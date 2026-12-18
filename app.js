import {initializeApp} from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js';
import {getAuth,onAuthStateChanged,GoogleAuthProvider,signInWithPopup,signInWithRedirect,getRedirectResult,signInAnonymously,signOut} from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-auth.js';
import {getFirestore,doc,setDoc,updateDoc,getDoc,onSnapshot,collection,query,where,getDocs} from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-firestore.js';

/* ================= Firestore wrapper ================= */
const wrapDoc=s=>({exists:s.exists(),id:s.id,data:()=>s.data()});
function mkdb(fs){return{
  doc:p=>{const r=doc(fs,p);return{set:d=>setDoc(r,d),update:d=>updateDoc(r,d),get:async()=>wrapDoc(await getDoc(r)),onSnapshot:(cb,e)=>onSnapshot(r,s=>cb(wrapDoc(s)),e)}},
  collection:p=>{const q=qq=>({where:(f,o,v)=>q(query(qq,where(f,o,v))),get:()=>getDocs(qq),onSnapshot:(cb,e)=>onSnapshot(qq,cb,e)});return q(collection(fs,p))}
}}

/* ================= state & helpers ================= */
const S={db:null,auth:null,me:null,gmap:{},sum:{},myMembers:[],leagueNames:{},league:null,lid:null,members:[],trades:[],chat:[],tab:'mk',sport:'ALL',game:null,ready:false,loaded:false,unsub:[],pendingJoin:'',userName:'',sheet:null};
const $=id=>document.getElementById(id);
const esc=v=>String(v??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const pad=n=>String(n).padStart(2,'0');
const today=()=>{const d=new Date();return d.getFullYear()+'-'+pad(d.getMonth()+1)+'-'+pad(d.getDate())};
const ld=s=>{const[y,m,d]=String(s).split('-').map(Number);return new Date(y,m-1,d)};
const daysBetween=(a,b)=>Math.round((ld(b)-ld(a))/864e5);
const r2=n=>Math.round(n*100)/100;
const money=n=>(n<0?'-':'')+'$'+Math.abs(n).toLocaleString(undefined,{minimumFractionDigits:2,maximumFractionDigits:2});
const money0=n=>(n<0?'-':'')+'$'+Math.abs(n).toLocaleString(undefined,{maximumFractionDigits:0});
const cents=p=>Math.round(p*100)+'¢';
const fl=l=>l>0?'+'+l:l===0?'PK':''+l;
const rid=()=>(crypto.randomUUID?crypto.randomUUID():Date.now().toString(36)+Math.random().toString(36).slice(2)).replace(/-/g,'').slice(0,16);
const mkCode=()=>Array.from({length:6},()=>'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'[Math.floor(Math.random()*32)]).join('');
const store={get(k){try{return localStorage.getItem(k)}catch(e){return null}},set(k,v){try{localStorage.setItem(k,v)}catch(e){}},del(k){try{localStorage.removeItem(k)}catch(e){}}};
const jget=(k,d)=>{try{return JSON.parse(store.get(k))||d}catch(e){return d}};
function toast(t){const e=$('toast');e.textContent=t;e.style.display='block';clearTimeout(toast.t);toast.t=setTimeout(()=>e.style.display='none',2600)}
const SP={NFL:'NFL',NBA:'NBA',CFB:'College football'};
const clamp=p=>Math.min(.99,Math.max(.01,p));

/* ================= probability model ================= */
function Phi(x){const t=1/(1+.2316419*Math.abs(x)),d=.3989423*Math.exp(-x*x/2),p=d*t*(.3193815+t*(-.3565638+t*(1.781478+t*(-1.821256+t*1.330274))));return x>0?1-p:p}
function PhiInv(p){p=Math.min(.999,Math.max(.001,p));let lo=-6,hi=6;for(let i=0;i<50;i++){const m=(lo+hi)/2;Phi(m)<p?lo=m:hi=m}return(lo+hi)/2}
const CFG={NFL:{P:4,Q:15,sdM:13.5,sdT:13},CFB:{P:4,Q:15,sdM:16,sdT:17},NBA:{P:4,Q:12,sdM:12,sdT:17}};
function frac(g){
  if(!g||g.state==='pre')return 1;if(g.final||g.state==='post')return 0;
  const c=CFG[g.sport],tot=c.P*c.Q,p=g.period||1,s=(g.clock||0)/60;
  if(g.half)return .5;
  if(p>c.P)return Math.max(.004,s/tot);
  return Math.max(.004,((c.P-p)*c.Q+s)/tot);
}
const imp=a=>a==null?null:a>0?100/(a+100):-a/(-a+100);
function lines(eid){const g=S.gmap[eid]||{},c=S.pre[eid]||{};return{spread:g.state==='pre'&&g.spread!=null?g.spread:(c.spread??g.spread),total:g.state==='pre'&&g.total!=null?g.total:(c.total??g.total),mlH:c.mlH??g.mlH,mlA:c.mlA??g.mlA}}
function homeWin(g){
  const L=lines(g.eid),sm=S.sum[g.eid];
  if(g.final)return(+g.home.score>+g.away.score)?1:(+g.home.score<+g.away.score)?0:.5;
  if(g.state==='in'&&sm&&sm.wp&&sm.wp.length)return clamp(sm.wp[sm.wp.length-1]);
  if(g.state==='pre'&&L.mlH!=null&&L.mlA!=null){const h=imp(L.mlH),a=imp(L.mlA);return clamp(h/(h+a))}
  const c=CFG[g.sport],f=frac(g),mu=(+g.home.score-+g.away.score)+(-(L.spread||0))*f;return clamp(Phi(mu/(c.sdM*Math.sqrt(f))));
}
function muSd(g){const c=CFG[g.sport],f=frac(g),sd=c.sdM*Math.sqrt(f);const wp=homeWin(g);return{mu:sd*PhiInv(wp),sd,f}}
function liveStat(eid,aid,key){const sm=S.sum[eid];if(!sm||!sm.stats)return null;const s=sm.stats[aid];if(!s)return null;return s[key]??0}

/* outcome of a market: 'yes' | 'no' | 'void' | null (still open) */
function outcome(m){
  const g=S.gmap[m.eid],fin=S.fin[m.eid]||(S.sum[m.eid]&&S.sum[m.eid].final?S.sum[m.eid]:null);
  const final=fin||(g&&g.final?{hs:+g.home.score,as:+g.away.score}:null);
  if(!final)return null;
  const hs=final.hs,as=final.as;
  if(m.type==='win')return hs>as?'yes':hs<as?'no':'void';
  if(m.type==='sp'){const v=hs-as+m.line;return v>0?'yes':v<0?'no':'void'}
  if(m.type==='tot'){const t=hs+as;return t>m.line?'yes':t<m.line?'no':'void'}
  if(m.type==='pp'){if(!fin||!fin.stats)return null;const s=fin.stats[m.aid];if(!s)return 'void';const v=s[m.key]??0;return v>m.line?'yes':'no'}
  return null;
}
function priceYes(m){
  const o=outcome(m);if(o)return o==='yes'?1:o==='no'?0:.5;
  const g=S.gmap[m.eid];if(!g)return lastPrice(m.mk)??.5;
  if(m.type==='win')return homeWin(g);
  const c=CFG[g.sport];
  if(m.type==='sp'){const{mu,sd}=muSd(g);return clamp(Phi((mu+m.line)/sd))}
  if(m.type==='tot'){const f=frac(g),L=lines(g.eid),cur=(+g.home.score||0)+(+g.away.score||0);const exp=cur+(L.total??m.line)*f;return clamp(Phi((exp-m.line)/(c.sdT*Math.sqrt(f))))}
  if(m.type==='pp'){
    if(g.state==='in'&&!S.sum[g.eid])return lastPrice(m.mk)??.5;
    const f=frac(g),cur=liveStat(g.eid,m.aid,m.key)||0;if(cur>m.line)return .99;
    const avg=m.avg||m.line,k=g.sport==='NBA'?(m.key==='points'?.33:.45):.5;const exp=cur+avg*f,sd=Math.max(k*avg*Math.sqrt(f),.35);
    return clamp(Phi((exp-m.line)/sd))}
  return .5;
}
const priceSide=(m,side)=>{const p=priceYes(m);return side==='yes'?p:1-p};
function lastPrice(mk){let t=null;for(const x of S.trades)if(x.mk===mk&&(!t||x.at>t.at))t=x;return t?t.price_yes??(t.side==='yes'?t.price:1-t.price):null}

/* ================= markets for a game ================= */
function marketsFor(g){
  const L=lines(g.eid),H=g.home.name,A=g.away.name,ms=[];
  ms.push({mk:`${g.eid}|win`,eid:g.eid,sport:g.sport,type:'win',line:0,start:g.start,title:`${A} at ${H}: who wins?`,yes:H,no:A});
  if(L.spread!=null&&L.spread!==0){const s=L.spread,fav=s<0?H:A,n=Math.floor(Math.abs(s))+1;
    ms.push({mk:`${g.eid}|sp|${s}`,eid:g.eid,sport:g.sport,type:'sp',line:s,start:g.start,title:`${fav} wins by ${n}+`,sub:`Spread: ${H} ${fl(s)}`,yes:`${H} ${fl(s)}`,no:`${A} ${fl(-s)}`})}
  if(L.total!=null)ms.push({mk:`${g.eid}|tot|${L.total}`,eid:g.eid,sport:g.sport,type:'tot',line:L.total,start:g.start,title:`Over ${L.total} total points`,sub:`${A} + ${H} combined`,yes:'Over',no:'Under'});
  const props={};for(const p of (S.pre[g.eid]||{}).props||g.props||[])props[p.aid+':'+p.key+'|'+p.line]=p;
  for(const t of S.trades)if(t.eid===g.eid&&t.m&&t.m.type==='pp')props[t.m.aid+':'+t.m.key+'|'+t.m.line]={aid:t.m.aid,key:t.m.key,line:t.m.line,avg:t.m.avg,name:t.m.name,label:t.m.label,team:t.m.team};
  for(const p of Object.values(props))ms.push({mk:`${g.eid}|pp|${p.aid}|${p.key}|${p.line}`,eid:g.eid,sport:g.sport,type:'pp',line:p.line,aid:p.aid,key:p.key,avg:p.avg||p.line,name:p.name,label:p.label,team:p.team,start:g.start,title:`${p.name}: ${Math.ceil(p.line)}+ ${String(p.label).toLowerCase()}`,sub:p.team,yes:'Yes',no:'No'});
  return ms;
}

/* ================= ESPN live data ================= */
const API='https://site.api.espn.com/apis/site/v2/sports/';
const FEED={NFL:'football/nfl',NBA:'basketball/nba',CFB:'football/college-football'};
const num=x=>{if(x==null||x==='')return null;if(/even/i.test(x))return 100;const n=parseFloat(String(x).replace(/^[ou]/i,''));return isNaN(n)?null:n};
const etDay=off=>new Date(Date.now()+off*864e5).toLocaleDateString('en-CA',{timeZone:'America/New_York'}).replace(/-/g,'');
S.pre=jget('br-pre',{});S.fin=jget('br-fin',{});
async function getJSON(u){const r=await fetch(u);if(!r.ok)throw new Error('HTTP '+r.status);return r.json()}
function parseOdds(o,homeAbbr){
  if(!o)return{};const c=x=>(x&&(x.close||x.open))||{};const ps=o.pointSpread||{},ml=o.moneyline||{},tt=o.total||{};
  let spread=num(c(ps.home).line);
  if(spread==null&&o.details){const d=String(o.details);if(/even|pk/i.test(d))spread=0;else{const m=d.match(/^(\S+)\s+([-+]?\d+(\.\d+)?)/);if(m){const v=Math.abs(+m[2]);spread=m[1]===homeAbbr?-v:v}}}
  return{spread,mlH:num(c(ml.home).odds)??num(o.homeTeamOdds&&o.homeTeamOdds.moneyLine),mlA:num(c(ml.away).odds)??num(o.awayTeamOdds&&o.awayTeamOdds.moneyLine),total:num(c(tt.over).line)??num(o.overUnder)};
}
function makeProps(sport,comp){
  const out=[];
  for(const t of comp.competitors||[]){
    const rec=(t.records||[]).find(r=>r.type==='total'||r.name==='overall')||(t.records||[])[0];
    const gp=rec?String(rec.summary||'').split('-').reduce((a,b)=>a+(+b||0),0):0;
    for(const L of t.leaders||[]){
      const top=(L.leaders||[])[0];if(!top||!top.athlete)continue;const n=String(L.name||'');let key,label,pg;
      if(sport==='NBA'){if(n.startsWith('points')){key='points';label='Points'}else if(n.startsWith('rebounds')){key='rebounds';label='Rebounds'}else if(n.startsWith('assists')){key='assists';label='Assists'}else continue;pg=+top.value}
      else{if(n.startsWith('passing')){key='passingYards';label='Pass yds'}else if(n.startsWith('rushing')){key='rushingYards';label='Rush yds'}else if(n.startsWith('receiving')){key='receivingYards';label='Rec yds'}else continue;if(!gp)continue;pg=+top.value/gp;if(pg<(key==='passingYards'?150:35))continue}
      if(!(pg>0))continue;
      out.push({id:top.athlete.id+':'+key,aid:String(top.athlete.id),name:top.athlete.displayName||top.athlete.shortName,key,label,line:Math.floor(pg)+.5,avg:r2(pg),team:t.team&&t.team.abbreviation});
    }
  }
  return out;
}
function parseEvent(sport,ev){
  const c=(ev.competitions||[])[0];if(!c)return null;
  const h=c.competitors.find(x=>x.homeAway==='home'),a=c.competitors.find(x=>x.homeAway==='away');if(!h||!a)return null;
  const stt=c.status||ev.status||{},st=stt.type||{};
  const tm=x=>{const r=(x.records||[]).find(r=>r.type==='total'||r.name==='overall');return{name:x.team.shortDisplayName||x.team.displayName,abbr:x.team.abbreviation,score:x.score,color:x.team.color?'#'+x.team.color:'#667',logo:x.team.logo||'',rec:r?r.summary:''}};
  const g={id:sport+':'+ev.id,eid:String(ev.id),sport,start:ev.date,state:st.state,final:!!st.completed,detail:st.shortDetail||'',half:/HALFTIME/.test(st.name||''),period:stt.period,clock:stt.clock,home:tm(h),away:tm(a),note:(c.notes&&c.notes[0]&&c.notes[0].headline)||'',...parseOdds((c.odds||[])[0],h.team.abbreviation),props:[]};
  const sit=c.situation&&c.situation.lastPlay&&c.situation.lastPlay.probability;
  if(sit&&g.state==='in'&&sit.homeWinPercentage!=null){const sm=S.sum[g.eid]||(S.sum[g.eid]={wp:[]});if(!sm.full){sm.wp=sm.wp||[];if(sm.wp[sm.wp.length-1]!==sit.homeWinPercentage)sm.wp.push(sit.homeWinPercentage)}}
  if(g.state==='pre'){g.props=makeProps(sport,c);S.pre[g.eid]={spread:g.spread,total:g.total,mlH:g.mlH,mlA:g.mlA,props:g.props.length?g.props:(S.pre[g.eid]||{}).props||[],start:g.start};S.preDirty=true}
  return g;
}
async function loadDay(sport,day){
  const u=`${API}${FEED[sport]}/scoreboard${day?`?dates=${day}`:''}${sport==='CFB'?(day?'&':'?')+'groups=80':''}`;
  try{const j=await getJSON(u);for(const ev of j.events||[]){const g=parseEvent(sport,ev);if(g)S.gmap[g.eid]=g}return true}catch(e){return false}
}
async function fast(){
  const r=await Promise.all([loadDay('NFL',''),loadDay('NBA',etDay(0)),loadDay('CFB',etDay(0))]);
  if(r.some(Boolean))S.loaded=true;else if(!S.loaded)S.feedErr=true;
  savePre();refreshUI();
}
async function slow(){
  const jobs=[loadDay('NBA',etDay(-1)),loadDay('NBA',etDay(1)),loadDay('NBA',etDay(2))];
  for(let i=-1;i<=7;i++)if(i)jobs.push(loadDay('CFB',etDay(i)));
  await Promise.all(jobs);S.loaded=true;savePre();refreshUI();
}
function savePre(){
  if(!S.preDirty)return;S.preDirty=false;
  for(const[k,v]of Object.entries(S.pre))if(v.start&&Date.now()-Date.parse(v.start)>10*864e5)delete S.pre[k];
  store.set('br-pre',JSON.stringify(S.pre));
}
function parseSummary(j,sport){
  const c=j.header&&j.header.competitions&&j.header.competitions[0];if(!c)return null;
  const st=(c.status||{}).type||{};
  const h=c.competitors.find(x=>x.homeAway==='home'),a=c.competitors.find(x=>x.homeAway==='away');
  const r={final:!!st.completed,state:st.state,hs:+(h&&h.score)||0,as:+(a&&a.score)||0,stats:{},wp:(j.winprobability||[]).map(x=>x.homeWinPercentage),full:true,teams:[],sport};
  r.cands=[];
  for(const team of (j.boxscore&&j.boxscore.players)||[]){const abbr=team.team&&team.team.abbreviation;for(const cat of team.statistics||[]){
    const keys=cat.keys||[];
    for(const at of cat.athletes||[]){const id=at.athlete&&String(at.athlete.id);if(!id||at.didNotPlay||!(at.stats||[]).length)continue;
      const o=r.stats[id]||(r.stats[id]={});keys.forEach((k,i)=>{const v=parseFloat(at.stats[i]);if(!isNaN(v)&&!(k in o))o[k]=v});
      r.cands.push({aid:id,name:at.athlete.displayName||at.athlete.shortName,team:abbr,cat:cat.name||'',o})}
  }}
  for(const t of (j.boxscore&&j.boxscore.teams)||[])r.teams.push({side:t.homeAway,stats:(t.statistics||[]).map(s=>[s.label||s.name,s.displayValue])});
  return r;
}
const sumAt={},derived={};
async function deriveProps(g){
  if(derived[g.eid])return;derived[g.eid]=1;
  const sm=S.sum[g.eid];if(!sm||!sm.cands)return;
  const want=[],seen=new Set(),add=(c,key,label)=>{const k=c.aid+key;if(!seen.has(k)){seen.add(k);want.push({...c,key,label})}};
  const teams=[...new Set(sm.cands.map(c=>c.team))];
  for(const t of teams){const cs=sm.cands.filter(c=>c.team===t);const top=(f,n)=>cs.filter(c=>c.o[f]!=null).sort((a,b)=>b.o[f]-a.o[f]).slice(0,n);
    if(g.sport==='NBA'){top('points',2).forEach(c=>add(c,'points','Points'));top('rebounds',1).forEach(c=>add(c,'rebounds','Rebounds'));top('assists',1).forEach(c=>add(c,'assists','Assists'))}
    else{cs.filter(c=>c.cat==='passing').sort((a,b)=>(b.o.passingYards||0)-(a.o.passingYards||0)).slice(0,1).forEach(c=>add(c,'passingYards','Pass yds'));
      cs.filter(c=>c.cat==='rushing').sort((a,b)=>(b.o.rushingYards||0)-(a.o.rushingYards||0)).slice(0,1).forEach(c=>add(c,'rushingYards','Rush yds'));
      cs.filter(c=>c.cat==='receiving').sort((a,b)=>(b.o.receivingYards||0)-(a.o.receivingYards||0)).slice(0,1).forEach(c=>add(c,'receivingYards','Rec yds'))}}
  const out=[];
  await Promise.all(want.map(async c=>{try{
    const j=await getJSON(`https://site.web.api.espn.com/apis/common/v3/sports/${FEED[g.sport]}/athletes/${c.aid}/overview`);
    const st=j.statistics||{},lab=st.labels||[],sp=(st.splits||[])[0];if(!sp)return;const v=x=>parseFloat(String(sp.stats[lab.indexOf(x)]||'').replace(/,/g,''));
    let avg;
    if(g.sport==='NBA')avg=v({points:'PTS',rebounds:'REB',assists:'AST'}[c.key]);
    else{const gp=v('GP'),yd=v('YDS');avg=gp>0?yd/gp:NaN;if(!(avg>=(c.key==='passingYards'?120:25)))return}
    if(!(avg>0))return;
    out.push({id:c.aid+':'+c.key,aid:c.aid,name:c.name,key:c.key,label:c.label,line:Math.floor(avg)+.5,avg:r2(avg),team:c.team});
  }catch(e){}}));
  if(out.length){out.sort((a,b)=>a.team<b.team?-1:1);S.pre[g.eid]={...(S.pre[g.eid]||{start:g.start}),props:out};S.preDirty=true;savePre();refreshUI()}
}
async function fetchSum(eid,sport){
  sumAt[eid]=Date.now();
  try{const r=parseSummary(await getJSON(`${API}${FEED[sport]}/summary?event=${eid}`),sport);if(!r)return;
    const prev=S.sum[eid];if(prev&&prev.wp&&!r.wp.length)r.wp=prev.wp;S.sum[eid]=r;
    const g=S.gmap[eid];if(g&&g.state==='in'&&!((S.pre[eid]||{}).props||[]).length)deriveProps(g);
    if(r.final){const keep={};for(const[k,v]of Object.entries(r.stats))keep[k]=Object.fromEntries(Object.entries(v).filter(([x])=>['points','rebounds','assists','passingYards','rushingYards','receivingYards'].includes(x)));S.fin[eid]={hs:r.hs,as:r.as,stats:keep,t:Date.now()};
      for(const[k,v]of Object.entries(S.fin))if(Date.now()-v.t>60*864e5)delete S.fin[k];store.set('br-fin',JSON.stringify(S.fin))}
  }catch(e){}
}
async function pollSums(){
  const want=new Map(),now=Date.now();
  if(S.game){const g=S.gmap[S.game];if(g&&g.state!=='pre'&&!S.fin[g.eid])want.set(g.eid,[g.sport,15e3])}
  for(const t of S.trades){const g=S.gmap[t.eid];if(S.fin[t.eid]||(g&&g.state==='pre')||want.has(t.eid))continue;
    want.set(t.eid,[t.sport,g&&g.state==='in'?45e3:6e4])}
  const jobs=[];for(const[eid,[sport,every]]of want)if(!sumAt[eid]||now-sumAt[eid]>=every)jobs.push(fetchSum(eid,sport));
  if(jobs.length){await Promise.all(jobs);refreshUI()}
}

/* ================= portfolio math ================= */
function book(uid){
  const L=S.league,m=S.members.find(x=>x.uid===uid);if(!L||!m)return null;
  const base=+L.start+(+L.daily)*Math.max(0,daysBetween(m.joined,today()));let cash=base;
  const pos={};
  for(const t of [...S.trades].sort((a,b)=>a.at-b.at)){if(t.uid!==uid)continue;const k=t.mk+'|'+t.side;const p=pos[k]||(pos[k]={k,mk:t.mk,side:t.side,m:t.m,shares:0,cost:0,first:t.at});
    if(t.act==='buy'){cash-=t.stake;p.shares+=t.shares;p.cost+=t.stake}else{cash+=t.stake;const avg=p.shares>0?p.cost/p.shares:0;p.shares-=t.shares;p.cost-=avg*t.shares}}
  const open=[],closed=[];let value=0;
  for(const p of Object.values(pos)){if(p.shares<1e-6)continue;const o=outcome(p.m);
    if(o){const pay=o==='void'?Math.max(0,p.cost):(o===p.side?p.shares:0);cash+=pay;closed.push({...p,o,pay})}
    else{const px=priceSide(p.m,p.side),v=p.shares*px;value+=v;open.push({...p,px,v})}}
  return{base,cash:r2(cash),value:r2(value),total:r2(cash+value),open,closed};
}
const nick=uid=>(S.members.find(m=>m.uid===uid)||{}).nick||'Someone';

/* ================= rendering ================= */
const logo=t=>t.logo?`<img class="logo" src="${esc(t.logo)}" alt="" loading="lazy">`:`<span class="lg" style="background:${esc(t.color)}">${esc(t.abbr)}</span>`;
function status(g){
  if(g.final)return '<b>Final</b>';
  if(g.state==='in')return `<span class="live">● ${esc(g.detail)}</span>`;
  const t=new Date(g.start),same=t.toDateString()===new Date().toDateString();
  return (same?'':t.toLocaleDateString([],{weekday:'short'})+' ')+t.toLocaleTimeString([],{hour:'numeric',minute:'2-digit'});
}
function renderHead(){
  const sel=$('lgSel');
  if(S.myMembers.length){sel.hidden=false;sel.innerHTML=S.myMembers.map(m=>`<option value="${esc(m.leagueId)}"${m.leagueId===S.lid?' selected':''}>${esc(S.leagueNames[m.leagueId]||'League')}</option>`).join('')+'<option value="__new">+ Start or join a league</option>'}else sel.hidden=true;
  const b=S.league&&book(S.me);
  if(b){const pl=b.total-b.base;
    $('bank').innerHTML=`<div><small>Portfolio</small><div class="num">${money(b.total)}</div></div><div class="stat"><b>${money(b.cash)}</b>cash</div><div class="stat"><b style="color:${pl>=0?'#5be3a0':'#ff8a9b'}">${pl>=0?'+':''}${money(pl)}</b>all-time</div><div class="stat"><b>+${money0(+S.league.daily)}</b>tomorrow</div>`}
  else if(S.ready)$('bank').innerHTML='<div><small>Play money only. No real dollars, ever.</small><div class="num" style="font-size:30px">Trade the game, not your wallet</div></div>';
  const tabs=[['mk','Markets'],['pf','Portfolio'],['lb','Leaderboard'],['chat','Chat'],['league','League']];
  const nav=$('nav');nav.hidden=!S.league||S.tab==='join';
  nav.innerHTML=tabs.map(([k,t])=>`<button data-tab="${k}" aria-current="${S.tab===k}">${t}</button>`).join('');
}
function refreshUI(){renderView();updSheet()}
function renderView(force){
  const v=$('view'),a=document.activeElement;
  if(!force&&a&&v.contains(a)&&/INPUT|SELECT|TEXTAREA/.test(a.tagName)){if(S.tab==='chat')renderMsgs();renderHead();return}
  if(!S.me)return;renderHead();if(!S.ready)return;
  if(!S.league||S.tab==='join'){v.innerHTML=viewJoin();return}
  if(S.tab==='mk'&&S.game){v.innerHTML=viewGame();drawWP();return}
  const f={mk:viewMarkets,pf:viewPortfolio,lb:viewLeader,chat:viewChat,league:viewLeague}[S.tab]||viewMarkets;
  v.innerHTML=f();if(S.tab==='chat')renderMsgs(force);
}
function card(g){
  const ms=marketsFor(g),m=ms[0],p=priceYes(m),dis=!!outcome(m)||g.final,sc=g.state!=='pre';
  const row=(t,side,px)=>`<div class="trow">${logo(t)}<div class="tn">${esc(t.name)}<small>${esc(t.rec)}</small></div><span class="sc">${sc?esc(t.score):''}</span><button class="px ${side==='no'?'no':''}" data-buy="${esc(m.mk)}" data-side="${side}" data-g="${esc(g.eid)}" ${dis?'disabled':''}>${cents(px)}</button></div>`;
  return `<div class="card"><div class="ghead"><span><b>${esc(g.sport)}</b>${g.note?' · '+esc(g.note):''}</span><span>${status(g)}</span></div>
  ${row(g.away,'no',1-p)}${row(g.home,'yes',p)}
  <div class="open"><span>${ms.length} market${ms.length>1?'s':''}</span><button data-game="${esc(g.eid)}">${g.state==='in'?'Live chart & stats':'All markets'} ›</button></div></div>`;
}
function viewMarkets(){
  const chips=['ALL','NFL','NBA','CFB'].map(s=>`<button class="chip" data-sport="${s}" aria-pressed="${S.sport===s}">${s==='ALL'?'All':SP[s]}</button>`).join('');
  if(!S.loaded)return `<div class="chips">${chips}</div><div class="empty">${S.feedErr?'Couldn’t reach the live feed. Retrying…':'Loading live games…'}</div>`;
  const gs=Object.values(S.gmap).filter(g=>S.sport==='ALL'||g.sport===S.sport).sort((a,b)=>Date.parse(a.start)-Date.parse(b.start));
  const live=gs.filter(g=>g.state==='in'),up=gs.filter(g=>g.state==='pre'),fin=gs.filter(g=>g.final&&Date.now()-Date.parse(g.start)<20*36e5).reverse();
  let out=`<div class="chips">${chips}</div>`;
  if(live.length)out+=`<div class="sec"><span class="dot"></span>Live now</div>`+live.map(card).join('');
  let last='';for(const g of up){const d=new Date(g.start).toLocaleDateString([],{weekday:'long',month:'short',day:'numeric'});if(d!==last){out+=`<div class="sec">${d}</div>`;last=d}out+=card(g)}
  if(fin.length)out+=`<div class="sec">Final</div>`+fin.map(card).join('');
  if(!live.length&&!up.length&&!fin.length)out+='<div class="empty">No games right now.</div>';
  return out+'<p class="note">Prices move live with ESPN win probability and the score. A share pays $1 if you’re right and $0 if you’re wrong. Sell any time before the game ends.</p>';
}
function mktRow(m){
  const p=priceYes(m),o=outcome(m),dis=!!o,g=S.gmap[m.eid];let sub=m.sub||'';
  if(m.type==='pp'){const v=liveStat(m.eid,m.aid,m.key);sub=`${m.team} · ${v!=null?`now ${v} · `:''}season avg ${m.avg}`}
  if(m.type==='tot'&&g&&g.state!=='pre')sub=`${(+g.home.score||0)+(+g.away.score||0)} points so far`;
  return `<div class="mkt"><div class="mt">${esc(m.title)}</div><div class="ms">${esc(sub)}${o?` · <b>Settled: ${esc(o==='void'?'refunded':o==='yes'?m.yes:m.no)}</b>`:''}</div>
  <div class="yn"><button class="px" data-buy="${esc(m.mk)}" data-side="yes" data-g="${esc(m.eid)}" ${dis?'disabled':''}><small>${esc(m.yes)}</small>${cents(p)}</button><button class="px no" data-buy="${esc(m.mk)}" data-side="no" data-g="${esc(m.eid)}" ${dis?'disabled':''}><small>${esc(m.no)}</small>${cents(1-p)}</button></div></div>`;
}
function viewGame(){
  const g=S.gmap[S.game];if(!g)return '<button class="back" data-act="back">‹ All games</button><div class="empty">Game not found.</div>';
  const ms=marketsFor(g),hp=homeWin(g),sm=S.sum[g.eid],sc=g.state!=='pre';
  const side=t=>`<div>${logo(t)}<div class="tn">${esc(t.name)}</div>${sc?`<div class="big">${esc(t.score)}</div>`:`<div class="note" style="margin:0">${esc(t.rec)}</div>`}</div>`;
  let h=`<button class="back" data-act="back">‹ All games</button>
  <div class="card"><div class="ghead"><span><b>${esc(g.sport)}</b>${g.note?' · '+esc(g.note):''}</span><span>${status(g)}</span></div>
  <div class="board">${side(g.away)}<div class="clock">${g.final?'FINAL':g.state==='in'?esc(g.detail):'vs'}</div>${side(g.home)}</div>
  <div class="wpbar"><span style="width:${(1-hp)*100}%;background:${esc(g.away.color)}"></span><span style="width:${hp*100}%;background:${esc(g.home.color)}"></span></div>
  <div class="wplab"><span>${esc(g.away.abbr)} ${Math.round((1-hp)*100)}%</span><span style="color:var(--mute);font-weight:600">Win chance</span><span>${esc(g.home.abbr)} ${Math.round(hp*100)}%</span></div>
  ${sm&&sm.wp&&sm.wp.length>2?`<svg id="wp" role="img" aria-label="Win probability during the game"></svg>`:`<p class="note">${g.state==='pre'?'The live win-probability chart starts at kickoff.':'Loading the live chart…'}</p>`}
  </div><div class="card"><h2 class="h2">Markets</h2>${ms.map(mktRow).join('')}</div>`;
  if(sm&&sm.teams&&sm.teams.length===2){
    const aw=sm.teams.find(t=>t.side==='away')||sm.teams[0],hm=sm.teams.find(t=>t.side==='home')||sm.teams[1];
    const rows=aw.stats.slice(0,10).map(([lab,v],i)=>`<tr><td>${esc(v)}</td><td>${esc(lab)}</td><td>${esc((hm.stats[i]||[])[1])}</td></tr>`).join('');
    h+=`<div class="card"><h2 class="h2">Live stats</h2><table class="stbl"><thead><tr><th>${esc(g.away.abbr)}</th><th></th><th>${esc(g.home.abbr)}</th></tr></thead><tbody>${rows}</tbody></table></div>`;
  }
  return h;
}
function drawWP(){
  const svg=$('wp');if(!svg)return;const g=S.gmap[S.game],d=S.sum[g.eid].wp;
  const W=svg.clientWidth||320,H=150,py=12,x=i=>i/(d.length-1)*W,y=p=>py+(1-p)*(H-2*py);
  svg.setAttribute('viewBox',`0 0 ${W} ${H}`);
  svg.innerHTML=`<line x1="0" x2="${W}" y1="${y(.5)}" y2="${y(.5)}" stroke="currentColor" opacity=".2" stroke-dasharray="4 4"/>
  <text x="4" y="11" font-size="11" fill="currentColor" opacity=".6">${esc(g.home.abbr)}</text><text x="4" y="${H-2}" font-size="11" fill="currentColor" opacity=".6">${esc(g.away.abbr)}</text>
  <polyline points="${d.map((p,i)=>x(i).toFixed(1)+','+y(p).toFixed(1)).join(' ')}" fill="none" stroke="${esc(g.home.color)}" stroke-width="2.5" stroke-linejoin="round"/>
  <circle cx="${x(d.length-1)}" cy="${y(d[d.length-1])}" r="4" fill="${esc(g.home.color)}"/>`;
}
function viewPortfolio(){
  const b=book(S.me);if(!b)return '<div class="empty">Loading…</div>';
  const op=b.open.sort((a,c)=>c.v-a.v).map(p=>{const pl=p.v-p.cost,lab=p.side==='yes'?p.m.yes:p.m.no;
    return `<div class="pos"><div><div class="t">${esc(p.m.title)}</div><div class="s"><span class="side ${p.side}">${esc(lab)}</span> · ${p.shares.toFixed(1)} sh · avg ${cents(p.cost/p.shares)} → ${cents(p.px)}</div></div>
    <div class="amt"><b>${money(p.v)}</b><span class="${pl>=0?'up':'dn'}">${pl>=0?'+':''}${money(pl)}</span><br><button class="btn ghost" style="min-height:34px;padding:4px 14px;margin-top:4px" data-buy="${esc(p.mk)}" data-side="${p.side}" data-g="${esc(p.m.eid)}" data-sell="1">Sell</button></div></div>`}).join('');
  const cl=b.closed.sort((a,c)=>c.first-a.first).slice(0,40).map(p=>{const pl=p.pay-p.cost,lab=p.side==='yes'?p.m.yes:p.m.no;
    return `<div class="pos"><div><div class="t">${esc(p.m.title)}</div><div class="s"><span class="side ${p.side}">${esc(lab)}</span> · ${p.o==='void'?'refunded':p.o===p.side?'won':'lost'}</div></div><div class="amt"><b>${money(p.pay)}</b><span class="${pl>=0?'up':'dn'}">${pl>=0?'+':''}${money(pl)}</span></div></div>`}).join('');
  return `<div class="card"><div class="row2" style="gap:6px;grid-template-columns:1fr 1fr"><div><div class="note" style="margin:0">Cash</div><div class="num" style="font-size:28px">${money(b.cash)}</div></div><div><div class="note" style="margin:0">Positions</div><div class="num" style="font-size:28px">${money(b.value)}</div></div></div></div>
  <div class="card"><h2 class="h2">Open positions</h2>${op||'<p class="note">No open positions. Find a game in Markets.</p>'}</div>
  <div class="card"><h2 class="h2">Settled</h2>${cl||'<p class="note">Nothing settled yet.</p>'}</div>`;
}
function viewLeader(){
  const rows=S.members.map(m=>({m,b:book(m.uid)})).filter(x=>x.b).sort((a,c)=>c.b.total-a.b.total);
  const lb=rows.map((x,i)=>{const pl=x.b.total-x.b.base;return `<div class="lb"><span class="r">${i+1}</span><div><b>${esc(x.m.nick)}</b>${x.m.uid===S.me?' (you)':''}<div class="note" style="margin:0">${x.b.open.length} open · <span class="${pl>=0?'up':'dn'}">${pl>=0?'+':''}${money0(pl)}</span></div></div><div class="amt"><b>${money(x.b.total)}</b></div></div>`}).join('');
  const acts=[...S.trades].sort((a,c)=>c.at-a.at).slice(0,40).map(t=>{const lab=t.side==='yes'?t.m.yes:t.m.no;
    return `<div class="feed"><time>${new Date(t.at).toLocaleString([],{weekday:'short',hour:'numeric',minute:'2-digit'})}</time><b>${esc(nick(t.uid))}</b> ${t.act==='buy'?'bought':'sold'} ${money0(t.stake)} of <span class="side ${t.side}">${esc(lab)}</span> at ${cents(t.price)} · ${esc(t.m.title)}</div>`}).join('');
  return `<div class="card"><h2 class="h2">${esc(S.league.name)}</h2>${lb}<p class="note">Ranked by portfolio value: cash plus open positions at live prices.</p></div><div class="card"><h2 class="h2">Activity</h2>${acts||'<p class="note">No trades yet.</p>'}</div>`;
}
function viewChat(){return `<div class="card chat"><div id="msgs" aria-live="polite"></div><form id="fChat"><input id="cTxt" maxlength="500" autocomplete="off" placeholder="Talk some trash…" aria-label="Message"><button class="btn">Send</button></form></div>`}
function renderMsgs(jump){
  const box=$('msgs');if(!box)return;const near=jump||box.scrollHeight-box.scrollTop-box.clientHeight<80;
  const ms=[...S.chat].sort((a,b)=>a.at-b.at).slice(-200);
  box.innerHTML=ms.length?ms.map(m=>`<div class="msg${m.uid===S.me?' me':''}"><div class="who">${m.uid===S.me?'You':esc(nick(m.uid))} · ${new Date(m.at).toLocaleString([],{weekday:'short',hour:'numeric',minute:'2-digit'})}</div><div class="tx">${esc(m.text)}</div></div>`).join(''):'<p class="note" style="text-align:center">No messages yet. Start the trash talk.</p>';
  if(near)box.scrollTop=box.scrollHeight;
}
const inviteUrl=()=>location.origin+location.pathname+'?join='+encodeURIComponent(S.league.code);
function viewLeague(){
  const L=S.league,isC=L.commish===S.me;
  return `<div class="row2"><div class="card"><h2 class="h2">Invite friends</h2><p>Send this link. Friends tap it, sign in, and they’re in.</p><div class="link">${esc(inviteUrl())}</div><button class="btn" data-act="share" style="width:100%">Share invite link</button><p class="note">League code: <b>${esc(L.code)}</b></p></div>
  <div class="card"><h2 class="h2">Rules</h2><p class="num" style="font-size:20px">${money0(+L.start)} to start · ${money0(+L.daily)} a day</p><p class="note">Each share pays $1 if it’s right and $0 if it’s wrong. Prices follow ESPN’s live win probability and the score. Exact pushes, and props on players who don’t play, are refunded.</p>
  ${isC?`<form id="fSet"><label>League name<input id="sName" maxlength="40" value="${esc(L.name)}"></label><div class="row2" style="gap:10px"><label>Starting dollars<input id="sStart" type="number" min="0" value="${esc(L.start)}"></label><label>Daily deposit<input id="sDaily" type="number" min="0" value="${esc(L.daily)}"></label></div><button class="btn">Save settings</button></form>`:`<p class="note">Commissioner: ${esc(nick(L.commish))}</p>`}</div></div>
  <div class="card"><h2 class="h2">Members (${S.members.length})</h2>${S.members.map(m=>`<div class="feed">${esc(m.nick)}${m.uid===S.me?' (you)':''} <time>joined ${esc(m.joined)}</time></div>`).join('')}</div>
  <button class="btn ghost" data-act="signout">Sign out</button>${S.isGuest?'<p class="note">You’re a guest on this device. Signing out or clearing your browser loses this account.</p>':''}`;
}
function viewJoin(){
  const code=S.pendingJoin;
  if(code&&!S.showCreate)return `<form class="card hero" id="fJoin"><h2>${S.inviteName?'Join '+esc(S.inviteName):'Join the league'}</h2><p class="note">You were invited. Pick the name your friends will see.</p><input type="hidden" id="jCode" value="${esc(code)}">
    <label style="text-align:left">Your name<input id="jNick" required maxlength="20" value="${esc(S.userName)}"></label><button class="btn">Join league</button><button type="button" class="btn ghost" data-act="showcreate">Start my own league instead</button></form>`;
  return `<div class="row2"><form class="card" id="fNew"><h2 class="h2">Start a league</h2><label>League name<input id="nName" required maxlength="40" placeholder="Sunday Degenerates"></label><label>Your name<input id="nNick" required maxlength="20" value="${esc(S.userName)}"></label>
    <div class="row2" style="gap:10px"><label>Starting dollars<input id="nStart" type="number" min="0" step="1" value="1000" required></label><label>Daily deposit<input id="nDaily" type="number" min="0" step="1" value="100" required></label></div><button class="btn">Create league</button></form>
  <form class="card" id="fJoin"><h2 class="h2">Have a code?</h2><label>League code<input id="jCode" required maxlength="6" autocomplete="off" style="text-transform:uppercase;letter-spacing:3px" placeholder="ABC123"></label><label>Your name<input id="jNick" required maxlength="20" value="${esc(S.userName)}"></label><button class="btn">Join league</button></form></div>
  ${S.league?'<button class="btn ghost" data-act="back2">Back to my league</button>':''}`;
}

/* ================= trade sheet ================= */
function findMarket(mk,eid){const g=S.gmap[eid];if(g){const m=marketsFor(g).find(x=>x.mk===mk);if(m)return m}const t=S.trades.find(x=>x.mk===mk&&x.m);return t?{...t.m,mk}:null}
function held(m,side){const b=book(S.me);return(b&&b.open.find(x=>x.mk===m.mk&&x.side===side))||null}
function openSheet(mk,eid,side,sell){const m=findMarket(mk,eid);if(!m)return;S.sheet={m,side,mode:sell?'sell':'buy',amt:'',sh:''};renderSheet();$('sheet').classList.add('on')}
function renderSheet(){
  const s=S.sheet;if(!s)return;const m=s.m,p=priceSide(m,s.side),h=held(m,s.side),b=book(S.me),g=S.gmap[m.eid];
  const lab=s.side==='yes'?m.yes:m.no;
  $('sheetIn').innerHTML=`<div class="sh-t">${esc(m.title)}</div><div class="sh-s">${g?esc(g.away.name+' @ '+g.home.name)+' · '+status(g).replace(/<[^>]+>/g,''):''}</div>
  <div class="seg"><button class="y" data-sside="yes" aria-pressed="${s.side==='yes'}">${esc(m.yes)} <span id="pY">${cents(priceSide(m,'yes'))}</span></button><button class="n" data-sside="no" aria-pressed="${s.side==='no'}">${esc(m.no)} <span id="pN">${cents(priceSide(m,'no'))}</span></button></div>
  ${s.mode==='buy'?`<div class="amtin"><span>$</span><input id="amt" inputmode="decimal" type="number" min="1" step="1" placeholder="0" value="${esc(s.amt)}" aria-label="Amount to spend"></div>
  <div class="quick">${[10,25,50,100].map(v=>`<button data-q="${v}">$${v}</button>`).join('')}<button data-q="max">Max</button></div>
  <div class="sumr"><span>Price</span><b id="sPx">${cents(p)}</b></div><div class="sumr"><span>Shares</span><b id="sSh">—</b></div><div class="sumr"><span>Payout if right</span><b id="sPay" class="up">—</b></div><div class="sumr"><span>Cash</span><b>${money(b?b.cash:0)}</b></div>
  <button class="go ${s.side==='no'?'no':''}" data-act="buy">Buy ${esc(lab)}</button>`
  :`<div class="amtin"><input id="shs" inputmode="decimal" type="number" min="0.01" step="0.01" placeholder="Shares to sell" value="${esc(s.sh)}" aria-label="Shares to sell"></div>
  <div class="quick"><button data-qs=".25">25%</button><button data-qs=".5">50%</button><button data-qs="1">All</button></div>
  <div class="sumr"><span>Sell price</span><b id="sPx">${cents(p)}</b></div><div class="sumr"><span>You get</span><b id="sGet">—</b></div>
  <button class="go sell" data-act="sell">Sell ${esc(lab)}</button>`}
  ${h?`<div class="hold">You own <b>${h.shares.toFixed(1)}</b> ${esc(lab)} shares · avg ${cents(h.cost/h.shares)} · worth <b id="hW">${money(h.shares*p)}</b>
   ${s.mode==='buy'?`<button class="back" data-mode="sell" style="display:block">Sell shares ›</button>`:`<button class="back" data-mode="buy" style="display:block">‹ Buy more</button>`}</div>`:''}
  <button class="btn ghost" data-act="close" style="width:100%;margin-top:12px">Close</button>`;
  updSheet();
}
function updSheet(){
  const s=S.sheet;if(!s||!$('sheet').classList.contains('on'))return;
  const m=s.m,p=priceSide(m,s.side),set=(id,t)=>{const e=$(id);if(e)e.textContent=t};
  set('pY',cents(priceSide(m,'yes')));set('pN',cents(priceSide(m,'no')));set('sPx',cents(p));
  const h=held(m,s.side);if(h)set('hW',money(h.shares*p));
  if(s.mode==='buy'){const a=+s.amt||0;set('sSh',a?(a/p).toFixed(2):'—');set('sPay',a?money(a/p):'—')}else{const n=+s.sh||0;set('sGet',n?money(n*p):'—')}
  const o=outcome(m),go=document.querySelector('#sheetIn .go');if(go&&o){go.disabled=true;go.textContent='Market settled'}
}
function closeSheet(){S.sheet=null;$('sheet').classList.remove('on')}
async function trade(act){
  const s=S.sheet;if(!s)return;const m=s.m,p=priceSide(m,s.side),g=S.gmap[m.eid];
  if(outcome(m)||(g&&g.final))return toast('This market has settled.');
  if(p<=.01||p>=.99)return toast('That price is at its limit.');
  const b=book(S.me);let shares,stake;
  if(act==='buy'){stake=r2(+s.amt||0);if(stake<1)return toast('Enter at least $1');if(stake>b.cash+1e-9)return toast(`You have ${money(b.cash)} cash`);shares=r2(stake/p)}
  else{const h=held(m,s.side);shares=r2(+s.sh||0);if(!h||shares<=0)return toast('Enter shares to sell');if(shares>h.shares)shares=Math.floor(h.shares*100)/100;stake=r2(shares*p);if(stake<=0)return toast('Nothing to sell')}
  const mm={eid:m.eid,sport:m.sport,type:m.type,line:m.line,start:m.start,title:m.title,yes:m.yes,no:m.no};
  if(m.type==='pp')Object.assign(mm,{aid:m.aid,key:m.key,avg:m.avg,name:m.name,label:m.label,team:m.team});
  try{const id=rid();await S.db.doc('bets/'+id).set({id,leagueId:S.lid,uid:S.me,stake,mk:m.mk,eid:m.eid,sport:m.sport,side:s.side,act,shares,price:r2(p),m:mm,at:Date.now()});
    toast(`${act==='buy'?'Bought':'Sold'} ${shares.toFixed(1)} ${s.side==='yes'?m.yes:m.no} at ${cents(p)}`);closeSheet();renderView(true)}
  catch(e){toast('Trade failed: '+(e.message||e))}
}

/* ================= leagues & auth ================= */
function stopL(){S.unsub.forEach(f=>{try{f()}catch(e){}});S.unsub=[]}
function openLeague(id){
  if(S.lid===id)return;stopL();S.lid=id;S.league=null;S.members=[];S.trades=[];S.chat=[];store.set('br-league',id);const db=S.db;
  S.unsub.push(db.doc('leagues/'+id).onSnapshot(s=>{if(s.exists){S.league={...s.data(),id};S.leagueNames[id]=S.league.name;if(S.tab==='join'&&!S.pendingJoin)S.tab='mk'}renderView()},err));
  S.unsub.push(db.collection('members').where('leagueId','==',id).onSnapshot(s=>{S.members=s.docs.map(d=>d.data());renderView()},err));
  S.unsub.push(db.collection('chat').where('leagueId','==',id).onSnapshot(s=>{S.chat=s.docs.map(d=>d.data());if(S.tab==='chat')renderMsgs()},err));
  S.unsub.push(db.collection('bets').where('leagueId','==',id).onSnapshot(s=>{S.trades=s.docs.map(d=>d.data()).filter(t=>t.mk&&t.m);renderView();updSheet();pollSums()},err));
}
function err(e){console.log('db error',e);toast('Connection problem: '+(e&&e.message||e))}
function clearJoin(){S.pendingJoin='';S.inviteName='';store.del('br-join');if(location.search)history.replaceState(null,'',location.pathname+location.hash)}
function showSignIn(){
  $('nav').hidden=true;$('lgSel').hidden=true;
  $('bank').innerHTML='<div><small>Play money only. No real dollars, ever.</small><div class="num" style="font-size:30px">Trade the game, not your wallet</div></div>';
  $('view').innerHTML=`<div class="card hero"><h2>${S.pendingJoin?'You’re invited':'Welcome'}</h2><p>${S.pendingJoin?'Sign in to join your friend’s league.':'A fake-money prediction market for NFL, NBA and college football. Prices move live during every game.'}</p>
  <button class="btn" data-act="google">Continue with Google</button><button class="btn ghost" data-act="guest">Play as a guest</button><p class="note">Guest accounts live on this device only.</p></div>`;
}
let started=false;
function start(){
  if(started)return;started=true;const db=S.db;
  db.collection('members').where('uid','==',S.me).onSnapshot(async s=>{
    S.myMembers=s.docs.map(d=>d.data()).sort((a,b)=>a.at-b.at);
    for(const m of S.myMembers)if(!S.leagueNames[m.leagueId]){try{const l=await db.doc('leagues/'+m.leagueId).get();if(l.exists)S.leagueNames[m.leagueId]=l.data().name}catch(e){}}
    if(S.pendingJoin&&!S.inviteChecked){S.inviteChecked=true;try{const q=await db.collection('leagues').where('code','==',S.pendingJoin).get();const d0=q.docs[0];
      if(d0){const L=d0.data(),lid=L.id||d0.id;S.inviteName=L.name;if(S.myMembers.some(m=>m.leagueId===lid)){clearJoin();store.set('br-league',lid)}else S.tab='join'}else{toast('That invite link is no longer valid');clearJoin()}}catch(e){}}
    S.ready=true;const want=store.get('br-league');
    const pick=S.myMembers.find(m=>m.leagueId===S.lid)||S.myMembers.find(m=>m.leagueId===want)||S.myMembers[S.myMembers.length-1];
    if(pick)openLeague(pick.leagueId);renderView(true);
  },err);
}
function boot(){
  fast();slow();setInterval(fast,20000);setInterval(slow,300000);setInterval(pollSums,5000);
  const F=(window.BR_CONFIG||{}).firebase||{};
  const app=initializeApp(F);S.auth=getAuth(app);S.db=mkdb(getFirestore(app));
  const jc=new URLSearchParams(location.search).get('join');if(jc)store.set('br-join',jc.toUpperCase());
  S.pendingJoin=(store.get('br-join')||'').toUpperCase();
  getRedirectResult(S.auth).catch(()=>{});
  onAuthStateChanged(S.auth,u=>{
    if(!u){S.me=null;showSignIn();return}
    if(S.me===u.uid)return;S.me=u.uid;S.userName=(u.displayName||'').split(' ')[0];S.isGuest=u.isAnonymous;
    $('view').innerHTML='<div class="empty">Loading your leagues…</div>';start();
  });
}

/* ================= events ================= */
document.addEventListener('click',async e=>{
  if(e.target.classList&&e.target.classList.contains('bg')){closeSheet();return}
  const t=e.target.closest('button');if(!t)return;const d=t.dataset;
  if(d.tab){S.tab=d.tab;S.game=null;renderView(true);scrollTo(0,0);return}
  if(d.sport){S.sport=d.sport;renderView(true);return}
  if(d.game){S.game=d.game;renderView(true);scrollTo(0,0);pollSums();return}
  if(d.buy){openSheet(d.buy,d.g,d.side,d.sell);return}
  if(d.sside&&S.sheet){S.sheet.side=d.sside;if(S.sheet.mode==='sell'&&!held(S.sheet.m,d.sside))S.sheet.mode='buy';renderSheet();return}
  if(d.mode&&S.sheet){S.sheet.mode=d.mode;renderSheet();return}
  if(d.q&&S.sheet){const b=book(S.me);S.sheet.amt=d.q==='max'?String(Math.floor(b.cash*100)/100):d.q;$('amt').value=S.sheet.amt;updSheet();return}
  if(d.qs&&S.sheet){const h=held(S.sheet.m,S.sheet.side);if(h){S.sheet.sh=String(Math.floor(h.shares*(+d.qs)*100)/100);$('shs').value=S.sheet.sh;updSheet()}return}
  switch(d.act){
    case 'close':closeSheet();break;
    case 'buy':trade('buy');break;
    case 'sell':trade('sell');break;
    case 'back':S.game=null;renderView(true);break;
    case 'back2':S.tab='mk';renderView(true);break;
    case 'showcreate':S.showCreate=true;renderView(true);break;
    case 'share':{const url=inviteUrl(),text=`Join my Bragging Rights league "${S.league.name}". Fake money, real bragging rights.`;
      if(navigator.share){try{await navigator.share({title:'Bragging Rights',text,url})}catch(x){}}else{try{await navigator.clipboard.writeText(text+' '+url);toast('Invite link copied')}catch(x){toast(url)}}break}
    case 'google':{const pr=new GoogleAuthProvider();try{await signInWithPopup(S.auth,pr)}catch(x){if(/popup|environment/.test(x.code||''))signInWithRedirect(S.auth,pr);else toast('Sign-in failed: '+(x.code||x.message))}break}
    case 'guest':try{await signInAnonymously(S.auth)}catch(x){toast('Guest sign-in failed: '+(x.code||x.message))}break;
    case 'signout':stopL();await signOut(S.auth);location.reload();break;
  }
});
$('lgSel').addEventListener('change',e=>{const v=e.target.value;if(v==='__new'){S.tab='join';S.showCreate=true;renderView(true)}else{S.tab='mk';S.game=null;openLeague(v);renderView(true)}});
document.addEventListener('input',e=>{const t=e.target;if(!S.sheet)return;if(t.id==='amt'){S.sheet.amt=t.value;updSheet()}else if(t.id==='shs'){S.sheet.sh=t.value;updSheet()}});
document.addEventListener('submit',async e=>{
  e.preventDefault();const f=e.target,v=id=>$(id).value.trim();
  try{
    if(f.id==='fChat'){const tx=v('cTxt');if(!tx||!S.lid)return;$('cTxt').value='';const id=rid();await S.db.doc('chat/'+id).set({id,leagueId:S.lid,uid:S.me,text:tx.slice(0,500),at:Date.now()});return}
    if(f.id==='fNew'){const id=rid(),code=mkCode();
      await S.db.doc('leagues/'+id).set({id,name:v('nName'),code,commish:S.me,start:Math.max(0,+v('nStart')||0),daily:Math.max(0,+v('nDaily')||0),created:Date.now()});
      store.set('br-league',id);S.leagueNames[id]=v('nName');await S.db.doc('members/'+id+'_'+S.me).set({leagueId:id,uid:S.me,nick:v('nNick'),joined:today(),at:Date.now()});
      clearJoin();S.showCreate=false;S.tab='league';openLeague(id);renderView(true);toast('League created. Share the invite link!')}
    if(f.id==='fJoin'){const code=v('jCode').toUpperCase();const q=await S.db.collection('leagues').where('code','==',code).get();
      if(!q.docs.length)return toast('No league with that code');const L=q.docs[0].data(),id=L.id||q.docs[0].id;
      if(!S.myMembers.some(m=>m.leagueId===id))await S.db.doc('members/'+id+'_'+S.me).set({leagueId:id,uid:S.me,nick:v('jNick'),joined:today(),at:Date.now()});
      store.set('br-league',id);S.leagueNames[id]=L.name;clearJoin();S.tab='mk';openLeague(id);renderView(true);toast('Welcome to '+L.name)}
    if(f.id==='fSet'){await S.db.doc('leagues/'+S.lid).update({name:v('sName'),start:Math.max(0,+v('sStart')||0),daily:Math.max(0,+v('sDaily')||0)});toast('Settings saved')}
  }catch(x){toast('Could not save: '+(x.message||x))}
});
addEventListener('resize',()=>{if(S.game)drawWP()});
boot();
