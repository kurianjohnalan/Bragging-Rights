import {initializeApp} from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-app.js';
import {getAuth,onAuthStateChanged,GoogleAuthProvider,signInWithPopup,signInWithRedirect,getRedirectResult,signInAnonymously,signOut} from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-auth.js';
import {getFirestore,doc,setDoc,updateDoc,getDoc,onSnapshot,collection,query,where,getDocs} from 'https://www.gstatic.com/firebasejs/10.12.2/firebase-firestore.js';

/* ---------- tiny Firestore wrapper ---------- */
const wrapDoc=s=>({exists:s.exists(),id:s.id,data:()=>s.data()});
function mkdb(fs){return{
  doc:p=>{const r=doc(fs,p);return{set:d=>setDoc(r,d),update:d=>updateDoc(r,d),get:async()=>wrapDoc(await getDoc(r)),onSnapshot:(cb,e)=>onSnapshot(r,s=>cb(wrapDoc(s)),e)}},
  collection:p=>{const q=qq=>({where:(f,o,v)=>q(query(qq,where(f,o,v))),get:()=>getDocs(qq),onSnapshot:(cb,e)=>onSnapshot(qq,cb,e)});return q(collection(fs,p))}
}}

/* ---------- state + helpers ---------- */
const S={db:null,auth:null,me:null,games:[],results:{},myMembers:[],leagueNames:{},league:null,lid:null,members:[],bets:[],chat:[],tab:'board',sport:'ALL',slip:[],mode:'single',slipOpen:false,openProps:{},ready:false,boardLoaded:false,unsub:[],pendingJoin:'',userName:''};
const $=id=>document.getElementById(id);
const esc=v=>String(v??'').replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const pad=n=>String(n).padStart(2,'0');
const ymdOf=d=>d.getFullYear()+pad(d.getMonth()+1)+pad(d.getDate());
const today=()=>{const d=new Date();return d.getFullYear()+'-'+pad(d.getMonth()+1)+'-'+pad(d.getDate())};
const ld=s=>{const[y,m,d]=String(s).split('-').map(Number);return new Date(y,m-1,d)};
const daysBetween=(a,b)=>Math.round((ld(b)-ld(a))/864e5);
const addDays=(d,n)=>{const x=new Date(d);x.setDate(x.getDate()+n);return x};
const r2=n=>Math.round(n*100)/100;
const money=n=>(n<0?'-':'')+'$'+Math.abs(n).toLocaleString(undefined,{minimumFractionDigits:Math.abs(n)%1?2:0,maximumFractionDigits:2});
const fo=a=>a==null?'':(a>0?'+':'')+a;
const fl=l=>l>0?'+'+l:l===0?'PK':''+l;
const dec=a=>a>0?1+a/100:1+100/Math.abs(a);
const toAm=d=>d>=2?Math.round((d-1)*100):Math.round(-100/(d-1));
const rid=()=>(crypto.randomUUID?crypto.randomUUID():Date.now().toString(36)+Math.random().toString(36).slice(2)).replace(/-/g,'').slice(0,16);
const mkCode=()=>Array.from({length:6},()=>'ABCDEFGHJKLMNPQRSTUVWXYZ23456789'[Math.floor(Math.random()*32)]).join('');
const store={get(k){try{return localStorage.getItem(k)}catch(e){return null}},set(k,v){try{localStorage.setItem(k,v)}catch(e){}},del(k){try{localStorage.removeItem(k)}catch(e){}}};
function toast(t){const e=$('toast');e.textContent=t;e.style.display='block';clearTimeout(toast.t);toast.t=setTimeout(()=>e.style.display='none',2800)}
const SP={NFL:'NFL',NBA:'NBA',CFB:'College football'};

/* ---------- ESPN feed ---------- */
const FEED={NFL:'football/nfl',NBA:'basketball/nba',CFB:'football/college-football'};
const API='https://site.api.espn.com/apis/site/v2/sports/';
const num=x=>{if(x==null||x==='')return null;if(/even/i.test(x))return 100;const n=parseFloat(String(x).replace(/^[ou]/i,''));return isNaN(n)?null:n};
function parseOdds(o,homeAbbr){
  if(!o) return {};
  const c=x=>(x&&(x.close||x.open))||{};
  const ps=o.pointSpread||{},ml=o.moneyline||{},tt=o.total||{};
  let spread=num(c(ps.home).line);
  if(spread==null&&o.details){const d=String(o.details);if(/even|pk/i.test(d))spread=0;else{const m=d.match(/^(\S+)\s+([-+]?\d+(\.\d+)?)/);if(m){const v=Math.abs(+m[2]);spread=m[1]===homeAbbr?-v:v}}}
  return {spread,sOH:num(c(ps.home).odds)||-110,sOA:num(c(ps.away).odds)||-110,
    mlH:num(c(ml.home).odds)??num(o.homeTeamOdds&&o.homeTeamOdds.moneyLine),mlA:num(c(ml.away).odds)??num(o.awayTeamOdds&&o.awayTeamOdds.moneyLine),
    total:num(c(tt.over).line)??num(o.overUnder),oO:num(c(tt.over).odds)||-110,oU:num(c(tt.under).odds)||-110};
}
const half=v=>Math.floor(v)+0.5;
function makeProps(sport,comp){
  const out=[];
  for(const t of comp.competitors||[]){
    const rec=(t.records||[]).find(r=>r.type==='total'||r.name==='overall')||(t.records||[])[0];
    const gp=rec?String(rec.summary||'').split('-').reduce((a,b)=>a+(+b||0),0):0;
    for(const L of t.leaders||[]){
      const top=(L.leaders||[])[0];if(!top||!top.athlete)continue;
      const n=String(L.name||'');let key,label,pg;
      if(sport==='NBA'){
        if(n.startsWith('points')){key='points';label='Points'}else if(n.startsWith('rebounds')){key='rebounds';label='Rebounds'}else if(n.startsWith('assists')){key='assists';label='Assists'}else continue;
        pg=+top.value;
      }else{
        if(n.startsWith('passing')){key='passingYards';label='Pass yds'}else if(n.startsWith('rushing')){key='rushingYards';label='Rush yds'}else if(n.startsWith('receiving')){key='receivingYards';label='Rec yds'}else continue;
        if(!gp)continue;pg=+top.value/gp;if(pg<15)continue;
      }
      if(!(pg>0))continue;
      out.push({id:top.athlete.id+':'+key,aid:String(top.athlete.id),name:top.athlete.displayName||top.athlete.shortName,key,label,line:half(pg),team:t.team&&t.team.abbreviation});
    }
  }
  return out;
}
function parseEvent(sport,ev){
  const c=(ev.competitions||[])[0];if(!c)return null;
  const h=c.competitors.find(x=>x.homeAway==='home'),a=c.competitors.find(x=>x.homeAway==='away');if(!h||!a)return null;
  const st=(c.status||ev.status||{}).type||{};
  const tm=x=>({name:x.team.shortDisplayName||x.team.displayName,abbr:x.team.abbreviation,score:x.score});
  const g={id:sport+':'+ev.id,eid:String(ev.id),sport,start:ev.date,state:st.state,final:!!st.completed,detail:st.shortDetail||'',home:tm(h),away:tm(a),note:(c.notes&&c.notes[0]&&c.notes[0].headline)||'',...parseOdds((c.odds||[])[0],h.team.abbreviation)};
  g.props=g.state==='pre'?makeProps(sport,c):[];
  if(g.final)S.results[g.eid]=S.results[g.eid]&&S.results[g.eid].stats?S.results[g.eid]:{final:true,hs:+g.home.score||0,as:+g.away.score||0};
  return g;
}
async function getJSON(u){const r=await fetch(u);if(!r.ok)throw new Error('HTTP '+r.status);return r.json()}
async function loadBoard(){
  const now=new Date(),from=ymdOf(addDays(now,-1));
  const jobs=[['NFL',`${API}${FEED.NFL}/scoreboard?dates=${from}-${ymdOf(addDays(now,8))}&limit=100`],
              ['NBA',`${API}${FEED.NBA}/scoreboard?dates=${from}-${ymdOf(addDays(now,2))}&limit=100`],
              ['CFB',`${API}${FEED.CFB}/scoreboard?dates=${from}-${ymdOf(addDays(now,8))}&groups=80&limit=200`]];
  const res=await Promise.allSettled(jobs.map(([,u])=>getJSON(u)));
  const games=[];let ok=0;
  res.forEach((r,i)=>{if(r.status!=='fulfilled')return;ok++;for(const ev of r.value.events||[]){const g=parseEvent(jobs[i][0],ev);if(g)games.push(g)}});
  if(ok){S.games=games;S.boardLoaded=true;S.boardErr=false}else S.boardErr=true;
  renderView();renderSlip();refreshResults();
}

/* ---------- results for grading ---------- */
try{S.results=JSON.parse(store.get('br-results')||'{}')}catch(e){S.results={}}
const fetching={};
function parseSummary(j){
  const c=j.header&&j.header.competitions&&j.header.competitions[0];if(!c)return null;
  const st=(c.status||{}).type||{};
  const h=c.competitors.find(x=>x.homeAway==='home'),a=c.competitors.find(x=>x.homeAway==='away');
  const r={final:!!st.completed,hs:+(h&&h.score)||0,as:+(a&&a.score)||0,stats:{}};
  for(const team of (j.boxscore&&j.boxscore.players)||[])for(const cat of team.statistics||[]){
    const keys=cat.keys||[];
    for(const at of cat.athletes||[]){
      const id=at.athlete&&String(at.athlete.id);if(!id||at.didNotPlay||!(at.stats||[]).length)continue;
      const o=r.stats[id]||(r.stats[id]={});
      keys.forEach((k,i)=>{const v=parseFloat(at.stats[i]);if(!isNaN(v)&&!(k in o))o[k]=v});
    }
  }
  return r;
}
async function refreshResults(){
  const need=new Map();
  for(const b of S.bets)for(const l of b.legs){
    const r=S.results[l.eid];
    if(Date.parse(l.start)>Date.now())continue;
    if(r&&r.final&&(l.type!=='prop'||r.stats))continue;
    need.set(l.eid,l.sport);
  }
  let changed=false;
  await Promise.all([...need].map(async([eid,sport])=>{
    if(fetching[eid]&&Date.now()-fetching[eid]<55000)return;fetching[eid]=Date.now();
    try{const r=parseSummary(await getJSON(`${API}${FEED[sport]}/summary?event=${eid}`));if(r){S.results[eid]=r;changed=true}}catch(e){}
  }));
  if(changed){
    const keep={};for(const[k,v]of Object.entries(S.results))if(v.final&&v.stats)keep[k]=v;
    store.set('br-results',JSON.stringify(keep));
    renderView();renderSlip();
  }
}

/* ---------- grading ---------- */
function grade(l){
  const r=S.results[l.eid];if(!r||!r.final)return 'pending';
  if(l.type==='prop'){
    if(!r.stats)return 'pending';
    const s=r.stats[l.aid];if(!s)return 'push';
    const v=s[l.key]??0;return v===l.line?'push':((v>l.line)===(l.pick==='over')?'win':'loss');
  }
  const a=r.as,h=r.hs;
  if(l.type==='ml'){if(a===h)return 'push';return((h>a)===(l.pick==='home'))?'win':'loss'}
  if(l.type==='spread'){const m=(l.pick==='home'?h-a:a-h)+l.line;return m===0?'push':m>0?'win':'loss'}
  if(l.type==='total'){const t=a+h;return t===l.line?'push':((t>l.line)===(l.pick==='over')?'win':'loss')}
  return 'pending';
}
function settle(b){
  const rs=b.legs.map(grade);
  if(rs.includes('loss'))return{st:'loss',ret:0,rs};
  if(rs.includes('pending'))return{st:'pending',ret:0,rs};
  let d=1;b.legs.forEach((l,i)=>{if(rs[i]==='win')d*=dec(l.odds)});
  if(d===1)return{st:'push',ret:b.stake,rs};
  return{st:'win',ret:r2(b.stake*d),rs};
}
const betDec=b=>b.legs.reduce((d,l)=>d*dec(l.odds),1);
function bank(uid){
  const m=S.members.find(m=>m.uid===uid),L=S.league;if(!m||!L)return null;
  const days=Math.max(0,daysBetween(m.joined,today()));
  let bal=+L.start+(+L.daily)*days,w=0,l=0,p=0,risk=0,profit=0;
  for(const b of S.bets)if(b.uid===uid){const r=settle(b);bal-=b.stake;bal+=r.ret;if(r.st==='pending')risk+=b.stake;else{profit+=r.ret-b.stake;if(r.st==='win')w++;else if(r.st==='loss')l++;else p++}}
  return{bal:r2(bal),w,l,p,risk:r2(risk),profit:r2(profit)};
}
const nick=uid=>(S.members.find(m=>m.uid===uid)||{}).nick||'Someone';

/* ---------- picks ---------- */
const locked=g=>g.state!=='pre'||Date.parse(g.start)<=Date.now();
function mkLeg(g,type,pick,p){
  const base={sport:g.sport,eid:g.eid,start:g.start,type,pick,gm:`${g.away.abbr} @ ${g.home.abbr}`};
  const team=pick==='home'?g.home.name:g.away.name;
  if(type==='ml')return{...base,line:0,odds:pick==='home'?g.mlH:g.mlA,label:`${team} to win`};
  if(type==='spread'){const line=pick==='home'?g.spread:-g.spread;return{...base,line,odds:pick==='home'?g.sOH:g.sOA,label:`${team} ${fl(line)}`}}
  if(type==='total')return{...base,line:g.total,odds:pick==='over'?g.oO:g.oU,label:`${pick==='over'?'Over':'Under'} ${g.total} · ${g.away.name} @ ${g.home.name}`};
  return{...base,type:'prop',aid:p.aid,key:p.key,propId:p.id,line:p.line,odds:-115,label:`${p.name} ${pick} ${p.line} ${p.label}`};
}
const mkey=l=>l.eid+'|'+l.type+'|'+(l.propId||'');
const lkey=l=>mkey(l)+'|'+l.pick;
function toggle(gid,type,pick,pid){
  const g=S.games.find(x=>x.id===gid);if(!g||locked(g))return;
  const p=pid?g.props.find(x=>x.id===pid):null;
  const leg=mkLeg(g,type,pick,p);if(leg.odds==null)return;
  const i=S.slip.findIndex(x=>lkey(x)===lkey(leg));
  if(i>=0)S.slip.splice(i,1);else{S.slip=S.slip.filter(x=>mkey(x)!==mkey(leg));S.slip.push(leg)}
  if(!S.slip.length)S.slipOpen=false;
  renderView(true);renderSlip();
}

/* ---------- header ---------- */
function renderHead(){
  const sel=$('lgSel');
  if(S.myMembers.length){sel.hidden=false;sel.innerHTML=S.myMembers.map(m=>`<option value="${esc(m.leagueId)}"${m.leagueId===S.lid?' selected':''}>${esc(S.leagueNames[m.leagueId]||'League')}</option>`).join('')+'<option value="__new">+ Start or join a league</option>'}else sel.hidden=true;
  const b=S.league&&bank(S.me);
  if(b)$('bank').innerHTML=`<div><small>Available to bet</small><div class="num">${money(b.bal)}</div></div><div class="stat"><b>+${money(+S.league.daily)}</b>lands tomorrow</div><div class="stat"><b>${money(b.risk)}</b>at risk</div><div class="stat"><b>${b.w}-${b.l}${b.p?'-'+b.p:''}</b>record</div>`;
  else if(S.ready)$('bank').innerHTML='<div><small>Play money only. No real dollars, ever.</small><div class="num" style="font-size:36px">Bet with friends, not your wallet</div></div>';
  const tabs=[['board','Board'],['mine','My bets'],['stand','Standings'],['feed','Feed'],['chat','Chat'],['league','League']];
  const nav=$('nav');nav.hidden=!S.league||S.tab==='join';
  nav.innerHTML=tabs.map(([k,t])=>`<button data-tab="${k}" aria-current="${S.tab===k}">${t}</button>`).join('');
}

/* ---------- views ---------- */
function renderView(force){
  const v=$('view'),a=document.activeElement;
  if(!force&&a&&v.contains(a)&&/INPUT|SELECT|TEXTAREA/.test(a.tagName)){S.dirty=true;if(S.tab==='chat')renderMsgs();return}
  S.dirty=false;
  if(!S.me)return;
  renderHead();
  if(!S.ready)return;
  if(!S.league||S.tab==='join'){v.innerHTML=viewJoin();return}
  const f={board:viewBoard,mine:viewMine,stand:viewStand,feed:viewFeed,chat:viewChat,league:viewLeague}[S.tab]||viewBoard;
  v.innerHTML=f();
  if(S.tab==='chat')renderMsgs(true);
}
function viewJoin(){
  const code=S.pendingJoin;
  if(code&&!S.showCreate)return `<form class="panel hero" id="fJoin"><h2>${S.inviteName?'Join '+esc(S.inviteName):'Join the league'}</h2>
    <p class="note">You were invited. Pick the name your friends will see.</p><input type="hidden" id="jCode" value="${esc(code)}">
    <label style="text-align:left">Your name<input id="jNick" required maxlength="20" value="${esc(S.userName)}"></label>
    <button class="btn">Join league</button><button type="button" class="btn ghost" data-act="showcreate">Start my own league instead</button></form>`;
  return `<div class="row2">
  <form class="panel" id="fNew"><h2>Start a league</h2>
    <label>League name<input id="nName" required maxlength="40" placeholder="Sunday Degenerates"></label>
    <label>Your name<input id="nNick" required maxlength="20" value="${esc(S.userName)}"></label>
    <div class="row2" style="gap:10px"><label>Starting dollars<input id="nStart" type="number" min="0" step="1" value="1000" required></label><label>Daily deposit<input id="nDaily" type="number" min="0" step="1" value="100" required></label></div>
    <button class="btn">Create league</button><p class="note">You'll get an invite link to text your friends. They tap it and they're in.</p></form>
  <form class="panel" id="fJoin"><h2>Have a code?</h2>
    <label>League code<input id="jCode" required maxlength="6" autocomplete="off" style="text-transform:uppercase;letter-spacing:3px" placeholder="ABC123"></label>
    <label>Your name<input id="jNick" required maxlength="20" value="${esc(S.userName)}"></label><button class="btn">Join league</button></form></div>
  ${S.league?'<button class="btn ghost" data-act="back">Back to my league</button>':''}`;
}
function oddBtn(g,type,pick,top,bot,val){
  const leg=mkLeg(g,type,pick);const on=S.slip.some(x=>lkey(x)===lkey(leg));const bad=val==null;
  return `<button class="odd" data-g="${esc(g.id)}" data-t="${type}" data-p="${pick}" aria-pressed="${on}" ${locked(g)||bad?'disabled':''}>${bad?'—':esc(top)}<small>${bad?'':esc(bot)}</small></button>`;
}
function gameCard(g){
  const lk=locked(g),t=new Date(g.start);
  const status=g.final?'<span class="tag">Final</span>':g.state==='in'?`<span class="live">${esc(g.detail)} · locked</span>`:lk?'<span class="live">Locked</span>':t.toLocaleTimeString([],{hour:'numeric',minute:'2-digit'});
  const sc=g.state!=='pre';const open=S.openProps[g.id];const ps=g.props||[];
  return `<div class="game"><div class="ghead"><span><span class="tag">${esc(g.sport)}</span>${g.note?' · '+esc(g.note):''}</span><span>${status}</span></div>
  <div class="grid"><span></span><span class="colh">Spread</span><span class="colh">Winner</span><span class="colh">Total</span>
  <span class="team">${esc(g.away.name)}${sc?`<span class="sc">${esc(g.away.score)}</span>`:''}</span>${oddBtn(g,'spread','away',g.spread==null?'':fl(-g.spread),fo(g.sOA),g.spread)}${oddBtn(g,'ml','away',fo(g.mlA),'',g.mlA)}${oddBtn(g,'total','over','O '+g.total,fo(g.oO),g.total)}
  <span class="team">@ ${esc(g.home.name)}${sc?`<span class="sc">${esc(g.home.score)}</span>`:''}</span>${oddBtn(g,'spread','home',g.spread==null?'':fl(g.spread),fo(g.sOH),g.spread)}${oddBtn(g,'ml','home',fo(g.mlH),'',g.mlH)}${oddBtn(g,'total','under','U '+g.total,fo(g.oU),g.total)}</div>
  ${ps.length&&!lk?`<button class="pbtn" data-props="${esc(g.id)}" aria-expanded="${!!open}">${open?'Hide':'Show'} player props (${ps.length})</button>`:''}
  ${ps.length&&open&&!lk?`<div class="props">${ps.map(p=>{const on=pk=>S.slip.some(x=>x.propId===p.id&&x.eid===g.eid&&x.pick===pk);
    return `<div class="prop"><span>${esc(p.name)}<small>${esc(p.label)} · ${esc(p.team)}</small></span>
    <button class="odd" data-g="${esc(g.id)}" data-t="prop" data-p="over" data-pid="${esc(p.id)}" aria-pressed="${on('over')}">O ${p.line}<small>-115</small></button>
    <button class="odd" data-g="${esc(g.id)}" data-t="prop" data-p="under" data-pid="${esc(p.id)}" aria-pressed="${on('under')}">U ${p.line}<small>-115</small></button></div>`}).join('')}<p class="note" style="margin:4px 0 0">Prop lines are set from each player's season average.</p></div>`:''}
  </div>`;
}
function viewBoard(){
  const chips=['ALL','NFL','NBA','CFB'].map(s=>`<button class="chip" data-sport="${s}" aria-pressed="${S.sport===s}">${s==='ALL'?'All':SP[s]}</button>`).join('');
  if(!S.boardLoaded)return `<div class="chips">${chips}</div><div class="empty">${S.boardErr?'Couldn\u2019t reach the live sports feed. Retrying\u2026':'Loading live games and lines\u2026'}</div>`;
  const gs=S.games.filter(g=>S.sport==='ALL'||g.sport===S.sport).filter(g=>!g.final||Date.now()-Date.parse(g.start)<30*36e5).sort((a,b)=>(a.final-b.final)||Date.parse(a.start)-Date.parse(b.start));
  if(!gs.length)return `<div class="chips">${chips}</div><div class="empty">No games in the next few days.</div>`;
  let out='',last='';
  for(const g of gs){const d=g.final?'Recent finals':new Date(g.start).toLocaleDateString([],{weekday:'long',month:'short',day:'numeric'});if(d!==last){out+=`<div class="day">${d}</div>`;last=d}out+=gameCard(g)}
  return `<div class="chips">${chips}</div>${out}<p class="note">Lines and scores update automatically from ESPN (DraftKings odds). Bets settle on their own when games end.</p>`;
}
function betRow(b,who){
  const r=settle(b),am=b.legs.length>1?toAm(betDec(b)):b.legs[0].odds;
  const legs=b.legs.map((l,i)=>`<div class="${r.rs[i]==='win'?'l-win':r.rs[i]==='loss'?'l-loss':''}">${esc(l.label)} <span style="color:var(--mute)">${fo(l.odds)}</span></div>`).join('');
  const out=r.st==='pending'?`to win ${money(r2(b.stake*betDec(b)-b.stake))}`:r.st==='win'?`<span class="pos">+${money(r2(r.ret-b.stake))}</span>`:r.st==='loss'?`<span class="neg">-${money(b.stake)}</span>`:'refunded';
  return `<div class="bet"><div class="legs">${who?`<b>${esc(nick(b.uid))}</b> · `:''}<span class="res ${r.st}">${r.st==='pending'?'Open':r.st}</span>${b.legs.length>1?` · ${b.legs.length}-leg parlay ${fo(am)}`:''}${legs}</div><div class="amt"><b>${money(b.stake)}</b>${out}</div></div>`;
}
function viewMine(){
  const mine=S.bets.filter(b=>b.uid===S.me).sort((a,b)=>b.placed-a.placed);
  const open=mine.filter(b=>settle(b).st==='pending'),done=mine.filter(b=>settle(b).st!=='pending'),b=bank(S.me);
  return `<div class="panel"><h2>Open bets</h2>${open.length?open.map(x=>betRow(x)).join(''):'<p class="note">Nothing open. Hit the board.</p>'}</div>
  <div class="panel"><h2>Settled</h2>${done.length?`<p class="note">Profit on settled bets: <b class="${b.profit>=0?'pos':'neg'}">${b.profit>=0?'+':''}${money(b.profit)}</b></p>`+done.map(x=>betRow(x)).join(''):'<p class="note">No settled bets yet.</p>'}</div>`;
}
function viewStand(){
  const rows=S.members.map(m=>({m,b:bank(m.uid)})).filter(x=>x.b).sort((a,b)=>b.b.bal-a.b.bal);
  return `<div class="panel"><h2>${esc(S.league.name)} standings</h2><table class="stack"><thead><tr><th>#</th><th>Player</th><th>Bankroll</th><th>Record</th><th>Profit</th><th>At risk</th></tr></thead><tbody>
  ${rows.map((x,i)=>`<tr><td class="rank">${i+1}</td><td><b>${esc(x.m.nick)}</b>${x.m.uid===S.me?' (you)':''}${x.m.uid===S.league.commish?' · commish':''}</td><td class="big">${money(x.b.bal)}</td><td>${x.b.w}-${x.b.l}-${x.b.p}</td><td class="${x.b.profit>=0?'pos':'neg'}">${x.b.profit>=0?'+':''}${money(x.b.profit)}</td><td>${money(x.b.risk)}</td></tr>`).join('')}
  </tbody></table><p class="note">Bankroll = starting dollars + daily deposits + winnings − stakes.</p></div>`;
}
function viewFeed(){
  const items=[...S.bets.map(b=>({at:b.placed,b})),...S.members.map(m=>({at:m.at,m}))].sort((a,b)=>b.at-a.at).slice(0,80);
  if(!items.length)return '<div class="empty">Nothing yet. Place the first bet.</div>';
  return `<div class="panel"><h2>League feed</h2>${items.map(x=>{const t=new Date(x.at).toLocaleString([],{weekday:'short',hour:'numeric',minute:'2-digit'});
    return x.m?`<div class="feed"><time>${t}</time><b>${esc(x.m.nick)}</b> joined the league.</div>`:`<div class="feed"><time>${t}</time>${betRow(x.b,true)}</div>`}).join('')}</div>`;
}
function viewChat(){return `<div class="panel chat"><div id="msgs" aria-live="polite"></div><form id="fChat"><input id="cTxt" maxlength="500" autocomplete="off" placeholder="Talk some trash…" aria-label="Message"><button class="btn">Send</button></form></div>`}
function renderMsgs(jump){
  const box=$('msgs');if(!box)return;
  const near=jump||box.scrollHeight-box.scrollTop-box.clientHeight<80;
  const ms=[...S.chat].sort((a,b)=>a.at-b.at).slice(-200);
  box.innerHTML=ms.length?ms.map(m=>`<div class="msg${m.uid===S.me?' me':''}"><div class="who">${m.uid===S.me?'You':esc(nick(m.uid))} · ${new Date(m.at).toLocaleString([],{weekday:'short',hour:'numeric',minute:'2-digit'})}</div><div class="tx">${esc(m.text)}</div></div>`).join(''):'<p class="note" style="text-align:center">No messages yet. Start the trash talk.</p>';
  if(near)box.scrollTop=box.scrollHeight;
}
const inviteUrl=()=>location.origin+location.pathname+'?join='+encodeURIComponent(S.league.code);
function viewLeague(){
  const L=S.league,isC=L.commish===S.me;
  return `<div class="row2"><div class="panel"><h2>Invite friends</h2><p>Send this link. Friends tap it, sign in, and they're in.</p>
    <div class="link">${esc(inviteUrl())}</div><button class="btn" data-act="share" style="width:100%">Share invite link</button><p class="note">League code: <b>${esc(L.code)}</b></p></div>
  <div class="panel"><h2>Rules</h2><p class="big">${money(+L.start)} to start · ${money(+L.daily)} a day</p><p class="note">Bets lock at kickoff or tip-off. Parlays need 2+ legs from different games. A push refunds a single; a pushed parlay leg drops out. A prop on a player who doesn't play is refunded.</p>
  ${isC?`<form id="fSet"><label>League name<input id="sName" maxlength="40" value="${esc(L.name)}"></label><div class="row2" style="gap:10px"><label>Starting dollars<input id="sStart" type="number" min="0" value="${esc(L.start)}"></label><label>Daily deposit<input id="sDaily" type="number" min="0" value="${esc(L.daily)}"></label></div><button class="btn">Save settings</button><p class="note">You're the commissioner. Changing amounts recalculates everyone from the day they joined.</p></form>`:`<p class="note">Commissioner: ${esc(nick(L.commish))}</p>`}</div></div>
  <div class="panel"><h2>Members (${S.members.length})</h2>${S.members.map(m=>`<div class="feed">${esc(m.nick)}${m.uid===S.me?' (you)':''} <time>joined ${esc(m.joined)}</time></div>`).join('')}</div>
  <button class="btn ghost" data-act="signout">Sign out</button>${S.isGuest?'<p class="note">You\u2019re a guest on this device. Signing out or clearing your browser loses this account.</p>':''}`;
}

/* ---------- slip ---------- */
function renderSlip(){
  const el=$('slip');if(!S.slip.length||!S.league){el.innerHTML='';return}
  const n=S.slip.length,par=S.mode==='parlay',pd=S.slip.reduce((d,l)=>d*dec(l.odds),1);
  const bar=`<button class="sbar" data-act="slip"><span>Bet slip · ${n} pick${n>1?'s':''}</span><span>${par&&n>1?'Parlay '+fo(toAm(pd)):S.slipOpen?'Hide':'Open'}</span></button>`;
  if(!S.slipOpen){el.innerHTML=`<div class="in">${bar}</div>`;return}
  const bal=(bank(S.me)||{bal:0}).bal;
  const legs=S.slip.map((l,i)=>`<div class="sleg"><div><b>${esc(l.label)}</b> ${fo(l.odds)}${!par?`<div class="stake"><input type="number" min="1" step="1" inputmode="decimal" id="st${i}" data-i="${i}" placeholder="Stake $" value="${esc(l.stake||'')}"><span class="win2" id="w${i}"></span></div>`:''}</div><button class="x" data-rm="${i}" aria-label="Remove">×</button></div>`).join('');
  el.innerHTML=`<div class="in"><div class="sbody"><div class="seg"><button data-mode="single" aria-pressed="${!par}">Singles</button><button data-mode="parlay" aria-pressed="${par}" ${n<2?'disabled':''}>Parlay</button></div>${legs}
  ${par?`<div class="stake" style="margin-top:12px"><b>Parlay ${fo(toAm(pd))}</b><input type="number" min="1" step="1" inputmode="decimal" id="stP" placeholder="Stake $" value="${esc(S.pStake||'')}"><span class="win2" id="wP"></span></div>`:''}
  <p class="note">Available: <b>${money(bal)}</b></p><div style="display:flex;gap:10px"><button class="btn" data-act="place" style="flex:1">Place bet${!par&&n>1?'s':''}</button><button class="btn ghost" data-act="clear">Clear</button></div></div>${bar}</div>`;
  updWins();
}
function updWins(){
  S.slip.forEach((l,i)=>{const w=$('w'+i);if(w){const s=+l.stake||0;w.textContent=s?'to win '+money(r2(s*dec(l.odds)-s)):''}});
  const w=$('wP');if(w){const s=+S.pStake||0,d=S.slip.reduce((d,l)=>d*dec(l.odds),1);w.textContent=s?'to win '+money(r2(s*d-s)):''}
}
async function place(){
  const par=S.mode==='parlay'&&S.slip.length>1;
  for(const l of S.slip){const g=S.games.find(x=>x.eid===l.eid&&x.sport===l.sport);if(!g||locked(g))return toast('One of your picks is locked now. Remove it.')}
  const bal=bank(S.me).bal;let bets=[];
  if(par){const s=r2(+S.pStake||0);if(s<1)return toast('Enter a stake of at least $1');const ids=S.slip.map(l=>l.eid);if(new Set(ids).size!==ids.length)return toast('Parlay legs must come from different games');bets=[{stake:s,legs:S.slip.map(({stake,...l})=>l)}]}
  else for(const l of S.slip){const s=r2(+l.stake||0);if(s<1)return toast('Enter a stake for every pick');const{stake,...leg}=l;bets.push({stake:s,legs:[leg]})}
  const tot=bets.reduce((t,b)=>t+b.stake,0);if(tot>bal+1e-9)return toast(`Not enough. You have ${money(bal)}.`);
  try{for(const b of bets){const id=rid();await S.db.doc('bets/'+id).set({id,leagueId:S.lid,uid:S.me,stake:b.stake,legs:b.legs,placed:Date.now()})}
    toast(bets.length>1?`${bets.length} bets placed`:'Bet placed');S.slip=[];S.pStake='';S.slipOpen=false;S.mode='single';renderSlip();renderView(true)}
  catch(e){toast('Could not place bet: '+(e.message||e))}
}

/* ---------- leagues ---------- */
function stopL(){S.unsub.forEach(f=>{try{f()}catch(e){}});S.unsub=[]}
function openLeague(id){
  if(S.lid===id)return;
  stopL();S.lid=id;S.league=null;S.members=[];S.bets=[];S.chat=[];store.set('br-league',id);
  const db=S.db;
  S.unsub.push(db.doc('leagues/'+id).onSnapshot(s=>{if(s.exists){S.league={...s.data(),id};S.leagueNames[id]=S.league.name;if(S.tab==='join'&&!S.pendingJoin)S.tab='board'}renderView();renderSlip()},err));
  S.unsub.push(db.collection('members').where('leagueId','==',id).onSnapshot(s=>{S.members=s.docs.map(d=>d.data());renderView();renderSlip()},err));
  S.unsub.push(db.collection('chat').where('leagueId','==',id).onSnapshot(s=>{S.chat=s.docs.map(d=>d.data());if(S.tab==='chat')renderMsgs()},err));
  S.unsub.push(db.collection('bets').where('leagueId','==',id).onSnapshot(s=>{S.bets=s.docs.map(d=>({...d.data(),id:d.id}));renderView();renderSlip();refreshResults()},err));
}
function err(e){console.log('db error',e);toast('Connection problem: '+(e&&e.message||e))}
function clearJoin(){S.pendingJoin='';S.inviteName='';store.del('br-join');if(location.search)history.replaceState(null,'',location.pathname+location.hash)}
function showSignIn(){
  $('nav').hidden=true;$('lgSel').hidden=true;
  $('bank').innerHTML='<div><small>Play money only. No real dollars, ever.</small><div class="num" style="font-size:36px">Bet with friends, not your wallet</div></div>';
  $('view').innerHTML=`<div class="panel hero"><h2>${S.pendingJoin?'You\u2019re invited':'Welcome'}</h2>
  <p>${S.pendingJoin?'Sign in to join your friend\u2019s league.':'Spreads, winners, totals, player props and parlays on NFL, NBA and college football, with live lines and fake money.'}</p>
  <button class="btn" data-act="google">Continue with Google</button><button class="btn ghost" data-act="guest">Play as a guest</button><p class="note">Guest accounts live on this device only.</p></div>`;
}
let started=false;
function start(){
  if(started)return;started=true;
  const db=S.db;
  db.collection('members').where('uid','==',S.me).onSnapshot(async s=>{
    S.myMembers=s.docs.map(d=>d.data()).sort((a,b)=>a.at-b.at);
    for(const m of S.myMembers)if(!S.leagueNames[m.leagueId]){try{const l=await db.doc('leagues/'+m.leagueId).get();if(l.exists)S.leagueNames[m.leagueId]=l.data().name}catch(e){}}
    if(S.pendingJoin&&!S.inviteChecked){S.inviteChecked=true;
      try{const q=await db.collection('leagues').where('code','==',S.pendingJoin).get();const d0=q.docs[0];
        if(d0){const L=d0.data(),lid=L.id||d0.id;S.inviteName=L.name;if(S.myMembers.some(m=>m.leagueId===lid)){clearJoin();store.set('br-league',lid)}else S.tab='join'}
        else{toast('That invite link is no longer valid');clearJoin()}}catch(e){}}
    S.ready=true;
    const want=store.get('br-league');
    const pick=S.myMembers.find(m=>m.leagueId===S.lid)||S.myMembers.find(m=>m.leagueId===want)||S.myMembers[S.myMembers.length-1];
    if(pick)openLeague(pick.leagueId);
    renderView(true);
  },err);
}
function boot(){
  loadBoard();setInterval(loadBoard,120000);setInterval(refreshResults,60000);
  const C=window.BR_CONFIG||{},F=C.firebase||{};
  if(!F.apiKey||/PASTE/.test(F.apiKey)){$('view').innerHTML='<div class="panel hero"><h2>Almost there</h2><p>Paste your Firebase settings into <b>config.js</b>, then reload.</p></div>';$('bank').innerHTML='<div><small>Setup needed</small><div class="num">Bragging Rights</div></div>';return}
  const app=initializeApp(F);S.auth=getAuth(app);S.db=mkdb(getFirestore(app));
  const jc=new URLSearchParams(location.search).get('join');if(jc)store.set('br-join',jc.toUpperCase());
  S.pendingJoin=(store.get('br-join')||'').toUpperCase();
  getRedirectResult(S.auth).catch(()=>{});
  onAuthStateChanged(S.auth,u=>{
    if(!u){S.me=null;showSignIn();return}
    if(S.me===u.uid)return;
    S.me=u.uid;S.userName=(u.displayName||'').split(' ')[0];S.isGuest=u.isAnonymous;
    $('view').innerHTML='<div class="empty">Loading your leagues…</div>';
    start();
  });
}

/* ---------- events ---------- */
document.addEventListener('click',async e=>{
  const t=e.target.closest('button');if(!t)return;const d=t.dataset;
  if(d.tab){S.tab=d.tab;renderView(true);scrollTo(0,0);return}
  if(d.sport){S.sport=d.sport;renderView(true);return}
  if(d.props){S.openProps[d.props]=!S.openProps[d.props];renderView(true);return}
  if(d.g&&d.t){toggle(d.g,d.t,d.p,d.pid);return}
  if(d.rm!==undefined){S.slip.splice(+d.rm,1);if(S.slip.length<2)S.mode='single';if(!S.slip.length)S.slipOpen=false;renderSlip();renderView(true);return}
  if(d.mode){S.mode=d.mode;renderSlip();return}
  switch(d.act){
    case 'slip':S.slipOpen=!S.slipOpen;renderSlip();break;
    case 'clear':S.slip=[];S.slipOpen=false;renderSlip();renderView(true);break;
    case 'place':place();break;
    case 'back':S.tab='board';renderView(true);break;
    case 'showcreate':S.showCreate=true;renderView(true);break;
    case 'share':{const url=inviteUrl(),text=`Join my Bragging Rights league "${S.league.name}". Play money only.`;
      if(navigator.share){try{await navigator.share({title:'Bragging Rights',text,url})}catch(x){}}
      else{try{await navigator.clipboard.writeText(text+' '+url);toast('Invite link copied')}catch(x){toast(url)}}break}
    case 'google':{const pr=new GoogleAuthProvider();try{await signInWithPopup(S.auth,pr)}catch(x){if(/popup|environment/.test(x.code||''))signInWithRedirect(S.auth,pr);else toast('Sign-in failed: '+(x.code||x.message))}break}
    case 'guest':try{await signInAnonymously(S.auth)}catch(x){toast('Guest sign-in failed: '+(x.code||x.message))}break;
    case 'signout':stopL();await signOut(S.auth);location.reload();break;
  }
});
$('lgSel').addEventListener('change',e=>{const v=e.target.value;if(v==='__new'){S.tab='join';S.showCreate=true;renderView(true)}else{S.tab='board';openLeague(v);renderView(true)}});
document.addEventListener('input',e=>{const t=e.target;if(t.dataset.i!==undefined){S.slip[+t.dataset.i].stake=t.value;updWins()}else if(t.id==='stP'){S.pStake=t.value;updWins()}});
document.addEventListener('focusout',()=>setTimeout(()=>{if(S.dirty)renderView()},50));
document.addEventListener('submit',async e=>{
  e.preventDefault();const f=e.target,v=id=>$(id).value.trim();
  try{
    if(f.id==='fChat'){const tx=v('cTxt');if(!tx||!S.lid)return;$('cTxt').value='';const id=rid();await S.db.doc('chat/'+id).set({id,leagueId:S.lid,uid:S.me,text:tx.slice(0,500),at:Date.now()});return}
    if(f.id==='fNew'){
      const id=rid(),code=mkCode();
      await S.db.doc('leagues/'+id).set({id,name:v('nName'),code,commish:S.me,start:Math.max(0,+v('nStart')||0),daily:Math.max(0,+v('nDaily')||0),created:Date.now()});
      store.set('br-league',id);S.leagueNames[id]=v('nName');
      await S.db.doc('members/'+id+'_'+S.me).set({leagueId:id,uid:S.me,nick:v('nNick'),joined:today(),at:Date.now()});
      clearJoin();S.showCreate=false;S.tab='league';openLeague(id);renderView(true);toast('League created. Share the invite link!');
    }
    if(f.id==='fJoin'){
      const code=v('jCode').toUpperCase();const q=await S.db.collection('leagues').where('code','==',code).get();
      if(!q.docs.length)return toast('No league with that code');
      const L=q.docs[0].data(),id=L.id||q.docs[0].id;
      if(!S.myMembers.some(m=>m.leagueId===id))await S.db.doc('members/'+id+'_'+S.me).set({leagueId:id,uid:S.me,nick:v('jNick'),joined:today(),at:Date.now()});
      store.set('br-league',id);S.leagueNames[id]=L.name;clearJoin();S.tab='board';openLeague(id);renderView(true);toast('Welcome to '+L.name);
    }
    if(f.id==='fSet'){await S.db.doc('leagues/'+S.lid).update({name:v('sName'),start:Math.max(0,+v('sStart')||0),daily:Math.max(0,+v('sDaily')||0)});toast('Settings saved')}
  }catch(x){toast('Could not save: '+(x.message||x))}
});
boot();
