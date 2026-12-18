// Runs on GitHub Actions every ~10 minutes. Pulls games, lines, scores and box scores
// from ESPN and saves them to data/board.json and data/results.json for the site.
import fs from 'fs';

const API = 'https://site.api.espn.com/apis/site/v2/sports/';
const FEED = { NFL: 'football/nfl', NBA: 'basketball/nba', CFB: 'football/college-football' };
const KEEP = ['points', 'rebounds', 'assists', 'passingYards', 'rushingYards', 'receivingYards'];
const pad = n => String(n).padStart(2, '0');
const ymd = d => d.getUTCFullYear() + pad(d.getUTCMonth() + 1) + pad(d.getUTCDate());
const addDays = (d, n) => new Date(d.getTime() + n * 864e5);
const num = x => { if (x == null || x === '') return null; if (/even/i.test(x)) return 100; const n = parseFloat(String(x).replace(/^[ou]/i, '')); return isNaN(n) ? null : n; };
const half = v => Math.floor(v) + 0.5;

async function getJSON(u) {
  for (let i = 0; i < 3; i++) {
    try { const r = await fetch(u, { headers: { 'User-Agent': 'Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/124 Safari/537.36', 'Accept': 'application/json' } }); if (r.ok) return await r.json(); console.log('HTTP', r.status, u); } catch (e) { console.log('ERR', e.message, u); }
    await new Promise(r => setTimeout(r, 1500));
  }
  throw new Error('fetch failed ' + u);
}

function parseOdds(o, homeAbbr) {
  if (!o) return {};
  const c = x => (x && (x.close || x.open)) || {};
  const ps = o.pointSpread || {}, ml = o.moneyline || {}, tt = o.total || {};
  let spread = num(c(ps.home).line);
  if (spread == null && o.details) {
    const d = String(o.details);
    if (/even|pk/i.test(d)) spread = 0;
    else { const m = d.match(/^(\S+)\s+([-+]?\d+(\.\d+)?)/); if (m) { const v = Math.abs(+m[2]); spread = m[1] === homeAbbr ? -v : v; } }
  }
  return {
    spread, sOH: num(c(ps.home).odds) || -110, sOA: num(c(ps.away).odds) || -110,
    mlH: num(c(ml.home).odds) ?? num(o.homeTeamOdds && o.homeTeamOdds.moneyLine),
    mlA: num(c(ml.away).odds) ?? num(o.awayTeamOdds && o.awayTeamOdds.moneyLine),
    total: num(c(tt.over).line) ?? num(o.overUnder), oO: num(c(tt.over).odds) || -110, oU: num(c(tt.under).odds) || -110
  };
}

function makeProps(sport, comp) {
  const out = [];
  for (const t of comp.competitors || []) {
    const rec = (t.records || []).find(r => r.type === 'total' || r.name === 'overall') || (t.records || [])[0];
    const gp = rec ? String(rec.summary || '').split('-').reduce((a, b) => a + (+b || 0), 0) : 0;
    for (const L of t.leaders || []) {
      const top = (L.leaders || [])[0]; if (!top || !top.athlete) continue;
      const n = String(L.name || ''); let key, label, pg;
      if (sport === 'NBA') {
        if (n.startsWith('points')) { key = 'points'; label = 'Points'; }
        else if (n.startsWith('rebounds')) { key = 'rebounds'; label = 'Rebounds'; }
        else if (n.startsWith('assists')) { key = 'assists'; label = 'Assists'; }
        else continue;
        pg = +top.value;
      } else {
        if (n.startsWith('passing')) { key = 'passingYards'; label = 'Pass yds'; }
        else if (n.startsWith('rushing')) { key = 'rushingYards'; label = 'Rush yds'; }
        else if (n.startsWith('receiving')) { key = 'receivingYards'; label = 'Rec yds'; }
        else continue;
        if (!gp) continue; pg = +top.value / gp; if (pg < (key === 'passingYards' ? 150 : 35)) continue; // skip backups / part-time players
      }
      if (!(pg > 0)) continue;
      out.push({ id: top.athlete.id + ':' + key, aid: String(top.athlete.id), name: top.athlete.displayName || top.athlete.shortName, key, label, line: half(pg), team: t.team && t.team.abbreviation });
    }
  }
  return out;
}

function parseEvent(sport, ev) {
  const c = (ev.competitions || [])[0]; if (!c) return null;
  const h = c.competitors.find(x => x.homeAway === 'home'), a = c.competitors.find(x => x.homeAway === 'away'); if (!h || !a) return null;
  const st = (c.status || ev.status || {}).type || {};
  const tm = x => ({ name: x.team.shortDisplayName || x.team.displayName, abbr: x.team.abbreviation, score: x.score });
  const g = {
    id: sport + ':' + ev.id, eid: String(ev.id), sport, start: ev.date, state: st.state, final: !!st.completed, detail: st.shortDetail || '',
    home: tm(h), away: tm(a), note: (c.notes && c.notes[0] && c.notes[0].headline) || '', ...parseOdds((c.odds || [])[0], h.team.abbreviation)
  };
  g.props = g.state === 'pre' ? makeProps(sport, c) : [];
  return g;
}

function parseSummary(j) {
  const c = j.header && j.header.competitions && j.header.competitions[0]; if (!c) return null;
  const st = (c.status || {}).type || {};
  const h = c.competitors.find(x => x.homeAway === 'home'), a = c.competitors.find(x => x.homeAway === 'away');
  const r = { final: !!st.completed, hs: +(h && h.score) || 0, as: +(a && a.score) || 0, stats: {} };
  for (const team of (j.boxscore && j.boxscore.players) || []) for (const cat of team.statistics || []) {
    const keys = cat.keys || [];
    for (const at of cat.athletes || []) {
      const id = at.athlete && String(at.athlete.id); if (!id || at.didNotPlay || !(at.stats || []).length) continue;
      const o = r.stats[id] || (r.stats[id] = {});
      keys.forEach((k, i) => { if (!KEEP.includes(k)) return; const v = parseFloat(at.stats[i]); if (!isNaN(v) && !(k in o)) o[k] = v; });
    }
  }
  return r;
}

const now = new Date(), from = ymd(addDays(now, -3));
const jobs = [
  ['NFL', `${API}${FEED.NFL}/scoreboard?dates=${from}-${ymd(addDays(now, 8))}&limit=100`],
  ['NBA', `${API}${FEED.NBA}/scoreboard?dates=${from}-${ymd(addDays(now, 2))}&limit=200`],
  ['CFB', `${API}${FEED.CFB}/scoreboard?dates=${from}-${ymd(addDays(now, 8))}&groups=80&limit=300`]
];
const games = [];
const seen = new Set();
const addEvents = (sport, j) => { for (const ev of j.events || []) { if (seen.has(sport + ev.id)) continue; seen.add(sport + ev.id); const g = parseEvent(sport, ev); if (g) games.push(g); } };
for (const [sport, url] of jobs) {
  try { addEvents(sport, await getJSON(url)); continue; } catch (e) { console.log(sport, 'range failed, trying day by day'); }
  const days = sport === 'NBA' ? 5 : 11;
  for (let i = 0; i < days; i++) {
    const d = ymd(addDays(now, i - 3));
    try { addEvents(sport, await getJSON(`${API}${FEED[sport]}/scoreboard?dates=${d}${sport === 'CFB' ? '&groups=80' : ''}`)); } catch (e) {}
  }
  if (!games.some(g => g.sport === sport)) { try { addEvents(sport, await getJSON(`${API}${FEED[sport]}/scoreboard`)); } catch (e) {} }
}
if (!games.length) { console.log('No games fetched; leaving files unchanged.'); process.exit(0); }

fs.mkdirSync('data', { recursive: true });
let results = {};
try { results = JSON.parse(fs.readFileSync('data/results.json', 'utf8')).results || {}; } catch (e) {}

// Box scores for finished or live games we don't have a final box score for yet.
for (const g of games) {
  if (g.state === 'pre') continue;
  const have = results[g.eid];
  if (have && have.final && have.stats) continue;
  try { const r = parseSummary(await getJSON(`${API}${FEED[g.sport]}/summary?event=${g.eid}`)); if (r) { r.sport = g.sport; r.start = g.start; results[g.eid] = r; } }
  catch (e) { console.log('summary', g.eid, e.message); }
}
// Drop results older than 45 days.
for (const [k, v] of Object.entries(results)) if (v.start && Date.now() - Date.parse(v.start) > 45 * 864e5) delete results[k];

fs.writeFileSync('data/board.json', JSON.stringify({ updated: now.toISOString(), games }));
fs.writeFileSync('data/results.json', JSON.stringify({ updated: now.toISOString(), results }));
console.log(`Saved ${games.length} games, ${Object.keys(results).length} results.`);
