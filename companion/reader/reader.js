"use strict";

const colors = {
  Checked: ["✓", "The linked Lean declaration checks the stated claim under the listed assumptions."],
  Stronger: ["↑", "Lean proves a more general version of the claim."],
  Refuted: ["×", "Lean rules out the specific reading or proposed extension shown in the note."],
  Repair: ["△", "A qualification or a different argument is needed. The conclusion may still hold."],
  Open: ["○", "The claim has no proof in this companion yet."],
  Context: ["·", "Motivation, an interpretation, or a choice of foundations."]
};
const $ = id => document.getElementById(id);
const esc = s => s.replaceAll("&","&amp;").replaceAll("<","&lt;").replaceAll(">","&gt;").replaceAll('"',"&quot;");
const inline = s => esc(s).replace(/`([^`]+)`/g,"<code>$1</code>").replace(/\[\^(\d+)\]/g,"<sup>$1</sup>");
function status(s, extra = "") {
  const label=s==="Refuted" ? "Refuted reading" : s;
  return '<span class="status '+s+'"><b aria-hidden="true">'+colors[s][0]+'</b>'+label+extra+'</span>';
}
const byKey = new Map(chapters.flatMap(c => c.entries.map(e => [e.key, {c,e}])));
const onPages = location.hostname === "cattheory.org" || location.hostname.endsWith(".github.io");
if (onPages) document.querySelector(".brand").href = "../../";
const mobile = matchMedia("(max-width:860px)");
const compact = matchMedia("(max-width:1190px)");
const drawer = $("drawer"), viewer = $("source");
let current, selected;

$("legend").innerHTML = Object.keys(colors).map(s=>status(s)).join("");
$("definitions").innerHTML = Object.entries(colors).map(([s,[,meaning]]) =>
  "<div>"+status(s)+"<span>"+meaning+"</span></div>").join("");
$("legend").onclick = $("help").onclick = () => $("key").showModal();
$("contents").innerHTML = chapters.map((c,i) =>
  (i===0 ? "<h2>I · Computation</h2>" : i===12 ? "<h2>II · Logic</h2>" : "")+
  '<a href="#'+c.key+'"><span>'+String(i%12+1).padStart(2,"0")+"</span>"+esc(c.title)+"</a>").join("");

function restoreDrawer() {
  if (drawer.contains($("contents"))) document.querySelector(".layout").prepend($("contents"));
  if (drawer.contains($("note"))) $("margin").append($("note"));
}
function showDrawer(id) {
  restoreDrawer();
  drawer.querySelector("div").append($(id));
  drawer.setAttribute("aria-label",id==="contents" ? "Chapters" : "Claim note");
  if (!drawer.open) drawer.showModal();
  drawer.scrollTop = 0;
}
$("menu").onclick = () => showDrawer("contents");
drawer.onclose = restoreDrawer;
for (const d of document.querySelectorAll("dialog")) {
  d.querySelector(".close").onclick = () => d.close();
  d.onclick = event => {
    if (event.target !== d) return;
    const b = d.getBoundingClientRect();
    if (event.clientX < b.left || event.clientX > b.right ||
        event.clientY < b.top || event.clientY > b.bottom) d.close();
  };
}
mobile.onchange = compact.onchange = () => drawer.close();

// Preserve line coordinates while splitting paragraphs only where coverage changes.
// A passage can carry several independent claims. Every one keeps its own link.
function passages(c) {
  const blocks = [];
  let code = false;
  for (const [i,line] of c.text.split("\n").entries()) {
    const n = i+1;
    if (n===1) continue;
    if (line.startsWith("```")) { code = !code; continue; }
    const entries = c.entries.filter(e=>e.start<=n && n<=e.end);
    const ids = entries.map(e=>e.key).join(" ");
    if (!code && !line.trim()) { blocks.push(null); continue; }
    const heading = !code && line.match(/^(#{1,3})\s+(.+)$/);
    const bullet = !code && line.startsWith("- ");
    const prev = blocks.at(-1);
    if (!heading && !bullet && prev && !prev.heading && prev.ids===ids && prev.code===code) {
      prev.body += (code ? "\n" : " ")+line;
      continue;
    }
    blocks.push({entries, ids, heading, code, bullet, body:line, n});
  }
  const groups = [];
  for (const b of blocks.filter(Boolean)) {
    let body;
    if (b.heading) {
      const tag = b.heading[1].length===3 ? "h3" : "h2";
      body = "<"+tag+">"+inline(b.heading[2])+"</"+tag+">";
    } else if (b.code) body = "<pre>"+esc(b.body)+"</pre>";
    else body = (b.bullet ? '<p class="item">' : "<p>")+inline(b.body)+"</p>";
    const prev = groups.at(-1);
    if (prev && prev.ids===b.ids) prev.body+=body;
    else groups.push({...b,body});
  }
  return groups.map(({entries,ids,body,n}) => {
    if (!entries.length) return body;
    const tags = entries.map(e=>'<a href="#'+e.key+'">'+status(e.status,' <span class="ref">'+e.key+'</span>')+"</a>").join("");
    return '<section class="passage '+entries[0].status+'" data-line="'+n+'" data-keys="'+ids+'">'+
      '<div class="tags">'+tags+'</div><a class="words" href="#'+entries[0].key+'">'+body+"</a></section>";
  }).join("");
}

function renderChapter(c) {
  current=c;
  const idx=chapters.indexOf(c);
  document.title=c.key+" · "+c.title+" — cattheory.org";
  $("part").textContent=(idx<12 ? "Computation" : "Logic")+"   /   "+c.key;
  $("heading").textContent=c.text.split("\n")[0].replace(/^#+\s*I+\.\s*\d+\.\s*/,"");
  $("original").href="../../"+(onPages ? c.file.replace(/\.md$/, ".html") : c.file);
  $("strip").innerHTML=c.entries.map(e=>'<a class="'+e.status+'" href="#'+e.key+'" aria-label="'+
    esc(e.key+" · "+e.status+" · "+e.claim)+'" title="'+esc(e.key+" · "+e.status+" · "+e.claim)+'"></a>').join("");
  $("text").innerHTML=passages(c);
  $("contents").querySelectorAll("a").forEach(a=>{
    if (a.hash==="#"+c.key) a.setAttribute("aria-current","page");
    else a.removeAttribute("aria-current");
  });
  const nav=$("contents"), link=nav.querySelector("[aria-current]");
  if (link.offsetTop+link.clientHeight>nav.scrollTop+nav.clientHeight || link.offsetTop<nav.scrollTop)
    nav.scrollTop=link.offsetTop-nav.clientHeight/2;
  document.querySelector("footer").innerHTML=[chapters[idx-1],chapters[idx+1]].map((d,i)=>
    d ? '<a href="#'+d.key+'">'+(i?"":"← ")+d.key+" · "+esc(d.title)+(i?" →":"")+"</a>" : "<span></span>").join("");
  window.scrollTo(0,0);
}

function renderNote(c,e) {
  selected=e;
  const i=c.entries.indexOf(e);
  const more=c.entries.filter(x=>x!==e && x.start<=e.end && x.end>=e.start);
  const label={Repair:"Correction note",Refuted:"Counterexample to this reading",Open:"What remains to prove",
    Context:"Background",Checked:"What Lean checks",Stronger:"What the proof adds"}[e.status];
  const link=(d,dir,arrow)=>d?'<a aria-label="'+dir+' claim" href="#'+d.key+'">'+arrow+"</a>":"";
  $("note").innerHTML='<div class="note-nav"><small>Claim '+e.key+'</small><div>'+
    link(c.entries[i-1],"Previous","←")+link(c.entries[i+1],"Next","→")+'</div></div>'+
    status(e.status)+'<h2>'+inline(e.claim)+'</h2><h3>'+label+'</h3><p>'+inline(e.explanation)+'</p>'+
    '<a class="location" href="#'+e.key+'">↖ Lines '+e.start+"–"+e.end+" · Show passage</a>"+
    (e.proofs.length ? '<h3>Lean source</h3>'+e.proofs.map((p,j)=>
      '<a class="proof" href="#'+e.key+'/lean/'+j+'"><span><strong>'+esc(p.symbol)+'</strong><em>'+
      esc(p.path.split("/").at(-1))+":"+p.line+'</em></span><span aria-hidden="true">↗</span></a>').join(""):"")+
    (more.length?'<h3>Also in this passage</h3>'+more.map(x=>'<a class="more" href="#'+x.key+'">'+
      status(x.status," · "+x.key)+inline(x.claim)+"</a>").join(""):"");
  $("margin").scrollTop=0;
  for (const a of document.querySelectorAll("#strip a,.tags a")) {
    if (a.hash==="#"+e.key) a.setAttribute("aria-current","true");
    else a.removeAttribute("aria-current");
  }
  let first;
  for (const block of document.querySelectorAll(".passage")) {
    const ids=block.dataset.keys.split(" ");
    const active=ids.includes(e.key);
    if (active && !first) first=block;
    const target=active?e:byKey.get(ids[0]).e;
    block.className="passage "+target.status+(active?" active":"");
    const words=block.querySelector(".words");
    // A refuted extension can share a range with a correct theorem. Keep the
    // text in the theorem's color, with a separate red flag for the reading.
    const other=ids.map(id=>byKey.get(id).e).find(d=>d.status!=="Refuted");
    words.className="words"+(target.status==="Refuted" && other ? " "+other.status : "");
    words.href="#"+target.key;
  }
  return first;
}

function renderProof(p) {
  $("filename").textContent=p.path+" · L"+p.line;
  $("symbol").textContent=p.symbol;
  const sourceRoot=onPages ? "https://github.com/qualiascript/cat-theory/blob/master/" : "../../";
  $("raw").href=sourceRoot+p.path+"#L"+p.line;
  $("code").innerHTML=lean[p.path].split("\n").map((line,i)=>
    '<span data-line="'+(i+1)+'"'+(i+1===p.line?' class="target"':"")+'>'+esc(line)+"</span>").join("");
  if (!viewer.open) viewer.showModal();
  const code=$("code");
  code.scrollLeft=0;
  code.scrollTop=code.querySelector(".target").offsetTop-code.offsetTop-55;
}

function route(origin) {
  const [id,kind,index]=location.hash.slice(1).split("/");
  const match=byKey.get(id);
  const c=match?.c || chapters.find(c=>c.key===id) || chapters[0];
  const e=match?.e || c.entries[0];
  const proof=kind==="lean" && /^\d+$/.test(index) && e.proofs[Number(index)];
  if (!proof && viewer.open) viewer.close();
  if (proof && e===selected && !viewer.open) { renderProof(proof); return; }
  const jump=origin?.classList.contains("location");
  const changing=current!==c;
  if (drawer.open && (changing || !mobile.matches || !match || jump)) {
    drawer.close();
    restoreDrawer();
  }
  if (changing || !match) renderChapter(c);
  const first=renderNote(c,e);
  if (match && first && (jump || !origin?.closest(".passage")) && (!proof || changing))
    first.scrollIntoView({block:"start"});
  if (mobile.matches && match && !jump) showDrawer("note");
  if (proof) renderProof(proof);
}
viewer.onclose=()=>{
  if (location.hash.includes("/lean/")) history.replaceState(null,"","#"+selected.key);
};
document.addEventListener("click",event=>{
  const a=event.target.closest('a[href^="#"]');
  if (!a || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
  event.preventDefault();
  if (a.hash!==location.hash) history.pushState(null,"",a.hash);
  route(a);
});
window.addEventListener("popstate",()=>route());
route();
