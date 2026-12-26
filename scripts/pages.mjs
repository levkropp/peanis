// Offline site. No bundler, remote scripts or runtime API.
import {readFileSync,writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {spawnSync} from 'node:child_process'
import assert from 'node:assert/strict'
import {root,reference,tools,resources,prompts,modern,legacy} from '../mcp/contract.mjs'
import {order} from './order.mjs'
import {metric} from './metric.mjs'
import {estimates} from './estimates.mjs'
import {series} from './series.mjs'
import {differentiation} from './differentiation.mjs'

const dry = process.argv.includes('--check')
const read = path=>readFileSync(join(root,path),'utf8').replaceAll('\r\n','\n')
const load = path=>JSON.parse(read(path))
const example = name=>load('Examples/'+name+'.json')
function save(file,html) {
  const path = 'docs/'+file+'.html'
  const data = html.trim().replace(/[ \t]+$/gm,'')+'\n'
  if(dry) {
    if(read(path)!==data) throw new Error('stale '+path)
  } else writeFileSync(join(root,path),data)
}
const repo = 'https://github.com/levkropp/peanis'
const source = file=>repo+'/blob/main/'+file
const escape = t=>String(t).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
const code = x=>'<code>'+escape(x)+'</code>'
const link = (href,title)=>'<a href="'+escape(href)+'">'+title+'</a>'
const file = (path,title)=>link(source(path),title)
const anchor = text=>text.toLowerCase().replace(/[^a-z0-9]+/g,'-')
const groups = [['Arithmetic',load('Peanis/Arithmetic.json')],['Order',order],
  ['Estimates',estimates],['Metric',metric],['Series',series],['Differentiation',differentiation]]
const count = groups.reduce((n,[,rs])=>n+rs.length,0)
const nav = {index:'Overview',language:'Language',library:'Library',analysis:'Analysis',verification:'Verification',mcp:'MCP'}
const repoIcon = '<svg viewBox="0 0 24 24" aria-hidden="true" fill="currentColor"><path d="M12 .8a11.5 11.5 0 0 0-3.6 22.4c.6.1.8-.2.8-.5v-2.2c-3.3.7-4-1.4-4-1.4-.6-1.3-1.4-1.7-1.4-1.7-1-.7.1-.7.1-.7 1.2.1 1.8 1.2 1.8 1.2 1 1.8 2.7 1.3 3.5 1 .1-.7.4-1.3.8-1.6-2.6-.3-5.4-1.3-5.4-5.8 0-1.3.5-2.3 1.2-3.1-.1-.4-.5-1.6.2-3.2 0 0 1-.3 3.3 1.2a11 11 0 0 1 6.1 0c2.3-1.5 3.3-1.2 3.3-1.2.7 1.6.3 2.8.2 3.2.7.8 1.2 1.8 1.2 3.1 0 4.5-2.8 5.5-5.4 5.8.4.4.8 1.1.8 2.2v3.2c0 .3.2.6.8.5A11.5 11.5 0 0 0 12 .8Z"/></svg>'
const copyButton = '<button type="button" class="copy"><svg aria-hidden="true" width="16" height="16" viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.5"><rect x="7" y="7" width="11" height="11" rx="2"/><path d="M13 5V4a2 2 0 0 0-2-2H4a2 2 0 0 0-2 2v7a2 2 0 0 0 2 2h1"/></svg><span aria-live="polite">Copy</span></button>'
const {version,lean} = reference
function panel(...items) {
  const bar = items.length===1 ? '<span>'+escape(items[0][0])+'</span>' :
    '<div class="tabs">'+items.map(([label],i)=>`<button type="button" data-tab aria-pressed="${!i}" class="${i?'':'active'}">${escape(label)}</button>`).join('')+'</div>'
  const blocks = items.map(([,text,format],i)=>{
    const safe = escape(text)
    const content = format==='terminal' ? safe.split('\n').map(s=>'<span>$ </span>'+s).join('\n') :
      format==='json' ? safe.replace(/&quot;(\?|pa|aca0|auto|hyp|rfl|induction|use|ring)&quot;/g,'<i>&quot;$1&quot;</i>') : safe
    return `<pre tabindex="0"${i?' hidden':''}>${content}</pre>`
  }).join('\n')
  return `<div class="panel">
  <div class="toolbar">${bar}${copyButton}</div>
  ${blocks}
</div>`
}
const terminal = (...cmds)=>panel(['Terminal',cmds.join('\n'),'terminal'])
const json = (label,obj)=>panel([label,JSON.stringify(obj),'json'])
const filter = (placeholder,what='row')=>`<div class="finder"><input id="filter" type="search" aria-label="${escape(placeholder)}" placeholder="${escape(placeholder)}" data-find="${what}" autocomplete="off"><span id="hits" role="status"></span></div>`
const empty = '<p id="empty" hidden>No matches. Try a shorter term.</p>'
function table(heads,rows,cls='') {
  return `<table class="${cls}"><thead><tr>${heads.map(h=>'<th scope="col">'+h+'</th>').join('')}</tr></thead>
  <tbody>${rows.map(xs=>'<tr>'+xs.map(x=>'<td>'+x+'</td>').join('')+'</tr>').join('\n  ')}</tbody></table>`
}
function page(id,title,description,body) {
  const links = Object.entries(nav).map(([key,label])=>
    `<a href="${key}.html"${id===key?' aria-current="page"':''}>${label}</a>`).join('\n      ')
  save(id,`<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width,initial-scale=1">
  <title>${escape(title)} · Peanis</title>
  <meta name="description" content="${escape(description)}">
  <link rel="icon" type="image/svg+xml" href="peanis.svg">
  <meta name="theme-color" content="#101722">
  <link rel="stylesheet" href="style.css">
  ${id==='analysis'?'<script src="cutoff.js" defer></script>':''}
  <script src="ui.js" defer></script>
</head>
<body>
<a class="skip" href="#content">Skip to content</a>
<header><div class="wrap">
  <a class="brand" href="index.html"><img src="peanis.svg" alt=""><span>Peanis<small>Arithmetic proof language</small></span></a>
  <nav aria-label="Documentation">
      ${links}
  </nav>
  <div class="header-actions"><button class="theme-toggle" type="button" aria-label="Switch to light theme" title="Switch theme" data-theme-toggle><svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.5" aria-hidden="true"><circle cx="12" cy="12" r="4"/><path d="M12 2v2m0 16v2M2 12h2m16 0h2M5 5l1.5 1.5m11 11L19 19M19 5l-1.5 1.5m-11 11L5 19"/></svg><span>Light</span></button><a class="repo" href="${repo}">${repoIcon}<span>GitHub</span>↗</a></div>
</div></header>
${body}
<footer><div class="wrap">
  <div class="footer-brand"><strong>Peanis v${version} <span>candidate</span></strong><small>Stock Lean ${lean} · an arithmetic-first proof system</small></div>
  <div class="links">${link('https://levkropp.github.io/peanlib/','Peanlib ↗')}${link('request.schema.json','JSON Schema')}${link('interface.json','Reference JSON')}${file('AGENTS.md','Agent guide ↗')}<a href="peanis.svg" download>Logo SVG ↓</a></div>
</div></footer>
</body>
</html>`)
}
function guide(id,title,intro,sections) {
  const aside = sections.map(([hash,label])=>link('#'+hash,label)).join('\n    ')
  const content = sections.map(([hash,label,html,heading])=>
    `<section id="${hash}"><h2>${heading||label}</h2>\n${html.trim()}\n</section>`).join('\n')
  page(id,title,intro,`<main id="content" class="wrap layout">
  <aside class="side" aria-label="On this page"><strong>On this page</strong>
    ${aside}
  </aside>
  <article>
    <p class="kicker">Peanis / v${version}</p>
    <h1>${escape(title)}</h1>
    <p class="lead">${escape(intro)}</p>
    ${content}
  </article>
</main>`)
}

const lead = 'A proof language for agents working in first-order Peano arithmetic and ACA₀, with task-pinned certificates independently replayable in stock Lean.'
const openTask = `[
  "pa",
  ["all", ["=", ["+", 0, ["v", 0]], ["v", 0]]],
  ["induct", "?", "?"]
]`
const completed = openTask.replace('["induct", "?", "?"]',`["induct", ["add0", 0],
    ["trans", ["s", ["+", 0, ["v", 0]]],
      ["addS", 0, ["v", 0]], ["congrS", "hyp"]]]`)
const goals = `Path [2, 1]  ·  Base
0 + 0 = 0

Path [2, 2]  ·  Step
Given  0 + n = n
Prove  0 + S(n) = S(n)`
const repair = panel(['Task',openTask,'json'],['Goals',goals],['Proof',completed,'json'],['Tactic',JSON.stringify(example('induction')),'json'])

page('index','Arithmetic with evidence',lead,`<main id="content" class="wrap landing">
<section class="hero">
  <div class="hero-copy">
    <div class="eyebrow"><span class="signal-dot"></span> Peano arithmetic · proof workbench <span class="version">v${version} candidate</span></div>
    <h1>Arithmetic<br>with <em>evidence.</em></h1>
    <p>${lead} Audited core theorem roots use no Lean axioms, including classical choice.</p>
    <div class="actions">
      <a class="button" href="#start">Start a proof <span>↓</span></a>
      <a class="button secondary" href="verification.html">How verification works <span>↗</span></a>
    </div>
    <div class="hero-caption">Open source &nbsp; / &nbsp; JSON proof trees &nbsp; / &nbsp; Stock Lean replay</div>
  </div>
  <div class="hero-board" aria-label="Illustrated proof anatomy">
    <div class="board-top"><div><span class="board-label">FIG 01 · THE PROOF OBJECT</span><strong>One theorem. An explicit certificate.</strong></div><span class="pill">Example</span></div>
    <div class="board-grid">
      <svg class="diagram-lines" viewBox="0 0 480 240" preserveAspectRatio="none" aria-hidden="true"><path d="M240 41 V91 M240 91 H113 V119 M240 91 H367 V119 M113 163 V193 H240 M367 163 V193 H240 V216" fill="none" stroke="currentColor" stroke-width="1.2" stroke-dasharray="5 4"/></svg>
      <div class="diagram-goal"><span>PINNED PA TASK</span><strong>∀n, 0 + n = n</strong></div>
      <div class="diagram-branches"><div class="diagram-node"><span>01 / BASE</span><strong>0 + 0 = 0</strong><small>add0</small></div><div class="diagram-node"><span>02 / STEP</span><strong>0 + S(n) = S(n)</strong><small>addS · congrS · hyp</small></div></div>
      <div class="diagram-result"><span class="signal-dot"></span><span>STOCK KERNEL REPLAY</span><strong>Replay.verified</strong></div>
    </div>
    <div class="board-foot"><span>Illustration of the shipped <a href="${source('Examples/zero_add.json')}">zero_add</a> example.</span><a href="#repair">Inspect the proof →</a></div>
  </div>
</section>
<section class="metrics" aria-label="Peanis in numbers">
  <div><span>01 / THEORIES</span><strong>PA <small>+</small> ACA₀</strong><p>Arithmetic and arithmetic comprehension.</p></div>
  <div><span>02 / LIBRARY</span><strong>${count}</strong><p>Reusable checked PA lemmas in Peanis.</p></div>
  <div><span>03 / REPLAY</span><strong>Lean ${lean}</strong><p>Pin the goal, inspect the certificate.</p></div>
  <div><span>04 / TRUST</span><strong>0 <small>axioms</small></strong><p>Audited core Lean theorem dependencies.</p></div>
</section>
<section class="band theory-band" id="theories">
  <div class="band-heading"><span class="section-no">01 / Foundations</span><h2>Choose the theory, keep the theorem.</h2><p>PA works with numbers. ACA₀ adds sets of numbers and arithmetic comprehension. An accepted ACA₀ proof of a closed first-order conclusion can be transformed into a PA certificate of that exact conclusion.</p><a href="verification.html#conservation" class="textlink">Read conservation theorem →</a></div>
  <div class="explorer" data-choice="theory">
    <div class="choice-tabs" aria-label="Proof theory"><button type="button" data-choice-key="pa" aria-pressed="true">PA <span>First order</span></button><button type="button" data-choice-key="aca" aria-pressed="false">ACA₀ <span>Two sorted</span></button></div>
    <div class="choice-panel" data-choice-panel="pa"><div class="choice-top"><span class="pill">Numbers only</span><span class="choice-code">"pa"</span></div><h3>Peano arithmetic</h3><p>Number variables, zero, successor, addition, multiplication, quantifiers and induction. The certificate checks against one closed arithmetic formula.</p><div class="math-callout">∀n, 0 + n = n</div><a href="${source('Examples/zero_add.json')}">View the actual PA certificate ↗</a></div>
    <div class="choice-panel" data-choice-panel="aca" hidden><div class="choice-top"><span class="pill amber">Numbers + sets</span><span class="choice-code">"aca0"</span></div><h3>Arithmetical comprehension</h3><p>Set variables and comprehension are available, with arithmetic induction. The conservation transformer removes intermediate set reasoning when the conclusion is closed and first-order.</p><div class="math-callout">ACA₀ proof &nbsp; → &nbsp; same PA conclusion</div><a href="${source('Examples/conservation.json')}">View the actual conservation certificate ↗</a></div>
    <div class="explorer-caption">Theory comparison · explanatory, not a live verifier.</div>
  </div>
</section>
<section class="band" id="start">
  <div class="band-heading"><span class="section-no">02 / Local CLI</span><h2>Quick start.</h2>
    <p>Install ${link('https://lean-lang.org/install/','Lean with Elan')}, build the checker, and verify <i>0 + n = n</i> against its original PA task. The build also audits the metatheory for axiom dependencies.</p>
    <a href="language.html" class="textlink">Read the language guide →</a>
  </div>
  ${panel(['Checkout',`git clone ${repo}.git
cd peanis
lake build
lake exe peanis verify Examples/zero_add.json Examples/holes.json`,'terminal'],
['Local build',`lake build
lake exe peanis check Examples/zero_add.json
lake exe peanis self-verify Examples/zero_add.json Examples/holes.json`,'terminal'])}
</section>
<section class="band" id="repair">
  <div class="band-heading"><span class="section-no">03 / Interactive example</span><h2>Repair a proof.</h2>
    <p>Each question mark requests a local goal. Inspect the actual obligations, compare the manual proof with the generated induction proof, and keep the original task fixed.</p>
    <p class="note">These are examples, not executed in your browser. The task-pinned checker does the verification.</p>
    <a href="mcp.html#tools" class="textlink">Explore the MCP tools →</a>
  </div>
  ${repair}
</section>
<section class="wide-band" id="certificate">
  <div class="wide-heading"><div><span class="section-no">04 / Certificate lifecycle</span><h2>Every conclusion has a trail.</h2></div><p>Explore what happens from a proposed proof to an independent replay. The checker and the stock Lean kernel, not the browser, establish acceptance.</p></div>
  <div class="lifecycle" data-choice="lifecycle">
    <div class="stage-list" aria-label="Certificate lifecycle stages">
      <button type="button" data-choice-key="task" aria-pressed="true"><span>01</span><strong>Pin the task</strong><small>One formula, one theory</small></button>
      <button type="button" data-choice-key="expand" aria-pressed="false"><span>02</span><strong>Expand the proof</strong><small>Primitive derivation tree</small></button>
      <button type="button" data-choice-key="check" aria-pressed="false"><span>03</span><strong>Check the certificate</strong><small>Actual stock Lean gate</small></button>
      <button type="button" data-choice-key="replay" aria-pressed="false"><span>04</span><strong>Replay independently</strong><small>Inspect the theorem and axioms</small></button>
    </div>
    <div class="stage-details">
      <div class="stage-panel" data-choice-panel="task"><span class="pill">01 / Immutable goal</span><h3>Separate the request from the proof.</h3><p>The original task is a closed formula and theory. A correct proof of a different goal is rejected, even if the proposed proof itself is valid.</p><code>[ "pa", &lt;formula&gt;, "?" ]</code><a href="language.html#request">Task and proof syntax →</a></div>
      <div class="stage-panel" data-choice-panel="expand" hidden><span class="pill">02 / Untrusted synthesis</span><h3>Macros are not axioms.</h3><p>Library references, rewrites and bounded tactics expand into primitive proof constructors. A tactic failure leaves the task open; a successful suggestion must still pass the checker.</p><code>peanis expand FILE TASK</code><a href="language.html#automation">Read proof search limits →</a></div>
      <div class="stage-panel" data-choice-panel="check" hidden><span class="pill">03 / Checked judgment</span><h3>Stock Lean verifies the actual certificate.</h3><p>The checker enforces the theory, syntax and accepted derivation. For successful verification require the real response's <code>ok:true</code> and <code>kernel:true</code>. Certificate-specific stock checking is an opt-in route.</p><code>peanis verify FILE TASK</code><a href="verification.html#stock-path">Compare stock verification paths →</a></div>
      <div class="stage-panel" data-choice-panel="replay" hidden><span class="pill">04 / Portable evidence</span><h3>Re-run the standalone source yourself.</h3><p>The emitted Lean file includes the checker, proof and audited statement. Negative interpretation is unconditional; ordinary export may explicitly require excluded middle. The file is not an independent result until stock Lean checks it.</p><code>lean Replay.lean</code><a href="verification.html#export">Explore export guarantees →</a></div>
    </div>
  </div>
</section>
<section class="wide-band" id="explore">
  <div class="wide-heading"><div><span class="section-no">05 / Documentation</span><h2>A small foundation, built to extend.</h2></div><p>Read the proof language, explore checked lemmas, and inspect the boundaries of the verifier.</p></div>
  <div class="route-grid">
    <a class="route-card" href="library.html"><span>01 / CATALOG</span><strong>${count} PA lemmas</strong><p>Search proofs, specialize terms and inspect dependencies.</p><b>Explore library ↗</b></a>
    <a class="route-card" href="analysis.html"><span>02 / ANALYSIS</span><strong>Explicit error bounds</strong><p>Explore the actual finite cutoff and construct a complex-series request.</p><b>Open analysis ↗</b></a>
    <a class="route-card" href="verification.html#conservation"><span>03 / CONSERVATION</span><strong>From ACA₀ to PA</strong><p>Eliminate set reasoning from first-order conclusions.</p><b>Read theorem ↗</b></a>
    <a class="route-card" href="verification.html#self"><span>04 / REFLECTION</span><strong>PeanisPeanis</strong><p>Check the checker inside the object language, with a precise external theorem.</p><b>Inspect scope ↗</b></a>
    <a class="route-card hol-card" href="verification.html#hol4"><span>05 / INDEPENDENT RESEARCH</span><strong>HOL4 and CakeML</strong><p>Shared primitive PA decision, HOL soundness and source semantics. Not an executable-correctness claim.</p><b>See trust boundary ↗</b></a>
    <a class="route-card" href="https://levkropp.github.io/peanlib/"><span>06 / COMPANION PROJECT</span><strong>Peanlib</strong><p>Explore checked Mathlib-to-PA ports and their exact evidence; progress lives in the companion catalog.</p><b>Visit Peanlib ↗</b></a>
  </div>
</section>
<section class="closing-band"><div><span class="section-no">06 / Open source</span><h2>Make the proof inspectable.</h2><p>Read the implementation, follow the source links, or use the agent protocol to repair your next arithmetic task.</p></div><div class="actions"><a class="button" href="${repo}">Source on GitHub ↗</a><a class="button secondary" href="mcp.html">MCP reference →</a></div></section>
</main>`)

const grammar = Object.entries(reference.syntax).map(([name,rows])=>`
<div class="syntax-block">
  <h3>${name[0].toUpperCase()+name.slice(1)}${name==='rational'||name==='complex'?' expressions':'s'}</h3>
  ${table(['Shape','Meaning'],rows.map(([shape,desc])=>[code(shape),escape(desc)]),'grammar')}
</div>`).join('')
const exampleRows = reference.examples.map(({name,theory,status,description})=>`<details class="sample" id="example-${name}">
  <summary><code>${name}</code><span class="status ${status}">${theory} · ${status}</span></summary>
  <p>${description} ${file('Examples/'+name+'.json','View file ↗')}</p>
  ${json('Request',example(name))}
</details>`).join('\n')
guide('language','Language & CLI','Keep a fixed theorem in one file. Submit a JSON proof tree in another. Each hole returns a goal, a context and the path to replace.',[
  ['request','Request',`<p>The top-level array contains a theory string, a closed formula and a proof. Choose ${code('pa')} for first-order arithmetic or ${code('aca0')} for the two-sorted calculus. The latter permits set parameters in arithmetic induction and comprehension. Neither schema allows set quantification inside the defining predicate.</p>
${repair}
<p>All paths start at the request root. Index 2 is the proof. In the open example ${code('[2,1]')} is the base case and ${code('[2,2]')} the step. Replace a subtree with ${code('"?"')} to see its local obligations. The newest hypothesis appears first.</p>`],
  ['indices','Binders',`<p>Number indices and set indices count independently from zero. A binder shifts outer variables of its own sort. A number variable is ${code('["v",i]')}. A membership formula uses the set index directly.</p>
${json('Two independent slots',['aca0',['all',['allS',['imp',['in',['v',0],0],['in',['v',0],0]]]],['gen',['genS',['intro','hyp']]]])}
<p>A motive P has an additional number slot 0. Substitution P[t] drops that slot and avoids capture. Set specialization works in the same way on set indices. Arithmetic in goals stays syntactic until you supply evidence.</p>`],
  ['automation','Proof search',`<p>Start with a hypothesis or reflexivity. For arithmetic try a bounded tactic. Each pass has a budget of 4,096 search ticks. Failure leaves the goal open. Use explicit proof steps to narrow a larger search.</p>
${panel(['Simplify',JSON.stringify(['pa',['=',['*',4,3],12],'simp']),'json'],['Normalize',JSON.stringify(example('polynomial')),'json'],['Induct',JSON.stringify(example('induction')),'json'])}
<p>${code('simp')} evaluates the recursion equations and uses decreasing local equalities. ${code('ring')} normalizes natural-number polynomials using checked semiring proofs. ${code('induction')} attempts a base case and step for an arithmetic universal. ${code('auto')} tries these strategies in the order given in the grammar. Each successful result must pass the ordinary checker.</p>
<p>For a rewrite, ${code('["rw",a,b,D,E]')} asks D to prove a=b. E then proves the changed goal. ${link('library.html','Named proofs')} specialize from the outermost binder inward.</p>`],
  ['syntax','Syntax',`<p>The first item in an operator array is a JSON string. Bare proof tokens such as ${code('"hyp"')} are strings too. Download the ${link('request.schema.json','shape schema')} or the ${link('interface.json','machine reference')}.</p>
<p><b>i</b> is a natural index. Lowercase letters are terms. <b>A B P</b> denote formulas, <b>D E</b> proofs, <b>U V</b> rational expressions, and <b>X Y</b> complex expressions.</p>
${filter('Find a rule, operator or meaning','grammar')}
${grammar}
${empty}`],
  ['cli','CLI commands',`<p>After ${code('lake build')}, use ${code('.lake/build/bin/peanis')} or ${code('.\\.lake\\build\\bin\\peanis.exe')} from the checkout root. Prefix the commands below with that path. The default command is ${code('serve')}.</p>
${table(['Command','Action'],reference.commands.map(([cmd,desc])=>[code(cmd),escape(desc)]))}
<p>In file commands TASK pins the expanded formula and theory. For ${code('conserve')} use a PA task for the output. For ${code('reflect')} pin the original input. The returned statement is a new ACA₀ task. See ${link('verification.html','verification')}.</p>
<p>Exit 0 indicates success, 1 a rejection, and 2 usage or I/O trouble. ${code('serve')} reads and writes one JSON value per line and exits 0 on EOF. Inspect each reply separately. For ${code('verify')} and ${code('self-verify')}, require both ${code('ok:true')} and ${code('kernel:true')}.</p>`],
  ['examples','Examples',`<p>Open an example to copy its request. The status is checked by the release tests. A hole is intentional in the two open tasks.</p>${exampleRows}`]
])

const executable = join(root,'.lake','build','bin',process.platform==='win32'?'peanis.exe':'peanis')
const checked = spawnSync(executable,['library'],{cwd:root,encoding:'utf8',maxBuffer:16<<20})
assert.equal(checked.status,0,'Build the CLI before generating Pages')
const catalog = JSON.parse(checked.stdout).lemmas
assert.deepEqual(catalog.map(l=>[l.name,l.notation]),groups.flatMap(([,rows])=>rows.map(([n,g])=>[n,g])))
const byName = new Map(catalog.map(r=>[r.name,r]))
const renderTerm = (t,vs) => {
  if (typeof t==='number') return String(t)
  const [op,a,b] = t
  if (op==='v') return vs[a]
  if (op==='s') return 'S('+renderTerm(a,vs)+')'
  if (op==='pair') return 'pair('+renderTerm(a,vs)+', '+renderTerm(b,vs)+')'
  return '('+renderTerm(a,vs)+(op==='*'?' · ':' + ')+renderTerm(b,vs)+')'
}
function amount(t,vs) {
  if(['q+','c+','q*','c*'].includes(t[0])) return '('+amount(t[1],vs)+(t[0][1]==='+'?' + ':' · ')+amount(t[2],vs)+')'
  if(['qscale','cscale'].includes(t[0])) return '('+amount(t[1],vs)+' · '+renderTerm(t[2],vs)+'/S('+renderTerm(t[3],vs)+'))'
  if(t[0]==='qneg') return '−'+amount(t[1],vs)
  return (t.length===3?'Q':'C')+'('+t.map(v=>renderTerm(v,vs)).join(', ')+')'
}
function renderForm(f,vs=[]) {
  if(f==='bot') return '⊥'
  const [op,a,b,c,d]=f
  const t = x=>renderTerm(x,vs), p = x=>renderForm(x,vs), q = x=>amount(x,vs)
  if(op==='all'||op==='ex') {
    const u = 'abcdefghijklmnpqrstuvwxyz'[vs.length]??'x'+vs.length
    return (op==='all'?'∀':'∃')+u+' '+renderForm(a,[u,...vs])
  }
  if(op==='imp') return '('+p(a)+' → '+p(b)+')'
  if(op==='and') return '('+p(a)+' ∧ '+p(b)+')'
  if(op==='not') return '¬('+p(a)+')'
  if(op==='within') return '|'+t(a)+' − '+t(b)+'| ≤ '+t(c)
  if(op==='qeq'||op==='ceq'||op==='qle') return q(a)+(op==='qle'?' ≤ ':' = ')+q(b)
  if(op==='qnear'||op==='cnear') return 'dist('+q(a)+', '+q(b)+') ≤ '+t(c)+'/S('+t(d)+')'
  if(['=','le','lt'].includes(op)) return t(a)+({'=':' = ',le:' ≤ ',lt:' < '})[op]+t(b)
  throw new Error('Unknown catalog operation '+op)
}
const examplesByGroup = {
  Arithmetic:'Addition, multiplication, cancellation and divisibility.',
  Order:'Natural-number gaps, strict order, positive cancellation and injective pairing.',
  Estimates:'Signed errors, product enclosures and rational comparisons.',
  Metric:'Triangle inequalities, perturbation bounds and exactness.',
  Series:'Term recurrence, cutoff, convergence and Cauchy proofs.',
  Differentiation:'Linearization of complex squaring with a uniform error modulus.'
}
function lemma(name) {
  const {arity,notation,uses} = byName.get(name)
  const deps = uses.map(n=>link('#lemma-'+n,escape(n))).join(' · ')
  const request = ['pa',notation,['use',name]]
  return `<details class="lemma" id="lemma-${name}" data-name="${name}">
<summary><code>${name}</code><span>${arity} ${arity===1?'binder':'binders'}</span></summary>
<div class="formula">${escape(renderForm(notation))}</div>
${deps?'<p class="deps">Uses '+deps+'</p>':'<p class="deps">No named dependencies.</p>'}
${panel(['Request',JSON.stringify(request),'json'],['Proof',JSON.stringify(request[2]),'json'],['Goal',JSON.stringify(notation),'json'])}
</details>`
}
guide('library','Lemma library','Search '+count+' named PA lemmas. Open a row to copy a closed request, inspect its direct dependencies or reuse its proof.',[
  ['use','Specialization',`<p>The number of binders gives the maximum number of term arguments. A shorter argument list keeps the remaining quantifiers. Inspect the resulting formula before using it as a proof subtree.</p>
${terminal('lake exe peanis library-index','lake exe peanis library add_comm',"lake exe peanis specialize add_comm '[1]'")}
${json('Commutativity at one',['pa',['all',['=',['+',1,['v',0]],['+',['v',0],1]]],['use','add_comm',1]])}
<p>Every selected dependency is checked once in the resulting proof. The emitted Lean file needs no library installation. A local ${code('library')} block can also declare closed PA lemmas in dependency order. Self-reference, forward references, name collisions and invalid unused rows are rejected.</p>
<p>${link('language.html#example-library','See a local proof library →')}</p>`],
  ['catalog','Catalog',`<p>Q and C use the ${link('analysis.html#notation','rational and complex tuple conventions')}. Distance means absolute error or the maximum of coordinate errors. The original JSON in each row pins the exact statement.</p>
${filter('Search by lemma, dependency or expression','lemma')}${empty}`],
  ...groups.map(([name,rows])=>[anchor(name),name,
    `<p>${examplesByGroup[name]}</p><div class="list">${rows.map(([n])=>lemma(n)).join('\n')}</div>`,
    name+' <span class="count">'+rows.length+'</span>']),
  ['share','Sharing',`<p>Use ${code('peanis expand FILE TASK')} to inspect all primitive steps. The checker has no rule for named imports. References become hypotheses and universal specializations, with each shared declaration introduced by an ordinary cut.</p>`]
])

const entry = name=>link('library.html#lemma-'+name,code(name))
const demo = `<div class="experiment">
  <div class="controls">
    <div><label for="precision">Precision k</label> <output id="precision-value" for="precision">1</output>
      <input id="precision" type="range" min="0" max="23" value="1">
    </div>
    <div><label for="terms">Terms n</label> <output id="terms-value" for="terms">14</output>
      <input id="terms" type="range" min="0" max="175" value="14">
    </div>
  </div>
  <div class="legend"><span>Exact error <b id="error-value">1/15</b></span><span>Target <b id="target-value">1/2</b></span><span>Cutoff <b id="cutoff-value">14</b></span></div>
  <svg viewBox="0 0 622 249" role="img" aria-label="The maximum coordinate error is one over n plus one. The shaded region begins at the sufficient PA cutoff.">
    <rect id="cutoff-area" x="94" y="21" width="506" height="186" fill="var(--accent-soft)"/>
    <g stroke="var(--line)" fill="none">
      <path d="M50 21H600M50 67H600M50 113H600M50 159H600M50 205H600M50 21V205"/>
    </g>
    <g text-anchor="end" class="ticks" fill="currentColor">
      <text x="39" y="25">1</text><text x="39" y="71">¼</text><text x="39" y="117">1/16</text><text x="39" y="163">1/64</text><text x="39" y="209">1/256</text>
    </g>
    <g text-anchor="middle" class="ticks" fill="currentColor">
      ${[0,35,70,105,140,175].map(t=>'<text x="'+(50+550*t/175)+'" y="228">'+t+'</text>').join('')}
    </g>
    <g fill="none" stroke-width="2">
      <line id="guide" x1="94" y1="21" x2="94" y2="205" stroke="var(--cyan)"/>
      <line id="threshold" x1="50" y1="44" x2="600" y2="44" stroke="var(--amber)" stroke-dasharray="7 5"/>
      <path id="tail-path" stroke="var(--accent)" stroke-width="2.8" d="${Array.from({length:176},(_,i)=>(i?'L':'M')+(50+550*i/175).toFixed(1)+' '+(21+Math.log2(i+1)*23).toFixed(1)).join(' ')}"/>
      <circle id="tail-dot" cx="94" cy="111" r="6" fill="var(--accent)" stroke="var(--code)"/>
    </g>
  </svg>
  <div class="experiment-end"><span>Terms n · logarithmic error scale</span><button id="set-cutoff" type="button" disabled>Use cutoff</button></div>
</div>
<p id="cutoff-state" role="status">The index meets the hypothesis. Copy this request and replay it in Peanis.</p>
<div id="cutoff-code">${json('PA request',example('complex_cutoff'))}</div>`

guide('analysis','Explicit error bounds','Compute with signed rationals and complex pairs using only natural numbers. Each estimate is a formula with a proof you can replay.',[
  ['notation','Notation',`<p>A tuple stores the positive and negative parts of a numerator separately. Its last entry is one less than its denominator. Every entry can be a number term. This makes the denominator positive by construction.</p>
${table(['Expression','Meaning'],[
  [code('[p,m,d]'),'Q = (p − m)/(d+1)'],
  [code('[p,m,i,j,d]'),'C = ((p − m) + (i − j)·√−1)/(d+1)'],
  [code('["within",a,b,r]'),'|a − b| ≤ r'],
  [code('["qnear",x,y,r,k]'),'|x − y| ≤ r/(k+1)'],
  [code('["cnear",z,w,r,k]'),'Both coordinates differ by at most r/(k+1)'],
  [code('["cscale",z,n,d]'),'Multiply z by n/(d+1). Use qscale for a rational.']
])}
<p>${code('qeq')}, ${code('qle')} and ${code('ceq')} compare values after clearing positive denominators. The terms stay unreduced. For example, these proofs compute ½ − ⅓ = ⅙ and i² = −1.</p>
${panel(['Rational',JSON.stringify(example('rational_sum')),'json'],['Complex',JSON.stringify(example('complex_product')),'json'])}
<p>Read the ${file('Peanis/Analysis.lean','arithmetic expansions ↗')} or ${link('language.html#syntax','full grammar')}. Each denominator comes with a Lean proof of positivity. The ${file('Peanis/Analysis/Semantics.lean','semantics theorems ↗')} identify the resulting formulas with signed integer comparisons for arbitrary inputs.</p>
<p>For a top-level ${code('qnear')} or ${code('cnear')} request, ${code('emit')} and ${code('self-emit')} also produce ${code('Replay.errorBound')}. If the two rational values are A/B and C/D, this unconditional Lean theorem states |AD − CB| · (k+1) ≤ BDr. The complex theorem has one inequality per coordinate.</p>
${json('Error at most one sixth',example('rational_error'))}`],
  ['estimates','Estimates',`<p>Order means existence of a natural gap. In PA, ${entry('mul_le_cancel_pos')} lets us cancel a common positive factor. This is useful when two error estimates use different denominators.</p>
<p>${entry('rational_triangle')} and ${entry('complex_triangle')} combine errors r/(k+1) and s/(k+1) to give (r+s)/(k+1). Each input can have a different positive denominator. The complex distance is the maximum absolute coordinate difference.</p>
<p>${entry('complex_product_error')} works on signed numerator pairs after clearing denominators. Suppose the coordinate errors for x and y are bounded by e and f. If y is bounded by B and the approximation to x by A, each product coordinate has error at most 2(eB + Af). The factor two covers the two signed products in each coordinate.</p>`],
  ['linearization','Complex squaring',`<p>Let z and h be complex rational pairs, with independent positive denominators. Approximate (z+h)² by z²+2zh. Since the remainder is h², the maximum coordinate error is at most 2ρ² whenever each coordinate of h has absolute value at most ρ.</p>
<div class="equation">2ρ(k+1) ≤ 1 &nbsp; ⇒ &nbsp; ‖(z+h)² − z(z+2h)‖<sub>∞</sub> ≤ ρ/(k+1)</div>
<p>${entry('complex_square_linearization')} uses ρ = r/(d+1). The premise bounds each signed numerator of h by r. After clearing denominators the precision argument is d + (d+1)k, so its successor equals (d+1)(k+1).</p>
<p>${entry('complex_square_modulus')} quantifies over k and supplies the cutoff t = 2k+1. The hypothesis r(t+1) ≤ d+1 works at <em>every</em> base point z. This is a uniform error estimate on the rational complex plane. Extending the derivative to a completed field takes further work.</p>
${terminal('lake exe peanis verify Examples/complex_square_modulus.json')}`],
  ['series','A convergent series',`<p>Fix z = C(p,m,i,j,d). Start at index 0 and sum n terms. Consecutive fractions telescope.</p>
<div class="equation">a<sub>n</sub> = z / ((n+1)(n+2))<br>S<sub>n</sub> = z · n / (n+1)<br>z − S<sub>n</sub> = z / (n+1)</div>
<p>The PA certificate ${entry('series_step')} proves the cleared recurrence separately for each natural numerator component. ${entry('series_remainder')} gives the remaining numerator. Set R = (p+m)+(i+j). For all k the same sufficient cutoff works for both results.</p>
<ul><li>For n ≥ R(k+1), the error between S<sub>n</sub> and z is at most 1/(k+1) in each coordinate. See ${entry('complex_series_limit')}.</li>
<li>For m and n both at or above this cutoff, the error between the two partial sums is at most 1/(k+1). See ${entry('complex_series_cauchy')}.</li></ul>
<p>The ${entry('rational_series_converges')} and ${entry('complex_series_is_cauchy')} statements quantify over precisions and supply existential witnesses. Use their limit and Cauchy lemmas to specialize at concrete indices.</p>`],
  ['try','Try a precision',`<p>Take z = ½ − i, encoded as ${code('[2,1,1,3,1]')}. Here R = 7 and the exact maximum coordinate error is 1/(n+1). Adjust either slider. The shaded region shows where the general PA theorem applies.</p>
${demo}
<p>The chart runs locally. It builds a proposal using ${entry('le_refl')} at the cutoff or ${entry('le_add_right')} above it. Save the request as ${code('Trial.json')} and check it with ${code('lake exe peanis verify Trial.json')}. Keep a separate task to pin an existing goal.</p>`],
  ['graphs','Sequence graphs',`<p>The PA estimates apply to the explicit scaled numerators u<sub>n</sub> = a·n. Inside ACA₀ a set can also represent a sequence using the arithmetic code ${code('pair(n,u) = (n+u)²+n')}. The ${entry('pair_inj')} proof establishes injectivity.</p>
<div class="equation">u<sub>0</sub> = 0<br>(n+1) u<sub>n+1</sub> = (n+2) u<sub>n</sub> + a</div>
<p>The ${link('language.html#example-series_existence','existence proof')} produces a graph by comprehension. The ${link('language.html#example-series_uniqueness','uniqueness proof')} identifies each entry on paired indices. The graph statements have set quantifiers and stay in ACA₀. The PA results above stand on their own.</p>`],
  ['replay','Replay bounds',`${terminal('lake exe peanis verify Examples/complex_cutoff.json','lake exe peanis verify Examples/complex_series_limit.json','node scripts/test-analysis.mjs')}
<p>These certificates cover rational estimates, complex squaring and this family of series. General complex function theory and the link to a number-theoretic characterization of RH are further ${link('verification.html#research','research obligations')}.</p>`]
])

guide('verification','Verification','Follow the proof from JSON to a primitive certificate, a theorem in Lean and an independent computation of the checker.',[
  ['kernel','What is checked',`<p>A file supplies a theory, a formula and a proof. The front end resolves notation, libraries and tactics. The ${file('Peanis/Kernel.lean','reference checker')} accepts a closed goal only if its syntax is permitted in that theory and every proof step checks.</p>
${table(['Theorem','Content'],[
  ['check_correct','Every successful check yields a derivation in the stated context.'],
  ['check_complete','Every derivation has a certificate. This is completeness with respect to the calculus.'],
  ['accept_iff','Acceptance of some proof is equivalent to closure, permitted syntax and a derivation from the empty context.'],
  ['accept_sound','An accepted proof validates the goal under the negative interpretation.'],
  ['consistent','Falsity has no derivation from the empty context, for either mode.']
].map(([n,d])=>[file('Peanis/Correctness.lean',code(n)),d]))}
<p>Both object theories have double-negation elimination. The ${file('Peanis/Model.lean','model in Lean')} interprets set membership with double negation. This supports an external consistency proof without assuming classical choice. The model uses Lean’s natural numbers and predicates on them.</p>`],
  ['export','Lean export',`${terminal('lake exe peanis verify Examples/zero_add.json Examples/holes.json')}
<p>Use the built binary to save source. In a POSIX shell run</p>
${terminal('.lake/build/bin/peanis emit Examples/multiples.json > Replay.lean','lean Replay.lean')}
<p>For Windows PowerShell 5 see ${file('README.md','the UTF-8 instructions ↗')}. The emitted file uses stock Lean ${lean}. It includes the primitive checker and soundness proofs and builds shared syntax from constructor tables. It does not need a Peanis package or a lemma database.</p>
<p>Inspect ${code('Replay.target')} and ${code('Replay.verified')}. Lean reduces the checker on the concrete certificate in the kernel. Large libraries split leading cuts into blocks to save memory. ${file('Peanis/Replay.lean',code('ReplayBlock.exactness'))} proves that every split gives the original checker result in either theory.</p>
<p>The CLI requires a successful Lean run and the expected zero-axiom reports. The final declarations expose two readings of the result.</p>
<ul><li>${code('Replay.exportedNegative')} is unconditional. Set membership is interpreted as ¬¬X(n) and the core connectives retain their negative reading.</li>
<li>For a top-level ${code('qnear')} or ${code('cnear')}, ${code('Replay.errorBound')} recovers ${link('analysis.html#notation','an explicit integer inequality')} without an excluded-middle parameter.</li>
<li>${code('Replay.exported')} states the ordinary proposition. Where needed its parameter ${code('em : ∀ P : Prop, P ∨ ¬P')} makes classical recovery explicit. An empty axiom list can accompany a conditional theorem.</li></ul>
<p>${file('Peanis/Translation.lean',code('roundtrip'))} and ${code('translation_iff')} prove syntactic recovery and semantic equivalence for every formula. ${code('export_correct')} applies this to every accepted proof. Large exports can state both readings via semantic functions of the target. The text printer and JSON parser stay outside those general proofs. The emitted file checks the concrete result.</p>`],
  ['stock-path','Stock verification paths',`<div class="notice"><span class="pill">Production boundary</span><p>Stock Lean ${lean} remains the authoritative verification path. Candidate v${version} adds optional certificate-specific checking and combined emission; legacy receipt handling remains unchanged.</p></div>
${table(['Path','Guarantee'],[
  [code('verify FILE TASK'),'Normal stock checker and existing receipt contract.'],
  [code('verify-fast FILE TASK'),'Hybrid opt-in: supported larger primitive PA proofs use the certificate-specific stock path; other inputs fall back explicitly.'],
  [code('verify-checked FILE TASK'),'Forces certificate-specific checking on supported PA inputs.'],
  [code('verify-emit-checked FILE TASK'),'Returns the stock verification report and decoded emittedSource on success. Replay that source independently.']
])}
<p>On a successful certificate-specific stock route, the exact original <code>Replay.verified</code> and five other receipt theorem types are checked with the <code>peanis/checked-pa/v1</code> schema. This is distinct from the experimental direct-derivation-only schema, and distinct from a legacy result. The response identifies the actual engine and matching emission command.</p>
<p>${file('docs/combined-cli.md','Combined verification and emission ↗')} · ${file('docs/direct-pa.md','Stock receipt trust boundary ↗')}</p>
<p>Do not replace the independent pinned stock replay with performance benchmarks, a generated source string, or an alternative checker. Native slean or a replacement kernel is not an established production guarantee of this release.</p>`],
  ['hol4','Independent HOL4 / CakeML',`<div class="notice research"><span class="pill amber">Separate research path</span><p>An optional independent PA development now checks the primitive checker from a shared rule specification. It is not the Peanis production CLI or verification of the official Lean executable.</p></div>
${table(['Layer','Verified scope'],[
  ['Independent AST and shared rules','All 13 primitive decision cases and structural transport. In stock Lean, <code>HOLPA.check_exact</code> and <code>acceptance_refinement</code> prove universal agreement with actual Peanis PA acceptance, with zero Lean axioms.'],
  ['HOL4 soundness','Acceptance implies derivability and natural-number-model validity in HOL. Standard HOL foundations remain trusted; checked theorems have no additional explicit axiom or external/cheat oracle tags.'],
  ['Canonical wire','A new 31-constructor wire schema and exact decoder decisions bind the actual expected target, including malformed and rejected input. Lean wire-decoder proofs use standard <code>propext</code> metatheory; that is not a PA certificate rule.'],
  ['CakeML source semantics','Proof-producing translation and modeled source TextIO behavior are checked. This is not a claim of native executable correctness.']
])}
<p>The independent checker concerns the primitive first-order PA kernel. It does not verify ACA₀, proof search, library expansion or the conservation transformer. Its wire format is not the historical JSON protocol. Production Peanlib source bridges and receipt replay stay separate.</p>
<p>${file('verification/hol4/README.md','Read the complete theorem matrix and scope ↗')} · ${file('verification/hol4/lean/SharedPA.lean','Lean shared-rule implementation ↗')}</p>`],
  ['conservation','Conservation',`<p>Use ${code('conserve')} on an accepted ACA₀ certificate whose conclusion has no membership or set quantifiers. Supply a PA task containing the same goal. The result is a primitive PA submission. For example, this source uses comprehension and induction on membership.</p>
${terminal('.lake/build/bin/peanis conserve Examples/conservation.json Examples/holes.json > PA.json','.lake/build/bin/peanis verify PA.json Examples/holes.json')}
${panel(['Conservation.complete','∀ (p : Form) (d : Proof),\n  accept .aca0 p d → p.firstOrder →\n  ∃ r, eliminate p d = some r ∧ accept .pa p r'])}
<p>The ${file('Peanis/Conservation.lean','total transformer')} interprets set variables as arithmetic predicates. It evaluates proof steps using PA proofs that persist under extension and substitution, then recovers a certificate with the original formula. It can immediately reuse a source certificate already accepted by PA.</p>
<p>This is a theorem for every accepted input in the stated domain, including arbitrary intermediate set reasoning allowed by the checker. ${code('Conservation.correct')} also proves that every successful return has the required source checks and output acceptance. Time and memory still limit executable runs. The conversion uses no search budget or extra hypothesis.</p>`],
  ['self','PeanisPeanis',`<p>PeanisPeanis expresses the finite checker inside ACA₀. Its ${file('Peanis/Self/Checker.json','83 clauses')} plus 44 checks for well-formed data compile to a ${file('Peanis/Self/Program.lean','single formula')} about arithmetic codes. It asks whether the acceptance fact belongs to every set closed under the rules. The finite-derivation theorem connects that formulation to executions.</p>
${terminal('lake exe peanis checker','lake exe peanis self Examples/zero_add.json Examples/holes.json','lake exe peanis self-verify Examples/zero_add.json Examples/holes.json')}
<p>Slot 0 in the open predicate is a proof code, slot 1 a formula code and slot 2 a theory code. Its set variable is bound. ${code('["peanispeanis",m,p,d]')} applies the predicate in theory, formula, proof order. The interpreter uses symbolic trees to avoid evaluating enormous natural numbers.</p>
${panel(['Self.agreement','Holds (input ρ m p d) checker ↔ accept m p d = true'])}
<ul><li>${file('Peanis/Self.lean',code('Self.agreement'))} applies to both modes, all formulas and all proof trees, including rejected inputs. ${code('Self.ordinary')} gives the direct reading with an explicit excluded-middle parameter.</li>
<li>${code('Self.accept_runs')} characterizes finite computations over trees and natural codes. ${code('Self.no_junk')} excludes acceptance of malformed codes. ${file('Peanis/Self/Receipt.lean',code('Self.verify_iff'))} characterizes the existence of a checked receipt.</li>
<li>${file('Peanis/Self/Internal.lean',code('Self.internal'))} proves externally that the individual checker sentence has an ordinary ACA₀ proof exactly when the input passes. The proof adds no internal consistency principle.</li></ul>
<p>${code('self-emit')} includes the concrete computation, the general theorems and a separate replay of the original certificate. ${code('reflect')} produces a new closed ACA₀ task for a small input. Its explicit arithmetic encoding has a size limit. For larger inputs use ${code('self-verify')}. A PA result keeps its original mode.</p>
${terminal('lake exe peanis reflect Examples/reflexivity.json','lake exe peanis verify Examples/peanispeanis.json')}`],
  ['audit','Trust & replay',`<p>${file('Audit.lean','The build audit')} checks all theorems in the imported Peanis and Examples namespaces, including private helpers, and explicitly checks the 127 rule projections. It fails on any axiom. Each independent export repeats an audit on the result. Use a trusted Lean installation and compare the pinned goal to your intended statement.</p>
${terminal('lake build','node scripts/test.mjs')}
<p>The release tests cover tampered certificates, adversarial syntax, theory mismatches, general lemma replays, self-checking and the agent protocol. The executable, input parser, task comparison and surrounding tools are ordinary software. Run resource-intensive tasks in a suitable environment.</p>`],
  ['research','RH research',`<p>${link('https://math.mit.edu/~drew/shortgrh/','MIT’s verification record')} for the ${link('https://github.com/lsernau/grh-lean','short Lean development')} covers RH and GRH for Dirichlet L-functions and records the use of classical choice. The conservation theorem above takes Peanis ACA₀ proofs. Translating external work into that calculus requires separate proofs. ${link('https://github.com/anthropics/rattle','Rattle')} is an interesting implementation target. This checker is implemented in Lean.</p>
<p>${link('language.html#example-mertens','The open Mertens task')} is motivated by the ${link('https://arxiv.org/pdf/1804.08826#page=4','Mertens criterion')}. Its PA syntax and closure are checked. The correctness of the arithmetic encoding and its equivalence to RH remain open obligations here. This release makes no claim to a PA proof of RH or GRH.</p>`]
])

const meta = {
  'io.modelcontextprotocol/protocolVersion':modern,
  'io.modelcontextprotocol/clientCapabilities':{},
  'io.modelcontextprotocol/clientInfo':{name:'local-agent',version:'1.0.0'}
}
const rpc = (id,method,params)=>JSON.stringify({jsonrpc:'2.0',id,method,params})
const task = example('holes')
const calls = [
  rpc(1,'server/discover',{_meta:meta}),
  rpc(2,'tools/call',{_meta:meta,name:'peanis_trials',arguments:{task,proofs:['hyp','induction']}}),
  rpc(3,'tools/call',{_meta:meta,name:'peanis_verify',arguments:{task,submission:example('induction')}})
]
const start = [
  rpc(1,'initialize',{protocolVersion:legacy[0],capabilities:{},clientInfo:{name:'local-agent',version:'1.0.0'}}),
  JSON.stringify({jsonrpc:'2.0',method:'notifications/initialized'}),
  rpc(2,'tools/list',{}),
  rpc(3,'tools/call',{name:'peanis_check',arguments:{request:task}})
]
const conf = {mcpServers:{peanis:{command:'node',args:['/absolute/path/to/peanis/mcp/server.mjs']}}}
const mcpLink = (sub,title)=>link('https://modelcontextprotocol.io/specification/'+modern+'/'+sub,title)
const toolRows = tools.map(({name,description,inputSchema})=>{
  const args = Object.entries(inputSchema.properties).map(([k,p])=>
    code(k+(inputSchema.required.includes(k)?'':'?'))+' <small>'+p.type+'</small>').join('<br>')
  return [code(name),args||'—',escape(description)]
})
guide('mcp','MCP reference','Connect a proof agent to the local checker. Send JSON over stdio, repair proof trees and replay the result against an immutable task.',[
  ['setup','Setup',`<p>Install the pinned Lean ${lean} and Node.js 22 or newer. Build the checkout once. Keep Lake and Lean on the client process’s PATH. There are no npm packages to install.</p>
${terminal('lake build','node mcp/server.mjs')}
<p>Point your client to the absolute path of the server script. In JSON use forward slashes for Windows paths or escape each backslash. The client starts the process and owns its standard streams.</p>
${panel(['JSON',JSON.stringify(conf,null,2),'json'],['TOML','[mcp_servers.peanis]\ncommand = "node"\nargs = ["/absolute/path/to/peanis/mcp/server.mjs"]'])}
<p>The server works relative to its own checkout. It creates temporary files under ${code('.lake')} and invokes the local CLI. Tool arguments contain Peanis data. They cannot select shell commands or file paths. Use a trusted checkout and a client with appropriate limits.</p>`],
  ['workflow','Agent loop',`<ol>
<li>Read ${code('peanis://guide')} and ${code('peanis://reference')}. Save the full input as ${code('task')}. Keep its theory and goal fixed.</li>
<li>Use ${code('peanis_check')} with a question mark at a proof subtree. Each issue’s path is relative to the entire request. The context lists newest hypotheses first.</li>
<li>Call ${code('peanis_trials')} with up to 64 proof fields. For a promising lemma use ${code('peanis_specialize')} to inspect the exact goal. Insert only its returned proof field.</li>
<li>Call ${code('peanis_verify')} with the original task and a complete submission. Require ${code('ok:true')} and ${code('kernel:true')}. Use ${code('peanis_self_verify')} for the PeanisPeanis computation too.</li></ol>
${panel(['Trials',JSON.stringify({task,proofs:['hyp','induction']},null,0),'json'],['Verify',JSON.stringify({task,submission:example('induction')}),'json'])}
<p>${code('peanis_conserve')} takes an ACA₀ source and a PA output task. Independently verify the returned PA request against that same output task. ${code('peanis_reflect')} creates a separate ACA₀ statement about its input. See the ${link('verification.html','theorem scopes')}.</p>`],
  ['tools','Tools',`<p>${tools.length} tools are available through ${code('tools/list')}. The arguments below are fields of the ${code('arguments')} object. A trailing ? marks an optional field. A request, task or submission is a three-item Peanis array. Never serialize one of those fields as a string for a tool call.</p>
${filter('Find a tool, argument or action','tools')}
${table(['Tool','Arguments','Result'],toolRows,'tools')}
${empty}`],
  ['resources','Resources',`<p>Use ${code('resources/list')} to enumerate all ${resources.length} URIs. Fetch a single item with ${code('resources/read')} and a string ${code('uri')}.</p>
${table(['Resource','Contents'],resources.filter(r=>!r.uri.includes('/examples/')).map(r=>[code(r.uri),escape(r.name)]).concat([[code('peanis://examples/NAME'),link('language.html#examples','One of '+reference.examples.length+' example requests')]]))}
<h3>Prompts</h3>
<p>Use ${code('prompts/list')} and ${code('prompts/get')}. Each named argument here is JSON <b>text</b>, including the outer quotes and brackets as appropriate for the enclosing request.</p>
${table(['Prompt','Arguments','Purpose'],prompts.map(p=>[code(p.name),p.arguments.map(a=>code(a.name)).join(', '),escape(p.description)]))}`],
  ['protocol','Transport',`<p>Each line is one UTF-8 JSON-RPC 2.0 message. Use a distinct request ID. For MCP ${modern} include client capabilities and the protocol version in ${code('params._meta')} on each request. Use ${code('server/discover')} for discovery.</p>
${panel(['Discover',calls[0],'json'],['Try',calls[1],'json'],['Verify',calls[2],'json'])}
<p>See the MCP specifications for ${mcpLink('basic/versioning','versioning')}, ${mcpLink('server/discover','discovery')} and ${mcpLink('server/tools','tools')}. The result carries ${code('resultType:"complete"')} and server information.</p>
<h3>Earlier clients</h3>
<p>The server also accepts ${legacy.join(', ')}. Initialize once, wait for the negotiated version and then send ${code('notifications/initialized')}. That notification has no reply.</p>
${panel(['Legacy session',start.join('\n'),'json'])}`],
  ['errors','Results & errors',`<p>Look first for a JSON-RPC error. A tool execution problem sets ${code('result.isError')}. A rejected mathematical proof is a normal result with ${code('ok:false')}. Read ${code('structuredContent')} or the text in ${code('content[0]')} for earlier clients. Trial results are under ${code('trials')}, generated requests under ${code('request')} and standalone source under ${code('source')}.</p>
${table(['Signal','Response'],[
  [code('issues'),'Repair each path using its goal and context. Keep the original task.'],
  [code('task_mismatch'),'Check theory and expanded goal. Restore the pinned task.'],
  [code('-32602'),'Check the method, argument names, array shapes and version metadata.'],
  [code('-32002'),'Use an exact resource URI from resources/list.'],
  [code('-32022'),'Select a supported protocol version.'],
  [code('isError:true'),'Read the text diagnostic. Check the build, input types and available resources.']
])}
<p>The adapter expects nonnegative safe integers written as decimal digits, a maximum of 128 MiB per checker output stream and a five-minute checker process timeout. A timeout gives no conclusion about the formula. For large proofs use the ${link('language.html#cli','CLI')} directly.</p>
${terminal('node mcp/test.mjs')}`]
])
console.log((dry?'Checked':'Generated')+' '+Object.keys(nav).length+' pages, '+count+' PA lemmas and '+tools.length+' MCP tools.')
