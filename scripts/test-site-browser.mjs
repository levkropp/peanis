import assert from 'node:assert/strict'
import {createServer} from 'node:http'
import {spawn} from 'node:child_process'
import {existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs'
import {resolve, join, extname, sep} from 'node:path'
import {fileURLToPath} from 'node:url'

const root = fileURLToPath(new URL('../', import.meta.url))
const docs = join(root, 'docs')
const artifacts = resolve(process.env.SITE_ARTIFACTS || join(root, '.lake', 'site-preview'))
mkdirSync(artifacts,{recursive:true})
const profile = mkdtempSync(join(artifacts, 'browser-'))
const candidates = [
  process.env.PEANIS_SITE_BROWSER,
  'C:/Program Files/Chromium/Application/chrome.exe',
  'C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe',
  'C:/Program Files/Google/Chrome/Application/chrome.exe',
  '/usr/bin/chromium', '/usr/bin/google-chrome'
].filter(Boolean)
const browser = candidates.find(f=>existsSync(f))
assert.ok(browser,'Set PEANIS_SITE_BROWSER to a Chromium-family browser executable')
const mime = {'.html':'text/html; charset=utf-8','.css':'text/css; charset=utf-8','.js':'text/javascript; charset=utf-8','.json':'application/json','.svg':'image/svg+xml'}
const server = createServer((req,res)=>{
  const path = resolve(docs,'.'+(new URL(req.url,'http://localhost').pathname || '/index.html'))
  if (!path.startsWith(docs+sep) || !existsSync(path)) {res.writeHead(404);res.end();return}
  try {res.writeHead(200,{'Content-Type':mime[extname(path)]||'application/octet-stream','Cache-Control':'no-store'});res.end(readFileSync(path))}
  catch {res.writeHead(404);res.end()}
})
await new Promise(ready=>server.listen(0,'127.0.0.1',ready))
const origin = 'http://127.0.0.1:'+server.address().port
const child = spawn(browser,[
  '--headless=new','--disable-gpu','--no-first-run','--disable-extensions','--disable-background-networking',
  '--no-default-browser-check','--disable-component-update','--remote-debugging-address=127.0.0.1',
  '--remote-debugging-port=0','--user-data-dir='+profile,'about:blank'
],{stdio:['ignore','ignore','ignore'],windowsHide:true})
const pause = ms=>new Promise(r=>setTimeout(r,ms))
async function until(f,description) {
  for(let t=0;t<200;t++) { const v=await f(); if(v)return v; await pause(100) }
  throw new Error('Timed out: '+description)
}
async function connect(url) {
  const ws=new WebSocket(url)
  await new Promise((yes,no)=>{ws.addEventListener('open',yes,{once:true});ws.addEventListener('error',no,{once:true})})
  let id=0
  const pending=new Map(),handlers=new Map()
  ws.addEventListener('message', e=>{
    const o=JSON.parse(e.data)
    if(o.id && pending.has(o.id)){const [yes,no]=pending.get(o.id);pending.delete(o.id);o.error?no(Error(JSON.stringify(o.error))):yes(o.result)}
    else for(const f of handlers.get(o.method)||[]) f(o.params)
  })
  const call=(method,params={})=>new Promise((yes,no)=>{
    const n=++id;pending.set(n,[yes,no]);ws.send(JSON.stringify({id:n,method,params}))
  })
  return {call,on:(name,f)=>handlers.set(name,[...(handlers.get(name)||[]),f]),close:()=>ws.close()}
}
let cdp, browserCDP
try{
  const active=join(profile,'DevToolsActivePort')
  await until(()=>existsSync(active),'browser debugging port')
  const lines=readFileSync(active,'utf8').trim().split(/\r?\n/)
  const endpoint='http://127.0.0.1:'+lines[0]
  browserCDP=await connect('ws://127.0.0.1:'+lines[0]+lines[1])
  const targets=await (await fetch(endpoint+'/json/list')).json()
  cdp=await connect(targets.find(t=>t.type==='page').webSocketDebuggerUrl)
  const errors=[]
  cdp.on('Runtime.exceptionThrown',e=>errors.push(e.exceptionDetails))
  await cdp.call('Page.enable')
  await cdp.call('Runtime.enable')
  async function evaluate(expression) {
    const r=await cdp.call('Runtime.evaluate',{expression,returnByValue:true,awaitPromise:true})
    if(r.exceptionDetails)throw Error(JSON.stringify(r.exceptionDetails))
    return r.result.value
  }
  async function open(file,width,height,mobile=false) {
    await cdp.call('Emulation.setDeviceMetricsOverride',{width,height,deviceScaleFactor:1,mobile,screenWidth:width,screenHeight:height})
    await cdp.call('Page.navigate',{url:origin+'/'+file})
    await until(async()=>await evaluate('document.readyState==="complete" && location.href===' + JSON.stringify(origin+'/'+file) + ' && document.querySelector("main")!==null').catch(()=>false),'page load '+file)
    if(file.includes('#'))await evaluate('document.getElementById(location.hash.slice(1))?.scrollIntoView({block:"start",behavior:"instant"})')
    await pause(200)
    const fit=await evaluate('({width:innerWidth,scroll:document.documentElement.scrollWidth,title:document.title})')
    assert.ok(fit.scroll<=fit.width+1,'Horizontal overflow: '+file+' '+JSON.stringify(fit))
    assert.match(fit.title,/Peanis/)
    console.log('LAYOUT PASS',file,width+'×'+height)
  }
  async function screenshot(file) {
    const shot=await cdp.call('Page.captureScreenshot',{format:'png',fromSurface:true,captureBeyondViewport:false})
    writeFileSync(join(artifacts,file+'.png'),Buffer.from(shot.data,'base64'))
  }
  for(const [width,height] of [[768,1024],[834,1112],[1024,768],[1180,820],[1280,800],[1920,1080],[2560,1440]]){
    await open('index.html',width,height)
    const geometry=await evaluate('(()=>{const a=document.querySelector(".quiet-copy").getBoundingClientRect(),b=document.querySelector(".proof-art").getBoundingClientRect(),p=document.querySelector(".quiet-example .panel").getBoundingClientRect();return {copyBottom:a.bottom,artTop:b.top,artLeft:b.left,artRight:b.right,panelWidth:p.width,viewport:document.documentElement.clientWidth}})()')
    assert.ok(geometry.artTop>=geometry.copyBottom-1, 'Proof illustration overlaps text at '+width)
    assert.ok(geometry.artLeft>=0&&geometry.artRight<=geometry.viewport+1,'Proof illustration clipped at '+width)
    assert.ok(geometry.panelWidth<=geometry.viewport,'Proof example exceeds viewport at '+width)
    await pause(2300);await screenshot('home-width-'+width)
  }
  for(const width of [768,834,1024,1280,1920]){
    for(const page of ['language.html','library.html','analysis.html','verification.html','mcp.html'])await open(page,width,900)
  }
  await open('index.html',1440,1000)
  await pause(2800)
  await screenshot('home-desktop')
  assert.equal(await evaluate('document.querySelectorAll("details.quiet-disclosure[open]").length'),0)
  await evaluate('document.querySelector(".quiet-actions a").click()')
  await until(async()=>await evaluate('document.querySelector("#start").open'),'direct quick-start disclosure')
  await evaluate('document.querySelector("#start").open=false;history.replaceState(null,"",location.pathname)')
  assert.equal(await evaluate('document.querySelectorAll(".quiet-disclosure[open]").length'),0,'Homepage disclosures should be closed by default')
  await evaluate('document.querySelector("[data-replay-art]").click()')
  assert.equal(await evaluate('document.querySelector("[data-proof-art]").classList.contains("is-playing")'),true)
  await evaluate('document.querySelector("#theories summary").click()')
  assert.equal(await evaluate('document.querySelector("#theories").open'),true)
  await evaluate('document.querySelector("[data-choice-key=aca]").click()')
  assert.equal(await evaluate('!document.querySelector("[data-choice-panel=aca]").hidden && document.querySelector("[data-choice-panel=pa]").hidden'),true)
  await evaluate('document.querySelector("[data-choice-key=aca]").dispatchEvent(new KeyboardEvent("keydown",{key:"ArrowLeft",bubbles:true}))')
  assert.equal(await evaluate('!document.querySelector("[data-choice-panel=pa]").hidden'),true)
  await evaluate('document.querySelector("#certificate summary").click()')
  assert.equal(await evaluate('document.querySelector("#certificate").open'),true)
  await evaluate('document.querySelector("[data-choice-key=replay]").click()')
  assert.equal(await evaluate('!document.querySelector("[data-choice-panel=replay]").hidden'),true)
  await evaluate('document.querySelector("#certificate").scrollIntoView({block:"start",behavior:"instant"})')
  await screenshot('certificate-desktop')
  await evaluate('document.querySelector("#repair [data-tab]:nth-child(3)").click()')
  assert.match(await evaluate('document.querySelector("#repair pre:not([hidden])").textContent'),/congrS/)
  await evaluate('document.querySelector("#repair .copy").click()')
  await pause(150)
  assert.match(await evaluate('document.querySelector("#repair .copy span").textContent'),/Copied|Selected/)
  await evaluate('document.querySelector("[data-theme-toggle]").click()')
  assert.equal(await evaluate('document.documentElement.dataset.theme'),'light')
  await open('library.html',1440,1000)
  assert.equal(await evaluate('document.documentElement.dataset.theme'),'light')
  await evaluate('document.querySelector("[data-theme-toggle]").click()')
  await evaluate('document.querySelector("#filter").value="add_comm";document.querySelector("#filter").dispatchEvent(new Event("input"))')
  assert.equal(await evaluate('document.querySelector("#lemma-add_comm").hidden'),false)
  assert.match(await evaluate('document.querySelector("#hits").textContent'),/^[1-9]\d* \/ 112$/)
  await evaluate('document.querySelector("#lemma-add_comm summary").click()')
  assert.equal(await evaluate('document.querySelector("#lemma-add_comm").open'),true)
  await evaluate('document.querySelector("#catalog").scrollIntoView({block:"start",behavior:"instant"})')
  await screenshot('library-desktop')
  await evaluate('document.querySelector("#filter").value="peanis-nonsense-unmatched";document.querySelector("#filter").dispatchEvent(new Event("input"))')
  assert.equal(await evaluate('document.querySelector("#empty").hidden'),false)
  await evaluate('location.hash="#lemma-add_comm"')
  await pause(200)
  assert.equal(await evaluate('document.querySelector("#filter").value'),'')
  await open('language.html',1440,1000)
  await evaluate('document.querySelector("#filter").value="induct";document.querySelector("#filter").dispatchEvent(new Event("input"))')
  assert.match(await evaluate('document.querySelector("#hits").textContent'),/^[1-9]/)
  await open('analysis.html',1440,1000)
  await evaluate('document.querySelector("#precision").value="3";document.querySelector("#precision").dispatchEvent(new Event("input"));document.querySelector("#terms").value="0";document.querySelector("#terms").dispatchEvent(new Event("input"))')
  assert.equal(await evaluate('document.querySelector("#cutoff-code").hidden'),true)
  await evaluate('document.querySelector("#set-cutoff").click()')
  assert.equal(await evaluate('document.querySelector("#terms").value'),'28')
  assert.equal(await evaluate('JSON.parse(document.querySelector("#cutoff-code pre").textContent)[0]'),'pa')
  await evaluate('document.querySelector(".experiment").scrollIntoView({block:"start",behavior:"instant"})')
  await screenshot('analysis-desktop')
  await open('verification.html#hol4',1440,1000)
  assert.equal(await evaluate('!!document.querySelector("#hol4") && !!document.querySelector("#stock-path")'),true)
  await screenshot('verification-desktop')
  await open('mcp.html',1440,1000)
  for(const file of ['index.html','language.html','library.html','analysis.html','verification.html','mcp.html']){
    await open(file,390,844,true)
    if(file==='index.html'){await pause(2300);await screenshot('home-mobile')}
    if(file==='library.html'){await evaluate('document.querySelector("#catalog").scrollIntoView({block:"start",behavior:"instant"})');await screenshot('library-mobile')}
    if(file==='analysis.html'){await evaluate('document.querySelector(".experiment").scrollIntoView({block:"start",behavior:"instant"})');await screenshot('analysis-mobile')}
  }
  await open('index.html',320,740,true)
  await screenshot('home-small-mobile')
  assert.deepEqual(errors,[],'Browser JavaScript exceptions')
  console.log('INTERACTION PASS: PA/ACA0 selector, keyboard stages, proof tabs/copy, persistent light mode, library filter/deep-link, syntax search, cutoff, verification links, six mobile layouts.')
  console.log('Screenshots:',artifacts)
}finally{
  if(cdp)cdp.close()
  if(browserCDP){try{await Promise.race([browserCDP.call('Browser.close'),pause(1500)])}catch{};browserCDP.close()}
  if(child.exitCode===null)child.kill()
  server.close()
}
