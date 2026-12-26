/* Offline documentation interactions. None accepts or verifies a proof. */
const themeButton = document.querySelector('[data-theme-toggle]')
function setTheme(theme, persist = false) {
  const light = theme === 'light'
  document.documentElement.dataset.theme = light ? 'light' : 'dark'
  document.querySelector('meta[name=theme-color]')?.setAttribute('content', light ? '#f8f7f3' : '#111211')
  if (themeButton) {
    themeButton.querySelector('span').textContent = light ? 'Dark' : 'Light'
    themeButton.setAttribute('aria-label', light ? 'Switch to dark theme' : 'Switch to light theme')
    themeButton.title = light ? 'Switch to dark theme' : 'Switch to light theme'
  }
  if (persist) {
    try { localStorage.setItem('peanis-theme', light ? 'light' : 'dark') } catch {}
  }
}
let storedTheme
try { storedTheme = localStorage.getItem('peanis-theme') } catch {}
setTheme(storedTheme === 'dark' ? 'dark' : 'light')
themeButton?.addEventListener('click', () => {
  setTheme(document.documentElement.dataset.theme === 'light' ? 'dark' : 'light', true)
})

function keyboardSwitch(buttons, activate) {
  buttons.forEach((button, index) => button.addEventListener('keydown', event => {
    let next
    if (event.key === 'ArrowRight' || event.key === 'ArrowDown') next = (index+1)%buttons.length
    if (event.key === 'ArrowLeft' || event.key === 'ArrowUp') next = (index+buttons.length-1)%buttons.length
    if (event.key === 'Home') next = 0
    if (event.key === 'End') next = buttons.length-1
    if (next === undefined) return
    event.preventDefault()
    buttons[next].focus()
    activate(next)
  }))
}

document.querySelectorAll('.panel').forEach((panel, paneIndex) => {
  const buttons = [...panel.querySelectorAll('[data-tab]')]
  const blocks = [...panel.querySelectorAll('pre')]
  const copy = panel.querySelector('.copy')
  const label = copy?.querySelector('span')
  let reset
  const activate = index => {
    buttons.forEach((b,i) => {
      b.setAttribute('aria-pressed', i === index)
      b.classList.toggle('active', i === index)
    })
    blocks.forEach((block,i) => { block.hidden = i !== index })
    if (label) label.textContent = 'Copy'
  }
  buttons.forEach((button,index) => {
    if (blocks[index]) {
      blocks[index].id ||= 'code-pane-'+paneIndex+'-'+index
      button.setAttribute('aria-controls', blocks[index].id)
    }
    button.addEventListener('click', () => activate(index))
  })
  if (buttons.length > 1) keyboardSwitch(buttons, activate)
  copy?.addEventListener('click', async () => {
    const block = blocks.find(b => !b.hidden)
    if (!block || !label) return
    const content = block.cloneNode(true)
    content.querySelectorAll('span').forEach(el => el.remove())
    try {
      await navigator.clipboard.writeText(content.textContent)
      label.textContent = 'Copied'
    } catch {
      const range = document.createRange()
      range.selectNodeContents(block)
      window.getSelection().removeAllRanges()
      window.getSelection().addRange(range)
      label.textContent = 'Selected'
    }
    clearTimeout(reset)
    reset = setTimeout(() => { label.textContent = 'Copy' }, 1700)
  })
})

document.querySelectorAll('[data-choice]').forEach(group => {
  const buttons = [...group.querySelectorAll('[data-choice-key]')]
  const panels = [...group.querySelectorAll('[data-choice-panel]')]
  const activate = index => {
    const key = buttons[index].dataset.choiceKey
    buttons.forEach(b => b.setAttribute('aria-pressed', b.dataset.choiceKey === key))
    panels.forEach(p => { p.hidden = p.dataset.choicePanel !== key })
  }
  buttons.forEach((button,index) => {
    const key = button.dataset.choiceKey
    const panel = panels.find(p => p.dataset.choicePanel === key)
    if (panel) {
      panel.id ||= 'choice-'+group.dataset.choice+'-'+key
      button.setAttribute('aria-controls', panel.id)
    }
    button.addEventListener('click', () => activate(index))
  })
  if (buttons.length > 1) keyboardSwitch(buttons, activate)
})

const search = document.querySelector('#filter')
const anchors = [...document.querySelectorAll('.side a')]
function highlight() {
  const limit = (document.querySelector('header')?.getBoundingClientRect().bottom ?? 0) + 42
  const current = anchors.filter(a => {
    if (a.hidden) return false
    const section = document.getElementById(a.hash.slice(1))
    return section && !section.hidden && section.getBoundingClientRect().top < limit
  }).pop()
  anchors.forEach(a => {
    a.classList.toggle('current',a === current)
    if (a === current) a.setAttribute('aria-current','location')
    else a.removeAttribute('aria-current')
  })
}
if (search) {
  const type = search.dataset.find
  const rows = [...document.querySelectorAll(type === 'lemma' ? '.lemma' : '.'+type+' tbody tr')]
  const groups = [...document.querySelectorAll(type === 'lemma' ? 'section:has(.lemma)' : '.syntax-block')]
  // Search the visible catalog fields, not the large embedded proof JSON.
  const text = rows.map(row => {
    if (type !== 'lemma') return row.textContent.toLowerCase()
    return [...row.querySelectorAll('summary, .formula, .deps')].map(part => part.textContent).join(' ').toLowerCase()
  })
  function update() {
    const words = search.value.toLowerCase().trim().split(/\s+/)
    let hits = 0
    rows.forEach((row,i) => {
      row.hidden = !words.every(q => text[i].includes(q))
      if (!row.hidden) hits++
    })
    groups.forEach(group => {
      const n = group.querySelectorAll(type === 'lemma' ? '.lemma:not([hidden])' : 'tbody tr:not([hidden])').length
      group.hidden = n === 0
      if (type === 'lemma') {
        const count = group.querySelector('.count')
        if (count) count.textContent = n
        const anchor = anchors.find(a => a.hash === '#'+group.id)
        if (anchor) anchor.hidden = group.hidden
      }
    })
    document.querySelector('#empty').hidden = hits !== 0
    document.querySelector('#hits').textContent = hits+' / '+rows.length
    highlight()
  }
  search.addEventListener('input',update)
  update()
}
function reveal() {
  const target = document.getElementById(location.hash.slice(1))
  if (!target) return
  if (search && target.closest('[hidden]')) {
    search.value = ''
    search.dispatchEvent(new Event('input'))
  }
  if (target.matches('details')) {
    target.open = true
    target.scrollIntoView({block:'start'})
  }
}
reveal()
addEventListener('hashchange',reveal)
if (anchors.length) {
  highlight()
  addEventListener('scroll',highlight,{passive:true})
  addEventListener('resize',highlight,{passive:true})
}

/* A gentle, replayable illustration; no proof or checker state is simulated. */
const proofArt=document.querySelector('[data-proof-art]');
if(proofArt){
  const play=()=>{
    proofArt.classList.remove('is-playing');
    void proofArt.offsetWidth;
    proofArt.classList.add('is-playing');
  };
  if(!matchMedia('(prefers-reduced-motion: reduce)').matches) requestAnimationFrame(play);
  proofArt.querySelector('[data-replay-art]')?.addEventListener('click',play);
}
function openQuietDisclosure(){
  if(!location.hash)return;
  try{
    const target=document.getElementById(decodeURIComponent(location.hash.slice(1)));
    if(target?.matches('details.quiet-disclosure'))target.open=true;
    else if(target?.closest('details.quiet-disclosure'))target.closest('details.quiet-disclosure').open=true;
  }catch{}
}
addEventListener('hashchange',openQuietDisclosure);
openQuietDisclosure();
