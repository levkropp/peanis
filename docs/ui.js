document.querySelectorAll('.panel').forEach(panel => {
  const buttons = panel.querySelectorAll('[data-tab]')
  const blocks = panel.querySelectorAll('pre')
  const label = panel.querySelector('.copy span')
  buttons.forEach((button, index) => button.addEventListener('click', () => {
    buttons.forEach(b => {
      b.setAttribute('aria-pressed', b === button)
      b.classList.toggle('active', b === button)
    })
    blocks.forEach((block, i) => { block.hidden = i !== index })
    label.textContent = 'Copy'
  }))
  panel.querySelector('.copy').addEventListener('click', async () => {
    const block = panel.querySelector('pre:not([hidden])')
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
    setTimeout(() => { label.textContent = 'Copy' }, 1700)
  })
})
const search = document.querySelector('#filter')
const anchors = [...document.querySelectorAll('.side a')]
function highlight() {
  const current = anchors.filter(a => !a.hidden && document.querySelector(a.hash).getBoundingClientRect().top < 130).pop()
  anchors.forEach(a => a.classList.toggle('current', a === current))
}
if (search) {
  const type = search.dataset.find
  const rows = [...document.querySelectorAll(type === 'lemma' ? '.lemma' : '.'+type+' tbody tr')]
  const groups = [...document.querySelectorAll(type === 'lemma' ? 'section:has(.lemma)' : '.syntax-block')]
  const text = rows.map(row => row.textContent.toLowerCase())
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
        group.querySelector('.count').textContent = n
        anchors.find(a => a.hash === '#'+group.id).hidden = group.hidden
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
}
