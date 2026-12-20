// This constructs a Peanis request. Checking it remains the job of the kernel.
function cutoffRequest(k,n) {
  if (!Number.isInteger(k) || !Number.isInteger(n) ||
      k < 0 || k > 23 || n < 0 || n > 175) throw new RangeError('Outside the chart')
  const gap = n - 7*(k+1)
  if (gap < 0) return null
  const x = [2,1,1,3,1]
  const c = ['*',['+',['+',2,1],['+',1,3]],['s',k]]
  const j = gap === 0 ? c : ['+',c,gap]
  return ['pa',['cnear',x,['cscale',x,j,j],1,k],
    ['mp',['le',c,j],['use','complex_series_limit',...x,k,j],
      gap === 0 ? ['use','le_refl',c] : ['use','le_add_right',c,gap]]]
}

if (typeof document !== 'undefined') {
  const el = id => document.getElementById(id)
  const k = el('precision'), n = el('terms')
  const x = i=>50+(i/175)*550
  const y = d=>21+Math.log2(d)*23
  const attr = (id,attrs)=>Object.entries(attrs).forEach(([p,v])=>el(id).setAttribute(p,v))
  attr('tail-path',{d:Array.from({length:176},(_,i)=>`${i?'L':'M'}${x(i)} ${y(i+1)}`).join(' ')})
  function render() {
    const p = Number(k.value), m = Number(n.value), cut = 7*(p+1)
    const q = cutoffRequest(p,m)
    el('precision-value').value = p
    el('terms-value').value = m
    el('target-value').textContent = p === 0 ? '1' : '1/'+(p+1)
    el('error-value').textContent = m === 0 ? '1' : '1/'+(m+1)
    el('cutoff-value').textContent = cut
    el('set-cutoff').disabled = cut === m
    attr('threshold',{y1:y(p+1),y2:y(p+1)})
    attr('guide',{x1:x(cut),x2:x(cut)})
    attr('cutoff-area',{x:x(cut),width:x(175)-x(cut)})
    attr('tail-dot',{cx:x(m),cy:y(m+1)})
    el('cutoff-state').textContent = q
      ? 'The index meets the hypothesis. Copy this request and replay it in Peanis.'
      : 'The index is below the sufficient cutoff. This lemma gives no certificate here.'
    el('cutoff-code').hidden = !q
    el('cutoff-code').querySelector('pre').textContent = q ? JSON.stringify(q) : ''
  }
  k.addEventListener('input',render)
  n.addEventListener('input',render)
  el('set-cutoff').addEventListener('click',()=>{
    n.value = 7*(Number(k.value)+1)
    render()
  })
  render()
}
