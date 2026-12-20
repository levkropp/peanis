import { readFileSync, writeFileSync } from 'node:fs'
import { encode, add, mul, s, le, use, mp } from './pa.mjs'
import { order } from './order.mjs'
import { estimates } from './estimates.mjs'
import { metric } from './metric.mjs'
import { series, existence, uniqueness } from './series.mjs'
import { differentiation } from './differentiation.mjs'

const rows = [...order, ...estimates, ...metric, ...series, ...differentiation]
const check = process.argv.includes('--check')
function save(path, text) {
  const file = new URL('../'+path,import.meta.url)
  if (check) {
    if (readFileSync(file,'utf8').replaceAll('\r\n','\n') !== text) throw new Error('stale '+path)
  } else writeFileSync(file,text)
}
function example(name, request) {
  save('Examples/'+name+'.json', JSON.stringify(request)+'\n')
}
save('Peanis/Analysis.json',encode(rows))
for (const name of ['rational_triangle','complex_product_enclosure',
  'complex_series_limit','complex_series_is_cauchy','complex_square_modulus']) {
  const [,goal] = rows.find(([key]) => key === name)
  example(name,['pa',goal,['use',name]])
}
example('series_existence',existence)
example('series_uniqueness',uniqueness)
const x = [2,1,1,3,1], k = 1
const cutoff = mul(add(add(2,1),add(1,3)),s(k))
example('complex_cutoff',['pa',['cnear',x,['cscale',x,cutoff,cutoff],1,k],
  mp(le(cutoff,cutoff),use('complex_series_limit',...x,k,cutoff),use('le_refl',cutoff))])
console.log((check ? 'Matched ' : 'Wrote ')+rows.length+' PA entries and eight analysis examples.')
