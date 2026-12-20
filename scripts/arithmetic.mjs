// Build with "node scripts/arithmetic.mjs". The Lean checker validates each
// generated entry. This code is only a notation for writing certificate trees.
import { readFileSync, writeFileSync } from 'node:fs'
const V = i => ['v', i], S = t => ['s', t]
const [x, y, z] = [0, 1, 2].map(V)
const eq = (a, b) => ['=', a, b], add = (a, b) => ['+', a, b], mul = (a, b) => ['*', a, b]
const implies = (a, b) => ['imp', a, b]
const all = (count, p) => count ? ['all', all(count - 1, p)] : p
const gen = (count, p) => count ? ['gen', gen(count - 1, p)] : p
const ind = (base, step) => ['induct', base, step]
const use = (name, ...args) => ['use', name, ...args]
const mp = (a, f, h) => ['mp', a, f, h]
const sym = d => ['symm', d]
const via = (mid, d, ...rest) => ['trans', mid, d, rest.length === 1 ? rest[0] : via(...rest)]
const succ = d => ['congrS', d]
function lift(t) {
  if (typeof t === 'number') return t
  if (t[0] === 'v') return V(t[1] + 1)
  return [t[0], ...t.slice(1).map(lift)]
}
const right = (op, l, a, b, d) => ['congr', op(lift(l), x), a, b, d]
const left = (op, r, a, b, d) => ['congr', op(x, lift(r)), a, b, d]
const rows = []
const lemma = (name, n, p, proof) => rows.push([name, all(n, p), proof])
const add0 = a => ['add0', a], addS = (a, b) => ['addS', a, b]
const mul0 = a => ['mul0', a], mulS = (a, b) => ['mulS', a, b]
const za = a => use('zero_add', a), sa = (a, b) => use('succ_add', a, b)
const ac = (a, b) => use('add_comm', a, b)
const aa = (a, b, c) => use('add_assoc', a, b, c)
const zm = a => use('zero_mul', a), sm = (a, b) => use('succ_mul', a, b)
const mc = (a, b) => use('mul_comm', a, b)

lemma('add_zero', 1, eq(add(x, 0), x), gen(1, add0(x)))
lemma('add_succ', 2, eq(add(y, S(x)), S(add(y, x))), gen(2, addS(y, x)))
lemma('zero_add', 1, eq(add(0, x), x),
  ind(add0(0), via(S(add(0, x)), addS(0, x), succ('hyp'))))
lemma('succ_add', 2, eq(add(S(y), x), S(add(y, x))), gen(1, ind(
  via(S(x), add0(S(x)), succ(sym(add0(x)))),
  via(S(add(S(y), x)), addS(S(y), x),
    S(S(add(y, x))), succ('hyp'), succ(sym(addS(y, x)))))))
lemma('add_comm', 2, eq(add(y, x), add(x, y)), gen(1, ind(
  via(x, add0(x), sym(za(x))),
  via(S(add(y, x)), addS(y, x), S(add(x, y)), succ('hyp'), sym(sa(x, y))))))
lemma('add_assoc', 3, eq(add(add(z, y), x), add(z, add(y, x))), gen(2, ind(
  via(add(y, x), add0(add(y, x)), right(add, y, x, add(x, 0), sym(add0(x)))),
  via(S(add(add(z, y), x)), addS(add(z, y), x), S(add(z, add(y, x))), succ('hyp'),
    add(z, S(add(y, x))), sym(addS(z, add(y, x))),
    right(add, z, S(add(y, x)), add(y, S(x)), sym(addS(y, x)))))))
lemma('add_right_comm', 3, eq(add(add(z, y), x), add(add(z, x), y)), gen(3,
  via(add(z, add(y, x)), aa(z, y, x),
    add(z, add(x, y)), right(add, z, add(y, x), add(x, y), ac(y, x)),
    sym(aa(z, x, y)))))
lemma('add_left_comm', 3, eq(add(z, add(y, x)), add(y, add(z, x))), gen(3,
  via(add(add(z, y), x), sym(aa(z, y, x)),
    add(add(y, z), x), left(add, x, add(z, y), add(y, z), ac(z, y)),
    aa(y, z, x))))
lemma('add_right_cancel', 3, implies(eq(add(z, x), add(y, x)), eq(z, y)), gen(2, ind(
  ['intro', via(add(y, 0), sym(add0(y)), add(x, 0), 'hyp', add0(x))],
  ['intro', mp(eq(add(z, x), add(y, x)), 'hyp',
    mp(eq(S(add(z, x)), S(add(y, x))), ['inj', add(z, x), add(y, x)],
      via(add(z, S(x)), sym(addS(z, x)), add(y, S(x)), 'hyp', addS(y, x))))])))
lemma('add_left_cancel', 3, implies(eq(add(x, z), add(x, y)), eq(z, y)), gen(3,
  ['intro', mp(eq(add(z, x), add(y, x)), use('add_right_cancel', z, y, x),
    via(add(x, z), ac(z, x), add(x, y), 'hyp', ac(x, y)))]))

lemma('mul_zero', 1, eq(mul(x, 0), 0), gen(1, mul0(x)))
lemma('mul_succ', 2, eq(mul(y, S(x)), add(mul(y, x), y)), gen(2, mulS(y, x)))
lemma('zero_mul', 1, eq(mul(0, x), 0),
  ind(mul0(0), via(add(mul(0, x), 0), mulS(0, x), mul(0, x), add0(mul(0, x)), 'hyp')))
lemma('mul_one', 1, eq(mul(x, 1), x), gen(1,
  via(add(mul(x, 0), x), mulS(x, 0), add(0, x), left(add, x, mul(x, 0), 0, mul0(x)), za(x))))
lemma('one_mul', 1, eq(mul(1, x), x), ind(mul0(1),
  via(add(mul(1, x), 1), mulS(1, x),
    S(add(mul(1, x), 0)), addS(mul(1, x), 0),
    S(mul(1, x)), succ(add0(mul(1, x))), succ('hyp'))))
const a = mul(y, x)
lemma('succ_mul', 2, eq(mul(S(y), x), add(a, x)), gen(1, ind(
  via(0, mul0(S(x)), mul(x, 0), sym(mul0(x)), sym(add0(mul(x, 0)))),
  via(add(mul(S(y), x), S(y)), mulS(S(y), x),
    add(add(a, x), S(y)), left(add, S(y), mul(S(y), x), add(a, x), 'hyp'),
    S(add(add(a, x), y)), addS(add(a, x), y),
    S(add(add(a, y), x)), succ(use('add_right_comm', a, x, y)),
    add(add(a, y), S(x)), sym(addS(add(a, y), x)),
    left(add, S(x), add(a, y), mul(y, S(x)), sym(mulS(y, x)))))))
lemma('mul_comm', 2, eq(mul(y, x), mul(x, y)), gen(1, ind(
  via(0, mul0(x), sym(zm(x))),
  via(add(a, y), mulS(y, x), add(mul(x, y), y),
    left(add, y, a, mul(x, y), 'hyp'), sym(sm(x, y))))))
const b = mul(z, y), c = mul(z, x)
lemma('mul_add', 3, eq(mul(z, add(y, x)), add(b, c)), gen(2, ind(
  via(mul(y, x), right(mul, y, add(x, 0), x, add0(x)), add(mul(y, x), 0),
    sym(add0(mul(y, x))), right(add, mul(y, x), 0, mul(y, 0), sym(mul0(y)))),
  via(mul(z, S(add(y, x))), right(mul, z, add(y, S(x)), S(add(y, x)), addS(y, x)),
    add(mul(z, add(y, x)), z), mulS(z, add(y, x)),
    add(add(b, c), z), left(add, z, mul(z, add(y, x)), add(b, c), 'hyp'),
    add(b, add(c, z)), aa(b, c, z),
    right(add, b, add(c, z), mul(z, S(x)), sym(mulS(z, x)))))))
lemma('add_mul', 3, eq(mul(add(z, y), x), add(c, a)), gen(3,
  via(mul(x, add(z, y)), mc(add(z, y), x),
    add(mul(x, z), mul(x, y)), use('mul_add', x, z, y),
    add(c, mul(x, y)), left(add, mul(x, y), mul(x, z), c, mc(x, z)),
    right(add, c, mul(x, y), a, mc(x, y)))))
lemma('mul_assoc', 3, eq(mul(b, x), mul(z, a)), gen(2, ind(
  via(0, mul0(mul(y, x)), mul(y, 0), sym(mul0(y)),
    right(mul, y, 0, mul(x, 0), sym(mul0(x)))),
  via(add(mul(b, x), b), mulS(b, x),
    add(mul(z, a), b), left(add, b, mul(b, x), mul(z, a), 'hyp'),
    mul(z, add(a, y)), sym(use('mul_add', z, a, y)),
    right(mul, z, add(a, y), mul(y, S(x)), sym(mulS(y, x)))))))
lemma('mul_right_comm', 3, eq(mul(b, x), mul(c, y)), gen(3,
  via(mul(z, a), use('mul_assoc', z, y, x),
    mul(z, mul(x, y)), right(mul, z, a, mul(x, y), mc(y, x)),
    sym(use('mul_assoc', z, x, y)))))
lemma('divides_self', 1, ['ex', eq(mul(y, x), y)], gen(1, ['witness', 1, use('mul_one', x)]))
lemma('one_divides', 1, ['ex', eq(mul(1, x), y)], gen(1, ['witness', x, use('one_mul', x)]))
lemma('divides_zero', 1, ['ex', eq(mul(y, x), 0)], gen(1, ['witness', 0, mul0(x)]))

const output = '[\n' + rows.map(r => '  ' + JSON.stringify(r)).join(',\n') + '\n]\n'
const file = new URL('../Peanis/Arithmetic.json', import.meta.url)
if (process.argv.includes('--check')) {
  if (readFileSync(file,'utf8').replaceAll('\r\n','\n') !== output)
    throw new Error('stale Peanis/Arithmetic.json')
} else writeFileSync(file, output)
console.log('Arithmetic library with '+rows.length+' proofs.')
