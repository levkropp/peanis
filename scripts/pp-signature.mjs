// Constructor and relation signatures for the many-sorted Horn notation.
// Constructor codes are local to a sort. N is always an arithmetic index.
export const types = {
  N:'Nat', M:'Theory', T:'Term', F:'Form', L:'Law', D:'Proof', G:'List Form', S:'Action'
}
// [pattern name, ordered fields, Lean constructor when different]
export const constructors = {
  N: [['zeroN','','zero'], ['s','N','succ']],
  M: [['pa',''],['aca0','']],
  T: [['v','N','var'],['zero',''],['succ','T'],['add','TT'],['mul','TT']],
  F: [['bot',''],['eq','TT'],['mem','TN'],['imp','FF'],['allN','F'],['allS','F']],
  L: [['refl','T'],['inj','TT','injective'],['nz','T','nonzero'],['add0','T','addZero'],
    ['addS','TT','addSucc'],['mul0','T','mulZero'],['mulS','TT','mulSucc']],
  D: [['hole',''],['hyp',''],['law','L'],['intro','D'],['app','FDD'],['dne','D'],
    ['genN','D'],['genS','D'],['specN','FTD'],['specS','FND'],['subst','FTTDD'],
    ['ind','F'],['comp','F']],
  G: [['nil',''],['cons','FG']],
  S: [['upN',''],['upS',''],['atN','T'],['atS','N'],['step',''],['liftN','S'],['liftS','S']]
}
// [name, argument types, output flag, Lean interpretation]. An output is
// always the final argument. Relations without an output are propositions.
export const relations = [
  ['lt','NN',false,'x0 < x1'],
  ['scopeT','NT',false,'x1.scoped x0 = true'],
  ['scopeF','NNF',false,'x2.scoped x0 x1 = true'],
  ['arith','F',false,'x0.arith = true'],
  ['perm','MF',false,'x0.permits x1 = true'],
  ['num','SNT',true,'x2 = x0.denote.num x1'],
  ['setAt','SNN',true,'x2 = x0.denote.set x1'],
  ['subT','STT',true,'x2 = x1.sub x0.denote.num'],
  ['subF','SFF',true,'x2 = x1.sub x0.denote'],
  ['mapCtx','SGG',true,'x2 = x1.map (Form.sub x0.denote)'],
  ['member','FG',false,'x0 ∈ x1'],
  ['claim','LF',true,'x1 = x0.claim'],
  ['mkNeg','FF',true,'x1 = x0.neg'],
  ['mkConj','FFF',true,'x2 = x0.conj x1'],
  ['mkIff','FFF',true,'x2 = x0.iff x1'],
  ['mkAllImp','FFF',true,'x2 = Form.allN (.imp x0 x1)'],
  ['indAx','FF',true,'x1 = x0.inductionAx'],
  ['compAx','FF',true,'x1 = x0.comprehension'],
  ['checks','MGFD',false,'check x0 x1 x2 x3 = true'],
  ['accepts','MFD',false,'accept x0 x1 x2 = true']
]
