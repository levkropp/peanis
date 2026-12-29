import PeanisBridge.FixedAxiomTrace

namespace PeanisBridge.FixedEqualityData
set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
def eq_refl_form : Peanis.Form := (.allN (.eq (.var 0) (.var 0)))
def eq_refl_proof : Peanis.Proof := (.genN (.law (.refl (.var 0))))
theorem eq_refl_accepted : Peanis.accept .pa eq_refl_form eq_refl_proof = true := by decide +kernel

def eq_symm_form : Peanis.Form := (.allN (.allN (.imp (.imp (.imp (.eq (.var 1) (.var 0)) .bot) .bot) (.eq (.var 0) (.var 1)))))
def eq_symm_proof : Peanis.Proof := (.genN (.genN (.intro (.subst (.eq (.var 0) (.var 2)) (.var 1) (.var 0) (.dne .hyp) (.law (.refl (.var 1)))))))
theorem eq_symm_accepted : Peanis.accept .pa eq_symm_form eq_symm_proof = true := by decide +kernel

def eq_trans_form : Peanis.Form := (.allN (.allN (.allN (.imp (.imp (.imp (.eq (.var 2) (.var 1)) .bot) .bot) (.imp (.imp (.imp (.eq (.var 1) (.var 0)) .bot) .bot) (.eq (.var 2) (.var 0)))))))
def eq_trans_proof : Peanis.Proof := (.genN (.genN (.genN (.intro (.intro (.subst (.eq (.var 3) (.var 0)) (.var 1) (.var 0) (.dne .hyp) (.dne .hyp)))))))
theorem eq_trans_accepted : Peanis.accept .pa eq_trans_form eq_trans_proof = true := by decide +kernel

def eq_func_zero_form : Peanis.Form := (.imp (.imp .bot .bot) (.eq .zero .zero))
def eq_func_zero_proof : Peanis.Proof := (.intro (.law (.refl .zero)))
theorem eq_func_zero_accepted : Peanis.accept .pa eq_func_zero_form eq_func_zero_proof = true := by decide +kernel

def eq_func_one_form : Peanis.Form := (.imp (.imp .bot .bot) (.eq (.succ .zero) (.succ .zero)))
def eq_func_one_proof : Peanis.Proof := (.intro (.law (.refl (.succ .zero))))
theorem eq_func_one_accepted : Peanis.accept .pa eq_func_one_form eq_func_one_proof = true := by decide +kernel

def eq_func_add_form : Peanis.Form := (.allN (.allN (.allN (.allN (.imp (.imp (.imp (.imp (.imp (.eq (.var 0) (.var 2)) .bot) .bot) (.imp (.imp (.imp (.eq (.var 1) (.var 3)) .bot) .bot) .bot)) .bot) (.eq (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))))))))
def eq_func_add_proof : Peanis.Proof := (.genN (.genN (.genN (.genN (.intro (.app (.imp (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .bot) (.intro (.app (.eq (.var 0) (.var 2)) (.intro (.app (.eq (.var 1) (.var 3)) (.intro (.subst (.eq (.add (.var 0) (.var 2)) (.add (.var 3) (.var 4))) (.var 2) (.var 0) (.subst (.eq (.var 0) (.var 1)) (.var 0) (.var 2) .hyp (.law (.refl (.var 0)))) (.subst (.eq (.add (.var 3) (.var 0)) (.add (.var 3) (.var 4))) (.var 3) (.var 1) (.subst (.eq (.var 0) (.var 2)) (.var 1) (.var 3) .hyp (.law (.refl (.var 1)))) (.law (.refl (.add (.var 2) (.var 3))))))) (.dne (.intro (.app (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .hyp (.intro (.intro (.app (.eq (.var 1) (.var 3)) .hyp .hyp)))))))) (.dne (.intro (.app (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .hyp (.intro (.intro (.app (.eq (.var 0) (.var 2)) .hyp .hyp)))))))) (.intro (.app (.imp (.imp (.imp (.eq (.var 0) (.var 2)) .bot) .bot) (.imp (.imp (.imp (.eq (.var 1) (.var 3)) .bot) .bot) .bot)) .hyp (.intro (.intro (.app (.eq (.var 1) (.var 3)) (.app (.eq (.var 0) (.var 2)) .hyp (.dne .hyp)) (.dne .hyp))))))))))))
theorem eq_func_add_accepted : Peanis.accept .pa eq_func_add_form eq_func_add_proof = true := by decide +kernel

def eq_func_mul_form : Peanis.Form := (.allN (.allN (.allN (.allN (.imp (.imp (.imp (.imp (.imp (.eq (.var 0) (.var 2)) .bot) .bot) (.imp (.imp (.imp (.eq (.var 1) (.var 3)) .bot) .bot) .bot)) .bot) (.eq (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))))))
def eq_func_mul_proof : Peanis.Proof := (.genN (.genN (.genN (.genN (.intro (.app (.imp (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .bot) (.intro (.app (.eq (.var 0) (.var 2)) (.intro (.app (.eq (.var 1) (.var 3)) (.intro (.subst (.eq (.mul (.var 0) (.var 2)) (.mul (.var 3) (.var 4))) (.var 2) (.var 0) (.subst (.eq (.var 0) (.var 1)) (.var 0) (.var 2) .hyp (.law (.refl (.var 0)))) (.subst (.eq (.mul (.var 3) (.var 0)) (.mul (.var 3) (.var 4))) (.var 3) (.var 1) (.subst (.eq (.var 0) (.var 2)) (.var 1) (.var 3) .hyp (.law (.refl (.var 1)))) (.law (.refl (.mul (.var 2) (.var 3))))))) (.dne (.intro (.app (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .hyp (.intro (.intro (.app (.eq (.var 1) (.var 3)) .hyp .hyp)))))))) (.dne (.intro (.app (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .hyp (.intro (.intro (.app (.eq (.var 0) (.var 2)) .hyp .hyp)))))))) (.intro (.app (.imp (.imp (.imp (.eq (.var 0) (.var 2)) .bot) .bot) (.imp (.imp (.imp (.eq (.var 1) (.var 3)) .bot) .bot) .bot)) .hyp (.intro (.intro (.app (.eq (.var 1) (.var 3)) (.app (.eq (.var 0) (.var 2)) .hyp (.dne .hyp)) (.dne .hyp))))))))))))
theorem eq_func_mul_accepted : Peanis.accept .pa eq_func_mul_form eq_func_mul_proof = true := by decide +kernel

def eq_rel_eq_form : Peanis.Form := (.allN (.allN (.allN (.allN (.imp (.imp (.imp (.imp (.imp (.eq (.var 0) (.var 2)) .bot) .bot) (.imp (.imp (.imp (.eq (.var 1) (.var 3)) .bot) .bot) .bot)) .bot) (.imp (.imp (.imp (.eq (.var 0) (.var 1)) .bot) .bot) (.eq (.var 2) (.var 3))))))))
def eq_rel_eq_proof : Peanis.Proof := (.genN (.genN (.genN (.genN (.intro (.app (.imp (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .bot) (.intro (.app (.eq (.var 0) (.var 2)) (.intro (.app (.eq (.var 1) (.var 3)) (.intro (.intro (.subst (.eq (.var 0) (.var 4)) (.var 0) (.var 2) (.subst (.eq (.var 0) (.var 3)) (.var 2) (.var 0) (.subst (.eq (.var 0) (.var 1)) (.var 0) (.var 2) .hyp (.law (.refl (.var 0)))) (.law (.refl (.var 2)))) (.subst (.eq (.var 1) (.var 0)) (.var 1) (.var 3) (.subst (.eq (.var 0) (.var 4)) (.var 3) (.var 1) (.subst (.eq (.var 0) (.var 2)) (.var 1) (.var 3) .hyp (.law (.refl (.var 1)))) (.law (.refl (.var 3)))) (.dne .hyp))))) (.dne (.intro (.app (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .hyp (.intro (.intro (.app (.eq (.var 1) (.var 3)) .hyp .hyp)))))))) (.dne (.intro (.app (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .hyp (.intro (.intro (.app (.eq (.var 0) (.var 2)) .hyp .hyp)))))))) (.intro (.app (.imp (.imp (.imp (.eq (.var 0) (.var 2)) .bot) .bot) (.imp (.imp (.imp (.eq (.var 1) (.var 3)) .bot) .bot) .bot)) .hyp (.intro (.intro (.app (.eq (.var 1) (.var 3)) (.app (.eq (.var 0) (.var 2)) .hyp (.dne .hyp)) (.dne .hyp))))))))))))
theorem eq_rel_eq_accepted : Peanis.accept .pa eq_rel_eq_form eq_rel_eq_proof = true := by decide +kernel

def eq_rel_lt_form : Peanis.Form := (.allN (.allN (.allN (.allN (.imp (.imp (.imp (.imp (.imp (.eq (.var 0) (.var 2)) .bot) .bot) (.imp (.imp (.imp (.eq (.var 1) (.var 3)) .bot) .bot) .bot)) .bot) (.imp (.imp (.imp (.imp (.allN (.imp (.eq (.add (.succ (.var 1)) (.var 0)) (.var 2)) .bot)) .bot) .bot) .bot) (.imp (.allN (.imp (.eq (.add (.succ (.var 3)) (.var 0)) (.var 4)) .bot)) .bot)))))))
def eq_rel_lt_proof : Peanis.Proof := (.genN (.genN (.genN (.genN (.intro (.app (.imp (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .bot) (.intro (.app (.eq (.var 0) (.var 2)) (.intro (.app (.eq (.var 1) (.var 3)) (.intro (.intro (.subst (.imp (.allN (.imp (.eq (.add (.succ (.var 1)) (.var 0)) (.var 5)) .bot)) .bot) (.var 0) (.var 2) (.subst (.eq (.var 0) (.var 3)) (.var 2) (.var 0) (.subst (.eq (.var 0) (.var 1)) (.var 0) (.var 2) .hyp (.law (.refl (.var 0)))) (.law (.refl (.var 2)))) (.subst (.imp (.allN (.imp (.eq (.add (.succ (.var 2)) (.var 0)) (.var 1)) .bot)) .bot) (.var 1) (.var 3) (.subst (.eq (.var 0) (.var 4)) (.var 3) (.var 1) (.subst (.eq (.var 0) (.var 2)) (.var 1) (.var 3) .hyp (.law (.refl (.var 1)))) (.law (.refl (.var 3)))) (.dne .hyp))))) (.dne (.intro (.app (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .hyp (.intro (.intro (.app (.eq (.var 1) (.var 3)) .hyp .hyp)))))))) (.dne (.intro (.app (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) .bot)) .hyp (.intro (.intro (.app (.eq (.var 0) (.var 2)) .hyp .hyp)))))))) (.intro (.app (.imp (.imp (.imp (.eq (.var 0) (.var 2)) .bot) .bot) (.imp (.imp (.imp (.eq (.var 1) (.var 3)) .bot) .bot) .bot)) .hyp (.intro (.intro (.app (.eq (.var 1) (.var 3)) (.app (.eq (.var 0) (.var 2)) .hyp (.dne .hyp)) (.dne .hyp))))))))))))
theorem eq_rel_lt_accepted : Peanis.accept .pa eq_rel_lt_form eq_rel_lt_proof = true := by decide +kernel

end PeanisBridge.FixedEqualityData
