Theory peanisApplicationEquiv
Ancestors
  peanisTextIOAST peanisSharedRules
Libs
  preamble

(* The translator certificates already checked the actual CakeML closure.
   Rewrite the function in those theorem conclusions using the proved
   generated-shared-rule equality (not by assuming it as an axiom). *)
val check_thm =
  REWRITE_RULE [GSYM peanisSharedRulesTheory.shared_check_fn_exact]
    peanisTextCoreTheory.check_certificate;
val accept_thm =
  REWRITE_RULE [GSYM peanisSharedRulesTheory.shared_accept_fn_exact]
    peanisTextCoreTheory.accept_certificate;
val _ =
  if can (find_term (fn t=>same_const t ``shared_check``)) (concl check_thm) andalso
     can (find_term (fn t=>same_const t ``shared_accept``)) (concl accept_thm)
  then () else raise Fail "shared function missing from actual translator theorem";
val _ = save_thm ("shared_check_certificate",check_thm);
val _ = save_thm ("shared_accept_certificate",accept_thm);
