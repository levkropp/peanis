Theory peanisEquiv
Ancestors
  peanisGeneric peanisFast peanisTarget peanisBytes peanisWire peanisPa
Libs
  bossLib BasicProvers

(* Exact decision refinement, not merely one-way soundness. *)
Theorem rows_acceptance_exact:
  !nodes ti pi.
    verify nodes ti pi <=>
      ?p d. select nodes ti pi = SOME (p,d) /\
            fscoped p 0 0 /\ first p /\ check d [] p
Proof
  rw [verify_def,accept_def,AllCaseEqs()] >>
  Cases_on `select nodes ti pi` >> fs [] >>
  PairCases_on `x` >> fs [accept_def]
QED

Theorem bytes_acceptance_exact:
  !bytes.
    verify_bytes bytes <=>
      ?nodes ti pi p d. parse_stream bytes = SOME (nodes,ti,pi) /\
        select nodes ti pi = SOME (p,d) /\
        fscoped p 0 0 /\ first p /\ check d [] p
Proof
  rw [verify_bytes_def] >>
  EVERY_CASE_TAC >> fs [rows_acceptance_exact]
QED

Theorem authorized_bytes_acceptance_exact:
  !auth expected proof.
    parse_target_stream auth = SOME expected ==>
    (verify_generic (auth ++ proof) <=>
      ?nodes ti pi d. parse_stream proof = SOME (nodes,ti,pi) /\
        select nodes ti pi = SOME (expected,d) /\
        fscoped expected 0 0 /\ first expected /\ check d [] expected)
Proof
  rw [] >> imp_res_tac verify_generic_exact >>
  simp [verify_fast_exact,verify_against_def] >>
  EVERY_CASE_TAC >> fs [accept_def] >> metis_tac []
QED
