open HolKernel Parse bossLib boolLib;

val _ = new_theory "p4_cake_validation";

open p4_cake_exec_semTheory;

(* TODO: Move this entire file to cake_exec_sem theory? *)

(* TODO: This is a variant of arch_multi_exec_total_cake that can give NONE as a result - try to merge with other definition *)
Definition arch_multi_exec_cake_def:
 (arch_multi_exec_cake actx ((aenv, g_scope_list, arch_frame_list, status):'a astate_cake) 0 =
  SOME (aenv, g_scope_list, arch_frame_list, status))
  /\
 (arch_multi_exec_cake actx (aenv, g_scope_list, arch_frame_list, status) (SUC fuel) =
  case arch_exec_cake actx (aenv, g_scope_list, arch_frame_list, status) of
  | SOME (aenv', g_scope_list', arch_frame_list', status') =>
   arch_multi_exec_cake actx (aenv', g_scope_list', arch_frame_list', status') fuel
  | NONE => NONE)
End

Theorem arch_multi_exec_cake_add:
!actx aenv g_scope_list arch_frame_list status m n.
arch_multi_exec_cake actx (aenv, g_scope_list, arch_frame_list, status) (m+n) =
 case arch_multi_exec_cake actx (aenv, g_scope_list, arch_frame_list, status) n of
 | SOME (aenv', g_scope_list', arch_frame_list', status') =>
  arch_multi_exec_cake actx (aenv', g_scope_list', arch_frame_list', status') m
 | NONE => NONE
Proof
Induct_on `n` >- (
 fs [arch_multi_exec_cake_def]
) >>
rpt strip_tac >>
fs [arch_multi_exec_cake_def, arithmeticTheory.ADD_CLAUSES] >>
Cases_on `arch_exec_cake actx (aenv,g_scope_list,arch_frame_list,status)` >> (
 fs []
) >>
PairCases_on `x` >>
fs []
QED

Theorem arch_multi_exec_cake_comp_n_tl:
!n m actx assl astate astate' astate''.
arch_multi_exec_cake actx astate n =
  SOME astate' ==>
arch_multi_exec_cake actx astate' m =
  SOME astate'' ==>
arch_multi_exec_cake actx astate (n+m) =
  SOME astate''
Proof
rpt strip_tac >>
gs[] >>
PairCases_on ‘astate’ >>
PairCases_on ‘astate'’ >>
PairCases_on ‘astate''’ >>
fs [arch_multi_exec_cake_add]
QED


val _ = export_theory ();
