Theory p4_symb_exec
Ancestors
  p4 p4_core list sorting symb_exec p4_v1model p4_bigstep p4_ebpf[qualified] p4_vss[qualified]
Libs
  wordsLib[qualified]
(* wordsLib is loaded for its side effect of adding the word simpsets to srw_ss *)

(* TODO: Hack, sort out *)

(* For the oracle index sanity lemmas of the architectures *)

(* TODO: Split into file used by symbolic execution and file used by contract derivation *)

Definition packet_has_port_def:
 packet_has_port (((i, in_out_list, in_out_list', scope), g_scope_list, arch_frame_list, status):'a astate) port_ok =
  case in_out_list' of
    [] => F
  | [(data, port)] => port = port_ok
  | _ => F
End

(* TODO: Just preliminary. Find out why packet is not found in output packet queue *)
(*
Definition get_packet'_def:
 get_packet' ((i, io_list, io_list', ((counter, ext_obj_map, v_map, ctrl):v1model_ascope)), g_scope_list, arch_frame_list, status) =
  case ALOOKUP ext_obj_map 0 of
  | SOME (INL (core_v_ext_packet bit_list)) => SOME bit_list
  | _ => NONE
End
*)

Definition get_packet_def:
 get_packet ((i, io_list, io_list', ((counter, ext_obj_map, v_map, ctrl, oracle_index):v1model_ascope)), g_scope_list, arch_frame_list, status) =
  case io_list' of
  | [(packet, port)] => SOME packet
  | _ => NONE
End

Definition packet_dropped_def:
 packet_dropped ((i, io_list, io_list', ((counter, ext_obj_map, v_map, ctrl, oracle_index):v1model_ascope)), g_scope_list, arch_frame_list, status) =
  case io_list' of
  | [] =>
   (case ALOOKUP v_map "standard_metadata" of
    | SOME (v_struct struct) =>
     (case ALOOKUP struct "egress_spec" of
      | SOME (v_bit (port_bl, n)) =>
       let port_out = v2n port_bl in
        if port_out = 511
        then T
        else F
      | _ => F)
    | _ => F)
  | _ => F
End

(* Note this can be simplified, since HOL4 functions are deterministic *)
Definition p4_contract_def:
 p4_contract P ctx s Q =
  (P ==> ?n. arch_multi_exec ctx s n <> NONE /\ !s'. arch_multi_exec ctx s n = SOME s' ==> Q s')
End

(* TODO: This can be written using FOLDL *)
Definition p4_contract_list_def:
 (p4_contract_list P [] ctx s Q = T) /\
 (p4_contract_list P (h::[]) ctx s Q = p4_contract (P /\ h) ctx s Q) /\
 (p4_contract_list P (h::t) ctx s Q = (p4_contract (P /\ h) ctx s Q /\ p4_contract_list P t ctx s Q))
End

Theorem p4_contract_list_REWR:
 !R P P_list P_list' ctx s Q b.
 ((p4_contract_list R P_list ctx s Q /\ p4_contract (R /\ P) ctx s Q) <=>
   p4_contract_list R (P_list++[P]) ctx s Q)
 /\
 ((p4_contract (R /\ P) ctx s Q /\ b) <=> (p4_contract_list R [P] ctx s Q /\ b))
Proof
fs[p4_contract_list_def] >>
Induct_on ‘P_list’ >> (
 fs[p4_contract_list_def]
) >>
Cases_on ‘P_list’ >> (
 fs[p4_contract_list_def] >>
 metis_tac[]
)
QED

Theorem p4_contract_list_trivial_REWR:
 !R P ctx s Q.
 p4_contract (R /\ P) ctx s Q <=>
   p4_contract_list R [P] ctx s Q
Proof
fs[p4_contract_list_def]
QED

(* Sometimes the conjunction has been flipped. Then this is useful.
 * (CONJ_COMM is looping and so a hassle to use in proof procedures, among other reasons) *)
Theorem p4_contract_list_GSYM_REWR:
 !R P P_list ctx s Q b.
 ((p4_contract_list R P_list ctx s Q /\ (p4_contract (P /\ R) ctx s Q)) <=> (p4_contract_list R (P_list++[P]) ctx s Q)) /\
 ((p4_contract (P /\ R) ctx s Q /\ b) <=> (p4_contract_list R [P] ctx s Q /\ b))
Proof
fs[p4_contract_list_def] >>
Induct_on ‘P_list’ >> (
 fs[p4_contract_list_def, CONJ_COMM]
) >>
Cases_on ‘P_list’ >> (
 fs[p4_contract_list_def, CONJ_COMM] >>
 metis_tac[]
)
QED

Theorem p4_contract_list_REWR2:
 !R P_list P_list' ctx s Q.
 ((p4_contract_list R P_list ctx s Q /\ p4_contract_list R P_list' ctx s Q) <=> (p4_contract_list R (P_list++P_list') ctx s Q))
Proof
fs[p4_contract_list_def] >>
Induct_on ‘P_list’ >> (
 gs[p4_contract_list_def]
) >>
Cases_on ‘P_list’ >> (
 gs[p4_contract_list_def]
) >- (
 Cases_on ‘P_list'’ >> (
  gs[p4_contract_list_def]
 )
) >>
rpt strip_tac >>
eq_tac >> (
 rpt strip_tac >>
 res_tac >>
 gs[p4_contract_list_def]
)
QED

Theorem p4_contract_imp_REWR:
 !P ctx s Q.
 ((p4_contract P ctx s Q) <=> (p4_contract (T /\ P) ctx s Q))
Proof
fs[p4_contract_def]
QED

Theorem p4_symb_exec_to_contract:
!P ctx s n s' Q.
(P ==> arch_multi_exec ctx s n = SOME s' /\ Q s') ==>
p4_contract P ctx s Q
Proof
fs[p4_contract_def] >>
rpt strip_tac >>
qexists_tac ‘n’ >>
rpt strip_tac >> (
 fs[]
)
QED

(* For branching and unification *)

Theorem p4_symb_exec_unify:
!P1 P2 ctx s Q.
p4_contract (P1 /\ P2) ctx s Q ==>
p4_contract (~P1 /\ P2) ctx s Q ==>
p4_contract P2 ctx s Q
Proof
fs[p4_contract_def] >>
metis_tac []
QED

(* Note that the point with this theorem is to avoid
 * brute-force rewriting or reasoning using disj_thm
 * when obtaining the conclusion *)
(*
Theorem p4_symb_exec_unify_n_gen:
!P_list R ctx s Q.
disj_list P_list ==>
p4_contract_list R P_list ctx s Q ==>
p4_contract R ctx s Q
Proof
Induct_on ‘P_list’ >> (
 fs [disj_list_def, p4_contract_list_def, p4_contract_def]
) >>
rpt strip_tac >> (
 Cases_on ‘P_list’ >> (
  fs [disj_list_def, p4_contract_list_def, p4_contract_def]
 )
)
QED
*)
Theorem p4_symb_exec_unify_n_gen:
!P_list R ctx s Q.
symb_branch_cases R P_list ==>
p4_contract_list R P_list ctx s Q ==>
p4_contract R ctx s Q
Proof
Induct_on ‘P_list’ >> (
 fs [symb_branch_cases_def, disj_list_def, p4_contract_list_def, p4_contract_def]
) >>
rpt strip_tac >> (
 Cases_on ‘P_list’ >> (
  fs [symb_branch_cases_def, disj_list_def, p4_contract_list_def, p4_contract_def] >>
  metis_tac[]
 )
)
QED

Theorem p4_contract_pre_str:
!P P' ctx s Q.
(P' ==> P) ==>
(p4_contract P ctx s Q ==>
p4_contract P' ctx s Q)
Proof
fs[p4_contract_def]
QED

Definition p4_contract'_def:
 p4_contract' P ctx Q <=>
  !s.
   P s ==>
   ?n. arch_multi_exec ctx s n <> NONE /\
       !s'. arch_multi_exec ctx s n = SOME s' ==> Q s'
End

(* Sanity check on the above formulation *)
Theorem p4_contract'_alt_shape:
!P ctx Q.
p4_contract' P ctx Q <=>
(!s.
 P s ==>
 ?n s'. arch_multi_exec ctx s n = SOME s' /\ Q s')
Proof
gs[p4_contract'_def] >>
rpt strip_tac >>
eq_tac >> (
 rpt strip_tac >>
 res_tac >>
 qexists_tac ‘n’ >>
 Cases_on ‘arch_multi_exec ctx s n’ >> (
  gs[]
 )
)
QED

(* The bit-string comparisons as word comparisons, so that the symbolic
 * branch decision (blastLib) can relate them to path conditions on words *)
(* The lengths of the results of bit-string operations, so that well-formedness
 * of e.g. register contents can be shown without evaluating symbolic arithmetic *)
Theorem LENGTH_bitv_ops:
 (!v. LENGTH (bitv_1comp v) = LENGTH v) /\
 (!v. LENGTH (bitv_2comp v) = LENGTH v) /\
 (!a b l. LENGTH (bitv_mul a b l) = l) /\
 (!a b l. LENGTH (bitv_div a b l) = l) /\
 (!a b l. LENGTH (bitv_mod a b l) = l) /\
 (!a b l. LENGTH (bitv_add a b l) = l) /\
 (!a b l. LENGTH (bitv_sub a b l) = l) /\
 (!a b l. LENGTH (bitv_saturate_add a b l) = l) /\
 (!a b l. LENGTH (bitv_saturate_sub a b l) = l) /\
 (!a b l. LENGTH (bitv_lsl_bv a b l) = l) /\
 (!a b l. LENGTH (bitv_lsr_bv a b l) = LENGTH a)
Proof
 rw[bitv_1comp_def, bitv_2comp_def, bitv_mul_def, bitv_div_def, bitv_mod_def,
    bitv_add_def, bitv_sub_def, bitv_saturate_add_def, bitv_saturate_sub_def,
    bitv_lsl_bv_def, bitv_lsr_bv_def, bitstringTheory.length_fixwidth, LENGTH_TAKE_EQ]
QED

Theorem bitv_lo_word:
 !a b. LENGTH a = dimindex(:'a) /\ LENGTH b = dimindex(:'a) ==>
  (bitv_lo a b <=> ((v2w a):'a word) <+ v2w b)
Proof
rpt strip_tac >>
`v2n a < 2 ** dimindex(:'a) /\ v2n b < 2 ** dimindex(:'a)` by metis_tac[bitstringTheory.v2n_lt] >>
simp[bitv_lo_def, wordsTheory.WORD_LO, bitstringTheory.w2n_v2w, bitTheory.MOD_2EXP_def]
QED

Theorem bitv_ls_word:
 !a b. LENGTH a = dimindex(:'a) /\ LENGTH b = dimindex(:'a) ==>
  (bitv_ls a b <=> ((v2w a):'a word) <=+ v2w b)
Proof
rpt strip_tac >>
`v2n a < 2 ** dimindex(:'a) /\ v2n b < 2 ** dimindex(:'a)` by metis_tac[bitstringTheory.v2n_lt] >>
simp[bitv_ls_def, wordsTheory.WORD_LS, bitstringTheory.w2n_v2w, bitTheory.MOD_2EXP_def]
QED

Theorem bitv_hi_word:
 !a b. LENGTH a = dimindex(:'a) /\ LENGTH b = dimindex(:'a) ==>
  (bitv_hi a b <=> ((v2w a):'a word) >+ v2w b)
Proof
rpt strip_tac >>
`v2n a < 2 ** dimindex(:'a) /\ v2n b < 2 ** dimindex(:'a)` by metis_tac[bitstringTheory.v2n_lt] >>
simp[bitv_hi_def, wordsTheory.WORD_HI, bitstringTheory.w2n_v2w, bitTheory.MOD_2EXP_def]
QED

Theorem bitv_hs_word:
 !a b. LENGTH a = dimindex(:'a) /\ LENGTH b = dimindex(:'a) ==>
  (bitv_hs a b <=> ((v2w a):'a word) >=+ v2w b)
Proof
rpt strip_tac >>
`v2n a < 2 ** dimindex(:'a) /\ v2n b < 2 ** dimindex(:'a)` by metis_tac[bitstringTheory.v2n_lt] >>
simp[bitv_hs_def, wordsTheory.WORD_HS, bitstringTheory.w2n_v2w, bitTheory.MOD_2EXP_def]
QED

Theorem bit_eq_thm:
 !x y. bit_eq (x, y) <=> (x <=> y)
Proof
Cases >> Cases >> simp[bit_eq_def]
QED

(* All input has been processed *)
Definition p4_finished_def:
 p4_finished (((i, in_out_list, in_out_list', ascope), g_scope_list, arch_frame_list, status):'a astate) <=>
  (i = 0 /\ in_out_list = [])
End

(* From every state satisfying P, a state satisfying both E and Q is reached *)
Definition p4_contract_at_def:
 p4_contract_at P ctx E Q <=>
  !s.
   P s ==>
   ?n s'. arch_multi_exec ctx s n = SOME s' /\ E s' /\ Q s'
End

Theorem p4_contract_at_contract':
!P ctx E Q.
p4_contract_at P ctx E Q <=> p4_contract' P ctx (\s. E s /\ Q s)
Proof
simp[p4_contract_at_def, p4_contract'_alt_shape]
QED

(* Marks the hypotheses that assume statements add when the executor checks assertions *)
Definition p4_assumption_def:
 p4_assumption (b:bool) = b
End

Theorem p4_contract_at_assume:
!H P ctx E Q.
(H ==> p4_contract_at P ctx E Q) ==> p4_contract_at (\s. P s /\ H) ctx E Q
Proof
rw[p4_contract_at_def]
QED

Theorem p4_contract'_contract_at:
!P ctx Q.
p4_contract' P ctx Q <=> p4_contract_at P ctx (\s. T) Q
Proof
simp[p4_contract_at_def, p4_contract'_alt_shape]
QED

Theorem arch_multi_exec_stuck:
!actx s n.
arch_exec actx s = NONE ==>
arch_multi_exec actx s (SUC n) = NONE
Proof
rpt strip_tac >>
PairCases_on ‘s’ >>
gs[p4_exec_semTheory.arch_multi_exec_def]
QED

Theorem arch_multi_exec_stuck_add:
!actx s n k s1 s2.
arch_multi_exec actx s n = SOME s1 ==>
arch_exec actx s1 = NONE ==>
arch_multi_exec actx s (n + k) = SOME s2 ==>
s2 = s1
Proof
rpt strip_tac >>
PairCases_on ‘s’ >>
PairCases_on ‘s1’ >>
qpat_x_assum ‘arch_multi_exec _ _ (n + k) = _’ mp_tac >>
ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >>
asm_simp_tac std_ss [p4_exec_semTheory.arch_multi_exec_add] >>
Cases_on ‘k’ >- (
 simp[p4_exec_semTheory.arch_multi_exec_def]
) >>
simp[arch_multi_exec_stuck]
QED

Theorem arch_multi_exec_stuck_unique:
!actx s n m s1 s2.
arch_multi_exec actx s n = SOME s1 ==>
arch_exec actx s1 = NONE ==>
arch_multi_exec actx s m = SOME s2 ==>
arch_exec actx s2 = NONE ==>
s1 = s2
Proof
rpt strip_tac >>
Cases_on ‘n <= m’ >- (
 gs[arithmeticTheory.LESS_EQ_EXISTS] >>
 imp_res_tac arch_multi_exec_stuck_add >>
 gs[]
) >>
gs[arithmeticTheory.NOT_LESS_EQUAL] >>
imp_res_tac arithmeticTheory.LESS_IMP_LESS_OR_EQ >>
gs[arithmeticTheory.LESS_EQ_EXISTS] >>
imp_res_tac arch_multi_exec_stuck_add >>
gs[]
QED

(* If execution stops at the end point, Q holds at every end point reached *)
Theorem p4_contract_at_final:
!P ctx E Q.
(!s. E s ==> arch_exec ctx s = NONE) ==>
(p4_contract_at P ctx E Q <=>
 !s.
  P s ==>
  (?n s'. arch_multi_exec ctx s n = SOME s' /\ E s') /\
  (!n s'. arch_multi_exec ctx s n = SOME s' /\ E s' ==> Q s'))
Proof
rw[p4_contract_at_def] >>
eq_tac >- (
 rpt strip_tac >>
 res_tac >- (
  qexistsl_tac [‘n’, ‘s'’] >>
  simp[]
 ) >>
 qspecl_then [‘ctx’, ‘s’, ‘n’, ‘n'’, ‘s'’, ‘s''’] mp_tac arch_multi_exec_stuck_unique >>
 gs[]
) >>
rpt strip_tac >>
res_tac >>
qexistsl_tac [‘n’, ‘s'’] >>
simp[]
QED

Theorem p4_finished_arch_exec:
!ab_list pblock_map ffblock_map input_f output_f copyin_pbl copyout_pbl apply_table_f ext_map func_map get_oracle_index set_oracle_index random_oracle s.
EL 0 ab_list = arch_block_inp ==>
(!ascope. input_f ([], ascope) = NONE) ==>
p4_finished s ==>
arch_exec ((ab_list, pblock_map, ffblock_map, input_f, output_f, copyin_pbl, copyout_pbl, apply_table_f, ext_map, func_map, get_oracle_index, set_oracle_index, random_oracle):'a actx) s = NONE
Proof
rpt strip_tac >>
PairCases_on ‘s’ >>
gs[p4_finished_def] >>
Cases_on ‘s5’ >> (
 Cases_on ‘s6’ >> (
  gs[p4_exec_semTheory.arch_exec_def, oEL_THM] >>
  Cases_on ‘ab_list’ >> gs[]
 )
)
QED

(* Old definition, using action list stored in tbl_map:
Definition ctrl_is_well_formed_def:
 ctrl_is_well_formed (ftymap, blftymap) (pblock_map:pblock_map, apply_table_f:'a apply_table_f) (ascope:'a) =
  !block_name pbl_type x_d_list b_func_map decl_list pars_map tbl_map.
   ALOOKUP pblock_map block_name = SOME (pbl_type, x_d_list, b_func_map, decl_list, pars_map, tbl_map) ==>
    !tbl mk_l actions default_f default_f_args.
     ALOOKUP tbl_map tbl = SOME (mk_l, actions, (default_f, default_f_args)) ==>
      !e_l. ?f f_args.
      apply_table_f (tbl, e_l, mk_l, actions, (default_f, default_f_args), ascope) = SOME (f, f_args) /\
       MEM f actions /\
       (EL 0 f_args = (e_v (v_bool T))) /\
       (f = default_f ==> ?b. EL 1 f_args = (e_v (v_bool b))) /\
       (f <> default_f ==> EL 1 f_args = (e_v (v_bool T))) /\
       ((?ftys ret_ty local_ftymap. ALOOKUP blftymap block_name = SOME local_ftymap /\
        ALOOKUP local_ftymap (funn_name f) = SOME (ftys, ret_ty:tau) /\
        v_to_tau_list (DROP 2 f_args) = SOME (ftys)) \/
       (ALOOKUP blftymap block_name = NONE \/
        (?local_ftymap.
         ALOOKUP blftymap block_name = SOME local_ftymap /\
         ALOOKUP local_ftymap (funn_name f) = NONE) /\
        (?ftys ret_ty. ALOOKUP ftymap (funn_name f) = SOME (ftys, ret_ty:tau) /\
         v_to_tau_list (DROP 2 f_args) = SOME (ftys))))
End
*)

Definition v1model_tbl_entry_is_well_formed_def:
 v1model_tbl_entry_is_well_formed (ftymap, blftymap) block_name actions (f, f_args) <=>
  MEM f actions /\
  (* The action was called by a table, and the table was hit *)
  oEL 0 f_args = SOME (e_v (v_bool T)) /\
  oEL 1 f_args = SOME (e_v (v_bool T)) /\
  (* The other arguments have the types of the action in the block-local or global ftymap *)
  ((?ftys ret_ty local_ftymap.
    ALOOKUP blftymap block_name = SOME local_ftymap /\
    ALOOKUP local_ftymap (funn_name f) = SOME (ftys, ret_ty:tau) /\
    v_to_tau_list (DROP 2 f_args) = SOME ftys) \/
   ((ALOOKUP blftymap block_name = NONE \/
     ?local_ftymap.
      ALOOKUP blftymap block_name = SOME local_ftymap /\
      ALOOKUP local_ftymap (funn_name f) = NONE) /\
    ?ftys ret_ty.
     ALOOKUP ftymap (funn_name f) = SOME (ftys, ret_ty:tau) /\
     v_to_tau_list (DROP 2 f_args) = SOME ftys))
End

(* Every entry of table tbl_name calls one of the table's actions with well-typed arguments *)
Definition v1model_tbl_is_well_formed_def:
 v1model_tbl_is_well_formed (ftymap, blftymap, pblock_action_names_map) (pblock_map:pblock_map) (tbl_name, tbl_entries:((s list # num), string # e_list) alist) =
  !block_name pbl_type x_d_list b_func_map decl_list pars_map tbl_map action_names_map mk_l default_action actions.
   ALOOKUP pblock_map block_name = SOME (pbl_type, x_d_list, b_func_map, decl_list, pars_map, tbl_map) ==>
   ALOOKUP pblock_action_names_map block_name = SOME action_names_map ==>
   ALOOKUP tbl_map tbl_name = SOME (mk_l, default_action) ==>
   ALOOKUP action_names_map tbl_name = SOME actions ==>
   EVERY (v1model_tbl_entry_is_well_formed (ftymap, blftymap) block_name actions) (MAP SND tbl_entries)
End

Theorem v1model_tbl_is_well_formed_NIL:
!ty_ctx pblock_map tbl_name.
v1model_tbl_is_well_formed ty_ctx pblock_map (tbl_name, [])
Proof
rpt strip_tac >>
PairCases_on ‘ty_ctx’ >>
simp[v1model_tbl_is_well_formed_def]
QED

Theorem FOLDL_MATCH_MEM:
!tbl e_l r.
MEM (FST (FOLDL_MATCH e_l r tbl)) (FST r::MAP SND tbl)
Proof
Induct >- (
 simp[FOLDL_MATCH_def]
) >>
rpt strip_tac >>
PairCases_on ‘h’ >>
Cases_on ‘r’ >>
simp[FOLDL_MATCH_def] >>
Cases_on ‘r'’ >> (
 rw[] >>
 qmatch_goalsub_abbrev_tac ‘FOLDL_MATCH e_l r' tbl’ >>
 first_x_assum (qspecl_then [‘e_l’, ‘r'’] mp_tac) >>
 rw[Abbr ‘r'’] >>
 simp[]
)
QED

Theorem FOLDL_MATCH_alt_MEM:
!tbl e_l r acc.
MEM (FST (FOLDL_MATCH_alt e_l r acc tbl)) (FST r::MAP SND tbl)
Proof
Induct >- (
 simp[FOLDL_MATCH_alt_def]
) >>
rpt strip_tac >>
PairCases_on ‘h’ >>
Cases_on ‘r’ >>
simp[FOLDL_MATCH_alt_def] >>
Cases_on ‘r'’ >> (
 rw[] >>
 qmatch_goalsub_abbrev_tac ‘FOLDL_MATCH_alt e_l r' acc' tbl’ >>
 first_x_assum (qspecl_then [‘e_l’, ‘r'’, ‘acc'’] mp_tac) >>
 rw[Abbr ‘r'’] >>
 simp[]
)
QED

(* A table lookup returns the default action or an entry's well-formed action *)
Theorem v1model_tbl_is_well_formed_FOLDL_MATCH:
!ftymap blftymap pblock_action_names_map pblock_map tbl_name tbl_entries block_name pbl_type x_d_list b_func_map decl_list pars_map tbl_map action_names_map mk_l default_action actions e_l.
v1model_tbl_is_well_formed (ftymap, blftymap, pblock_action_names_map) pblock_map (tbl_name, tbl_entries) ==>
ALOOKUP pblock_map block_name = SOME (pbl_type, x_d_list, b_func_map, decl_list, pars_map, tbl_map) ==>
ALOOKUP pblock_action_names_map block_name = SOME action_names_map ==>
ALOOKUP tbl_map tbl_name = SOME (mk_l, default_action) ==>
ALOOKUP action_names_map tbl_name = SOME actions ==>
(FST (FOLDL_MATCH e_l (default_action, NONE) tbl_entries) = default_action \/
 ?f f_args.
  FST (FOLDL_MATCH e_l (default_action, NONE) tbl_entries) = (f, f_args) /\
  v1model_tbl_entry_is_well_formed (ftymap, blftymap) block_name actions (f, f_args))
Proof
rpt strip_tac >>
gs[v1model_tbl_is_well_formed_def] >>
first_x_assum drule_all >>
strip_tac >>
qspecl_then [‘tbl_entries’, ‘e_l’, ‘(default_action, NONE)’] strip_assume_tac FOLDL_MATCH_MEM >>
gs[] >>
disj2_tac >>
gs[listTheory.EVERY_MEM] >>
res_tac >>
Cases_on ‘FST (FOLDL_MATCH e_l (default_action,NONE) tbl_entries)’ >>
gs[]
QED

Theorem v1model_tbl_is_well_formed_FOLDL_MATCH_alt:
!ftymap blftymap pblock_action_names_map pblock_map tbl_name tbl_entries block_name pbl_type x_d_list b_func_map decl_list pars_map tbl_map action_names_map mk_l default_action actions e_l acc.
v1model_tbl_is_well_formed (ftymap, blftymap, pblock_action_names_map) pblock_map (tbl_name, tbl_entries) ==>
ALOOKUP pblock_map block_name = SOME (pbl_type, x_d_list, b_func_map, decl_list, pars_map, tbl_map) ==>
ALOOKUP pblock_action_names_map block_name = SOME action_names_map ==>
ALOOKUP tbl_map tbl_name = SOME (mk_l, default_action) ==>
ALOOKUP action_names_map tbl_name = SOME actions ==>
(FST (FOLDL_MATCH_alt e_l (default_action, NONE) acc tbl_entries) = default_action \/
 ?f f_args.
  FST (FOLDL_MATCH_alt e_l (default_action, NONE) acc tbl_entries) = (f, f_args) /\
  v1model_tbl_entry_is_well_formed (ftymap, blftymap) block_name actions (f, f_args))
Proof
rpt strip_tac >>
gs[v1model_tbl_is_well_formed_def] >>
first_x_assum drule_all >>
strip_tac >>
qspecl_then [‘tbl_entries’, ‘e_l’, ‘(default_action, NONE)’, ‘acc’] strip_assume_tac FOLDL_MATCH_alt_MEM >>
gs[] >>
disj2_tac >>
gs[listTheory.EVERY_MEM] >>
res_tac >>
Cases_on ‘FST (FOLDL_MATCH_alt e_l (default_action,NONE) acc tbl_entries)’ >>
gs[]
QED

(* The checksum of v1model_update_checksum is 16 bits for data of whole 16-bit words *)
Theorem v2w16s'''_SOME:
!bl. LENGTH bl MOD 16 = 0 ==> ?l. v2w16s''' bl = SOME l /\ EVERY (\x. LENGTH x = 16) l
Proof
completeInduct_on ‘LENGTH bl’ >>
rpt strip_tac >>
gvs[] >>
Cases_on ‘bl’ >- simp[v2w16s'''_def] >>
‘16 <= SUC (LENGTH t)’ by (
 CCONTR_TAC >>
 gs[arithmeticTheory.NOT_LESS_EQUAL, arithmeticTheory.LESS_MOD]
) >>
ONCE_REWRITE_TAC[v2w16s'''_def] >>
simp[p4_coreTheory.oTAKE_DROP_THM] >>
first_x_assum (qspec_then ‘LENGTH (DROP 15 t)’ mp_tac) >>
impl_tac >- simp[] >>
disch_then (qspec_then ‘DROP 15 t’ mp_tac) >>
impl_tac >- simp[] >>
impl_tac >- (
 ‘LENGTH (DROP 15 t) = SUC (LENGTH t) - 16’ by simp[] >>
 pop_assum SUBST1_TAC >>
 qspecl_then [‘SUC (LENGTH t)’, ‘16’] mp_tac arithmeticTheory.SUB_MOD >>
 impl_tac >- simp[] >>
 disch_then SUBST1_TAC >>
 gs[]
) >>
strip_tac >>
simp[]
QED

Theorem compute_checksum16_inner_LENGTH:
!l. LENGTH (compute_checksum16_inner l) = 16
Proof
Cases >>
simp[compute_checksum16_inner_def, add_ones_complement'_def, add_with_carry'_def, bitstringTheory.length_fixwidth] >>
rw[bitstringTheory.length_fixwidth]
QED

Theorem all_lists_length_16_EVERY:
!l. all_lists_length_16 l <=> EVERY (\x. LENGTH x = 16) l
Proof
Induct >> rw[all_lists_length_16_def]
QED

Theorem v1model_update_checksum_inner_SOME:
!bl. LENGTH bl MOD 16 = 0 ==> ?r. LENGTH r = 16 /\ v1model_update_checksum_inner bl = SOME (v_bit (r, 16))
Proof
rpt strip_tac >>
drule v2w16s'''_SOME >>
strip_tac >>
simp[v1model_update_checksum_inner_def, compute_checksum16_def, all_lists_length_16_EVERY, compute_checksum16_inner_LENGTH]
QED

Definition wellformed_register_array_def:
(wellformed_register_array width [] = T) /\
(wellformed_register_array width ((bl:bool list,n)::t) =
 if n = width /\ LENGTH bl = width
 then wellformed_register_array width t
 else F)
End
        
Theorem wellformed_register_array_EVERY:
!width array.
wellformed_register_array width array <=>
EVERY (\(bl,n). LENGTH bl = width /\ n = width) array
Proof
Induct_on ‘array’ >> (
 gs[wellformed_register_array_def]
) >>
rpt strip_tac >>
Cases_on ‘h’ >>
gs[wellformed_register_array_def] >>
metis_tac[]
QED

Theorem wellformed_register_array_oEL:
!width array.
wellformed_register_array width array ==>
!i bl n. oEL i array = SOME (bl, n) ==> LENGTH bl = width /\ n = width
Proof
rpt gen_tac >>
rpt disch_tac >>
rpt gen_tac >>
rpt disch_tac >>
gs[wellformed_register_array_EVERY] >>
subgoal ‘i < LENGTH array’ >- (
 fs[listTheory.oEL_EQ_EL]
) >>
gs[listTheory.EVERY_EL] >>
res_tac >>
fs[listTheory.oEL_EQ_EL] >>
qpat_x_assum ‘(bl,n) = EL i array’ (fn thm => fs [GSYM thm])
QED

Theorem LENGTH_get_oracle_calls:
!n i f. LENGTH (get_oracle_calls n i f) = n
Proof
Induct >>
rw[get_oracle_calls_def]
QED

Theorem wellformed_register_array_get_oracle_calls_array:
!size w i r. wellformed_register_array w (get_oracle_calls_array w i r size)
Proof
Induct >>
rw[get_oracle_calls_array_def, wellformed_register_array_def, LENGTH_get_oracle_calls]
QED

Theorem wellformed_register_array_construct_inner:
!size w i r. wellformed_register_array w (v1model_register_construct_inner size w i r)
Proof
rw[v1model_register_construct_inner_def, wellformed_register_array_get_oracle_calls_array]
QED

Theorem wellformed_register_array_write_inner:
!w bl n idx arr.
wellformed_register_array w arr /\ n = w /\ LENGTH bl = w ==>
wellformed_register_array w (v1model_register_write_inner (bl, n) idx arr)
Proof
rw[wellformed_register_array_EVERY, v1model_register_write_inner_def, EVERY_EL, EL_LUPDATE] >>
rw[]
QED

Theorem wellformed_register_array_LUPDATE:
!w bl n i arr.
wellformed_register_array w arr /\ n = w /\ LENGTH bl = w ==>
wellformed_register_array w (LUPDATE (bl, n) i arr)
Proof
rw[wellformed_register_array_EVERY, EVERY_EL, EL_LUPDATE] >>
rw[]
QED

Definition wellformed_varbit_def:
 wellformed_varbit (w:num) ((bl:bool list), (n:num)) <=> (LENGTH bl = n /\ n <= w)
End

(* With a symbolic oracle index i, declarations and copy-in compare i with i + n *)
Theorem num_eq_add_numeral_F:
!m n. (m = m + NUMERAL (BIT1 n) <=> F) /\ (m = m + NUMERAL (BIT2 n) <=> F)
Proof
REWRITE_TAC [arithmeticTheory.NUMERAL_DEF, arithmeticTheory.BIT1, arithmeticTheory.BIT2] >>
decide_tac
QED

Theorem v1model_random_inner_LENGTH:
!lo hi w i f. LENGTH lo = w ==> LENGTH (v1model_random_inner lo hi w i f) = w
Proof
rw[v1model_random_inner_def, LENGTH_get_oracle_calls]
QED

Theorem v1model_random_inner_range:
!lo hi w i f.
v2n lo <= v2n hi ==>
v2n lo <= v2n (v1model_random_inner lo hi w i f) /\ v2n (v1model_random_inner lo hi w i f) <= v2n hi
Proof
rpt gen_tac >>
strip_tac >>
simp[v1model_random_inner_def] >>
rw[] >>
qspec_then `get_oracle_calls w i f` assume_tac bitstringTheory.v2n_lt >>
fs[LENGTH_get_oracle_calls]
QED

Definition insert_all_def:
 (insert_all x [] = [[x]]) /\
 (insert_all x (h::t) = (x::h::t)::MAP (CONS h) (insert_all x t))
End

(* All permutations of a list, repeated ones included when the list has duplicates *)
Definition all_perms_def:
 (all_perms [] = [[]]) /\
 (all_perms (h::t) = FLAT (MAP (insert_all h) (all_perms t)))
End

(* Ports of the output packets, in output order *)
Definition output_ports_def:
 output_ports (((i, in_out_list, in_out_list', scope), g_scope_list, arch_frame_list, status):'a astate) =
  MAP SND in_out_list'
End

(* The multicast copy ordering of the V1Model traffic manager only permutes the copies *)
Definition v1model_wf_ordering_def[nocompute]:
 v1model_wf_ordering (f:num -> (num # num) list -> (num # num) list) <=> !i l. PERM (f i l) l
End

Theorem PERM_remove_first[local]:
!x l. MEM x l ==> PERM l (x::remove_first x l)
Proof
Induct_on ‘l’ >> (
 rw[remove_first_def]
) >>
irule PERM_TRANS >>
qexists_tac ‘h::x::remove_first x l’ >>
simp[PERM_SWAP_AT_FRONT]
QED

Theorem is_perm_PERM:
!l1 l2. is_perm l1 l2 <=> PERM l1 l2
Proof
Induct_on ‘l1’ >- (
 simp[is_perm_def, PERM_NIL]
) >>
rw[is_perm_def] >>
eq_tac >- (
 rpt strip_tac >>
 irule PERM_TRANS >>
 qexists_tac ‘h::remove_first h l2’ >>
 simp[Once PERM_SYM, PERM_remove_first]
) >>
strip_tac >>
subgoal ‘MEM h l2’ >- (
 drule_then (qspec_then ‘h’ mp_tac) PERM_MEM_EQ >>
 simp[]
) >>
simp[] >>
irule (iffLR PERM_CONS_IFF) >>
qexists_tac ‘h’ >>
irule PERM_TRANS >>
qexists_tac ‘l2’ >>
simp[PERM_remove_first]
QED

Theorem MEM_insert_all[local]:
!m n x. MEM (m ++ x::n) (insert_all x (m ++ n))
Proof
Induct_on ‘m’ >- (
 Cases_on ‘n’ >> (
  simp[insert_all_def]
 )
) >>
rpt strip_tac >>
rewrite_tac [listTheory.APPEND, insert_all_def, listTheory.MEM] >>
disj2_tac >>
irule listTheory.MEM_MAP_f >>
first_x_assum irule
QED

Theorem PERM_MEM_all_perms:
!l1 l2. PERM l1 l2 ==> MEM l1 (all_perms l2)
Proof
Induct_on ‘l2’ >- (
 simp[all_perms_def, PERM_NIL]
) >>
rpt strip_tac >>
drule_then assume_tac (iffLR PERM_SYM) >>
drule_then strip_assume_tac (iffLR PERM_CONS_EQ_APPEND) >>
rewrite_tac [all_perms_def, listTheory.MEM_FLAT, listTheory.MEM_MAP] >>
qexists_tac ‘insert_all h (M ++ N)’ >>
conj_tac >- (
 qexists_tac ‘M ++ N’ >>
 simp[] >>
 first_x_assum irule >>
 simp[Once PERM_SYM]
) >>
qpat_x_assum ‘l1 = _’ (fn thm => rewrite_tac [thm, MEM_insert_all])
QED

Theorem v1model_wf_ordering_all_perms:
!f i l. v1model_wf_ordering f ==> MEM (f i l) (all_perms l)
Proof
rw[v1model_wf_ordering_def] >>
irule PERM_MEM_all_perms >>
simp[]
QED

(*
Theorem wellformed_register_array_replicate_arb:
!m n.
wellformed_register_array n (replicate_arb m n)
Proof
gs[wellformed_register_array_EVERY, replicate_arb_def]
QED
*)

(*
(* Use this to easily identify abbreviations: a tuple is used
 * to easily identifies which abbreviations are currently in play *)
Definition symb_exec_abbrevs_def:
 (symb_exec_abbrevs stmt_stack_tl_abbrev_opt frame_stack_tl_abbrev_opt ascope_abbrev_opt =
  EVERY (\abbrev_opt. case abbrev_opt of NONE => T | SOME abbrev => abbrev) [stmt_stack_tl_abbrev_opt; frame_stack_tl_abbrev_opt; ascope_abbrev_opt]
 )
End
*)
(*
Definition symb_exec_abbrevs_def:
 (symb_exec_abbrevs [] = T) /\
 (symb_exec_abbrevs (h::t) = 
  (h /\ symb_exec_abbrevs t))
End

Theorem symb_exec_abbrevs_intro:
!A B C.
A /\ B /\ C <=>
symb_exec_abbrevs (SOME A) (SOME B) (SOME C)
Proof
gs[symb_exec_abbrevs_def]
QED

Theorem symb_exec_abbrevs_intro:
!A B C.
 (A /\ B /\ C) <=> symb_exec_abbrevs [A; B; C]
Proof
gs[symb_exec_abbrevs_def]
QED
*)

Definition symb_exec_abbrevs_def:
 (symb_exec_abbrevs P = P:bool)
End

Definition stmt_stack_abbrev_def:
 (stmt_stack_abbrev P = P:bool)
End

Definition frame_stack_abbrev_def:
 (frame_stack_abbrev P = P:bool)
End

Definition ascope_abbrev_def:
 (ascope_abbrev P = P:bool)
End

Definition p4_block_next_def:
 (p4_block_next (((i, in_out_list, in_out_list', ascope), [g_scope],
                  arch_frame_list_empty, status_running):'a astate) i' =
  if i = i'
  then T
  else F) /\
 (p4_block_next _ _ = F)
End

(* TODO: The below not usable in practice due to quantifiers...
Theorem p4_contract'_seq:
!P Q R ctx.
p4_contract' P ctx Q ==>
p4_contract' Q ctx R ==>
p4_contract' P ctx R
Proof
gs[p4_contract'_alt_shape] >>
rpt strip_tac >>
res_tac >>
res_tac >>
qexistsl_tac [‘n + n'’, ‘s''’] >>
gs[] >>
irule arch_multi_exec_comp_n_tl_alt >>
metis_tac[]
QED

Theorem p4_contract'_pre_str:
!P P' Q ctx.
(!s. P' s ==> P s) ==>
p4_contract' P ctx Q ==>
p4_contract' P' ctx Q
Proof
gs[p4_contract'_alt_shape] >>
rpt strip_tac >>
res_tac
QED
*)

(*
(* TODO: Does this already exist elsewhere? As an SML function? *)
Definition get_pblock_def:
get_pblock ab_list block_index pblock_map =
case EL (block_index + 1) ab_list of
   | (arch_block_pbl x el) =>
    (case ALOOKUP pblock_map x of
     | SOME (pbl_type, x_d_list, b_func_map, decl_list, pars_map, tbl_map) => SOME b_func_map
     | _ => NONE)
   | _ => NONE
End
*)

(* Looks up an L-value in the architectural value map *)
Definition p4_v1model_lookup_avar_def:
p4_v1model_lookup_avar varn (((i, in_out_list, in_out_list', (counter, ext_obj_map, v_map, ctrl)), g_scope_list, arch_frame_list, status):v1model_ascope astate) =
 lookup_lval [v_map_to_scope v_map] varn
End

Definition p4_v1model_lookup_avar_validity_def:
p4_v1model_lookup_avar_validity varn (((i, in_out_list, in_out_list', (counter, ext_obj_map, v_map, ctrl)), g_scope_list, arch_frame_list, status):v1model_ascope astate) =
 case lookup_lval [v_map_to_scope v_map] varn of
 | SOME $ v_header validity fields => SOME validity
 | _ => NONE
End

Theorem w2v_exists:
!w. ?b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15. w2v (w:word16) = [b0; b1; b2; b3; b4; b5; b6; b7; b8; b9; b10; b11; b12; b13; b14; b15]
Proof
rpt strip_tac >>
fs[bitstringTheory.w2v_def]
QED

(****************************)
(* Symbolic packet handling *)

Definition packet_slice_def:
 packet_slice n w (p:bool list) = GENLIST (\i. EL (n + i) p) w
End

Definition packet_word_def:
 packet_word n (p:bool list) = (v2w (packet_slice n (dimindex (:'a)) p)):'a word
End

Theorem LENGTH_packet_slice:
!n w p. LENGTH (packet_slice n w p) = w
Proof
simp[packet_slice_def]
QED

Theorem EL_packet_slice:
!n w p i. i < w ==> EL i (packet_slice n w p) = EL (n + i) p
Proof
simp[packet_slice_def, listTheory.EL_GENLIST]
QED

Theorem packet_slice_TAKE_DROP:
!n w p. n + w <= LENGTH p ==> packet_slice n w p = TAKE w (DROP n p)
Proof
rpt strip_tac >>
simp[listTheory.LIST_EQ_REWRITE, LENGTH_packet_slice, listTheory.LENGTH_TAKE, EL_packet_slice, listTheory.EL_TAKE, listTheory.EL_DROP]
QED

Theorem packet_in_take_slice:
!size n p.
 n + size <= LENGTH p ==>
 packet_in_take size (DROP n p) = SOME (packet_slice n size p, DROP (n + size) p)
Proof
asm_simp_tac (srw_ss() ++ numSimps.ARITH_ss) [packet_in_take_def, packet_slice_TAKE_DROP, rich_listTheory.DROP_DROP_T]
QED

Theorem packet_in_take_too_short:
!size n p.
 n <= LENGTH p /\ LENGTH p < n + size ==>
 packet_in_take size (DROP n p) = NONE
Proof
simp[packet_in_take_def]
QED

(* The oracle index getters and setters of the architectures are sane, as required by the
 * soundness theorems of the big-step semantics used for shortcutting symbolic execution *)
Theorem v1model_oracle_index_getter_setter_sane:
oracle_index_getter_setter_sane v1model_get_oracle_index v1model_set_oracle_index
Proof
gs[oracle_index_getter_setter_sane_def] >>
rpt strip_tac >> (
 PairCases_on ‘ascope’ >>
 gvs[v1model_get_oracle_index_def, v1model_set_oracle_index_def, get_oracle_index_gen_def, set_oracle_index_gen_def]
)
QED

Theorem vss_oracle_index_getter_setter_sane:
oracle_index_getter_setter_sane vss_get_oracle_index vss_set_oracle_index
Proof
gs[oracle_index_getter_setter_sane_def] >>
rpt strip_tac >> (
 PairCases_on ‘ascope’ >>
 gvs[p4_vssTheory.vss_get_oracle_index_def, p4_vssTheory.vss_set_oracle_index_def, get_oracle_index_gen_def, set_oracle_index_gen_def]
)
QED

Theorem ebpf_oracle_index_getter_setter_sane:
oracle_index_getter_setter_sane ebpf_get_oracle_index ebpf_set_oracle_index
Proof
gs[oracle_index_getter_setter_sane_def] >>
rpt strip_tac >> (
 PairCases_on ‘ascope’ >>
 gvs[p4_ebpfTheory.ebpf_get_oracle_index_def, p4_ebpfTheory.ebpf_set_oracle_index_def, get_oracle_index_gen_def, set_oracle_index_gen_def]
)
QED
