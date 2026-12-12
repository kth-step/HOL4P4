open HolKernel boolLib Parse bossLib;

val _ = new_theory "p4_exec_semProg";

open p4Theory p4_auxTheory p4_coreTheory p4_v1modelTheory
     p4_exec_semTheory;
open p4_exec_archTheory;

(* CakeML: *)
open preamble ml_translatorLib ml_progLib basisProgTheory;

intLib.deprecate_int();
val _ = (max_print_depth := 100);

val _ = translation_extends "basisProg";

val _ = ml_prog_update (open_module "p4_exec_semProg");

(************************)
(* Expression semantics *)

(* Variable look-up *)
val _ = translate INDEX_FIND_def;
val _ = translate find_topmost_map_def;
val _ = translate topmost_map_def;
val _ = translate lookup_map_def;
val _ = translate lookup_vexp2_def;

(* Struct/header field access *)
val _ = translate is_v_def;
val _ = translate e_exec_acc_def;

(* Unary arithmetic *)
val _ = translate bitv_1comp_def;
val _ = translate numposrepTheory.l2n_def;
val _ = translate bitstringTheory.bitify_def;
val _ = translate bitstringTheory.v2n_def;
Theorem l2n_side_thm:
!n l. l2n_side n l <=> (l <> [] ==> n <> 0)
Proof
strip_tac \\
Induct \\ (
 rpt strip_tac \\
 ONCE_REWRITE_TAC[theorem "l2n_side_def"] \\
 gs[]
) \\
Cases_on ‘l’ \\ (
 gs[]
)
QED
val _ = update_precondition l2n_side_thm;
Theorem v2n_side:
!v1. v2n_side v1
Proof
gs[definition "v2n_side_def", l2n_side_thm, bitstringTheory.bitify_def]
QED
val _ = update_precondition v2n_side;
val _ = translate bitstringTheory.zero_extend_def;
val _ = translate listTheory.DROP_def;
val _ = translate bitstringTheory.boolify_def;
val _ = translate numposrepTheory.n2l_def;
val _ = translate bitstringTheory.n2v_def;
Theorem n2l_side_thm:
!n m. n2l_side n m <=> n <> 0
Proof
strip_tac \\
completeInduct_on ‘m’ \\
rpt strip_tac \\
ONCE_REWRITE_TAC[theorem "n2l_side_def"] \\
gs[]
QED
val _ = update_precondition n2l_side_thm;
Theorem n2v_side:
!v. n2v_side v
Proof
gs[definition "n2v_side_def", n2l_side_thm]
QED
val _ = update_precondition n2v_side;
val _ = translate bitstringTheory.fixwidth_def;
val _ = translate bitv_2comp_def;
Theorem bitv_2comp_side:
!v. bitv_2comp_side v
Proof
gs[definition "bitv_2comp_side_def", arithmeticTheory.LT_IMP_LE, bitstringTheory.v2n_lt]
QED
val _ = update_precondition bitv_2comp_side;
val _ = translate bitv_unop_def;
val _ = translate unop_exec_def;
Theorem unop_exec_side:
!unop v. unop_exec_side unop v
Proof
gs[definition "unop_exec_side_def"] >>
rpt strip_tac >>
gs[definition "bitv_unop_side_def"]
QED
val _ = update_precondition unop_exec_side;
val _ = translate e_exec_unop_def;

(* Cast *)
val _ = translate bool_cast_def;
val _ = translate bitv_cast_def;
val _ = translate oHD_def;
val _ = translate to_bool_cast_exec_def;
val _ = translate cast_exec_def;
val _ = translate e_exec_cast_def;

(* Binary arithmetic *)
val _ = translate is_short_circuitable_def;
val _ = translate e_exec_short_circuit_def;

val _ = translate bitv_mul_def;
val _ = translate bitv_div_def;
val _ = translate bitv_mod_def;
val _ = translate bitv_add_def;
val _ = translate bitv_sub_def;
val _ = translate band'_def;
val _ = translate bitv_and_def;
val _ = translate bor'_def;
val _ = translate bitv_or_def;
val _ = translate bitstringTheory.bitwise_def;
val _ = translate bitstringTheory.bxor_def;
val _ = translate bitv_xor_def;
val _ = translate rich_listTheory.REPLICATE;
val _ = translate bitv_saturate_add_def;
val _ = translate bitv_saturate_sub_def;
val _ = translate bitv_lsl_bv_def;
val _ = translate TAKE_def;
val _ = translate bitv_lsr_bv_def;
val _ = translate get_bitv_binop_def;
val _ = translate bitv_binop_def;

val _ = translate bitv_bl_binop_def;
val _ = translate bitstringTheory.shiftl_def;

val _ = translate bitv_ls_def;
val _ = translate bitv_hs_def;
val _ = translate bitv_lo_def;
val _ = translate bitv_hi_def;
val _ = translate rich_listTheory.AND_EL_DEF;
val _ = translate bit_eq_def;
val _ = translate bitv_eq_def;
val _ = translate bitv_neq_def;
val _ = translate get_bitv_binpred_def;
val _ = translate bitv_binpred_def;

val _ = translate binop_exec_def;
val _ = translate e_exec_binop_def;

(* Concatenation *)
val _ = translate bitv_concat_def;
val _ = translate e_exec_concat_def;
val _ = translate is_v_bit_def;

(* Slicing *)
val _ = translate rich_listTheory.SEG;
Theorem seg_side_thm:
!len start l. seg_side len start l <=> (len <> 0 ==> (start + len <= LENGTH l))
Proof
Induct_on ‘l’ \\ (
 rpt strip_tac \\
 ONCE_REWRITE_TAC[theorem "seg_side_def"] \\
 Cases_on ‘len’ \\ Cases_on ‘start’ \\
 gs[]
) \\
Cases_on ‘n’ \\ gs[]
QED
val _ = update_precondition seg_side_thm;
val _ = translate bitv_bitslice_def;
val _ = translate slice'_def;
Theorem slice'_side:
!v1 v2 v3. slice'_side v1 v2 v3
Proof
simp[Once $ definition "slice'_side_def"] \\
simp[Once $ definition "bitv_bitslice_side_def"]
QED
val _ = update_precondition slice'_side;
val _ = translate e_exec_slice_def;

(* Function call *)
val _ = translate lookup_funn_sig_body_def;

val _ = translate is_d_out_def;

val _ = translate get_lval_of_e_def;

val _ = translate is_e_lval_def;
val _ = translate is_const_def;
val _ = translate is_e_saved_def;
val _ = translate is_arg_red_def;
val _ = translate find_unred_arg_def;
val _ = translate unred_arg_index_def;

val _ = translate is_d_in_def;
val _ = translate bitstringTheory.extend_def;

val _ = translate slice_lval'_def;
val _ = translate acc_f_def;
val _ = translate lookup_v_def;
val _ = translate lookup_lval'_def;

val _ = translate v_of_e_def;
(* Initialisation of out-directed arguments: the CakeML-translated semantics is
 * run with an all-false random oracle, which initialises with zeroes *)
(* Versions of init_out_v and init_from_tau with explicit mutual recursion instead of
 * recursion through FOLDL, so that the translator can derive their induction *)
Definition init_out_v_exec_def:
 (init_out_v_exec random_oracle i (v_bool boolv) = (v_bool (random_oracle i), i+1)) /\
 (init_out_v_exec random_oracle i (v_bit (bl, n)) = (v_bit (get_oracle_calls n i random_oracle, n), i+n)) /\
 (init_out_v_exec random_oracle i (v_varbit (bl, n) w) = (v_varbit ([], 0) w, i)) /\
 (init_out_v_exec random_oracle i (v_str x) = (v_str "", i)) /\
 (init_out_v_exec random_oracle i (v_struct x_v_l) =
  let (x_v_l', i') = init_out_v_exec_l random_oracle i x_v_l in (v_struct x_v_l', i')) /\
 (init_out_v_exec random_oracle i (v_header boolv x_v_l) =
  let (x_v_l', i') = init_out_v_exec_l random_oracle i x_v_l in (v_header F x_v_l', i')) /\
 (init_out_v_exec random_oracle i (v_ext_ref i') = (v_ext_ref i', i)) /\
 (init_out_v_exec random_oracle i v_bot = (v_bot, i)) /\
 (init_out_v_exec_l random_oracle i [] = ([], i)) /\
 (init_out_v_exec_l random_oracle i ((x, v)::t) =
  let (v', i') = init_out_v_exec random_oracle i v in
  let (t', i'') = init_out_v_exec_l random_oracle i' t in
   ((x, v')::t', i''))
End

Theorem init_out_v_exec_FOLDL[local]:
 (!random_oracle i v. init_out_v random_oracle i v = init_out_v_exec random_oracle i v) /\
 (!random_oracle i x_v_l acc.
   FOLDL (\ (x_v_l', i') (x, v). let (v', i'') = init_out_v random_oracle i' v in ((x, v')::x_v_l', i'')) (acc, i) x_v_l =
   let (x_v_l', i') = init_out_v_exec_l random_oracle i x_v_l in (REVERSE x_v_l' ++ acc, i'))
Proof
ho_match_mp_tac init_out_v_exec_ind >>
rpt strip_tac >> (
 simp[Once init_out_v_def, init_out_v_exec_def] >>
 rpt (pairarg_tac >> gvs[])
)
QED

Theorem init_out_v_exec_thm:
 !random_oracle i v. init_out_v random_oracle i v = init_out_v_exec random_oracle i v
Proof
metis_tac[init_out_v_exec_FOLDL]
QED

Definition init_from_tau_exec_def:
 (init_from_tau_exec random_oracle i tau_bool = (v_bool (random_oracle i), i+1)) /\
 (init_from_tau_exec random_oracle i (tau_bit w) = (v_bit (get_oracle_calls w i random_oracle, w), i+w)) /\
 (init_from_tau_exec random_oracle i (tau_varbit w) = (v_varbit ([], 0) w, i)) /\
 (init_from_tau_exec random_oracle i tau_bot = (v_bot, i)) /\
 (init_from_tau_exec random_oracle i tau_ext = (v_ext_ref 0, i)) /\
 (init_from_tau_exec random_oracle i (tau_xtl struct_ty_struct xtl) =
  let (x_v_l, i') = init_from_tau_exec_l random_oracle i xtl in (v_struct x_v_l, i')) /\
 (init_from_tau_exec random_oracle i (tau_xtl struct_ty_header xtl) =
  let (x_v_l, i') = init_from_tau_exec_l random_oracle i xtl in (v_header F x_v_l, i')) /\
 (init_from_tau_exec_l random_oracle i [] = ([], i)) /\
 (init_from_tau_exec_l random_oracle i ((x, tau)::t) =
  let (v, i') = init_from_tau_exec random_oracle i tau in
  let (t', i'') = init_from_tau_exec_l random_oracle i' t in
   ((x, v)::t', i''))
End

Theorem init_from_tau_exec_FOLDL[local]:
 (!random_oracle i tau. init_from_tau random_oracle i tau = init_from_tau_exec random_oracle i tau) /\
 (!random_oracle i xtl acc.
   FOLDL (\ (x_v_l, i') (x, tau). let (v, i'') = init_from_tau random_oracle i' tau in ((x, v)::x_v_l, i'')) (acc, i) xtl =
   let (x_v_l, i') = init_from_tau_exec_l random_oracle i xtl in (REVERSE x_v_l ++ acc, i'))
Proof
ho_match_mp_tac init_from_tau_exec_ind >>
rpt strip_tac >> (
 simp[Once init_from_tau_def, init_from_tau_exec_def] >>
 rpt (pairarg_tac >> gvs[])
)
QED

Theorem init_from_tau_exec_thm:
 !random_oracle i tau. init_from_tau random_oracle i tau = init_from_tau_exec random_oracle i tau
Proof
metis_tac[init_from_tau_exec_FOLDL]
QED

val _ = translate listTheory.FOLDL;
val _ = translate get_oracle_calls_def;
val _ = translate init_out_v_exec_def;
val _ = translate init_out_v_exec_thm;

Theorem FOLDL_and_elem_F:
!l f.
~FOLDL (λa b. f b ∧ a) F l
Proof
Induct >>
gs[]
QED

Theorem FOLDL_and_elem_nonempty:
!f b e h t.
FOLDL (λa b. f b ∧ a) e (h::t) ==> e
Proof
Induct_on ‘t’ >> (
 gs[]
) >>
rpt strip_tac >>
qpat_x_assum ‘!f e h. _’ irule >>
Cases_on ‘f h’ >> gs[] >- (
 metis_tac[]
) >>
gs[FOLDL_and_elem_F]
QED

Theorem FOLDL_and_member:
!f b e m l.
FOLDL (λa b. f b ∧ a) e l ==>
MEM m l ==>
f m
Proof
Induct_on ‘l’ >> (
 gs[]
) >>
rpt strip_tac >>
gvs[] >- (
 Cases_on ‘f h’ >> gs[FOLDL_and_elem_F]
) >>
metis_tac[]
QED

val _ = translate save_arg_exec_def;
val _ = translate arg_lval_v_exec_def;
val _ = translate one_arg_val_for_newscope_exec_def;

val _ = translate AFUPDKEY_def;
val _ = translate AUPDATE_def;
val _ = translate update_arg_for_newscope_exec_def;

val _ = translate all_arg_update_for_newscope_exec_def;

val _ = translate copyin_exec_def;

val _ = translate oEL_def;

(* Select *)

val _ = translate p4_match_range_exec_def;
val _ = translate p4_match_mask_exec_def;
val _ = translate match_exec_def;
val _ = translate match_all_exec_def;
val _ = translate pre_match_check_def;
val _ = translate e_exec_select_def;

(* Struct *)

val _ = translate unred_mem_def;
val _ = translate unred_mem_index_def;

val _ = translate get_v_def;
val _ = translate vl_of_el_exec_def;

(* The whole expression-level semantics: *)
val _ = translate e_exec_def;

Theorem LLOOKUP_MEM:
!l n e.
LLOOKUP l n = SOME e ==>
MEM e l
Proof
Induct >> gs[LLOOKUP_def] >>
rpt strip_tac >>
cases_on ‘n = 0’ >> gs[] >>
metis_tac[]
QED

Theorem LLOOKUP_MAP_SND:
!l n e.
LLOOKUP (MAP SND l) n = SOME e ==>
?x. LLOOKUP l n = SOME (x,e)
Proof
Induct >> gs[LLOOKUP_def] >>
rpt strip_tac >>
cases_on ‘n = 0’ >> gvs[] >>
qexists_tac ‘FST h’ >>
gs[]
QED


(*************************)
(** Statement semantics **)


(* Assignment *)
val _ = translate separate_exec_def;

val _ = translate lookup_out_def;
val _ = translate replace_bits_def;
val _ = translate assign_to_slice'_def;
val _ = translate listTheory.INDEX_OF_def;
val _ = translate assign'_def;
val _ = translate stmt_exec_ass_def;

(* Conditional *)
val _ = translate is_v_bool_def;
val _ = translate stmt_exec_cond_def;

(* Block *)
(* TODO: Fix this hack *)
val _ = translate init_from_tau_exec_def;
val _ = translate init_from_tau_exec_thm;
val _ = translate declare_list_in_scope_def;
val _ = translate declare_list_in_fresh_scope_def;

(* Return *)

(* Sequence *)
val _ = translate is_empty_def;

(* Transition *)
val _ = translate is_v_str_def;
val _ = translate stmt_exec_trans_def;

(* Apply *)
val _ = translate index_not_const_def;

val _ = translate is_consts_exec_def;

(* Extern *)
val _ = translate lookup_ext_fun_def;


(* ??? Why? *)
val _ = translate oDROP_def;
val _ = translate oTAKE_def;

(* The whole stmt semantics *)
val _ = translate stmt_exec_stack_finish_def;
val _ = translate stmt_exec_seq_finish_def;
(* ~14 mins of nothing, then

<<HOL warning: ThmSetData.revise_data: 
  Theorems in set "compute":
    ADD<scratch$generated_definition_def>
  invalidated by DelConstant(scratch$generated_definition)>>
  
then 3 minutes of silence, then

     Translating stmt_exec

then around a minute before finishing.

Total time: 16m52s
*)
val _ = translate stmt_exec_def;

(* The translator cannot derive the induction principle of stmt_exec: it is shown
 * here from the one of the HOL definition *)
Theorem stmt_exec_ind_thm[local]:
 stmt_exec_ind (:'a)
Proof
 once_rewrite_tac [fetch "-" "stmt_exec_ind_def"] >>
 rpt gen_tac >> strip_tac >>
 ‘∀v v1 v2 v3 v4. P v (v1,v2,v3,v4)’ suffices_by
  (disch_then (fn th => rpt gen_tac >> rename1 ‘P _ st’ >> PairCases_on ‘st’ >> MATCH_ACCEPT_TAC th)) >>
 ho_match_mp_tac p4_exec_semTheory.stmt_exec_ind >>
 rpt strip_tac >>
 last_x_assum irule >>
 simp[] >> rpt strip_tac >> gvs[]
QED
val _ = update_precondition stmt_exec_ind_thm;


(*********************)
(** Frame semantics **)

val _ = translate scopes_to_pass_exec_def;
val _ = translate scopes_to_retrieve_exec_def;
val _ = translate map_to_pass_def;
val _ = translate tbl_to_pass_def;
val _ = translate is_d_none_in_def;

val _ = translate update_return_frame_exec_def;
val _ = translate copyout_exec_def;

(* 29s *)
val _ = translate frames_exec_def;

(********************)
(** Arch semantics **)
val _ = translate lookup_block_body_def;
val _ = translate oLASTN_def;


val _ = translate AUPDATE_LIST_def;
val _ = translate var_star_updates_of_func_map_def;
val _ = translate var_star_updates_of_ext_map_def;
val _ = translate initialise_var_stars_def;

val _ = translate state_fin_exec_def;
val _ = translate set_fin_status_def;

(* 90s *)
val _ = translate arch_exec_def;

val _ = translate arch_multi_exec_def;
val _ = translate arch_multi_exec_total_def;

(* Note this is the only newly defined function, and the only one used by the
 * CakeML wrapper: it runs the semantics with the all-false random oracle, which
 * initialises uninitialised values with zeroes *)
Definition arch_multi_exec_total_zero_def:
 arch_multi_exec_total_zero ((ab_list, pblock_map, ffblock_map, input_f, output_f, copyin_pbl, copyout_pbl, apply_table_f, ext_map, func_map, get_oracle_index, set_oracle_index, random_oracle):'a actx) astate n =
  arch_multi_exec_total (ab_list, pblock_map, ffblock_map, input_f, output_f, copyin_pbl, copyout_pbl, apply_table_f, ext_map, func_map, get_oracle_index, set_oracle_index, K F) astate n
End
val _ = translate arch_multi_exec_total_zero_def;

(******************************)
(** Core arch implementation **)

val _ = translate header_is_valid_def;

val _ = translate header_set_valid_def;

val _ = translate header_set_invalid_def;

(* Common extern functions: *)
val _ = translate oTAKE_DROP_def;
val _ = translate v2w16s'''_def;
val _ = translate header_entries2v_def;
val _ = translate v2w16s''_def;
val _ = translate pad_bits_def;
val _ = translate get_checksum_incr''_def;
Theorem get_checksum_incr''_side_thm:
 !v4 v3. get_checksum_incr''_side v4 v3
Proof
rw[fetch "-" "get_checksum_incr''_side_def", fetch "-" "pad_bits_side_def"] >>
`LENGTH v1 MOD 16 < 16` by simp[] >>
simp[]
QED
val _ = update_precondition get_checksum_incr''_side_thm;

val _ = translate add_with_carry'_def;
val _ = translate add_ones_complement'_def;
val _ = translate compute_checksum16_inner_def;
val _ = translate all_lists_length_16_def;
val _ = translate compute_checksum16_def;
Theorem compute_checksum16_side:
!v1. compute_checksum16_side v1
Proof
simp[Once $ definition "compute_checksum16_side_def"] \\
Induct >- (
 simp[Once $ theorem "compute_checksum16_inner_side_def", all_lists_length_16_def]
) \\
rpt strip_tac \\
gs[all_lists_length_16_def, Once $ theorem "compute_checksum16_inner_side_def"] \\
Cases_on ‘v1’ >- (
 gs[theorem "compute_checksum16_inner_side_def",
    compute_checksum16_inner_def, Once $ definition "add_ones_complement'_side_def",
    Once $ definition "add_with_carry'_side_def"] \\
 rpt strip_tac \\ (
  gs[bitstringTheory.fixwidth_def, AllCaseEqs(), bitstringTheory.zero_extend_def,
     listTheory.PAD_LEFT]
 ) 
) \\
qpat_x_assum ‘!x2 x1. _’ (fn thm => ASSUME_TAC $ Q.SPECL [‘h'’, ‘t’] thm) \\
simp[Once $ theorem "compute_checksum16_inner_side_def",
     Once $ definition "add_ones_complement'_side_def",
     Once $ definition "add_with_carry'_side_def"] \\
rpt strip_tac >- (
 gs[]
) >- (
 gs[compute_checksum16_inner_def, add_ones_complement'_def, add_with_carry'_def,
    AllCaseEqs(), bitstringTheory.fixwidth_def, AllCaseEqs(),
    bitstringTheory.zero_extend_def, listTheory.PAD_LEFT]
) >- (
 gs[]
) >- (
 gs[bitstringTheory.fixwidth_def, AllCaseEqs(), bitstringTheory.zero_extend_def,
    listTheory.PAD_LEFT]
) \\
simp[Once $ theorem "compute_checksum16_inner_side_def"]
QED
val _ = update_precondition compute_checksum16_side;

(* Shared over all architectures, so goes here *)
val _ = translate p4_append_input_list_def;
val _ = translate p4_get_output_list_def;
val _ = translate word_def;

val _ = ml_prog_update (close_module NONE);

val _ = export_theory ();
