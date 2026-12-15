open HolKernel boolLib Parse bossLib;

val _ = new_theory "p4_cake_exec_semProg";

open p4Theory p4_exec_semTheory p4_auxTheory p4_coreTheory p4_v1modelTheory;
open p4_cake_auxTheory p4_cake_exec_semTheory p4_cake_archTheory;
open p4_cake_auxLib;

(* CakeML: *)
open preamble ml_translatorLib ml_progLib basisProgTheory;

intLib.deprecate_int();
val _ = (max_print_depth := 100);

val _ = translation_extends "basisProg";

val _ = ml_prog_update (open_module "p4_exec_sem_cakeProg");

(** Expression semantics **)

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

val _ = translate numposrepTheory.n2l_def;
val _ = translate bitstringTheory.boolify_def;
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

val _ = translate find_topmost_map_cake_def;
val _ = translate lookup_map_cake_def;
val _ = translate lookup_vexp2_cake_def;
val _ = translate is_v_cake_def;
val _ = translate e_exec_acc_cake_def;
val _ = translate INDEX_FIND_def;
val _ = translate is_const_cake_def;
val _ = translate unred_mem_cake_def;
val _ = translate unred_mem_index_cake_def;
val _ = translate MAP_SND_def;
val _ = translate v_of_e_cake_def;
val _ = translate vl_of_el_cake_def;
val _ = translate MAP_FST_def;
val _ = translate oEL_def;
val _ = translate listTheory.LUPDATE_DEF;

(* Function call *)
val _ = translate lookup_funn_sig_body_cake_def;
val _ = translate is_d_out_def;
val _ = translate get_lval_of_e_cake_def;
val _ = translate is_e_lval_cake_def;
val _ = translate is_arg_red_cake_def;
val _ = translate find_unred_arg_cake_def;
val _ = translate unred_arg_index_cake_def;
val _ = translate listTheory.FOLDL;
val _ = translate find_topmost_map_cake_def;
val _ = translate lookup_map_cake_def;
val _ = translate lookup_v_cake_def;
val _ = translate acc_f_cake_def;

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
val _ = translate slice_exec_def;
Theorem slice_exec_side:
!v1 v2 v3. slice_exec_side v1 v2 v3
Proof
simp[Once $ definition "slice_exec_side_def"] \\
simp[Once $ definition "bitv_bitslice_side_def"]
QED
val _ = update_precondition slice_exec_side;
val _ = translate slice_lval_cake_def;
val _ = translate lookup_lval_cake_def;

val _ = translate is_d_in_def;
val _ = translate bitstringTheory.extend_def;
val _ = translate init_out_v_cake_def;
val _ = translate one_arg_val_for_newscope_cake_def;
val _ = translate AFUPDKEY_def;
val _ = translate AUPDATE_def;
val _ = translate update_arg_for_newscope_cake_def;
val _ = translate all_arg_update_for_newscope_cake_def;
val _ = translate copyin_cake_def;

(* Cast *)
val _ = translate bitstringTheory.zero_extend_def;
val _ = translate listTheory.DROP_def;
val _ = translate bitstringTheory.fixwidth_def;
val _ = translate bool_cast_def;
val _ = translate bitv_cast_def;
val _ = translate oHD_def;
val _ = translate to_bool_cast_exec_def;
val _ = translate cast_exec_def;
val _ = translate e_exec_cast_cake_def;

(* Unops *)
val _ = translate bitv_1comp_def;
val _ = translate bitv_2comp_def;
Theorem bitv_2comp_side:
!v. bitv_2comp_side v
Proof
gs[definition "bitv_2comp_side_def", arithmeticTheory.LT_IMP_LE, bitstringTheory.v2n_lt]
QED
val _ = update_precondition bitv_2comp_side;
val _ = translate unop_exec_cake_def;
val _ = translate e_exec_unop_cake_def;

(* Binops *)
val _ = translate bitv_ls_def;
val _ = translate bitv_hs_def;
val _ = translate bitv_lo_def;
val _ = translate bitv_hi_def;
val _ = translate get_bitv_binpred_def;
val _ = translate bitv_binpred_def;

val _ = translate is_short_circuitable_def;
val _ = translate e_exec_short_circuit_cake_def;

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
val _ = translate TAKE_def;
val _ = translate bitv_shl_def;

val _ = translate p4Theory.binop2num_thm;
val _ = translate p4Theory.binop_CASE;
val _ = translate get_bitv_binop_def;
val _ = translate bitv_binop_def;

(* TODO: Not needed? At least not for binops?
val _ = translate (EVAL “w2v (w:word64)” |> SIMP_RULE (srw_ss()) [word_bit_test,word_bit_def,word_bit]);
val _ = translate (word_eq_def |> INST_TYPE [alpha|->match_width] |> INST_TYPE [beta|->match_width]);
*)

val _ = translate binop_exec_cake_def;
val _ = translate e_exec_binop_cake_def;

(* Select *)
val _ =
 if matching_optimization
 then
  let
   val match_width = “:64”;

   val word_msb_thm = Q.prove(
    ‘!w. word_msb (w:'a word) = BIT (dimindex (:'a) - 1) (w2n w)’,
    Cases \\ FULL_SIMP_TAC std_ss [word_msb_n2w,w2n_n2w])

   val _ = translate bitTheory.MOD_2EXP_def;
   val _ = translate bitTheory.DIV_2EXP_def;
   val _ = translate bitTheory.BITS_def;
   val _ = translate bitTheory.BIT_def;
   val _ = translate (word_msb_thm |> INST_TYPE [alpha|->match_width] |> SIMP_RULE (srw_ss()) []);
   val word_msb_side = Q.prove(
    ‘!w. word_msb_side w’,
    simp[Once $ definition "word_msb_side_def", definition "bit_side_def", definition "bits_side_def"])
   val _ = update_precondition word_msb_side;

   val _ = translate (word_mul_def |> INST_TYPE [alpha|->match_width] |> SIMP_RULE (srw_ss()) []);

   val _ = translate (word_2comp_def |> INST_TYPE [alpha|->match_width] |> SIMP_RULE (srw_ss()) [] |> SIMP_RULE std_ss [GSYM wordsTheory.WORD_NEG_MUL]);
   val word_2comp_side = Q.prove(
    ‘!w. word_2comp_side w’,
    simp[Once $ definition "word_2comp_side_def"] \\
    wordsLib.Induct_word \\ (
     gs[]
    ))
   val _ = update_precondition word_2comp_side;

   val _ = translate (nzcv_def |> INST_TYPE [alpha|->match_width] |> SIMP_RULE (srw_ss()) []);
   val nzcv_side = Q.prove(
    ‘!w w'. nzcv_side w w'’,
    simp[definition "nzcv_side_def", definition "bit_side_def", definition "bits_side_def"])
   val _ = update_precondition nzcv_side;
   val _ = translate (word_ls_def |> INST_TYPE [alpha|->match_width]);
   val _ = translate (word_lo_def |> INST_TYPE [alpha|->match_width]);
   val _ = translate p4_match_range_cake_words_def;
   val _ = translate p4_match_mask_cake_words_def;
   val _ = translate match_cake_words_def;
   val _ = translate match_all_cake_words_def;
   val _ = translate match_all_first_cake_words_def;

   val v2w_64_thm = Q.prove(
    ‘!v. v2w v = (n2w (v2n v)):word64’,
    FULL_SIMP_TAC std_ss [bitstringTheory.n2w_v2n])

   val _ = translate v2w_64_thm;
   val _ = translate v_list_to_word64s_list_def;
   val _ = translate match_all_first_def;
  in
   ()
  end
 else
  let
   val _ = translate p4_match_mask_cake_def;
   val _ = translate p4_match_range_cake_def;
   val _ = translate match_cake_def;
   val _ = translate match_all_cake_def;

   val _ = translate pre_match_check_cake_def;
  in
   ()
  end
;

val _ = translate e_exec_select_cake_def;

(* Concatenation *)
val _ = translate bitv_concat_def;
val _ = translate e_exec_concat_cake_def;
val _ = translate is_v_bit_cake_def;

(* Slicing *)
val _ = translate e_exec_slice_cake_def;

(* The whole expression-level semantics: *)
val _ = translate e_exec_cake_def;


(** Statement semantics **)

(* Assignment *)
val _ = translate lookup_out_cake_def;
val _ = translate listTheory.INDEX_OF_def;
val _ = translate replace_bits_def;
val _ = translate assign_to_slice_cake_def;
val _ = translate assign_cake_def;
val _ = translate stmt_exec_ass_cake_def;
val _ = translate oDROP_def;
val _ = translate oTAKE_def;
val _ = translate get_e_ctx_def;

(* Conditional *)
val _ = translate is_v_bool_cake_def;
val _ = translate stmt_exec_cond_cake_def;

(* Block *)
val _ = translate init_v_from_tau_cake_def;
val _ = translate declare_list_in_fresh_scope_cake_def;

(* Return *)
val _ = translate get_v_cake_def;

(* Sequence *)
val _ = translate is_empty_cake_def;

(* Transition *)
val _ = translate is_v_str_cake_def;
val _ = translate stmt_exec_trans_cake_def;

(* Apply *)
val _ = translate index_not_const_cake_def;
val _ = translate is_consts_exec_cake_def;

(* Extern *)
val _ = translate lookup_ext_fun_cake_def;
val _ = translate separate_cake_def;
val _ = translate stmt_exec_cake_def;


(** Frame semantics **)

val _ = translate scopes_to_pass_cake_def;
val _ = translate map_to_pass_cake_def;
val _ = translate tbl_to_pass_cake_def;
val _ = translate scopes_to_retrieve_cake_def;

val _ = translate is_d_none_in_def;
val _ = translate update_return_frame_cake_def;
val _ = translate copyout_cake_def;
val _ = translate frames_exec_cake_def;


(** Arch semantics **)

val _ = translate lookup_block_body_def;
val _ = translate oLASTN_def;
val _ = translate declare_list_in_scope_cake_def;
val _ = translate AUPDATE_LIST_def;
val _ = translate var_star_updates_of_func_map_cake_def;
val _ = translate var_star_updates_of_ext_map_cake_def;
val _ = translate initialise_var_stars_cake_def;
val _ = translate state_fin_exec_def;
val _ = translate set_fin_status_cake_def;

val _ = translate arch_exec_cake_def;

val _ = translate arch_multi_exec_total_cake_def;

(** Core arch implementation **)

val _ = translate header_is_valid_cake_def;

val _ = translate header_set_valid_cake_def;

val _ = translate header_set_invalid_cake_def;

(* Common extern functions: *)

val _ = translate oTAKE_DROP_def;
val _ = translate v2w16s'''_def;
val _ = translate header_entries2v_cake_def;
val _ = translate v2w16s''_def;
val _ = translate p4_cake_archTheory.get_checksum_incr_cake_def;

val _ = translate add_with_carry'_def;
val _ = translate add_ones_complement_def;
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
    compute_checksum16_inner_def, Once $ definition "add_ones_complement_side_def",
    Once $ definition "add_with_carry'_side_def"] \\
 rpt strip_tac \\ (
  gs[bitstringTheory.fixwidth_def, AllCaseEqs(), bitstringTheory.zero_extend_def,
     listTheory.PAD_LEFT]
 ) 
) \\
qpat_x_assum ‘!x2 x1. _’ (fn thm => ASSUME_TAC $ Q.SPECL [‘h'’, ‘t’] thm) \\
simp[Once $ theorem "compute_checksum16_inner_side_def",
     Once $ definition "add_ones_complement_side_def",
     Once $ definition "add_with_carry'_side_def"] \\
rpt strip_tac >- (
 gs[]
) >- (
 gs[compute_checksum16_inner_def, add_ones_complement_def, add_with_carry'_def,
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

(** For wrapper, rewrites, et.c. **)

val _ = translate p4_append_input_list_cake_def;
val _ = translate p4_get_output_list_cake_def;

val _ = translate word_def;

val _ = ml_prog_update (close_module NONE);

val _ = export_theory ();
