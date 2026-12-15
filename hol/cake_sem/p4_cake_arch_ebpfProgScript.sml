open HolKernel boolLib Parse bossLib;

val _ = new_theory "p4_cake_arch_ebpfProg";

open p4Theory p4_auxTheory p4_coreTheory p4_ebpfTheory;
open p4_cake_auxTheory p4_cake_archTheory p4_cake_arch_ebpfTheory;
open p4_cake_auxLib;
open p4_cake_exec_semTheory;
open p4_cake_exec_semProgTheory;

(* CakeML: *)
open preamble ml_translatorLib ml_progLib basisProgTheory;

intLib.deprecate_int();
val _ = (max_print_depth := 100);

val _ = translation_extends "p4_cake_exec_semProg";

(* Translates MEM as the MEMBER of the basis *)
val _ = use_mem_intro := true;

val _ = ml_prog_update (open_module "p4_cake_arch_ebpfProg");

(** eBPF arch implementation **)

(* Architectural functions: *)

val _ = translate v_map_to_scope_cake_def;
val _ = translate oCONS_def;
val _ = translate scope_to_vmap_cake_def;

val _ = translate ebpf_ascope_lookup_cake_def;
val _ = translate ebpf_ascope_update_cake_def;
val _ = translate ebpf_ascope_update_v_map_cake_def;

val _ = translate lookup_lval_header_cake_def;
val _ = translate (EVAL “w2v (w:word8)” |> SIMP_RULE (srw_ss()) [word_bit_test,word_bit_def,word_bit]);
val _ = translate w8_to_v_def;
val _ = translate byte_list_to_bool_list_take_def;
val _ = translate lookup_ascope_gen_def;
val _ = translate size_in_bits_cake_def;
val _ = translate set_bool_cake_def;
val _ = translate set_bit_cake_def;
val _ = translate set_fields_cake_def;
val _ = translate set_header_cake_def;
val _ = translate update_ascope_gen_def;
val _ = translate packet_in_extract_gen_cake_def;
val _ = translate ebpf_packet_in_extract_cake_def;

val _ = translate set_struct_cake_def;
val _ = translate set_v_cake_def;
val _ = translate packet_in_lookahead_gen_cake_def;
val _ = translate ebpf_packet_in_lookahead_cake_def;

val _ = translate lookup_lval_bit32_cake_def;
val _ = translate packet_in_advance_gen_cake_def;
val _ = translate ebpf_packet_in_advance_cake_def;

val _ = translate flatten_v_l_cake_def;
val _ = translate v2w8_def;
val _ = translate bool_list_to_byte_list_def;
val _ = translate packet_out_emit_gen_cake_def;
val _ = translate ebpf_packet_out_emit_cake_def;

val _ = translate verify_gen_cake_def;
val _ = translate ebpf_verify_cake_def;

(* Extern implementations *)

val _ = translate CounterArray_construct_cake_def;

val _ = translate CounterArray_increment_cake_def;

val _ = translate CounterArray_add_cake_def;

(* Misc. arch functions *)

val _ = translate ebpf_input_f_cake_def;

val _ = translate ebpf_reduce_nonout_cake_def;

val _ = translate ebpf_copyin_pbl_cake_def;

val _ = translate ebpf_lookup_obj_cake_def;
val _ = translate ebpf_inputPort_to_num_cake_def;
val _ = translate ebpf_output_f_cake_def;


val _ =
 if matching_optimization
 then
  let
(*
   val _ = translate match_all_e_alt_cake_words_def;
*)
   val _ = translate FOLDL_MATCH_cake_words_def;
   val _ = translate e_list_to_word64s_list_def;
   val _ = translate ebpf_apply_table_f_cake_words_def;
  in
   ()
  end
 else
  let
   val _ = translate match_all_cake_def;
   val _ = translate FOLDL_MATCH_alt_cake_def;
   val _ = translate FOLDL_MATCH_cake_def;
   val _ = translate ebpf_apply_table_f_cake_def;
  in
   ()
  end
;

val _ = ml_prog_update (close_module NONE);

val _ = export_theory ();
