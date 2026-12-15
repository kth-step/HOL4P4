open HolKernel boolLib Parse bossLib;

val _ = new_theory "p4_cake_arch_v1modelProg";

open p4Theory p4_auxTheory p4_coreTheory p4_v1modelTheory;
open p4_cake_auxTheory p4_cake_archTheory p4_cake_arch_v1modelTheory;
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

val _ = ml_prog_update (open_module "p4_cake_arch_v1modelProg");

(** V1Model arch implementation **)

(* Architectural functions: *)

val _ = translate v_map_to_scope_cake_def;
val _ = translate oCONS_def;
val _ = translate scope_to_vmap_cake_def;
val _ = translate v1model_ascope_update_cake_def;
val _ = translate v1model_postparser_cake_def;
val _ = translate v1model_preingress_cake_def;
val _ = translate v1model_traffic_manager_cake_def;
val _ = translate v1model_next_copy_cake_def;

val _ = translate v1model_input_f_cake_def;

val _ = translate v1model_is_drop_port_def;
val _ = translate v1model_lookup_obj_cake_def;
val _ = translate v1model_truncate_packet_cake_def;
val _ = translate v1model_output_f_cake_def;

val _ = translate v1model_reduce_nonout_cake_def;
val _ = translate v1model_copyin_pbl_cake_def;

val _ = translate copyout_pbl_gen_cake_def;
val _ = translate v1model_copyout_pbl_cake_def;

(* Table matching *)

val _ =
 if matching_optimization
 then
  let
(*
   val _ = translate match_all_e_alt_cake_words_def;
*)
   val _ = translate FOLDL_MATCH_alt_cake_words_def;
   val _ = translate FOLDL_MATCH_cake_words_def;
   val _ = translate e_list_to_word64s_list_def;
   val _ = translate v1model_apply_table_f_cake_words_def;
  in
   ()
  end
 else
  let
   val _ = translate match_all_cake_def;
   val _ = translate FOLDL_MATCH_alt_cake_def;
   val _ = translate FOLDL_MATCH_cake_def;
   val _ = translate v1model_apply_table_f_cake_def;
  in
   ()
  end
;

(* Extern implementations: *)

val _ = translate v1model_mark_to_drop_cake_def;

val _ = translate v1model_ascope_update_v_map_cake_def;
val _ = translate verify_gen_cake_def;
val _ = translate v1model_verify_cake_def;

val _ = translate v1model_assert_cake_def;

val _ = translate v1model_assume_cake_def;

val _ = translate lookup_lval_header_cake_def;
val _ = translate lookup_ascope_gen_def;
val _ = translate size_in_bits_cake_def;
val _ = translate set_bool_cake_def;
val _ = translate set_bit_cake_def;
val _ = translate set_fields_cake_def;
val _ = translate set_header_cake_def;
val _ = translate update_ascope_gen_def;

val _ = translate w8_to_v_def;
val _ = translate byte_list_to_bool_list_take_def;
val _ = translate packet_in_extract_gen_cake_def;
val _ = translate v1model_ascope_lookup_cake_def;
val _ = translate v1model_packet_in_extract_cake_def;

val _ = translate set_struct_cake_def;
val _ = translate set_v_cake_def;
val _ = translate packet_in_lookahead_gen_cake_def;
val _ = translate v1model_packet_in_lookahead_cake_def;

val _ = translate lookup_lval_bit32_cake_def;
val _ = translate packet_in_advance_gen_cake_def;
val _ = translate v1model_packet_in_advance_cake_def;

val _ = translate flatten_v_l_cake_def;
val _ = translate v2w8_def;
val _ = translate bool_list_to_byte_list_def;
val _ = translate packet_out_emit_gen_cake_def;
val _ = translate v1model_packet_out_emit_cake_def;

val _ = translate v1model_direct_counter_construct_cake_def;
val _ = translate v1model_direct_counter_count_cake_def;

val _ = translate v1model_direct_meter_construct_cake_def;

val _ = translate v1model_action_selector_construct_cake_def;

(* Registers. Their initial contents and out-of-range reads come from the
 * random oracle, which HOL4P4.EXE fixes to the all-false oracle (see README.md) *)
val _ = translate get_oracle_calls_def;
val _ = translate get_oracle_calls_array_def;
val _ = translate v1model_register_construct_inner_def;
val _ = translate register_construct_cake_def;

val _ = translate v1model_register_read_inner_def;
val _ = translate register_read_cake_def;

val _ = translate v1model_register_write_inner_def;
val _ = translate register_write_cake_def;

(* Counter *)
val _ = translate v1model_counter_count_inner_def;
val _ = translate counter_construct_cake_def;
val _ = translate counter_count_cake_def;

(* Truncate *)
val _ = translate v1model_truncate_cake_def;

(* Hash. As in retrofit_sem/p4_exec_arch_v1modelProgScript.sml: the CRCs of
 * v1model_hash_det are defined over polymorphic words, which the translator does
 * not take, so they are translated through the word16 and word32 instances below *)
Definition crc_step16_def:
 crc_step16 (poly:word16) (c:word16) = if c && 1w <> 0w then (c >>> 1) ?? poly else c >>> 1
End

Definition crc_step32_def:
 crc_step32 (poly:word32) (c:word32) = if c && 1w <> 0w then (c >>> 1) ?? poly else c >>> 1
End

Definition crc_byte16_def:
 crc_byte16 (poly:word16) (crc:word16) (b:word8) = FUNPOW (crc_step16 poly) 8 (crc ?? w2w b)
End

Definition crc_byte32_def:
 crc_byte32 (poly:word32) (crc:word32) (b:word8) = FUNPOW (crc_step32 poly) 8 (crc ?? w2w b)
End

Theorem crc16_alt:
 !bytes. crc16 bytes = FOLDL (crc_byte16 0xA001w) 0w bytes
Proof
 ‘crc_byte (0xA001w:word16) = crc_byte16 0xA001w’ suffices_by simp[crc16_def] >>
 rw[FUN_EQ_THM, crc_byte_def, crc_byte16_def] >>
 AP_THM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
 rw[FUN_EQ_THM, crc_step16_def] >>
 ‘word_lsb c <=> c && 1w <> 0w’ suffices_by rw[] >>
 blastLib.BBLAST_TAC
QED

Theorem crc32_alt:
 !bytes. crc32 bytes = (FOLDL (crc_byte32 0xEDB88320w) 0xFFFFFFFFw bytes) ?? 0xFFFFFFFFw
Proof
 ‘crc_byte (0xEDB88320w:word32) = crc_byte32 0xEDB88320w’ by (
  rw[FUN_EQ_THM, crc_byte_def, crc_byte32_def] >>
  AP_THM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  rw[FUN_EQ_THM, crc_step32_def] >>
  ‘word_lsb c <=> c && 1w <> 0w’ suffices_by rw[] >>
  blastLib.BBLAST_TAC) >>
 rw[crc32_def] >>
 blastLib.BBLAST_TAC
QED

Theorem v2w8s'_alt:
 (v2w8s' [] = []) /\
 (!h t. v2w8s' (h::t) = (n2w (v2n (TAKE 8 (h::t))):word8)::(v2w8s' (DROP 8 (h::t))))
Proof
 rw[v2w8s'_def, bitstringTheory.n2w_v2n]
QED

Theorem v2w16s'_alt:
 (v2w16s' [] = []) /\
 (!h t. v2w16s' (h::t) = (n2w (v2n (TAKE 16 (h::t))):word16)::(v2w16s' (DROP 16 (h::t))))
Proof
 rw[v2w16s'_def, bitstringTheory.n2w_v2n]
QED

(* The translator does not take an unapplied word_xor, as in the FOLDL of v1model_hash_det *)
Definition xor16_def:
 xor16 (a:word16) b = a ?? b
End

Theorem xor16_thm[local]:
 ($?? : word16 -> word16 -> word16) = xor16
Proof
 rw[FUN_EQ_THM, xor16_def]
QED

val _ = translate arithmeticTheory.FUNPOW;
val _ = translate crc_step16_def;
val _ = translate crc_step32_def;
val _ = translate crc_byte16_def;
val _ = translate crc_byte32_def;
val _ = translate crc16_alt;
val _ = translate crc32_alt;
val _ = translate v2w8s'_alt;
val _ = translate v2w16s'_alt;
val _ = translate optionTheory.OPTION_BIND_def;
val _ = translate pad_bits_def;
val _ = translate xor16_def;
val _ = translate (REWRITE_RULE [xor16_thm] v1model_hash_det_def);
Theorem v1model_hash_det_side_thm[local]:
 !algo bl. v1model_hash_det_side algo bl
Proof
 rw[fetch "-" "v1model_hash_det_side_def", fetch "-" "pad_bits_side_def"] >>
 irule arithmeticTheory.LESS_IMP_LESS_OR_EQ >> simp[]
QED
val _ = update_precondition v1model_hash_det_side_thm;

val _ = translate v1model_hash_range_def;
val _ = translate data_bits_cake_def;
val _ = translate v1model_hash_cake_def;

(* Checksums *)
val _ = translate payload_bits_cake_def;
val _ = translate v1model_checksum_data_cake_def;
Theorem v1model_checksum_data_cake_side_thm[local]:
 !with_payload ext_obj_map v_map bl. v1model_checksum_data_cake_side with_payload ext_obj_map v_map bl
Proof
 rw[fetch "-" "v1model_checksum_data_cake_side_def", fetch "-" "pad_bits_side_def"] >>
 irule arithmeticTheory.LESS_IMP_LESS_OR_EQ >> simp[]
QED
val _ = update_precondition v1model_checksum_data_cake_side_thm;
val _ = translate v1model_verify_checksum_gen_cake_def;
val _ = translate v1model_verify_checksum_cake_def;
val _ = translate v1model_verify_checksum_with_payload_cake_def;
val _ = translate v1model_update_checksum_gen_cake_def;
Theorem v1model_update_checksum_gen_cake_side_thm[local]:
 !with_payload x. v1model_update_checksum_gen_cake_side with_payload x
Proof
 rw[fetch "-" "v1model_update_checksum_gen_cake_side_def", fetch "-" "pad_bits_side_def"] >>
 irule arithmeticTheory.LESS_IMP_LESS_OR_EQ >> simp[]
QED
val _ = update_precondition v1model_update_checksum_gen_cake_side_thm;
val _ = translate v1model_update_checksum_cake_def;
val _ = translate v1model_update_checksum_with_payload_cake_def;

val _ = ml_prog_update (close_module NONE);

val _ = export_theory ();
