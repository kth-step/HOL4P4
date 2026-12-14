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

val _ = translate v_map_to_scope'_def;
val _ = translate oCONS_def;
val _ = translate scope_to_vmap'_def;
val _ = translate v1model_ascope_update'_def;
val _ = translate v1model_postparser'_def;
val _ = translate v1model_preingress'_def;
val _ = translate v1model_traffic_manager'_def;
val _ = translate v1model_next_copy'_def;

val _ = translate v1model_input_f'_def;

val _ = translate v1model_is_drop_port_def;
val _ = translate v1model_lookup_obj'_def;
val _ = translate v1model_truncate_packet'_def;
val _ = translate v1model_output_f'_def;

val _ = translate v1model_reduce_nonout'_def;
val _ = translate v1model_copyin_pbl'_def;

val _ = translate copyout_pbl_gen'_def;
val _ = translate v1model_copyout_pbl'_def;

(* Table matching *)

val _ =
 if matching_optimization
 then
  let
(*
   val _ = translate match_all_e_alt''_def;
*)
   val _ = translate FOLDL_MATCH_alt''_def;
   val _ = translate FOLDL_MATCH''_def;
   val _ = translate e_list_to_word64s_list_def;
   val _ = translate v1model_apply_table_f''_def;
  in
   ()
  end
 else
  let
   val _ = translate match_all'_def;
   val _ = translate FOLDL_MATCH_alt'_def;
   val _ = translate FOLDL_MATCH'_def;
   val _ = translate v1model_apply_table_f'_def;
  in
   ()
  end
;

(* Extern implementations: *)

val _ = translate v1model_mark_to_drop'_def;

val _ = translate v1model_ascope_update_v_map'_def;
val _ = translate verify_gen'_def;
val _ = translate v1model_verify'_def;

val _ = translate v1model_assert'_def;

val _ = translate v1model_assume'_def;

val _ = translate lookup_lval_header'_def;
val _ = translate lookup_ascope_gen_def;
val _ = translate size_in_bits'_def;
val _ = translate set_bool'_def;
val _ = translate set_bit'_def;
val _ = translate set_fields'_def;
val _ = translate set_header'_def;
val _ = translate update_ascope_gen_def;

val _ = translate w8_to_v_def;
val _ = translate byte_list_to_bool_list_take_def;
val _ = translate packet_in_extract_gen'_def;
val _ = translate v1model_ascope_lookup'_def;
val _ = translate v1model_packet_in_extract'_def;

val _ = translate set_struct'_def;
val _ = translate set_v'_def;
val _ = translate packet_in_lookahead_gen'_def;
val _ = translate v1model_packet_in_lookahead'_def;

val _ = translate lookup_lval_bit32'_def;
val _ = translate packet_in_advance_gen'_def;
val _ = translate v1model_packet_in_advance'_def;

val _ = translate flatten_v_l'_def;
val _ = translate v2w8_def;
val _ = translate bool_list_to_byte_list_def;
val _ = translate packet_out_emit_gen'_def;
val _ = translate v1model_packet_out_emit'_def;

val _ = translate v1model_direct_counter_construct'_def;
val _ = translate v1model_direct_counter_count'_def;

val _ = translate v1model_direct_meter_construct'_def;

val _ = translate v1model_action_selector_construct'_def;

(* Registers. Their initial contents and out-of-range reads come from the
 * random oracle, which HOL4P4.EXE fixes to the all-false oracle (see README.md) *)
val _ = translate get_oracle_calls_def;
val _ = translate get_oracle_calls_array_def;
val _ = translate v1model_register_construct_inner_def;
val _ = translate register_construct'_def;

val _ = translate v1model_register_read_inner_def;
val _ = translate register_read'_def;

val _ = translate v1model_register_write_inner_def;
val _ = translate register_write'_def;

(* Counter *)
val _ = translate v1model_counter_count_inner_def;
val _ = translate counter_construct'_def;
val _ = translate counter_count'_def;

(* Truncate *)
val _ = translate v1model_truncate'_def;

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
val _ = translate data_bits'_def;
val _ = translate v1model_hash'_def;

(* Checksums *)
val _ = translate payload_bits'_def;
val _ = translate v1model_checksum_data'_def;
Theorem v1model_checksum_data'_side_thm[local]:
 !with_payload ext_obj_map v_map bl. v1model_checksum_data'_side with_payload ext_obj_map v_map bl
Proof
 rw[fetch "-" "v1model_checksum_data'_side_def", fetch "-" "pad_bits_side_def"] >>
 irule arithmeticTheory.LESS_IMP_LESS_OR_EQ >> simp[]
QED
val _ = update_precondition v1model_checksum_data'_side_thm;
val _ = translate v1model_verify_checksum_gen'_def;
val _ = translate v1model_verify_checksum'_def;
val _ = translate v1model_verify_checksum_with_payload'_def;
val _ = translate v1model_update_checksum_gen'_def;
Theorem v1model_update_checksum_gen'_side_thm[local]:
 !with_payload x. v1model_update_checksum_gen'_side with_payload x
Proof
 rw[fetch "-" "v1model_update_checksum_gen'_side_def", fetch "-" "pad_bits_side_def"] >>
 irule arithmeticTheory.LESS_IMP_LESS_OR_EQ >> simp[]
QED
val _ = update_precondition v1model_update_checksum_gen'_side_thm;
val _ = translate v1model_update_checksum'_def;
val _ = translate v1model_update_checksum_with_payload'_def;

val _ = ml_prog_update (close_module NONE);

val _ = export_theory ();
