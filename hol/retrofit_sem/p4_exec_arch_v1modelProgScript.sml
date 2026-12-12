open HolKernel boolLib Parse bossLib;

val _ = new_theory "p4_exec_arch_v1modelProg";

open p4Theory p4_auxTheory p4_coreTheory p4_v1modelTheory;
open p4_exec_archTheory p4_exec_arch_v1modelTheory;
open p4_exec_semTheory;
open p4_exec_semProgTheory;

(* CakeML: *)
open preamble ml_translatorLib ml_progLib basisProgTheory;

intLib.deprecate_int();
val _ = (max_print_depth := 100);

val _ = translation_extends "p4_exec_semProg";

(* Translates MEM as the MEMBER of the basis *)
val _ = use_mem_intro := true;

val _ = ml_prog_update (open_module "p4_exec_arch_v1modelProg");

(** V1Model arch implementation **)

(* Architectural state: *)

val _ = translate ascope_lookup_gen_def;
val _ = translate ascope_update_gen_def;
val _ = translate ascope_update_v_map_gen_def;
val _ = translate v1model_ascope_lookup_def;
val _ = translate v1model_ascope_update_def;
val _ = translate v1model_ascope_update_v_map_def;

val _ = translate get_oracle_index_gen_def;
val _ = translate set_oracle_index_gen_def;
val _ = translate v1model_get_oracle_index_def;
val _ = translate v1model_set_oracle_index_def;

val _ = translate v_map_to_scope_def;
val _ = translate oCONS_def;
val _ = translate scope_to_vmap_def;
val _ = translate lookup_obj_def;

(* Architectural functions: *)

val _ = translate reset_ext_obj_map_gen_def;
val _ = translate v1model_draw_fields_def;
val _ = translate v1model_standard_metadata_zeroed_def;
val _ = translate v1model_input_f_def;

val _ = translate reduce_nonout_def;
val _ = translate copyin_pbl_gen_def;
val _ = translate v1model_copyin_pbl_def;

val _ = translate copyout_pbl_gen_def;
val _ = translate v1model_copyout_pbl_def;

val _ = translate v1model_postparser_def;

val _ = translate v1model_is_drop_port_def;
val _ = translate remove_first_def;
val _ = translate is_perm_def;
val _ = translate v1model_mcast_copies_def;
val _ = translate v1model_install_copy_def;
val _ = translate v1model_traffic_manager_def;

val _ = translate v1model_truncate_packet_def;
val _ = translate v1model_output_f_def;
val _ = translate v1model_next_copy_def;

val _ = translate FOLDL_MATCH_def;
val _ = translate FOLDL_MATCH_alt_def;
val _ = translate v1model_largest_wins_def;
val _ = translate apply_table_f_gen_def;
val _ = translate v1model_apply_table_f_def;

(* Extern implementations: *)

val _ = translate v1model_mark_to_drop_def;

val _ = translate verify_gen_def;
val _ = translate v1model_verify_def;

val _ = translate v1model_assert_def;
val _ = translate v1model_assume_def;

val _ = translate v1model_truncate_def;

(* The checksum, hash and random externs. The CRCs of v1model_hash_det are defined over
 * polymorphic words, which the translator does not take: they are translated through
 * the word16 and word32 instances below *)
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
(* The translator does not take an unapplied word_xor, as in the FOLDL of v1model_hash_det *)
Definition xor16_def:
 xor16 (a:word16) b = a ?? b
End
Theorem xor16_thm[local]:
 ($?? : word16 -> word16 -> word16) = xor16
Proof
 rw[FUN_EQ_THM, xor16_def]
QED
val _ = translate xor16_def;
val _ = translate (REWRITE_RULE [xor16_thm] v1model_hash_det_def);
Theorem v1model_hash_det_side_thm[local]:
 !algo bl. v1model_hash_det_side algo bl
Proof
 rw[fetch "-" "v1model_hash_det_side_def", DB.fetch "p4_exec_semProg" "pad_bits_side_def"] >>
 irule arithmeticTheory.LESS_IMP_LESS_OR_EQ >> simp[]
QED
val _ = update_precondition v1model_hash_det_side_thm;
val _ = translate v1model_checksum_data_def;
Theorem v1model_checksum_data_side_thm[local]:
 !with_payload ext_obj_map v_map bl. v1model_checksum_data_side with_payload ext_obj_map v_map bl
Proof
 rw[fetch "-" "v1model_checksum_data_side_def", DB.fetch "p4_exec_semProg" "pad_bits_side_def"] >>
 irule arithmeticTheory.LESS_IMP_LESS_OR_EQ >> simp[]
QED
val _ = update_precondition v1model_checksum_data_side_thm;
val _ = translate v1model_verify_checksum_gen_def;
val _ = translate v1model_verify_checksum_def;
val _ = translate v1model_verify_checksum_with_payload_def;
val _ = translate v1model_update_checksum_inner_def;
val _ = translate v1model_update_checksum_gen_def;
Theorem v1model_update_checksum_gen_side_thm[local]:
 !with_payload x. v1model_update_checksum_gen_side with_payload x
Proof
 rw[fetch "-" "v1model_update_checksum_gen_side_def", DB.fetch "p4_exec_semProg" "pad_bits_side_def"] >>
 irule arithmeticTheory.LESS_IMP_LESS_OR_EQ >> simp[]
QED
val _ = update_precondition v1model_update_checksum_gen_side_thm;
val _ = translate v1model_update_checksum_def;
val _ = translate v1model_update_checksum_with_payload_def;

val _ = translate v1model_hash_inner_def;
val _ = translate v1model_hash_range_def;
val _ = translate v1model_hash_def;
val _ = translate v1model_random_inner_def;
val _ = translate v1model_random_def;

val _ = translate lookup_lval_header_def;
val _ = translate lookup_ascope_gen_def;
val _ = translate size_in_bits_def;
val _ = translate set_bool_def;
val _ = translate set_bit_def;
val _ = translate set_fields_def;
val _ = translate set_header_def;
val _ = translate update_ascope_gen_def;
val _ = translate packet_in_take_def;
val _ = translate packet_in_extract_gen_def;
val _ = translate v1model_packet_in_extract_def;

val _ = translate set_struct_def;
val _ = translate set_v_def;
val _ = translate packet_in_lookahead_gen_def;
val _ = translate v1model_packet_in_lookahead_def;

val _ = translate lookup_lval_bit32_def;
val _ = translate packet_in_advance_gen_def;
val _ = translate v1model_packet_in_advance_def;

(* With a variable instead of a pair pattern as the argument of header_field_bits
 * and struct_member_bits, which the translator needs for mutual recursion *)
Theorem header_fields_bits_alt:
 (header_fields_bits [] = SOME []) /\
 (!h t. header_fields_bits (h::t) =
   case header_field_bits h of
   | SOME bl =>
    (case header_fields_bits t of
     | SOME bl' => SOME (bl++bl')
     | NONE => NONE)
   | NONE => NONE) /\
 (!xv. header_field_bits xv =
   case SND xv of
   | v_bit (bl, n) => SOME bl
   | v_varbit (bl, n) w => SOME bl
   | v_bool b => SOME [b]
   | v_struct x_v_l => header_fields_bits x_v_l
   | _ => NONE)
Proof
rpt strip_tac >> TRY (PairCases_on ‘xv’) >> simp[header_fields_bits_def]
QED
val _ = translate header_fields_bits_alt;
(* The induction obligation of the translator, from the induction theorem of the definition *)
Theorem header_fields_bits_ind_thm[local]:
 header_fields_bits_ind
Proof
 once_rewrite_tac [fetch "-" "header_fields_bits_ind_def"] >> rpt gen_tac >> strip_tac >>
 ho_match_mp_tac p4_coreTheory.header_fields_bits_ind >> rpt strip_tac >>
 first_assum irule >> rw[] >> fs[]
QED
val _ = update_precondition header_fields_bits_ind_thm;

Theorem struct_members_bits_alt:
 (struct_members_bits [] = SOME []) /\
 (!h t. struct_members_bits (h::t) =
   case struct_member_bits h of
   | SOME bl =>
    (case struct_members_bits t of
     | SOME bl' => SOME (bl++bl')
     | NONE => NONE)
   | NONE => NONE) /\
 (!xv. struct_member_bits xv =
   case SND xv of
   | v_header validity x_v_l => if validity then header_fields_bits x_v_l else SOME []
   | v_struct x_v_l => struct_members_bits x_v_l
   | _ => NONE)
Proof
rpt strip_tac >> TRY (PairCases_on ‘xv’) >> simp[struct_members_bits_def]
QED
val _ = translate struct_members_bits_alt;
(* The induction obligation of the translator, from the induction theorem of the definition *)
Theorem struct_members_bits_ind_thm[local]:
 struct_members_bits_ind
Proof
 once_rewrite_tac [fetch "-" "struct_members_bits_ind_def"] >> rpt gen_tac >> strip_tac >>
 ho_match_mp_tac p4_coreTheory.struct_members_bits_ind >> rpt strip_tac >>
 first_assum irule >> rw[] >> fs[]
QED
val _ = update_precondition struct_members_bits_ind_thm;
val _ = translate packet_out_emit_gen_def;
val _ = translate v1model_packet_out_emit_def;

val _ = translate v1model_direct_counter_construct_def;
val _ = translate v1model_direct_counter_count_def;

val _ = translate v1model_direct_meter_construct_def;

val _ = translate v1model_action_selector_construct_def;

val _ = translate get_oracle_calls_array_def;
val _ = translate v1model_register_construct_inner_def;
val _ = translate register_construct_def;

val _ = translate v1model_register_read_inner_def;
val _ = translate register_read_def;

val _ = translate v1model_register_write_inner_def;
val _ = translate register_write_def;

val _ = translate counter_construct_def;
val _ = translate v1model_counter_count_inner_def;
val _ = translate counter_count_def;

val _ = ml_prog_update (close_module NONE);

val _ = export_theory ();
