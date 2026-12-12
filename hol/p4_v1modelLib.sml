structure p4_v1modelLib :> p4_v1modelLib = struct

open HolKernel boolLib bossLib;

open pairSyntax;

open p4Syntax p4_coreLib;

local open p4Theory p4_v1modelTheory in end;

val v1model_arch_ty = ``:v1model_ascope``;

(* Architectural constants *)
(* TODO: Nothing other than enumeration types? *)
val v1model_init_global_scope = ``[]:scope``;

val v1model_init_ext_obj_map = “[]:(num, v1model_sum_v_ext) alist”;

val v1model_init_counter = rhs $ concl $ EVAL “LENGTH ^v1model_init_ext_obj_map”;

val v1model_init_v_map = ``^core_init_v_map:(string, v) alist``;

val v1model_standard_metadata_zeroed_tm = rhs $ concl $ p4_v1modelTheory.v1model_standard_metadata_zeroed_def

(*******************************************)
(* Architectural context (generic externs) *)

val v1model_objectless_map =
 ``[("mark_to_drop", ([("standard_metadata", d_inout)], v1model_mark_to_drop));
    ("verify", ([("condition", d_in); ("err", d_in)], v1model_verify));
    ("verify_checksum", ([("condition", d_in); ("data", d_in); ("checksum", d_in); ("algo", d_none)], v1model_verify_checksum));
    ("update_checksum", ([("condition", d_in); ("data", d_in); ("checksum", d_inout); ("algo", d_none)], v1model_update_checksum));
    ("verify_checksum_with_payload", ([("condition", d_in); ("data", d_in); ("checksum", d_in); ("algo", d_none)], v1model_verify_checksum_with_payload));
    ("update_checksum_with_payload", ([("condition", d_in); ("data", d_in); ("checksum", d_inout); ("algo", d_none)], v1model_update_checksum_with_payload));
    ("hash", ([("result", d_out); ("algo", d_none); ("base", d_in); ("data", d_in); ("max", d_in)], v1model_hash random_oracle));
    ("random", ([("result", d_out); ("lo", d_in); ("hi", d_in)], v1model_random random_oracle));
    ("truncate", ([("length", d_in)], v1model_truncate));
    ("assert", ([("check", d_in)], v1model_assert));
    ("assume", ([("check", d_in)], v1model_assume))]``;

val v1model_packet_in_map =
 ``[("extract", ([("this", d_in); ("headerLvalue", d_out)], v1model_packet_in_extract));
    ("extract_varbit", ([("this", d_in); ("headerLvalue", d_out); ("variableFieldSizeInBits", d_in)], v1model_packet_in_extract_varbit));
    ("lookahead", ([("this", d_in); ("targ1", d_in)], v1model_packet_in_lookahead));
    ("advance", ([("this", d_in); ("bits", d_in)], v1model_packet_in_advance))]``;

val v1model_packet_out_map =
 ``[("emit", ([("this", d_in); ("data", d_in)], v1model_packet_out_emit))]``;

(*************************)
(* Architectural context *)

(* Input function term *)
val v1model_input_f = ``v1model_input_f``;

(* Output function term *)
val v1model_output_f = ``v1model_output_f``;
val v1model_is_drop_port = ``v1model_is_drop_port``;

(* Programmable block input function term *)
val v1model_copyin_pbl = ``v1model_copyin_pbl``;

(* Programmable block output function term *)
val v1model_copyout_pbl = ``v1model_copyout_pbl``;

(* Programmable block output function term *)
val v1model_apply_table_f = ``v1model_apply_table_f``;

val v1model_direct_counter_map =
 ``[("count", ([("this", d_out)], v1model_direct_counter_count))]``;

(* Fixed-function block map, with order_f_tm as the order of multicast copies *)
local
 val order_f_var = mk_var ("order_f", ``:num -> (num # num) list -> (num # num) list``)
 val ffblock_map_tm = ``[("postparser", ffblock_ff v1model_postparser);
                         ("traffic_manager", ffblock_ff (v1model_traffic_manager random_oracle (order_f:num -> (num # num) list -> (num # num) list)));
                         ("next_copy", ffblock_ff (v1model_next_copy random_oracle))]``
in
fun v1model_ffblock_map_gen order_f_tm = subst [order_f_var |-> order_f_tm] ffblock_map_tm
end;

val v1model_ffblock_map = v1model_ffblock_map_gen ``\(i:num) (l:(num # num) list). l``;

val v1model_register_map =
 ``[("read", ([("this", d_in); ("result", d_out); ("index", d_in)], register_read random_oracle));
    ("write", ([("this", d_in); ("index", d_in); ("value", d_in)], register_write))]``;

val v1model_counter_map =
 ``[("count", ([("this", d_in); ("index", d_in)], counter_count))]``;

val v1model_ipsec_crypt_map =
 ``[("decrypt_aes_ctr", ([("this", d_in); ("ipv4", d_inout); ("esp", d_inout); ("standard_metadata", d_inout); ("key", d_in); ("key_hmac", d_in)], ipsec_crypt_decrypt_aes_ctr random_oracle));
    ("encrypt_aes_ctr", ([("this", d_in); ("ipv4", d_inout); ("esp", d_inout); ("key", d_in); ("key_hmac", d_in)], ipsec_crypt_encrypt_aes_ctr random_oracle));
    ("encrypt_null", ([("this", d_in); ("ipv4", d_inout); ("esp", d_inout)], ipsec_crypt_encrypt_null random_oracle));
    ("decrypt_null", ([("this", d_in); ("ipv4", d_inout); ("esp", d_inout); ("standard_metadata", d_inout)], ipsec_crypt_decrypt_null random_oracle))]``;

(* Extern (object) function map *)
val v1model_ext_map =
 ``((^(inst [``:'a`` |-> v1model_arch_ty] core_ext_map))
    ++ [("", (NONE, (^v1model_objectless_map)));
        ("packet_in", (NONE, (^v1model_packet_in_map)));
        ("packet_out", (NONE, (^v1model_packet_out_map)));
        ("direct_counter", (SOME ([("this", d_out); ("type", d_none)], v1model_direct_counter_construct), (^v1model_direct_counter_map)));
        ("direct_meter", (SOME ([("this", d_out); ("type", d_none); ("targ1", d_in)], v1model_direct_meter_construct), []));
        ("action_selector", (SOME ([("this", d_out); ("algorithm", d_none); ("size", d_none); ("outputWidth", d_none)], v1model_action_selector_construct), []));
        ("register", SOME ([("this", d_out); ("size", d_none); ("targ1", d_in)], register_construct random_oracle), (^v1model_register_map));
        ("counter", SOME ([("this", d_out); ("size", d_none); ("type", d_none)], counter_construct), (^v1model_counter_map));
        ("ipsec_crypt", SOME ([("this", d_out)], ipsec_crypt_construct), (^v1model_ipsec_crypt_map))])``;

(* Function map *)
val v1model_func_map = core_func_map;

(*****************)
(* Miscellaneous *)

fun dest_v1model_ascope v1model_ascope =
 let
  val (ext_counter, v1model_ascope') = dest_pair v1model_ascope
  val (ext_obj_map, v1model_ascope'') = dest_pair v1model_ascope'
  val (v_map, v1model_ascope''') = dest_pair v1model_ascope''
  val (ctrl, oracle_index) = dest_pair v1model_ascope'''
 in
  (ext_counter, ext_obj_map, v_map, ctrl, oracle_index)
 end
;

val (v1model_register_construct_inner_tm,  mk_v1model_register_construct_inner, dest_v1model_register_construct_inner, is_v1model_register_construct_inner) =
  syntax_fns4 "p4_v1model" "v1model_register_construct_inner";

val (v1model_register_read_inner_tm,  mk_v1model_register_read_inner, dest_v1model_register_read_inner, is_v1model_register_read_inner) =
  syntax_fns5 "p4_v1model" "v1model_register_read_inner";

val (v1model_register_write_inner_tm,  mk_v1model_register_write_inner, dest_v1model_register_write_inner, is_v1model_register_write_inner) =
  syntax_fns3 "p4_v1model" "v1model_register_write_inner";

val (v1model_update_checksum_inner_tm,  mk_v1model_update_checksum_inner, dest_v1model_update_checksum_inner, is_v1model_update_checksum_inner) =
  syntax_fns1 "p4_v1model" "v1model_update_checksum_inner";

val (v1model_random_inner_tm,  mk_v1model_random_inner, dest_v1model_random_inner, is_v1model_random_inner) =
  syntax_fns5 "p4_v1model" "v1model_random_inner";

(* Kept folded when the import tool runs the constructors *)
val v1model_construct_stop_consts = [v1model_register_construct_inner_tm];

end
