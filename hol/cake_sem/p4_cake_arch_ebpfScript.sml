open HolKernel boolLib Parse bossLib;

val _ = new_theory "p4_cake_arch_ebpf";

open p4Syntax;
open bitstringSyntax numSyntax pairSyntax;
open p4Theory p4_auxTheory p4_cake_auxTheory p4_cake_auxLib p4_cake_exec_semTheory p4_cake_archTheory;
open p4_coreTheory p4_ebpfTheory;

(* Note that the below have been manually translated using the dictionary mapping strings to words64
 * created using p4_transform_cakeLib *)

val _ = type_abbrev("ebpf_sum_v_ext_cake", “:(core_v_ext_cake, ebpf_v_ext) sum”);

val _ = type_abbrev("ebpf_ctrl_cake", “:(identifier, tbl_cake) alist”);

(* The architectural state type of the eBPF architecture model *)
val _ = type_abbrev("ebpf_ascope_cake", “:(num # ((num, ebpf_sum_v_ext_cake) alist) # ((identifier, v_cake) alist) # ebpf_ctrl_cake)”);

Definition ebpf_ascope_lookup_cake_def:
 ebpf_ascope_lookup_cake (ascope:ebpf_ascope_cake) ext_ref = 
  let ext_obj_map = FST $ SND ascope in
   ALOOKUP ext_obj_map ext_ref
End

Definition ebpf_ascope_update_cake_def:
 ebpf_ascope_update_cake ((counter, ext_obj_map, v_map, ctrl):ebpf_ascope_cake) ext_ref v_ext =
   (counter, AUPDATE ext_obj_map (ext_ref, v_ext), v_map, ctrl)
End

Definition ebpf_ascope_update_v_map_cake_def:
 ebpf_ascope_update_v_map_cake ((counter, ext_obj_map, v_map, ctrl):ebpf_ascope_cake) str v =
   (counter, ext_obj_map, AUPDATE v_map (str, v), ctrl)
End

Definition ebpf_packet_in_extract_cake_def:
 ebpf_packet_in_extract_cake = packet_in_extract_gen_cake ebpf_ascope_lookup_cake ebpf_ascope_update_cake ebpf_ascope_update_v_map_cake
End

Definition ebpf_packet_in_lookahead_cake_def:
 ebpf_packet_in_lookahead_cake = packet_in_lookahead_gen_cake ebpf_ascope_lookup_cake ebpf_ascope_update_v_map_cake
End

Definition ebpf_packet_in_advance_cake_def:
 ebpf_packet_in_advance_cake = packet_in_advance_gen_cake ebpf_ascope_lookup_cake ebpf_ascope_update_cake ebpf_ascope_update_v_map_cake
End

Definition ebpf_packet_out_emit_cake_def:
 ebpf_packet_out_emit_cake = packet_out_emit_gen_cake ebpf_ascope_lookup_cake ebpf_ascope_update_cake
End

Definition ebpf_verify_cake_def:
 (ebpf_verify_cake (ascope:ebpf_ascope_cake, g_scope_list, scope_list) =
  verify_gen_cake ebpf_ascope_update_v_map_cake (ascope, g_scope_list, scope_list))
End

(**********************************************************)
(*                     EXTERN OBJECTS                     *)
(**********************************************************)

(************************)
(* CounterArray methods *)
(************************)

(*************)
(* construct *)

(* Note that the "sparse" flag of the constructor is irrelevant for our representation, so this isn't used here. *)
Definition CounterArray_construct_cake_def:
 (CounterArray_construct_cake (ebpf_ascope, g_scope_list:g_scope_list_cake, scope_list) =
 SOME (ebpf_ascope, scope_list, status_returnv_cake v_bot_cake)
(*
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 75w)) of
  | SOME (v_bit_cake (bl,n)) =>
   let bitstring_list = REPLICATE (v2n bl) ((n2w 0):word32) in
   let ext_obj_map' = AUPDATE ext_obj_map (counter, INR (ebpf_v_ext_counterArray bitstring_list)) in
   (case assign_cake scope_list (v_ext_ref_cake counter) (lval_varname_cake (varn_name_cake 3w)) of
    | SOME scope_list' =>
     SOME ((counter + 1, ext_obj_map', v_map, ctrl), scope_list', status_returnv_cake v_bot_cake)
    | NONE => NONE)
  | _ => NONE
*)
 )
End

(*************)
(* increment *)
(* TODO: Dummy *)
(* Note that this always succeeds: if index is out of range, nothing will be updated *)
Definition update_index_def:
 (update_index _ _ [] = []) /\
 (update_index upd 0 (h::t) = ((upd h)::t)) /\
 (update_index upd (SUC n) (h::t) = (h::(update_index upd n t)))
End
(* TODO: Dummy *)
Definition CounterArray_increment_cake_def:
 (CounterArray_increment_cake (ebpf_ascope, g_scope_list:g_scope_list_cake, scope_list) =
 SOME (ebpf_ascope, scope_list, status_returnv_cake v_bot_cake)
(*
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 3w)) of
  | SOME (v_ext_ref_cake i) =>
   (case ALOOKUP ext_obj_map i of
    | SOME (INR (ebpf_v_ext_counterArray bitstring_list)) =>
     (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 19w)) of
      | SOME (v_bit_cake (bl,n)) =>
       let bitstring_list' = update_index ($word_add (1w:word32)) (v2n bl) bitstring_list in
        SOME ((counter, AUPDATE ext_obj_map (i, INR (ebpf_v_ext_counterArray bitstring_list')), v_map, ctrl), scope_list, status_returnv_cake v_bot_cake)
      | _ => NONE)
    | _ => NONE)
  | _ => NONE
*)
 )
End

(*******)
(* add *)
(* TODO: Dummy *)
Definition CounterArray_add_cake_def:
 (CounterArray_add_cake (ebpf_ascope, g_scope_list:g_scope_list_cake, scope_list) =
 SOME (ebpf_ascope, scope_list, status_returnv_cake v_bot_cake)
(*
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 3w)) of
  | SOME (v_ext_ref_cake i) =>
   (case ALOOKUP ext_obj_map i of
    | SOME (INR (ebpf_v_ext_counterArray bitstring_list)) =>
     (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 19w)) of
      | SOME (v_bit_cake (bl,n)) =>
       (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 20w)) of
        | SOME (v_bit_cake (bl',n')) =>
         let bitstring_list' = update_index ($word_add ((v2w bl'):word32)) (v2n bl) bitstring_list in
          SOME ((counter, AUPDATE ext_obj_map (i, INR (ebpf_v_ext_counterArray bitstring_list')), v_map, ctrl), scope_list, status_returnv_cake v_bot_cake)
        | _ => NONE)
      | _ => NONE)
    | _ => NONE)
  | _ => NONE
*)
 )
End

(**********************************************************)
(*                     MODEL-SPECIFIC                     *)
(**********************************************************)

(* TODO: This should also arbitrate between different ports, taking a list of lists of input *)

(* The first 14 bytes are always the Eth-II header.
 * The last 4 bytes are always the CRC checksum.
 * In between these is the IPv4 payload. The first 16 bytes
 * of this are mandatory fields. Depending on the IHL header
 * field, 0-46 bytes of option field follows. *)
(* NOTE: "b" renamed to "b_in" *)
(* TODO: Note that this also resets parseError to 0 *)
Definition ebpf_input_f_cake_def:
 (ebpf_input_f_cake n (io_list:in_out_list_cake, (counter, ext_obj_map, v_map, ctrl):ebpf_ascope_cake) =
  case io_list of
  | [] => NONE
  | ((bl,p)::t) =>
   (* As ebpf_input_f: the extern objects constructed before the first packet (those
    * with index below n) persist, and the packet and its copy are 0 and 1 *)
   let ext_obj_map' = AUPDATE_LIST (FILTER (\ (k, v_ext). k < n) ext_obj_map)
                                   [(0, INL (core_v_ext_packet_cake bl));
                                    (1, INL (core_v_ext_packet_cake bl))] in
   let v_map' = AUPDATE_LIST v_map [(^(get_id "packet"), v_ext_ref_cake 0);
                                    (^(get_id "packet_copy"), v_ext_ref_cake 1);
                                    (^(get_id "inCtrl"), v_struct_cake [(^(get_id "inputPort"),v_bit_cake ((fixwidth 32 $ n2v p, 32)))]);
                                    (^(get_id "parseError"), v_bit_cake (fixwidth 32 (n2v 0), 32));
                                    (^(get_id "parser_rejected"), v_bool_cake F)] in
     SOME (t, (n, ext_obj_map', v_map', ctrl):ebpf_ascope_cake))
End
(*
Definition ebpf_input_f_def:
 (ebpf_input_f tau_uninit_v (io_list:in_out_list, (counter, ext_obj_map, v_map, ctrl):ebpf_ascope) =
  case io_list of
  | [] => NONE
  | ((bl,p)::t) =>
   let ext_obj_map' = AUPDATE_LIST ext_obj_map [(counter, INL (core_v_ext_packet bl));
                                                (counter+1, INL (core_v_ext_packet bl))] in
   (* TODO: Slightly vestigial from the VSS model:
    * needed to remember port when packet is accepted. Change to a more elegant solution later *)
   let v_map' = AUPDATE_LIST v_map [("packet", v_ext_ref counter);
                                    ("packet_copy", v_ext_ref counter+1);
                                    ("headers", tau_uninit_v);
                                    ("accept", v_bit ([F], 1));
                                    ("inCtrl", v_struct [("inputPort",v_bit (w4 (n2w p)))]);
                                    ("parseError", v_bit (fixwidth 32 (n2v 0), 32))] in
    SOME (t, (counter, ext_obj_map', v_map', ctrl):ebpf_ascope)
    | _ => NONE)
End
*)

Definition ebpf_reduce_nonout_cake_def:
 (ebpf_reduce_nonout_cake ([], elist, v_map) = SOME []) /\
 (ebpf_reduce_nonout_cake (d::dlist, e::elist, v_map) =
  if is_d_out d
  then oCONS (e, ebpf_reduce_nonout_cake (dlist, elist, v_map))
  else
   (case e of
    | (e_var_cake (varn_name_cake x)) =>
     (case ALOOKUP v_map x of
      | SOME v =>
       if is_d_in d
       then oCONS (e_v_cake v, ebpf_reduce_nonout_cake (dlist, elist, v_map))
       else oCONS (e_v_cake (init_out_v_cake v), ebpf_reduce_nonout_cake (dlist, elist, v_map))       
      | _ => NONE)
    | _ => NONE)) /\
 (ebpf_reduce_nonout_cake (_, _, v_map) = NONE)
End

(* TODO: Since the same thing should be initialised
 *       for all known architectures, maybe it should be made a
 *       architecture-generic (core) function? *)
Definition ebpf_copyin_pbl_cake_def:
 ebpf_copyin_pbl_cake (xlist, dlist, elist, (counter, ext_obj_map, v_map, ctrl):ebpf_ascope_cake) =
  case ebpf_reduce_nonout_cake (dlist, elist, v_map) of
  | SOME elist' =>
   copyin_cake xlist dlist elist' [v_map_to_scope_cake v_map] [ [] ]
  | NONE => NONE
End

(* TODO: Does anything need to be looked up for this function? *)
(* Note that this re-uses the copyout function intended for P4 functions *)
Definition ebpf_copyout_pbl_cake_def:
 ebpf_copyout_pbl_cake (g_scope_list, (counter, ext_obj_map, v_map, ctrl):ebpf_ascope_cake, dlist, xlist, (status:status_cake)) =
  case copyout_pbl_gen_cake xlist dlist g_scope_list v_map of
  | SOME [v_map_scope] =>
   (case scope_to_vmap_cake v_map_scope of
    | SOME v_map' =>
     (* A parser reject is recorded, as in ebpf_copyout_pbl *)
     if status = status_trans_cake ^(get_id "reject")
     then SOME ((counter, ext_obj_map, AUPDATE v_map' (^(get_id "parser_rejected"), v_bool_cake T), ctrl):ebpf_ascope_cake)
     else SOME ((counter, ext_obj_map, v_map', ctrl):ebpf_ascope_cake)
    | NONE => NONE)
  | _ => NONE
End

Definition ebpf_lookup_obj_cake_def:
 ebpf_lookup_obj_cake ext_obj_map v_map k =
  case ALOOKUP v_map k of
  | SOME (v_ext_ref_cake i) =>
   ALOOKUP ext_obj_map i
  | _ => NONE
End

Definition ebpf_inputPort_to_num_cake_def:
 ebpf_inputPort_to_num_cake fields =
  case fields of
  | [(key, value)] =>
   (case value of
    | v_bit_cake bitv =>
     SOME (v2n $ FST bitv)
    | _ => NONE)
  | _ => NONE
End

(* TODO: Outsource obtaining the output port to an external function? *)
(* This will also look up the value of "pass" and only output a packet if it is true *)
Definition ebpf_output_f_cake_def:
 ebpf_output_f_cake (in_out_list:in_out_list_cake, (counter, ext_obj_map, v_map, ctrl):ebpf_ascope_cake) =
 (* A packet rejected by the parser is dropped, as by ebpf_parser_reject, which is the
  * identity in the CakeML-adjusted model since a fixed-function block here cannot skip
  * the blocks that follow it *)
 case ALOOKUP v_map ^(get_id "parser_rejected") of
 | SOME (v_bool_cake T) => SOME (in_out_list, (counter, ext_obj_map, v_map, ctrl))
 | _ =>
  case ALOOKUP v_map ^(get_id "accept") of
  | SOME (v_bool_cake T) =>
   (case ebpf_lookup_obj_cake ext_obj_map v_map ^(get_id "packet_copy") of
    | SOME (INL (core_v_ext_packet_cake bl)) =>
     (case ALOOKUP v_map ^(get_id "inCtrl") of
      | SOME (v_struct_cake fields) =>
       (case ebpf_inputPort_to_num_cake fields of
        | SOME port =>
         SOME (in_out_list++[(bl, port)], (counter, ext_obj_map, v_map, ctrl))
        | NONE => NONE)
      | _ => NONE)
    | _ => NONE)
  | SOME (v_bool_cake F) => SOME (in_out_list, (counter, ext_obj_map, v_map, ctrl))
  | _ => NONE
End

val ebpf_apply_table_f_cake_def =
 if matching_optimization
 then Define ‘ebpf_apply_table_f_cake = T’
 else
  Define
 ‘ebpf_apply_table_f_cake (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):ebpf_ascope_cake) =
  (* TODO: Note that this function could do other stuff here depending on table name.
   *       Ideally, one could make a general, not hard-coded, solution for this *)
  case ALOOKUP ctrl x of
   | SOME table =>
    (case vl_of_el_cake e_l of
     | SOME v_l =>
      (case table of
         tbl_impl_cake f => SOME $ f $ v_l
       | tbl_regular_cake tbl =>
        (* Largest priority wins *)
        SOME (FST $ FOLDL_MATCH_cake v_l ((x', e_l'), NONE) tbl))
     | NONE => NONE)
   | NONE => NONE’
;

val ebpf_apply_table_f_cake_words_def =
 if matching_optimization
 then Define
 ‘ebpf_apply_table_f_cake_words (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):ebpf_ascope_cake) =
  (* TODO: Note that this function could do other stuff here depending on table name.
   *       Ideally, one could make a general, not hard-coded, solution for this *)
  case ALOOKUP ctrl x of
   | SOME table =>
    (case e_list_to_word64s_list e_l of
     | SOME w_l =>
      (case table of
         tbl_impl_cake f => SOME $ f $ w_l
       | tbl_regular_cake tbl =>
        (* TODO: Largest priority wins (like for P4Runtime) is hard-coded *)
        SOME (FST $ FOLDL_MATCH_cake_words w_l ((x', e_l'), NONE) tbl))
     | NONE => NONE)
   | NONE => NONE’
 else Define ‘ebpf_apply_table_f_cake_words = T’
;

val _ = export_theory ();
