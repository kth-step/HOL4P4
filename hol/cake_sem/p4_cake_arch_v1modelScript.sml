open HolKernel boolLib Parse bossLib;

val _ = new_theory "p4_cake_arch_v1model";

open p4Syntax;
open bitstringSyntax numSyntax pairSyntax;
open p4Theory p4_auxTheory p4_cake_auxTheory p4_cake_auxLib p4_cake_exec_semTheory p4_cake_archTheory;
open p4_coreTheory p4_v1modelTheory;

(* Note that the below have been manually translated using the dictionary mapping strings to words64
 * created using p4_transform_cakeLib *)

val CONTROL_PLANE_API = 0;

val _ = type_abbrev("v1model_sum_v_ext_cake", “:(core_v_ext_cake, v1model_v_ext) sum”);

Type v1model_ctrl_cake = “:(identifier, tbl_cake) alist”;

Type v1model_ascope_cake = “:(num # ((num, v1model_sum_v_ext_cake) alist) # ((identifier, v_cake) alist) # v1model_ctrl_cake)”;

Definition v1model_ascope_lookup_cake_def:
 v1model_ascope_lookup_cake (ascope:v1model_ascope_cake) ext_ref = 
  let ext_obj_map = FST $ SND ascope in
   ALOOKUP ext_obj_map ext_ref
End

Definition v1model_ascope_update_cake_def:
 v1model_ascope_update_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) ext_ref v_ext =
   (counter, AUPDATE ext_obj_map (ext_ref, v_ext), v_map, ctrl)
End

Definition v1model_ascope_update_v_map_cake_def:
 v1model_ascope_update_v_map_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) str v =
   (counter, ext_obj_map, AUPDATE v_map (str, v), ctrl)
End

Definition v1model_ascope_of_conc_state_cake_def:
 v1model_ascope_of_conc_state_cake (io1,io2,(ascope:v1model_ascope_cake)) =
  ascope
End

Definition v1model_ascope_read_ext_obj_cake_def:
 v1model_ascope_read_ext_obj_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) vname =
  case ALOOKUP v_map vname of
  | SOME (v_ext_ref_cake n) =>
   ALOOKUP ext_obj_map n
  | _ => NONE
End

Definition v1model_postparser_cake_def:
 v1model_postparser_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
  (case ALOOKUP v_map ^(get_id "b") of
   | SOME (v_ext_ref_cake i) =>
    (case ALOOKUP ext_obj_map i of
     | SOME (INL (core_v_ext_packet_cake bl)) =>
      (case ALOOKUP v_map ^(get_id "b_temp") of
       | SOME (v_ext_ref_cake i') =>
        (case ALOOKUP v_map ^(get_id "parsedHdr") of
         | SOME v =>
          let v_map' = p4$AUPDATE v_map (^(get_id "hdr"), v) in
           (case ALOOKUP v_map ^(get_id "parseError") of
            | SOME v' =>
             (case assign_cake [v_map_to_scope_cake v_map'] v' (lval_field_cake (lval_varname_cake (varn_name_cake ^(get_id "standard_metadata"))) ^(get_id "parser_error")) of
              | SOME [v_map_scope] =>
               (case scope_to_vmap_cake v_map_scope of
                | SOME v_map'' =>
                 let v_map''' = p4$AUPDATE v_map'' (^(get_id "parseError"), v_bit_cake (fixwidth 32 (n2v 0), 32)) in
                 let (counter', ext_obj_map', v_map'''', ctrl') = (v1model_ascope_update_cake (counter, ext_obj_map, v_map''', ctrl) i' (INL (core_v_ext_packet_cake bl))) in
   SOME (v1model_ascope_update_cake (counter', ext_obj_map', v_map'''', ctrl') i (INL (core_v_ext_packet_cake [])))
                | NONE => NONE)
              | _ => NONE)
            | NONE => NONE)
         | _ => NONE)
       | _ => NONE)
     | _ => NONE)
   | _ => NONE)
End

Definition v1model_preingress_cake_def:
 v1model_preingress_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
  case ALOOKUP v_map ^(get_id "checksum_error") of
   | SOME v =>
    (case assign_cake [v_map_to_scope_cake v_map] v (lval_field_cake (lval_varname_cake (varn_name_cake ^(get_id "standard_metadata"))) ^(get_id "checksum_error")) of
     | SOME [v_map_scope] =>
      (case scope_to_vmap_cake v_map_scope of
       | SOME v_map' =>
        SOME (counter, ext_obj_map, v_map', ctrl)
       | NONE => NONE)
     | _ => NONE)
   | NONE => NONE
End

(* Unicast part of the traffic manager of p4_v1model (v1model_traffic_manager), run
 * between ingress and egress: the packet leaves on egress_spec. Multicast and the
 * timestamps and queue metadata are not modelled here *)
Definition v1model_traffic_manager_cake_def:
 v1model_traffic_manager_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
  case ALOOKUP v_map ^(get_id "standard_metadata") of
  | SOME (v_struct_cake fields) =>
   (case ALOOKUP fields ^(get_id "egress_spec") of
    | SOME (v_bit_cake spec) =>
     SOME (counter, ext_obj_map, p4$AUPDATE v_map (^(get_id "standard_metadata"), v_struct_cake (p4$AUPDATE fields (^(get_id "egress_port"), v_bit_cake spec))), ctrl)
    | _ => NONE)
  | _ => NONE
End

(* Without multicast there are no further copies to output after the deparser *)
Definition v1model_next_copy_cake_def:
 v1model_next_copy_cake (ascope:v1model_ascope_cake) = SOME ascope
End

val (v_bit_cake_tm, mk_v_bit_cake, dest_v_bit_cake, is_v_bit_cake) =
  syntax_fns1 "p4_cake_exec_sem" "v_bit_cake";

fun mk_v_bitii' (num, width) =
 let
  val width_tm = term_of_int width
 in
  mk_v_bit_cake $ mk_pair (mk_fixwidth (width_tm, mk_n2v $ term_of_int num), width_tm)
 end
;

val v1model_standard_metadata_zeroed' =
 let
  val id_list =
   if identifier = “:string”
   then
    [``"ingress_port"``,
     ``"egress_spec"``,
     ``"egress_port"``,
     ``"instance_type"``,
     ``"packet_length"``,
     ``"enq_timestamp"``,
     ``"enq_qdepth"``,
     ``"deq_timedelta"``,
     ``"deq_qdepth"``,
     ``"ingress_global_timestamp"``,
     ``"egress_global_timestamp"``,
     ``"mcast_grp"``,
     ``"egress_rid"``,
     ``"checksum_error"``,
     ``"parser_error"``,
     ``"priority"``]
   else if wordsSyntax.is_word_type identifier
   then
    [“22w:identifier”,
     “23w:identifier”,
     “24w:identifier”,
     “25w:identifier”,
     “26w:identifier”,
     “27w:identifier”,
     “28w:identifier”,
     “29w:identifier”,
     “30w:identifier”,
     “31w:identifier”,
     “32w:identifier”,
     “33w:identifier”,
     “34w:identifier”,
     “35w:identifier”,
     “36w:identifier”,
     “37w:identifier”]
    else raise (mk_HOL_ERR "p4_cake_arch_v1modelScript" "v1model_standard_metadata_zeroed'" ("identifier type not supported:"^(type_to_string identifier)))

   val v_list =
    [mk_v_bitii' (0, 9),
     mk_v_bitii' (0, 9),
     mk_v_bitii' (0, 9),
     mk_v_bitii' (0, 32),
     mk_v_bitii' (0, 32),
     mk_v_bitii' (0, 32),
     mk_v_bitii' (0, 19),
     mk_v_bitii' (0, 32),
     mk_v_bitii' (0, 19),
     mk_v_bitii' (0, 48),
     mk_v_bitii' (0, 48),
     mk_v_bitii' (0, 16),
     mk_v_bitii' (0, 16),
     mk_v_bitii' (0, 1),
     mk_v_bitii' (0, 32),
     mk_v_bitii' (0, 3)]
 in
  listSyntax.mk_list (map pairSyntax.mk_pair $ zip id_list v_list, “:(identifier # v_cake)”)
 end
;

(* Packets are byte lists with io_optimization, otherwise bit lists *)
val io_unit_tm = if io_optimization then “1:num” else “8:num”;

Definition v1model_input_f_cake_def:
 (v1model_input_f_cake n (tau1_uninit_v,tau2_uninit_v) (io_list:in_out_list_cake, (counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
  case io_list of
  | [] => NONE
  | ((byte_list,p)::t) =>
   (* As v1model_input_f: the extern objects constructed before the first packet
    * (those with index below n, such as registers) persist between packets, and
    * the packet and its copy get the next two indices *)
   let ext_obj_map' = AUPDATE_LIST (FILTER (\ (k, v_ext). k < n) ext_obj_map)
                                   [(n, INL (core_v_ext_packet_cake byte_list));
                                    (n+1, INL (core_v_ext_packet_cake []))] in
   let counter' = n+2 in
   (* TODO: Currently, no garbage collection in v_map is needed. As v1model_input_f,
    * this removes the length that truncate set for the previous packet *)
   let v_map' = AUPDATE_LIST (FILTER (\ (k, v). k <> ^(get_id "truncate_length")) v_map)
                                   [(^(get_id "b"), v_ext_ref_cake n);
                                    (^(get_id "b_temp"), v_ext_ref_cake (n+1));
                                    (^(get_id "standard_metadata"), v_struct_cake (p4$AUPDATE (p4$AUPDATE (^v1model_standard_metadata_zeroed') (^(get_id "ingress_port"), (v_bit_cake (fixwidth 9 $ n2v p, 9) ) )) (^(get_id "packet_length"), v_bit_cake (fixwidth 32 $ n2v ((LENGTH byte_list) DIV ^io_unit_tm), 32))));
                                    (^(get_id "parsedHdr"), tau1_uninit_v);
                                    (^(get_id "hdr"), tau1_uninit_v);
                                    (^(get_id "meta"), tau2_uninit_v);
                                    (^(get_id "checksum_error"), v_bit_cake ([F], 1))] in
    SOME (t, (counter', ext_obj_map', v_map', ctrl):v1model_ascope_cake))
End

Definition v1model_reduce_nonout_cake_def:
 (v1model_reduce_nonout_cake ([], elist:e_cake list, v_map) =
  SOME []
 ) /\
 (v1model_reduce_nonout_cake (d::dlist, e::elist, v_map) =
  if is_d_out d
  then oCONS (e, v1model_reduce_nonout_cake (dlist, elist, v_map))
  else
   (case e of
    | (e_var_cake (varn_name_cake x)) =>
     (case ALOOKUP v_map x of
      | SOME v =>
       if is_d_in d
       then oCONS (e_v_cake v, v1model_reduce_nonout_cake (dlist, elist, v_map))
       else oCONS (e_v_cake (init_out_v_cake v), v1model_reduce_nonout_cake (dlist, elist, v_map))       
      | _ => NONE)
    | _ => NONE)) /\
 (v1model_reduce_nonout_cake (_, _, v_map) = NONE)
End

Definition v1model_lookup_obj_cake_def:
 v1model_lookup_obj_cake ext_obj_map v_map k =
  case ALOOKUP v_map k of
  | SOME (v_ext_ref_cake i) =>
   ALOOKUP ext_obj_map i
  | _ => NONE
End

(* As v1model_truncate_packet: the smallest length requested by truncate, in bytes, cuts the output *)
Definition v1model_truncate_packet_cake_def:
 v1model_truncate_packet_cake v_map (packet:io_type) =
  case ALOOKUP v_map ^(get_id "truncate_length") of
  | SOME (v_bit_cake (len_bl, n)) => TAKE (^io_unit_tm * v2n len_bl) packet
  | _ => packet
End

Definition v1model_output_f_cake_def:
 v1model_output_f_cake (in_out_list:in_out_list_cake, (counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
  (case v1model_lookup_obj_cake ext_obj_map v_map ^(get_id "b") of
   | SOME (INL (core_v_ext_packet_cake byte_list)) =>
    (case v1model_lookup_obj_cake ext_obj_map v_map ^(get_id "b_temp") of
     | SOME (INL (core_v_ext_packet_cake byte_list')) =>
      (case ALOOKUP v_map ^(get_id "standard_metadata") of
       | SOME (v_struct_cake struct) =>
        (case ALOOKUP struct ^(get_id "egress_spec") of
         | SOME (v_bit_cake (port_bl, n)) =>
          SOME (in_out_list++(if v1model_is_drop_port port_bl then [] else [(v1model_truncate_packet_cake v_map (byte_list++byte_list'), v2n port_bl)]), (counter, ext_obj_map, v_map, ctrl))
         | _ => NONE)
       | _ => NONE)
     | _ => NONE)
   | _ => NONE)
End  

(* Uses the above and copyin_cake *)
Definition v1model_copyin_pbl_cake_def:
 v1model_copyin_pbl_cake (xlist, dlist, elist, (counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
  case v1model_reduce_nonout_cake (dlist, elist, v_map) of
  | SOME elist' =>
   (case copyin_cake xlist dlist elist' [v_map_to_scope_cake v_map] [ [] ] of
    | SOME scope =>
     SOME scope
    | NONE => NONE)
  | NONE => NONE
End

(*
(* Uses update_return_frame_cake *)
Definition copyout_pbl_gen_cake_def:
 copyout_pbl_gen_cake xlist dlist g_scope_list v_map =
  let v_map_scope = v_map_to_scope_cake v_map in
   update_return_frame_cake xlist dlist [v_map_scope] g_scope_list
End
*)

(* Uses the above *)
Definition v1model_copyout_pbl_cake_def:
 v1model_copyout_pbl_cake (g_scope_list, (counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake, dlist, xlist, (status:status_cake)) =
  case copyout_pbl_gen_cake xlist dlist g_scope_list v_map of
  | SOME [v_map_scope] =>
   (case scope_to_vmap_cake v_map_scope of
    | SOME v_map' => SOME ((counter, ext_obj_map, v_map', ctrl):v1model_ascope_cake)
    | NONE => NONE)
  | _ => NONE
End
(* TODO: Why both v1model_apply_table_f_cake and v1model_apply_table_f_cake_words? *)
val v1model_apply_table_f_cake_def =
 if matching_optimization
 then Define ‘v1model_apply_table_f_cake = T’
 else if CONTROL_PLANE_API = 0
 then xDefine "v1model_apply_table_f_cake"
  ‘v1model_apply_table_f_cake (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
    (* TODO: Note that this function could do other stuff here depending on table name.
     *       Ideally, one could make a general, not hard-coded, solution for this *)
    case ALOOKUP ctrl x of
     | SOME table =>
      (case vl_of_el_cake e_l of
       | SOME v_l =>
        (case table of
           tbl_impl_cake f => SOME $ f $ v_l
         | tbl_regular_cake tbl =>
           if (MEM mk_lpm mk_list)
           then
            (* Largest priority wins (like for P4Runtime API - should be equivalent to TDI
             * for tables that contain at most one LPM key, with others exact) *)
            SOME (FST $ FOLDL_MATCH_cake v_l ((x', e_l'), NONE) tbl)
           else
            (* Smallest priority wins (like for TDI) *)
            SOME (FST $ FOLDL_MATCH_alt_cake v_l ((x', e_l'), NONE) (1:num) tbl))
       | NONE => NONE)
     | NONE => NONE’
 else xDefine "v1model_apply_table_f_cake"
  ‘v1model_apply_table_f_cake (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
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
     | NONE => NONE’;

val v1model_apply_table_f_cake_words_def =
 if matching_optimization
 then if CONTROL_PLANE_API = 0
 then xDefine "v1model_apply_table_f_cake_words"
  ‘v1model_apply_table_f_cake_words (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
    (* TODO: Note that this function could do other stuff here depending on table name.
     *       Ideally, one could make a general, not hard-coded, solution for this *)
    case ALOOKUP ctrl x of
     | SOME table =>       
      (case e_list_to_word64s_list e_l of
       | SOME w_l =>
        (case table of
           tbl_impl_cake f => SOME $ f $ w_l
         | tbl_regular_cake tbl =>
           if (MEM mk_lpm mk_list)
           then
            (* Largest priority wins (like for P4Runtime API - should be equivalent to TDI
             * for tables that contain at most one LPM key, with others exact) *)
            SOME (FST $ FOLDL_MATCH_cake_words w_l ((x', e_l'), NONE) tbl)
           else
            (* Smallest priority wins (like for TDI) *)
            SOME (FST $ FOLDL_MATCH_alt_cake_words w_l ((x', e_l'), NONE) (1:num) tbl))
       | NONE => NONE)
     | NONE => NONE’
 else xDefine "v1model_apply_table_f_cake_words"
  ‘v1model_apply_table_f_cake_words (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
    (* TODO: Note that this function could do other stuff here depending on table name.
     *       Ideally, one could make a general, not hard-coded, solution for this *)
    case ALOOKUP ctrl x of
     | SOME table =>
      (case e_list_to_word64s_list e_l of
       | SOME w_l =>
        (case table of
           tbl_impl_cake f => SOME $ f $ w_l
         | tbl_regular_cake tbl =>
          (* Largest priority wins *)
          SOME (FST $ FOLDL_MATCH_cake_words w_l ((x', e_l'), NONE) table))
       | NONE => NONE)
     | NONE => NONE’
 else Define ‘v1model_apply_table_f_cake_words = T’;

(* OLD:
val v1model_apply_table_f_cake_def =
 if CONTROL_PLANE_API = 0
 then xDefine "v1model_apply_table_f_cake"
  ‘v1model_apply_table_f_cake (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
    (* TODO: Note that this function could do other stuff here depending on table name.
     *       Ideally, one could make a general, not hard-coded, solution for this *)
    case ALOOKUP ctrl x of
     | SOME table =>
      if (MEM mk_lpm mk_list)
      then
       (* Largest priority wins (like for P4Runtime API - should be equivalent to TDI
        * for tables that contain at most one LPM key, with others exact) *)
       SOME (FST $ FOLDL_MATCH e_l ((x', e_l'), NONE) table)
      else
       (* Smallest priority wins (like for TDI) *)
       SOME (FST $ FOLDL_MATCH_alt e_l ((x', e_l'), NONE) (1:num) table)
     | NONE => NONE’
 else xDefine "v1model_apply_table_f_cake"
  ‘v1model_apply_table_f_cake (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake) =
    (* TODO: Note that this function could do other stuff here depending on table name.
     *       Ideally, one could make a general, not hard-coded, solution for this *)
    case ALOOKUP ctrl x of
     | SOME table =>
      (* Largest priority wins *)
      SOME (FST $ FOLDL_MATCH e_l ((x', e_l'), NONE) table)
     | NONE => NONE’;
*)

(** Implementations **)

(*
Definition v1model_packet_in_extract_cake_def:
 v1model_packet_in_extract_cake (ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 3w)) of
  | SOME (v_ext_ref_cake i) =>
   (case lookup_lval_header_cake scope_list (lval_varname_cake (varn_name_cake 4w)) of
    | SOME (valid_bit, x_v_l) =>
     (case v1model_ascope_lookup_cake ascope i of
      | SOME ((INL (core_v_ext_packet packet_in_bl)):(core_v_ext, v1model_v_ext) sum) =>
       (case size_in_bits_cake (v_header_cake valid_bit x_v_l) of
        | SOME size =>
         if size <= LENGTH packet_in_bl
         then
          (case set_header_cake x_v_l packet_in_bl of
           | SOME header =>
            (case assign_cake scope_list header (lval_varname_cake (varn_name_cake 4w)) of
             | SOME scope_list' =>
              SOME (v1model_ascope_update_cake ascope i ((INL (core_v_ext_packet (DROP size packet_in_bl))):(core_v_ext, v1model_v_ext) sum), scope_list', status_returnv_cake v_bot_cake)
             | NONE => NONE)
           | NONE => NONE)
         else
          (* NOTE: Specific serialisation of errors is assumed here - "PacketTooShort" -> 1 *)
          SOME (v1model_ascope_update_v_map_cake (v1model_ascope_update_cake ascope i ((INL (core_v_ext_packet [])):(core_v_ext, v1model_v_ext) sum)) (0w:identifier) (v_bit_cake (fixwidth 32 (n2v 1), 32)), scope_list, status_trans_cake 40w)
        | NONE => NONE)
       | _ => NONE)
    | NONE => NONE)
  | _ => NONE
End
*)
Definition v1model_packet_in_extract_cake_def:
 v1model_packet_in_extract_cake = packet_in_extract_gen_cake v1model_ascope_lookup_cake v1model_ascope_update_cake v1model_ascope_update_v_map_cake
End

(*
Definition v1model_packet_in_lookahead_cake_def:
 (v1model_packet_in_lookahead_cake (ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 3w)) of
  | SOME (v_ext_ref_cake i) =>
   (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 5w)) of
    | SOME dummy_v =>
     (case v1model_ascope_lookup_cake ascope i of
      | SOME ((INL (core_v_ext_packet packet_in_bl)):(core_v_ext, v1model_v_ext) sum) =>
       (case size_in_bits_cake dummy_v of
        | SOME size =>
         if size <= LENGTH packet_in_bl
         then
          (case set_v_cake dummy_v packet_in_bl of
           | SOME v =>
            SOME (ascope, scope_list, status_returnv_cake v)
           | NONE => NONE)
         else
          (* NOTE: Specific serialisation of errors is assumed here - "PacketTooShort" -> 1 *)
          SOME (v1model_ascope_update_v_map_cake ascope (0w:identifier) (v_bit_cake (fixwidth 32 (n2v 1), 32)), scope_list, status_trans_cake 40w)
        | NONE => NONE)
       | _ => NONE)
    | NONE => NONE)
  | _ => NONE
 )
End
*)
Definition v1model_packet_in_lookahead_cake_def:
 v1model_packet_in_lookahead_cake = packet_in_lookahead_gen_cake v1model_ascope_lookup_cake v1model_ascope_update_v_map_cake
End

(*
Definition v1model_packet_in_advance_cake_def:
 (v1model_packet_in_advance_cake (ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 3w)) of
  | SOME (v_ext_ref_cake i) =>
   (case lookup_lval_bit32_cake scope_list (lval_varname_cake (varn_name_cake 6w)) of
    | SOME n_bits =>
     (case v1model_ascope_lookup_cake ascope i of
      | SOME ((INL (core_v_ext_packet packet_in_bl)):(core_v_ext, v1model_v_ext) sum) =>
       if n_bits <= LENGTH packet_in_bl
       then
        SOME (v1model_ascope_update_cake ascope i ((INL (core_v_ext_packet (DROP n_bits packet_in_bl))):(core_v_ext, v1model_v_ext) sum), scope_list, status_returnv_cake v_bot_cake)
       else
        (* NOTE: Serialisation of errors is assumed here - "PacketTooShort" -> 1 *)
        SOME (v1model_ascope_update_v_map_cake ascope (0w:identifier) (v_bit_cake (fixwidth 32 (n2v 1), 32)), scope_list, status_trans_cake 40w)
       | _ => NONE)
    | NONE => NONE)
  | _ => NONE
 )
End
*)
Definition v1model_packet_in_advance_cake_def:
 v1model_packet_in_advance_cake = packet_in_advance_gen_cake v1model_ascope_lookup_cake v1model_ascope_update_cake v1model_ascope_update_v_map_cake
End

(*
Definition v1model_packet_out_emit_cake_def:
 (v1model_packet_out_emit_cake (ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 3w)) of
  | SOME (v_ext_ref_cake i) =>
   (case v1model_ascope_lookup_cake ascope i of
    | SOME (INL (core_v_ext_packet packet_out_bl)) =>
     (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 7w)) of
      | SOME (v_header_cake F x_v_l) => SOME (ascope, scope_list, status_returnv_cake v_bot_cake)
      | SOME (v_header_cake T x_v_l) =>
       (case flatten_v_l_cake (MAP SND x_v_l) of
        | SOME bl =>
         SOME (v1model_ascope_update_cake ascope i ((INL (core_v_ext_packet (packet_out_bl++bl))):(core_v_ext, v1model_v_ext) sum), scope_list, status_returnv_cake v_bot_cake)
        | NONE => NONE)
      | SOME (v_struct_cake x_v_l) =>
       (case flatten_v_l_cake (MAP SND x_v_l) of
        | SOME bl =>
         SOME (v1model_ascope_update_cake ascope i ((INL (core_v_ext_packet (packet_out_bl++bl))):(core_v_ext, v1model_v_ext) sum), scope_list, status_returnv_cake v_bot_cake)
        | NONE => NONE)
      | SOME _ => NONE
      | NONE => NONE)
    | _ => NONE)
  | _ => NONE
 )
End
*)
Definition v1model_packet_out_emit_cake_def:
 v1model_packet_out_emit_cake = packet_out_emit_gen_cake v1model_ascope_lookup_cake v1model_ascope_update_cake
End

(*
Definition v1model_verify_cake_def:
 (v1model_verify_cake (ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 2w)) of
  | SOME (v_bool_cake T) =>
   SOME (ascope, scope_list, status_returnv_cake v_bot_cake)
  | SOME (v_bool_cake F) =>
   (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake 1w)) of
    | SOME (v_bit_cake bitv) =>
     SOME (v1model_ascope_update_v_map_cake ascope (0w:identifier) (v_bit_cake bitv), scope_list, status_trans_cake 40w)
    | _ => NONE)
  | _ => NONE
 )
End
*)
Definition v1model_verify_cake_def:
 (v1model_verify_cake (ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  verify_gen_cake v1model_ascope_update_v_map_cake (ascope, g_scope_list, scope_list))
End

Definition v1model_mark_to_drop_cake_def:
 v1model_mark_to_drop_cake (v1model_ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case assign_cake scope_list (v_bit_cake (fixwidth 9 (n2v 511), 9)) (lval_field_cake (lval_varname_cake (varn_name_cake ^(get_id "standard_metadata"))) ^(get_id "egress_spec")) of
   | SOME scope_list' =>
    (case assign_cake scope_list' (v_bit_cake (fixwidth 16 (n2v 0), 16)) (lval_field_cake (lval_varname_cake (varn_name_cake ^(get_id "standard_metadata"))) ^(get_id "mcast_grp")) of
     | SOME scope_list'' =>
      SOME (v1model_ascope, scope_list'', status_returnv_cake v_bot_cake)
     | NONE => NONE)
   | NONE => NONE
End

Definition v1model_assert_cake_def:
 v1model_assert_cake (v1model_ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "check"))) of
   | SOME $ v_bool_cake b =>
    (if b
     then SOME (v1model_ascope, scope_list, status_returnv_cake v_bot_cake)
     else NONE)
   | _ => NONE
End

Definition v1model_assume_cake_def:
 v1model_assume_cake (v1model_ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "check"))) of
   | SOME $ v_bool_cake b =>
    (if b
     then SOME (v1model_ascope, scope_list, status_returnv_cake v_bot_cake)
     else NONE)
   | _ => NONE
End

Definition v1model_direct_counter_construct_cake_def:
 v1model_direct_counter_construct_cake (v1model_ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list:scope_list_cake) =
  SOME (v1model_ascope, scope_list, status_returnv_cake v_bot_cake)
End

(* TODO: This is currently a noop - note the resulting data is not accessible from the data plane anyway. Counting should
 * use the apply_table_f instead. *)
Definition v1model_direct_counter_count_cake_def:
 v1model_direct_counter_count_cake (v1model_ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list:scope_list_cake) =
  SOME (v1model_ascope, scope_list, status_returnv_cake v_bot_cake)
End

Definition v1model_direct_meter_construct_cake_def:
 v1model_direct_meter_construct_cake (v1model_ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list:scope_list_cake) =
  SOME (v1model_ascope, scope_list, status_returnv_cake v_bot_cake)
End

Definition v1model_action_selector_construct_cake_def:
 v1model_action_selector_construct_cake (v1model_ascope:v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list:scope_list_cake) =
  SOME (v1model_ascope, scope_list, status_returnv_cake v_bot_cake)
End

Definition register_construct_cake_def:
 (register_construct_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "size"))) of
  | SOME (v_bit_cake (bl, n)) =>
   (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "targ1"))) of
    | SOME (v_bit_cake (bl', n')) =>
     let ext_obj_map' = AUPDATE ext_obj_map (counter, INR (v1model_v_ext_register (v1model_register_construct_inner (v2n bl) n' 0 (K F)))) in
     (case assign_cake scope_list (v_ext_ref_cake counter) (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
      | SOME scope_list' =>
       SOME ((counter + 1, ext_obj_map', v_map, ctrl), scope_list', status_returnv_cake v_bot_cake)
      | NONE => NONE)
    | _ => NONE)
  | _ => NONE
 )
End

Definition register_read_cake_def:
 (register_read_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "index"))) of
  | SOME (v_bit_cake (bl, n)) =>
   (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME (v_ext_ref_cake i) =>
     (case ALOOKUP ext_obj_map i of
      | SOME (INR (v1model_v_ext_register array)) =>
       (* TODO: HACK, looking up the result variable to get the result width. *)
       (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "result"))) of
        | SOME (v_bit_cake (bl'', n'')) =>      
         let (bl', n') = v1model_register_read_inner n'' bl array 0 (K F) in
           (case assign_cake scope_list (v_bit_cake (bl', n')) (lval_varname_cake (varn_name_cake ^(get_id "result"))) of
            | SOME scope_list' =>
             SOME ((counter, ext_obj_map, v_map, ctrl), scope_list', status_returnv_cake v_bot_cake)
            | NONE => NONE)
        | _ => NONE)
      | _ => NONE)
    | _ => NONE)
  | _ => NONE
 )
End

Definition register_write_cake_def:
 (register_write_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "index"))) of
  | SOME (v_bit_cake (bl, n)) =>
   (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "value"))) of
    | SOME (v_bit_cake (bl', n')) =>
     (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
      | SOME (v_ext_ref_cake i) =>
       (case ALOOKUP ext_obj_map i of
        | SOME (INR (v1model_v_ext_register array)) =>
         let array' = v1model_register_write_inner (bl', n') bl array in
         let ext_obj_map' = AUPDATE ext_obj_map (i, INR (v1model_v_ext_register array')) in
          SOME ((counter, ext_obj_map', v_map, ctrl), scope_list, status_returnv_cake v_bot_cake)
        | _ => NONE)
      | _ => NONE)
    | _ => NONE)
  | _ => NONE
 )
End

(**************)
(* Counter    *)
(**************)

(* As counter_construct of p4_v1model *)
Definition counter_construct_cake_def:
 (counter_construct_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "size"))) of
  | SOME (v_bit_cake (bl, n)) =>
   (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "type"))) of
    | SOME (v_bit_cake (bl', n')) =>
     let ext_obj_map' = AUPDATE ext_obj_map (counter, INR (v1model_v_ext_counter (v2n bl', v2n bl, []))) in
     (case assign_cake scope_list (v_ext_ref_cake counter) (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
      | SOME scope_list' =>
       SOME ((counter + 1, ext_obj_map', v_map, ctrl), scope_list', status_returnv_cake v_bot_cake)
      | NONE => NONE)
    | _ => NONE)
  | _ => NONE
 )
End

(* As counter_count of p4_v1model: counts the packet and its length in bytes *)
Definition counter_count_cake_def:
 (counter_count_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "index"))) of
  | SOME (v_bit_cake (bl, n)) =>
   (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME (v_ext_ref_cake i) =>
     (case ALOOKUP ext_obj_map i of
      | SOME (INR (v1model_v_ext_counter counter_state)) =>
       (case ALOOKUP v_map ^(get_id "standard_metadata") of
        | SOME (v_struct_cake fields) =>
         (case ALOOKUP fields ^(get_id "packet_length") of
          | SOME (v_bit_cake (bl', n')) =>
           let ext_obj_map' = AUPDATE ext_obj_map (i, INR (v1model_v_ext_counter (v1model_counter_count_inner counter_state (v2n bl) (v2n bl')))) in
            SOME ((counter, ext_obj_map', v_map, ctrl), scope_list, status_returnv_cake v_bot_cake)
          | _ => NONE)
        | _ => NONE)
      | _ => NONE)
    | _ => NONE)
  | _ => NONE
 )
End

(**************)
(* Truncate   *)
(**************)

(* As v1model_truncate of p4_v1model: keeps the smallest length requested, which
 * v1model_output_f_cake applies and v1model_input_f_cake removes *)
Definition v1model_truncate_cake_def:
 v1model_truncate_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "length"))) of
  | SOME (v_bit_cake (bl, n)) =>
   let bl' = (case ALOOKUP v_map ^(get_id "truncate_length") of
              | SOME (v_bit_cake (bl_old, n_old)) => if v2n bl_old <= v2n bl then bl_old else bl
              | _ => bl) in
    SOME ((counter, ext_obj_map, p4$AUPDATE v_map (^(get_id "truncate_length"), v_bit_cake (bl', n)), ctrl), scope_list, status_returnv_cake v_bot_cake)
  | _ => NONE
End

(**************)
(* Hash       *)
(**************)

(* As data_bits of p4_core: the bits of the data of hash and the checksums. Invalid
 * headers contribute no bits, as in BMv2 (calculations.cpp, BufBuilder). BMv2 also
 * leaves out the fields of invalid headers, such as h.x of an invalid h, but these
 * reach this function as values, without the validity of their header, so their
 * bits count here *)
Definition data_bits_cake_def:
 (data_bits_cake (INL []) = SOME []) /\
 (data_bits_cake (INL ((x:identifier, v)::t)) =
  case data_bits_cake (INR v) of
  | SOME bl =>
   (case data_bits_cake (INL t) of
    | SOME bl2 => SOME (bl++bl2)
    | NONE => NONE)
  | NONE => NONE) /\
 (data_bits_cake (INR v) =
  case v of
  | v_bit_cake (bl, n) => SOME bl
  | v_bool_cake b => SOME [b]
  | v_struct_cake x_v_l => data_bits_cake (INL x_v_l)
  | v_header_cake validity x_v_l => if validity then data_bits_cake (INL x_v_l) else SOME []
  | _ => NONE)
End

(* As v1model_hash of p4_v1model, but with the deterministic algorithms only
 * (v1model_hash_det): HashAlgorithm.random needs the random oracle, which
 * HOL4P4.EXE does not have, so it gives no result, as the random extern *)
Definition v1model_hash_cake_def:
 v1model_hash_cake ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "result"))) of
  | SOME (v_bit_cake (bl_res, width)) =>
   (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "algo"))) of
    | SOME (v_bit_cake (bl_algo, n_algo)) =>
     (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "base"))) of
      | SOME (v_bit_cake (bl_base, n_base)) =>
       (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "max"))) of
        | SOME (v_bit_cake (bl_max, n_max)) =>
         (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "data"))) of
          | SOME data =>
           (case data_bits_cake (INR data) of
            | SOME bl =>
             (case v1model_hash_det (v2n bl_algo) bl of
              | SOME h =>
               (case assign_cake scope_list (v_bit_cake (fixwidth width (n2v (v1model_hash_range (v2n bl_base) (v2n bl_max) h)), width)) (lval_varname_cake (varn_name_cake ^(get_id "result"))) of
                | SOME scope_list' =>
                 SOME ((counter, ext_obj_map, v_map, ctrl), scope_list', status_returnv_cake v_bot_cake)
                | NONE => NONE)
              | NONE => NONE)
            | NONE => NONE)
          | NONE => NONE)
        | _ => NONE)
      | _ => NONE)
    | _ => NONE)
  | _ => NONE
End

(**************)
(* Checksums  *)
(**************)

(* The bits of a packet *)
val payload_bits_cake_def =
 if io_optimization
 then Define
  ‘(payload_bits_cake ([]:word8 list) = []) /\
   (payload_bits_cake (h::t) = w8_to_v h ++ payload_bits_cake t)’
 else Define
  ‘payload_bits_cake (bl:bool list) = bl’;

(* As v1model_checksum_data of p4_v1model: the *_with_payload checksums append the
 * unparsed packet to the data padded to bytes, as BMv2's BufBuilder *)
Definition v1model_checksum_data_cake_def:
 v1model_checksum_data_cake with_payload ext_obj_map v_map bl =
  if with_payload
  then
   (case v1model_lookup_obj_cake ext_obj_map v_map ^(get_id "b_temp") of
    | SOME (INL (core_v_ext_packet_cake payload)) => SOME (pad_bits 8 bl ++ payload_bits_cake payload)
    | _ => NONE)
  else SOME bl
End

(* As v1model_verify_checksum_gen of p4_v1model: any algorithm of v1model_hash_det, data
 * length and checksum width; the comparison is numeric, as in BMv2 *)
Definition v1model_verify_checksum_gen_cake_def:
 (v1model_verify_checksum_gen_cake with_payload ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "condition"))) of
   | SOME $ v_bool_cake b =>
    if b
    then
     (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "algo"))) of
      | SOME $ v_bit_cake (bl, n) =>
       (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "data"))) of
        | SOME data =>
         (case OPTION_BIND (data_bits_cake (INR data)) (v1model_checksum_data_cake with_payload ext_obj_map v_map) of
          | SOME bl_data =>
           (case v1model_hash_det (v2n bl) bl_data of
            | SOME h =>
             (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "checksum"))) of
              | SOME $ v_bit_cake (bl', n') =>
               (if v2n bl' = h
                then SOME ((counter, ext_obj_map, v_map, ctrl), scope_list, status_returnv_cake v_bot_cake)
                else
                 (case assign_cake [v_map_to_scope_cake v_map] (v_bit_cake ([T], 1)) (lval_field_cake (lval_varname_cake (varn_name_cake ^(get_id "standard_metadata"))) ^(get_id "checksum_error")) of
                  | SOME [v_map_scope] =>
                   (case scope_to_vmap_cake v_map_scope of
                    | SOME v_map' =>
                     SOME ((counter, ext_obj_map, v_map', ctrl), scope_list, status_returnv_cake v_bot_cake)
                    | NONE => NONE)
                  | _ => NONE))
              | _ => NONE)
            | NONE => NONE)
          | NONE => NONE)
        | NONE => NONE)
      | _ => NONE)
    else SOME ((counter, ext_obj_map, v_map, ctrl), scope_list, status_returnv_cake v_bot_cake)
   | _ => NONE)
 )
End

Definition v1model_verify_checksum_cake_def:
 v1model_verify_checksum_cake = v1model_verify_checksum_gen_cake F
End

Definition v1model_verify_checksum_with_payload_cake_def:
 v1model_verify_checksum_with_payload_cake = v1model_verify_checksum_gen_cake T
End

(* As v1model_update_checksum_gen of p4_v1model. csum16 into a 16-bit field computes the
 * bit list of the checksum directly *)
Definition v1model_update_checksum_gen_cake_def:
 (v1model_update_checksum_gen_cake with_payload ((counter, ext_obj_map, v_map, ctrl):v1model_ascope_cake, g_scope_list:g_scope_list_cake, scope_list) =
  (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "condition"))) of
   | SOME $ v_bool_cake b =>
    if b
    then
     (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "algo"))) of
      | SOME $ v_bit_cake (bl, n) =>
       (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "data"))) of
        | SOME data =>
         (case OPTION_BIND (data_bits_cake (INR data)) (v1model_checksum_data_cake with_payload ext_obj_map v_map) of
          | SOME bl_data =>
           (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "checksum"))) of
            | SOME $ v_bit_cake (bl', n') =>
             if v2n bl = 6 /\ n' = 16
             then
              (case OPTION_BIND (v2w16s''' (pad_bits 16 bl_data)) compute_checksum16 of
               | SOME res =>
                (case assign_cake scope_list (v_bit_cake (res, 16)) (lval_varname_cake (varn_name_cake ^(get_id "checksum"))) of
                 | SOME scope_list' =>
                  SOME ((counter, ext_obj_map, v_map, ctrl), scope_list', status_returnv_cake v_bot_cake)
                 | NONE => NONE)
               | NONE => NONE)
             else
              (case v1model_hash_det (v2n bl) bl_data of
               | SOME h =>
                (case assign_cake scope_list (v_bit_cake (fixwidth n' (n2v h), n')) (lval_varname_cake (varn_name_cake ^(get_id "checksum"))) of
                 | SOME scope_list' =>
                  SOME ((counter, ext_obj_map, v_map, ctrl), scope_list', status_returnv_cake v_bot_cake)
                 | NONE => NONE)
               | NONE => NONE)
            | _ => NONE)
          | NONE => NONE)
        | NONE => NONE)
      | _ => NONE)
    else SOME ((counter, ext_obj_map, v_map, ctrl), scope_list, status_returnv_cake v_bot_cake)
   | _ => NONE)
 )
End

Definition v1model_update_checksum_cake_def:
 v1model_update_checksum_cake = v1model_update_checksum_gen_cake F
End

Definition v1model_update_checksum_with_payload_cake_def:
 v1model_update_checksum_with_payload_cake = v1model_update_checksum_gen_cake T
End

val _ = export_theory ();
