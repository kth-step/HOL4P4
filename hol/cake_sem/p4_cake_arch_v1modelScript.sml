open HolKernel boolLib Parse bossLib;

val _ = new_theory "p4_cake_arch_v1model";

open p4Syntax;
open bitstringSyntax numSyntax pairSyntax;
open p4Theory p4_auxTheory p4_cake_auxTheory p4_cake_auxLib p4_cake_exec_semTheory p4_cake_archTheory;
open p4_coreTheory p4_v1modelTheory;

(* Note that the below have been manually translated using the dictionary mapping strings to words64
 * created using p4_transform_cakeLib *)

val CONTROL_PLANE_API = 0;

val _ = type_abbrev("v1model_sum_v_ext'", “:(core_v_ext', v1model_v_ext) sum”);

Type v1model_ctrl' = “:(identifier, tbl') alist”;

Type v1model_ascope' = “:(num # ((num, v1model_sum_v_ext') alist) # ((identifier, v') alist) # v1model_ctrl')”;

Definition v1model_ascope_lookup'_def:
 v1model_ascope_lookup' (ascope:v1model_ascope') ext_ref = 
  let ext_obj_map = FST $ SND ascope in
   ALOOKUP ext_obj_map ext_ref
End

Definition v1model_ascope_update'_def:
 v1model_ascope_update' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope') ext_ref v_ext =
   (counter, AUPDATE ext_obj_map (ext_ref, v_ext), v_map, ctrl)
End

Definition v1model_ascope_update_v_map'_def:
 v1model_ascope_update_v_map' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope') str v =
   (counter, ext_obj_map, AUPDATE v_map (str, v), ctrl)
End

Definition v1model_ascope_of_conc_state'_def:
 v1model_ascope_of_conc_state' (io1,io2,(ascope:v1model_ascope')) =
  ascope
End

Definition v1model_ascope_read_ext_obj'_def:
 v1model_ascope_read_ext_obj' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope') vname =
  case ALOOKUP v_map vname of
  | SOME (v'_ext_ref n) =>
   ALOOKUP ext_obj_map n
  | _ => NONE
End

Definition v1model_postparser'_def:
 v1model_postparser' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
  (case ALOOKUP v_map ^(get_id "b") of
   | SOME (v'_ext_ref i) =>
    (case ALOOKUP ext_obj_map i of
     | SOME (INL (core_v_ext'_packet bl)) =>
      (case ALOOKUP v_map ^(get_id "b_temp") of
       | SOME (v'_ext_ref i') =>
        (case ALOOKUP v_map ^(get_id "parsedHdr") of
         | SOME v =>
          let v_map' = p4$AUPDATE v_map (^(get_id "hdr"), v) in
           (case ALOOKUP v_map ^(get_id "parseError") of
            | SOME v' =>
             (case assign' [v_map_to_scope' v_map'] v' (lval'_field (lval'_varname (varn'_name ^(get_id "standard_metadata"))) ^(get_id "parser_error")) of
              | SOME [v_map_scope] =>
               (case scope_to_vmap' v_map_scope of
                | SOME v_map'' =>
                 let v_map''' = p4$AUPDATE v_map'' (^(get_id "parseError"), v'_bit (fixwidth 32 (n2v 0), 32)) in
                 let (counter', ext_obj_map', v_map'''', ctrl') = (v1model_ascope_update' (counter, ext_obj_map, v_map''', ctrl) i' (INL (core_v_ext'_packet bl))) in
   SOME (v1model_ascope_update' (counter', ext_obj_map', v_map'''', ctrl') i (INL (core_v_ext'_packet [])))
                | NONE => NONE)
              | _ => NONE)
            | NONE => NONE)
         | _ => NONE)
       | _ => NONE)
     | _ => NONE)
   | _ => NONE)
End

Definition v1model_preingress'_def:
 v1model_preingress' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
  case ALOOKUP v_map ^(get_id "checksum_error") of
   | SOME v =>
    (case assign' [v_map_to_scope' v_map] v (lval'_field (lval'_varname (varn'_name ^(get_id "standard_metadata"))) ^(get_id "checksum_error")) of
     | SOME [v_map_scope] =>
      (case scope_to_vmap' v_map_scope of
       | SOME v_map' =>
        SOME (counter, ext_obj_map, v_map', ctrl)
       | NONE => NONE)
     | _ => NONE)
   | NONE => NONE
End

(* Unicast part of the traffic manager of p4_v1model (v1model_traffic_manager), run
 * between ingress and egress: the packet leaves on egress_spec. Multicast and the
 * timestamps and queue metadata are not modelled here *)
Definition v1model_traffic_manager'_def:
 v1model_traffic_manager' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
  case ALOOKUP v_map ^(get_id "standard_metadata") of
  | SOME (v'_struct fields) =>
   (case ALOOKUP fields ^(get_id "egress_spec") of
    | SOME (v'_bit spec) =>
     SOME (counter, ext_obj_map, p4$AUPDATE v_map (^(get_id "standard_metadata"), v'_struct (p4$AUPDATE fields (^(get_id "egress_port"), v'_bit spec))), ctrl)
    | _ => NONE)
  | _ => NONE
End

(* Without multicast there are no further copies to output after the deparser *)
Definition v1model_next_copy'_def:
 v1model_next_copy' (ascope:v1model_ascope') = SOME ascope
End

val (v'_bit_tm, mk_v'_bit, dest_v'_bit, is_v'_bit) =
  syntax_fns1 "p4_cake_exec_sem" "v'_bit";

fun mk_v_bitii' (num, width) =
 let
  val width_tm = term_of_int width
 in
  mk_v'_bit $ mk_pair (mk_fixwidth (width_tm, mk_n2v $ term_of_int num), width_tm)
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
  listSyntax.mk_list (map pairSyntax.mk_pair $ zip id_list v_list, “:(identifier # v')”)
 end
;

(* Packets are byte lists with io_optimization, otherwise bit lists *)
val io_unit_tm = if io_optimization then “1:num” else “8:num”;

Definition v1model_input_f'_def:
 (v1model_input_f' n (tau1_uninit_v,tau2_uninit_v) (io_list:in_out_list', (counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
  case io_list of
  | [] => NONE
  | ((byte_list,p)::t) =>
   (* As v1model_input_f: the extern objects constructed before the first packet
    * (those with index below n, such as registers) persist between packets, and
    * the packet and its copy get the next two indices *)
   let ext_obj_map' = AUPDATE_LIST (FILTER (\ (k, v_ext). k < n) ext_obj_map)
                                   [(n, INL (core_v_ext'_packet byte_list));
                                    (n+1, INL (core_v_ext'_packet []))] in
   let counter' = n+2 in
   (* TODO: Currently, no garbage collection in v_map is needed. As v1model_input_f,
    * this removes the length that truncate set for the previous packet *)
   let v_map' = AUPDATE_LIST (FILTER (\ (k, v). k <> ^(get_id "truncate_length")) v_map)
                                   [(^(get_id "b"), v'_ext_ref n);
                                    (^(get_id "b_temp"), v'_ext_ref (n+1));
                                    (^(get_id "standard_metadata"), v'_struct (p4$AUPDATE (p4$AUPDATE (^v1model_standard_metadata_zeroed') (^(get_id "ingress_port"), (v'_bit (fixwidth 9 $ n2v p, 9) ) )) (^(get_id "packet_length"), v'_bit (fixwidth 32 $ n2v ((LENGTH byte_list) DIV ^io_unit_tm), 32))));
                                    (^(get_id "parsedHdr"), tau1_uninit_v);
                                    (^(get_id "hdr"), tau1_uninit_v);
                                    (^(get_id "meta"), tau2_uninit_v);
                                    (^(get_id "checksum_error"), v'_bit ([F], 1))] in
    SOME (t, (counter', ext_obj_map', v_map', ctrl):v1model_ascope'))
End

Definition v1model_reduce_nonout'_def:
 (v1model_reduce_nonout' ([], elist:e' list, v_map) =
  SOME []
 ) /\
 (v1model_reduce_nonout' (d::dlist, e::elist, v_map) =
  if is_d_out d
  then oCONS (e, v1model_reduce_nonout' (dlist, elist, v_map))
  else
   (case e of
    | (e'_var (varn'_name x)) =>
     (case ALOOKUP v_map x of
      | SOME v =>
       if is_d_in d
       then oCONS (e'_v v, v1model_reduce_nonout' (dlist, elist, v_map))
       else oCONS (e'_v (init_out_v_cake v), v1model_reduce_nonout' (dlist, elist, v_map))       
      | _ => NONE)
    | _ => NONE)) /\
 (v1model_reduce_nonout' (_, _, v_map) = NONE)
End

Definition v1model_lookup_obj'_def:
 v1model_lookup_obj' ext_obj_map v_map k =
  case ALOOKUP v_map k of
  | SOME (v'_ext_ref i) =>
   ALOOKUP ext_obj_map i
  | _ => NONE
End

(* As v1model_truncate_packet: the smallest length requested by truncate, in bytes, cuts the output *)
Definition v1model_truncate_packet'_def:
 v1model_truncate_packet' v_map (packet:io_type) =
  case ALOOKUP v_map ^(get_id "truncate_length") of
  | SOME (v'_bit (len_bl, n)) => TAKE (^io_unit_tm * v2n len_bl) packet
  | _ => packet
End

Definition v1model_output_f'_def:
 v1model_output_f' (in_out_list:in_out_list', (counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
  (case v1model_lookup_obj' ext_obj_map v_map ^(get_id "b") of
   | SOME (INL (core_v_ext'_packet byte_list)) =>
    (case v1model_lookup_obj' ext_obj_map v_map ^(get_id "b_temp") of
     | SOME (INL (core_v_ext'_packet byte_list')) =>
      (case ALOOKUP v_map ^(get_id "standard_metadata") of
       | SOME (v'_struct struct) =>
        (case ALOOKUP struct ^(get_id "egress_spec") of
         | SOME (v'_bit (port_bl, n)) =>
          SOME (in_out_list++(if v1model_is_drop_port port_bl then [] else [(v1model_truncate_packet' v_map (byte_list++byte_list'), v2n port_bl)]), (counter, ext_obj_map, v_map, ctrl))
         | _ => NONE)
       | _ => NONE)
     | _ => NONE)
   | _ => NONE)
End  

(* Uses the above and copyin' *)
Definition v1model_copyin_pbl'_def:
 v1model_copyin_pbl' (xlist, dlist, elist, (counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
  case v1model_reduce_nonout' (dlist, elist, v_map) of
  | SOME elist' =>
   (case copyin' xlist dlist elist' [v_map_to_scope' v_map] [ [] ] of
    | SOME scope =>
     SOME scope
    | NONE => NONE)
  | NONE => NONE
End

(*
(* Uses update_return_frame' *)
Definition copyout_pbl_gen'_def:
 copyout_pbl_gen' xlist dlist g_scope_list v_map =
  let v_map_scope = v_map_to_scope' v_map in
   update_return_frame' xlist dlist [v_map_scope] g_scope_list
End
*)

(* Uses the above *)
Definition v1model_copyout_pbl'_def:
 v1model_copyout_pbl' (g_scope_list, (counter, ext_obj_map, v_map, ctrl):v1model_ascope', dlist, xlist, (status:status')) =
  case copyout_pbl_gen' xlist dlist g_scope_list v_map of
  | SOME [v_map_scope] =>
   (case scope_to_vmap' v_map_scope of
    | SOME v_map' => SOME ((counter, ext_obj_map, v_map', ctrl):v1model_ascope')
    | NONE => NONE)
  | _ => NONE
End
(* TODO: Why both v1model_apply_table_f' and v1model_apply_table_f''? *)
val v1model_apply_table_f'_def =
 if matching_optimization
 then Define ‘v1model_apply_table_f' = T’
 else if CONTROL_PLANE_API = 0
 then xDefine "v1model_apply_table_f'"
  ‘v1model_apply_table_f' (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
    (* TODO: Note that this function could do other stuff here depending on table name.
     *       Ideally, one could make a general, not hard-coded, solution for this *)
    case ALOOKUP ctrl x of
     | SOME table =>
      (case vl_of_el' e_l of
       | SOME v_l =>
        (case table of
           tbl'_impl f => SOME $ f $ v_l
         | tbl'_regular tbl =>
           if (MEM mk_lpm mk_list)
           then
            (* Largest priority wins (like for P4Runtime API - should be equivalent to TDI
             * for tables that contain at most one LPM key, with others exact) *)
            SOME (FST $ FOLDL_MATCH' v_l ((x', e_l'), NONE) tbl)
           else
            (* Smallest priority wins (like for TDI) *)
            SOME (FST $ FOLDL_MATCH_alt' v_l ((x', e_l'), NONE) (1:num) tbl))
       | NONE => NONE)
     | NONE => NONE’
 else xDefine "v1model_apply_table_f'"
  ‘v1model_apply_table_f' (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
    (* TODO: Note that this function could do other stuff here depending on table name.
     *       Ideally, one could make a general, not hard-coded, solution for this *)
    case ALOOKUP ctrl x of
     | SOME table =>
      (case vl_of_el' e_l of
       | SOME v_l =>
        (case table of
           tbl'_impl f => SOME $ f $ v_l
         | tbl'_regular tbl =>
          (* Largest priority wins *)
          SOME (FST $ FOLDL_MATCH' v_l ((x', e_l'), NONE) tbl))
       | NONE => NONE)
     | NONE => NONE’;

val v1model_apply_table_f''_def =
 if matching_optimization
 then if CONTROL_PLANE_API = 0
 then xDefine "v1model_apply_table_f''"
  ‘v1model_apply_table_f'' (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
    (* TODO: Note that this function could do other stuff here depending on table name.
     *       Ideally, one could make a general, not hard-coded, solution for this *)
    case ALOOKUP ctrl x of
     | SOME table =>       
      (case e_list_to_word64s_list e_l of
       | SOME w_l =>
        (case table of
           tbl'_impl f => SOME $ f $ w_l
         | tbl'_regular tbl =>
           if (MEM mk_lpm mk_list)
           then
            (* Largest priority wins (like for P4Runtime API - should be equivalent to TDI
             * for tables that contain at most one LPM key, with others exact) *)
            SOME (FST $ FOLDL_MATCH'' w_l ((x', e_l'), NONE) tbl)
           else
            (* Smallest priority wins (like for TDI) *)
            SOME (FST $ FOLDL_MATCH_alt'' w_l ((x', e_l'), NONE) (1:num) tbl))
       | NONE => NONE)
     | NONE => NONE’
 else xDefine "v1model_apply_table_f''"
  ‘v1model_apply_table_f'' (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
    (* TODO: Note that this function could do other stuff here depending on table name.
     *       Ideally, one could make a general, not hard-coded, solution for this *)
    case ALOOKUP ctrl x of
     | SOME table =>
      (case e_list_to_word64s_list e_l of
       | SOME w_l =>
        (case table of
           tbl'_impl f => SOME $ f $ w_l
         | tbl'_regular tbl =>
          (* Largest priority wins *)
          SOME (FST $ FOLDL_MATCH'' w_l ((x', e_l'), NONE) table))
       | NONE => NONE)
     | NONE => NONE’
 else Define ‘v1model_apply_table_f'' = T’;

(* OLD:
val v1model_apply_table_f'_def =
 if CONTROL_PLANE_API = 0
 then xDefine "v1model_apply_table_f'"
  ‘v1model_apply_table_f' (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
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
 else xDefine "v1model_apply_table_f'"
  ‘v1model_apply_table_f' (x, e_l, mk_list:mk_list, (x', e_l'), (counter, ext_obj_map, v_map, ctrl):v1model_ascope') =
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
Definition v1model_packet_in_extract'_def:
 v1model_packet_in_extract' (ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name 3w)) of
  | SOME (v'_ext_ref i) =>
   (case lookup_lval_header' scope_list (lval'_varname (varn'_name 4w)) of
    | SOME (valid_bit, x_v_l) =>
     (case v1model_ascope_lookup' ascope i of
      | SOME ((INL (core_v_ext_packet packet_in_bl)):(core_v_ext, v1model_v_ext) sum) =>
       (case size_in_bits' (v'_header valid_bit x_v_l) of
        | SOME size =>
         if size <= LENGTH packet_in_bl
         then
          (case set_header' x_v_l packet_in_bl of
           | SOME header =>
            (case assign' scope_list header (lval'_varname (varn'_name 4w)) of
             | SOME scope_list' =>
              SOME (v1model_ascope_update' ascope i ((INL (core_v_ext_packet (DROP size packet_in_bl))):(core_v_ext, v1model_v_ext) sum), scope_list', status'_returnv v'_bot)
             | NONE => NONE)
           | NONE => NONE)
         else
          (* NOTE: Specific serialisation of errors is assumed here - "PacketTooShort" -> 1 *)
          SOME (v1model_ascope_update_v_map' (v1model_ascope_update' ascope i ((INL (core_v_ext_packet [])):(core_v_ext, v1model_v_ext) sum)) (0w:identifier) (v'_bit (fixwidth 32 (n2v 1), 32)), scope_list, status'_trans 40w)
        | NONE => NONE)
       | _ => NONE)
    | NONE => NONE)
  | _ => NONE
End
*)
Definition v1model_packet_in_extract'_def:
 v1model_packet_in_extract' = packet_in_extract_gen' v1model_ascope_lookup' v1model_ascope_update' v1model_ascope_update_v_map'
End

(*
Definition v1model_packet_in_lookahead'_def:
 (v1model_packet_in_lookahead' (ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name 3w)) of
  | SOME (v'_ext_ref i) =>
   (case lookup_lval'' scope_list (lval'_varname (varn'_name 5w)) of
    | SOME dummy_v =>
     (case v1model_ascope_lookup' ascope i of
      | SOME ((INL (core_v_ext_packet packet_in_bl)):(core_v_ext, v1model_v_ext) sum) =>
       (case size_in_bits' dummy_v of
        | SOME size =>
         if size <= LENGTH packet_in_bl
         then
          (case set_v' dummy_v packet_in_bl of
           | SOME v =>
            SOME (ascope, scope_list, status'_returnv v)
           | NONE => NONE)
         else
          (* NOTE: Specific serialisation of errors is assumed here - "PacketTooShort" -> 1 *)
          SOME (v1model_ascope_update_v_map' ascope (0w:identifier) (v'_bit (fixwidth 32 (n2v 1), 32)), scope_list, status'_trans 40w)
        | NONE => NONE)
       | _ => NONE)
    | NONE => NONE)
  | _ => NONE
 )
End
*)
Definition v1model_packet_in_lookahead'_def:
 v1model_packet_in_lookahead' = packet_in_lookahead_gen' v1model_ascope_lookup' v1model_ascope_update_v_map'
End

(*
Definition v1model_packet_in_advance'_def:
 (v1model_packet_in_advance' (ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name 3w)) of
  | SOME (v'_ext_ref i) =>
   (case lookup_lval_bit32' scope_list (lval'_varname (varn'_name 6w)) of
    | SOME n_bits =>
     (case v1model_ascope_lookup' ascope i of
      | SOME ((INL (core_v_ext_packet packet_in_bl)):(core_v_ext, v1model_v_ext) sum) =>
       if n_bits <= LENGTH packet_in_bl
       then
        SOME (v1model_ascope_update' ascope i ((INL (core_v_ext_packet (DROP n_bits packet_in_bl))):(core_v_ext, v1model_v_ext) sum), scope_list, status'_returnv v'_bot)
       else
        (* NOTE: Serialisation of errors is assumed here - "PacketTooShort" -> 1 *)
        SOME (v1model_ascope_update_v_map' ascope (0w:identifier) (v'_bit (fixwidth 32 (n2v 1), 32)), scope_list, status'_trans 40w)
       | _ => NONE)
    | NONE => NONE)
  | _ => NONE
 )
End
*)
Definition v1model_packet_in_advance'_def:
 v1model_packet_in_advance' = packet_in_advance_gen' v1model_ascope_lookup' v1model_ascope_update' v1model_ascope_update_v_map'
End

(*
Definition v1model_packet_out_emit'_def:
 (v1model_packet_out_emit' (ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name 3w)) of
  | SOME (v'_ext_ref i) =>
   (case v1model_ascope_lookup' ascope i of
    | SOME (INL (core_v_ext_packet packet_out_bl)) =>
     (case lookup_lval'' scope_list (lval'_varname (varn'_name 7w)) of
      | SOME (v'_header F x_v_l) => SOME (ascope, scope_list, status'_returnv v'_bot)
      | SOME (v'_header T x_v_l) =>
       (case flatten_v_l' (MAP SND x_v_l) of
        | SOME bl =>
         SOME (v1model_ascope_update' ascope i ((INL (core_v_ext_packet (packet_out_bl++bl))):(core_v_ext, v1model_v_ext) sum), scope_list, status'_returnv v'_bot)
        | NONE => NONE)
      | SOME (v'_struct x_v_l) =>
       (case flatten_v_l' (MAP SND x_v_l) of
        | SOME bl =>
         SOME (v1model_ascope_update' ascope i ((INL (core_v_ext_packet (packet_out_bl++bl))):(core_v_ext, v1model_v_ext) sum), scope_list, status'_returnv v'_bot)
        | NONE => NONE)
      | SOME _ => NONE
      | NONE => NONE)
    | _ => NONE)
  | _ => NONE
 )
End
*)
Definition v1model_packet_out_emit'_def:
 v1model_packet_out_emit' = packet_out_emit_gen' v1model_ascope_lookup' v1model_ascope_update'
End

(*
Definition v1model_verify'_def:
 (v1model_verify' (ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name 2w)) of
  | SOME (v'_bool T) =>
   SOME (ascope, scope_list, status'_returnv v'_bot)
  | SOME (v'_bool F) =>
   (case lookup_lval'' scope_list (lval'_varname (varn'_name 1w)) of
    | SOME (v'_bit bitv) =>
     SOME (v1model_ascope_update_v_map' ascope (0w:identifier) (v'_bit bitv), scope_list, status'_trans 40w)
    | _ => NONE)
  | _ => NONE
 )
End
*)
Definition v1model_verify'_def:
 (v1model_verify' (ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  verify_gen' v1model_ascope_update_v_map' (ascope, g_scope_list, scope_list))
End

Definition v1model_mark_to_drop'_def:
 v1model_mark_to_drop' (v1model_ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case assign' scope_list (v'_bit (fixwidth 9 (n2v 511), 9)) (lval'_field (lval'_varname (varn'_name ^(get_id "standard_metadata"))) ^(get_id "egress_spec")) of
   | SOME scope_list' =>
    (case assign' scope_list' (v'_bit (fixwidth 16 (n2v 0), 16)) (lval'_field (lval'_varname (varn'_name ^(get_id "standard_metadata"))) ^(get_id "mcast_grp")) of
     | SOME scope_list'' =>
      SOME (v1model_ascope, scope_list'', status'_returnv v'_bot)
     | NONE => NONE)
   | NONE => NONE
End

Definition v1model_assert'_def:
 v1model_assert' (v1model_ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "check"))) of
   | SOME $ v'_bool b =>
    (if b
     then SOME (v1model_ascope, scope_list, status'_returnv v'_bot)
     else NONE)
   | _ => NONE
End

Definition v1model_assume'_def:
 v1model_assume' (v1model_ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "check"))) of
   | SOME $ v'_bool b =>
    (if b
     then SOME (v1model_ascope, scope_list, status'_returnv v'_bot)
     else NONE)
   | _ => NONE
End

Definition v1model_direct_counter_construct'_def:
 v1model_direct_counter_construct' (v1model_ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list:scope_list') =
  SOME (v1model_ascope, scope_list, status'_returnv v'_bot)
End

(* TODO: This is currently a noop - note the resulting data is not accessible from the data plane anyway. Counting should
 * use the apply_table_f instead. *)
Definition v1model_direct_counter_count'_def:
 v1model_direct_counter_count' (v1model_ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list:scope_list') =
  SOME (v1model_ascope, scope_list, status'_returnv v'_bot)
End

Definition v1model_direct_meter_construct'_def:
 v1model_direct_meter_construct' (v1model_ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list:scope_list') =
  SOME (v1model_ascope, scope_list, status'_returnv v'_bot)
End

Definition v1model_action_selector_construct'_def:
 v1model_action_selector_construct' (v1model_ascope:v1model_ascope', g_scope_list:g_scope_list', scope_list:scope_list') =
  SOME (v1model_ascope, scope_list, status'_returnv v'_bot)
End

Definition register_construct'_def:
 (register_construct' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "size"))) of
  | SOME (v'_bit (bl, n)) =>
   (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "targ1"))) of
    | SOME (v'_bit (bl', n')) =>
     let ext_obj_map' = AUPDATE ext_obj_map (counter, INR (v1model_v_ext_register (v1model_register_construct_inner (v2n bl) n' 0 (K F)))) in
     (case assign' scope_list (v'_ext_ref counter) (lval'_varname (varn'_name ^(get_id "this"))) of
      | SOME scope_list' =>
       SOME ((counter + 1, ext_obj_map', v_map, ctrl), scope_list', status'_returnv v'_bot)
      | NONE => NONE)
    | _ => NONE)
  | _ => NONE
 )
End

Definition register_read'_def:
 (register_read' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "index"))) of
  | SOME (v'_bit (bl, n)) =>
   (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "this"))) of
    | SOME (v'_ext_ref i) =>
     (case ALOOKUP ext_obj_map i of
      | SOME (INR (v1model_v_ext_register array)) =>
       (* TODO: HACK, looking up the result variable to get the result width. *)
       (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "result"))) of
        | SOME (v'_bit (bl'', n'')) =>      
         let (bl', n') = v1model_register_read_inner n'' bl array 0 (K F) in
           (case assign' scope_list (v'_bit (bl', n')) (lval'_varname (varn'_name ^(get_id "result"))) of
            | SOME scope_list' =>
             SOME ((counter, ext_obj_map, v_map, ctrl), scope_list', status'_returnv v'_bot)
            | NONE => NONE)
        | _ => NONE)
      | _ => NONE)
    | _ => NONE)
  | _ => NONE
 )
End

Definition register_write'_def:
 (register_write' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "index"))) of
  | SOME (v'_bit (bl, n)) =>
   (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "value"))) of
    | SOME (v'_bit (bl', n')) =>
     (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "this"))) of
      | SOME (v'_ext_ref i) =>
       (case ALOOKUP ext_obj_map i of
        | SOME (INR (v1model_v_ext_register array)) =>
         let array' = v1model_register_write_inner (bl', n') bl array in
         let ext_obj_map' = AUPDATE ext_obj_map (i, INR (v1model_v_ext_register array')) in
          SOME ((counter, ext_obj_map', v_map, ctrl), scope_list, status'_returnv v'_bot)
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
Definition counter_construct'_def:
 (counter_construct' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "size"))) of
  | SOME (v'_bit (bl, n)) =>
   (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "type"))) of
    | SOME (v'_bit (bl', n')) =>
     let ext_obj_map' = AUPDATE ext_obj_map (counter, INR (v1model_v_ext_counter (v2n bl', v2n bl, []))) in
     (case assign' scope_list (v'_ext_ref counter) (lval'_varname (varn'_name ^(get_id "this"))) of
      | SOME scope_list' =>
       SOME ((counter + 1, ext_obj_map', v_map, ctrl), scope_list', status'_returnv v'_bot)
      | NONE => NONE)
    | _ => NONE)
  | _ => NONE
 )
End

(* As counter_count of p4_v1model: counts the packet and its length in bytes *)
Definition counter_count'_def:
 (counter_count' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "index"))) of
  | SOME (v'_bit (bl, n)) =>
   (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "this"))) of
    | SOME (v'_ext_ref i) =>
     (case ALOOKUP ext_obj_map i of
      | SOME (INR (v1model_v_ext_counter counter_state)) =>
       (case ALOOKUP v_map ^(get_id "standard_metadata") of
        | SOME (v'_struct fields) =>
         (case ALOOKUP fields ^(get_id "packet_length") of
          | SOME (v'_bit (bl', n')) =>
           let ext_obj_map' = AUPDATE ext_obj_map (i, INR (v1model_v_ext_counter (v1model_counter_count_inner counter_state (v2n bl) (v2n bl')))) in
            SOME ((counter, ext_obj_map', v_map, ctrl), scope_list, status'_returnv v'_bot)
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
 * v1model_output_f' applies and v1model_input_f' removes *)
Definition v1model_truncate'_def:
 v1model_truncate' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "length"))) of
  | SOME (v'_bit (bl, n)) =>
   let bl' = (case ALOOKUP v_map ^(get_id "truncate_length") of
              | SOME (v'_bit (bl_old, n_old)) => if v2n bl_old <= v2n bl then bl_old else bl
              | _ => bl) in
    SOME ((counter, ext_obj_map, p4$AUPDATE v_map (^(get_id "truncate_length"), v'_bit (bl', n)), ctrl), scope_list, status'_returnv v'_bot)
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
Definition data_bits'_def:
 (data_bits' (INL []) = SOME []) /\
 (data_bits' (INL ((x:identifier, v)::t)) =
  case data_bits' (INR v) of
  | SOME bl =>
   (case data_bits' (INL t) of
    | SOME bl2 => SOME (bl++bl2)
    | NONE => NONE)
  | NONE => NONE) /\
 (data_bits' (INR v) =
  case v of
  | v'_bit (bl, n) => SOME bl
  | v'_bool b => SOME [b]
  | v'_struct x_v_l => data_bits' (INL x_v_l)
  | v'_header validity x_v_l => if validity then data_bits' (INL x_v_l) else SOME []
  | _ => NONE)
End

(* As v1model_hash of p4_v1model, but with the deterministic algorithms only
 * (v1model_hash_det): HashAlgorithm.random needs the random oracle, which
 * HOL4P4.EXE does not have, so it gives no result, as the random extern *)
Definition v1model_hash'_def:
 v1model_hash' ((counter, ext_obj_map, v_map, ctrl):v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "result"))) of
  | SOME (v'_bit (bl_res, width)) =>
   (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "algo"))) of
    | SOME (v'_bit (bl_algo, n_algo)) =>
     (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "base"))) of
      | SOME (v'_bit (bl_base, n_base)) =>
       (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "max"))) of
        | SOME (v'_bit (bl_max, n_max)) =>
         (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "data"))) of
          | SOME data =>
           (case data_bits' (INR data) of
            | SOME bl =>
             (case v1model_hash_det (v2n bl_algo) bl of
              | SOME h =>
               (case assign' scope_list (v'_bit (fixwidth width (n2v (v1model_hash_range (v2n bl_base) (v2n bl_max) h)), width)) (lval'_varname (varn'_name ^(get_id "result"))) of
                | SOME scope_list' =>
                 SOME ((counter, ext_obj_map, v_map, ctrl), scope_list', status'_returnv v'_bot)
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
val payload_bits'_def =
 if io_optimization
 then Define
  ‘(payload_bits' ([]:word8 list) = []) /\
   (payload_bits' (h::t) = w8_to_v h ++ payload_bits' t)’
 else Define
  ‘payload_bits' (bl:bool list) = bl’;

(* As v1model_checksum_data of p4_v1model: the *_with_payload checksums append the
 * unparsed packet to the data padded to bytes, as BMv2's BufBuilder *)
Definition v1model_checksum_data'_def:
 v1model_checksum_data' with_payload ext_obj_map v_map bl =
  if with_payload
  then
   (case v1model_lookup_obj' ext_obj_map v_map ^(get_id "b_temp") of
    | SOME (INL (core_v_ext'_packet payload)) => SOME (pad_bits 8 bl ++ payload_bits' payload)
    | _ => NONE)
  else SOME bl
End

(* As v1model_verify_checksum_gen of p4_v1model: any algorithm of v1model_hash_det, data
 * length and checksum width; the comparison is numeric, as in BMv2 *)
Definition v1model_verify_checksum_gen'_def:
 (v1model_verify_checksum_gen' with_payload ((counter, ext_obj_map, v_map, ctrl):v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "condition"))) of
   | SOME $ v'_bool b =>
    if b
    then
     (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "algo"))) of
      | SOME $ v'_bit (bl, n) =>
       (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "data"))) of
        | SOME data =>
         (case OPTION_BIND (data_bits' (INR data)) (v1model_checksum_data' with_payload ext_obj_map v_map) of
          | SOME bl_data =>
           (case v1model_hash_det (v2n bl) bl_data of
            | SOME h =>
             (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "checksum"))) of
              | SOME $ v'_bit (bl', n') =>
               (if v2n bl' = h
                then SOME ((counter, ext_obj_map, v_map, ctrl), scope_list, status'_returnv v'_bot)
                else
                 (case assign' [v_map_to_scope' v_map] (v'_bit ([T], 1)) (lval'_field (lval'_varname (varn'_name ^(get_id "standard_metadata"))) ^(get_id "checksum_error")) of
                  | SOME [v_map_scope] =>
                   (case scope_to_vmap' v_map_scope of
                    | SOME v_map' =>
                     SOME ((counter, ext_obj_map, v_map', ctrl), scope_list, status'_returnv v'_bot)
                    | NONE => NONE)
                  | _ => NONE))
              | _ => NONE)
            | NONE => NONE)
          | NONE => NONE)
        | NONE => NONE)
      | _ => NONE)
    else SOME ((counter, ext_obj_map, v_map, ctrl), scope_list, status'_returnv v'_bot)
   | _ => NONE)
 )
End

Definition v1model_verify_checksum'_def:
 v1model_verify_checksum' = v1model_verify_checksum_gen' F
End

Definition v1model_verify_checksum_with_payload'_def:
 v1model_verify_checksum_with_payload' = v1model_verify_checksum_gen' T
End

(* As v1model_update_checksum_gen of p4_v1model. csum16 into a 16-bit field computes the
 * bit list of the checksum directly *)
Definition v1model_update_checksum_gen'_def:
 (v1model_update_checksum_gen' with_payload ((counter, ext_obj_map, v_map, ctrl):v1model_ascope', g_scope_list:g_scope_list', scope_list) =
  (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "condition"))) of
   | SOME $ v'_bool b =>
    if b
    then
     (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "algo"))) of
      | SOME $ v'_bit (bl, n) =>
       (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "data"))) of
        | SOME data =>
         (case OPTION_BIND (data_bits' (INR data)) (v1model_checksum_data' with_payload ext_obj_map v_map) of
          | SOME bl_data =>
           (case lookup_lval'' scope_list (lval'_varname (varn'_name ^(get_id "checksum"))) of
            | SOME $ v'_bit (bl', n') =>
             if v2n bl = 6 /\ n' = 16
             then
              (case OPTION_BIND (v2w16s''' (pad_bits 16 bl_data)) compute_checksum16 of
               | SOME res =>
                (case assign' scope_list (v'_bit (res, 16)) (lval'_varname (varn'_name ^(get_id "checksum"))) of
                 | SOME scope_list' =>
                  SOME ((counter, ext_obj_map, v_map, ctrl), scope_list', status'_returnv v'_bot)
                 | NONE => NONE)
               | NONE => NONE)
             else
              (case v1model_hash_det (v2n bl) bl_data of
               | SOME h =>
                (case assign' scope_list (v'_bit (fixwidth n' (n2v h), n')) (lval'_varname (varn'_name ^(get_id "checksum"))) of
                 | SOME scope_list' =>
                  SOME ((counter, ext_obj_map, v_map, ctrl), scope_list', status'_returnv v'_bot)
                 | NONE => NONE)
               | NONE => NONE)
            | _ => NONE)
          | NONE => NONE)
        | NONE => NONE)
      | _ => NONE)
    else SOME ((counter, ext_obj_map, v_map, ctrl), scope_list, status'_returnv v'_bot)
   | _ => NONE)
 )
End

Definition v1model_update_checksum'_def:
 v1model_update_checksum' = v1model_update_checksum_gen' F
End

Definition v1model_update_checksum_with_payload'_def:
 v1model_update_checksum_with_payload' = v1model_update_checksum_gen' T
End

val _ = export_theory ();
