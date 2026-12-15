open HolKernel boolLib Parse bossLib;

val _ = new_theory "p4_cake_arch";

open p4Syntax;
open bitstringSyntax numSyntax pairSyntax;
open p4Theory p4_auxTheory p4_cake_auxLib p4_cake_auxTheory p4_cake_exec_semTheory;
open p4_coreTheory p4_v1modelTheory;

(* Note that the below have been manually translated using the dictionary mapping strings to words64
 * created using p4_transform_cakeLib *)

(*********************)
(* Core architecture *)

Datatype:
 core_v_ext_cake =
  core_v_ext_packet_cake io_type
End

(* OLD
Datatype:
tbl_cake =
   (* Any regular table *)
   tbl_regular_cake ((s_cake list # num, (identifier # e_list_cake)) alist)
   (* A table with a custom implementation *)
 | tbl_impl_cake (((word64 # word64) list -> (identifier # e_list_cake)))
End
*)
val _ = Datatype
 (if matching_optimization
  then
   ‘tbl_cake =
      (* Any regular table *)
      tbl_regular_cake ((s_cake list # num, (identifier # e_list_cake)) alist)
      (* A table with a custom implementation *)
    | tbl_impl_cake (((word64 # word64) list -> (identifier # e_list_cake)))’
  else
   ‘tbl_cake =
      (* Any regular table *)
      tbl_regular_cake ((s_cake list # num, (identifier # e_list_cake)) alist)
      (* A table with a custom implementation *)
    | tbl_impl_cake ((v_cake list -> (identifier # e_list_cake)))’);

Definition header_entries2v_cake_def:
 (header_entries2v_cake (INL []) = SOME []) /\
 (header_entries2v_cake (INL (h::t)) =
  case header_entries2v_cake (INR h) of
  | SOME bl =>
  (case header_entries2v_cake (INL t) of
   | SOME bl2 => SOME (bl++bl2)
   | NONE => NONE)
  | NONE => NONE
 ) /\
 (header_entries2v_cake (INR (x, v)) =
  case v of
  | (v_bit_cake (bl, n)) => SOME bl
  | (v_struct_cake x_v_l) => header_entries2v_cake (INL x_v_l)
  | (v_header_cake validity x_v_l) => header_entries2v_cake (INL x_v_l)
  | _ => NONE
 )
End

Definition get_checksum_incr_cake_def:
 (get_checksum_incr_cake (scope_list:scope_list_cake) ext_data_name =
   (case lookup_lval_cake scope_list ext_data_name of
    | SOME (v_bit_cake (bl, n)) =>
     if n MOD 16 = 0 then (v2w16s''' bl) else NONE
    | SOME (v_header_cake vbit f_list) =>
     (case header_entries2v_cake (INL f_list) of
      | SOME bl => v2w16s'' bl
      | NONE => NONE)
    | SOME (v_struct_cake f_list) =>
     (case header_entries2v_cake (INL f_list) of
      | SOME bl => v2w16s'' bl
      | NONE => NONE)
    | _ => NONE)
 )
End

(** Some new architectural functions **)

Definition v_map_to_scope_cake_def:
 (v_map_to_scope_cake [] = []) /\
 (v_map_to_scope_cake (((k, v)::t)) =
  ((varn_name_cake k, (v:v_cake, NONE:lval_cake option))::v_map_to_scope_cake t))
End

Definition scope_to_vmap_cake_def:
 (scope_to_vmap_cake [] = SOME []) /\
 (scope_to_vmap_cake ((vn, (v:v_cake, lval_opt:lval_cake option))::t) =
  case vn of
   | (varn_name_cake k) => oCONS ((k, v), scope_to_vmap_cake t)
   | _ => NONE)
End

Definition copyout_pbl_gen_cake_def:
 copyout_pbl_gen_cake xlist dlist g_scope_list v_map =
  let v_map_scope = v_map_to_scope_cake v_map in
   update_return_frame_cake xlist dlist [v_map_scope] g_scope_list
End

(** Generic implementations **)
Definition verify_gen_cake_def:
 (verify_gen_cake ascope_update_v_map (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "condition"))) of
  | SOME (v_bool_cake T) =>
   SOME (ascope, scope_list, status_returnv_cake v_bot_cake)
  | SOME (v_bool_cake F) =>
   (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "err"))) of
    | SOME (v_bit_cake bitv) =>
     SOME (ascope_update_v_map ascope ^(get_id "parseError") (v_bit_cake bitv), scope_list, status_trans_cake ^(get_id "reject"))
    | _ => NONE)
  | _ => NONE
 )
End

Definition lookup_lval_header_cake_def:
 (lookup_lval_header_cake ss header_lval =
  case lookup_lval_cake ss header_lval of
   | SOME (v_header_cake valid_bit x_v_l) => SOME (valid_bit, x_v_l)
   | _ => NONE
 )
End

Definition size_in_bits_cake_def:
 (size_in_bits_cake (v_bool_cake b) = SOME 1) /\
 (size_in_bits_cake (v_bit_cake (bl, n)) = SOME n) /\
 (size_in_bits_cake (v_header_cake valid_bit []) = SOME 0) /\
 (size_in_bits_cake (v_struct_cake []) = SOME 0) /\
 (size_in_bits_cake (v_header_cake valid_bit (h::t)) =
  case SND h of
  | (v_bit_cake (bl, num)) =>
   (case size_in_bits_cake (v_header_cake valid_bit t) of
    | SOME num' => SOME (num + num')
    | NONE => NONE
   )
  | (v_bool_cake _) =>
   (case size_in_bits_cake (v_header_cake valid_bit t) of
    | SOME num' => SOME (1 + num')
    | NONE => NONE
   )
  | (v_struct_cake fields) =>
   (case size_in_bits_cake (v_header_cake valid_bit t) of
    | SOME num' =>
     (case size_in_bits_cake (v_struct_cake fields) of
      | SOME num'' =>
       SOME (num'' + num')
      | NONE => NONE
     )
    | NONE => NONE
   )
  | _ => NONE
 ) /\
 (size_in_bits_cake (v_struct_cake (h::t)) =
  case SND h of
  | (v_bit_cake (bl, num)) => 
   (case size_in_bits_cake (v_struct_cake t) of
    | SOME num' => SOME (num + num')
    | NONE => NONE
   )
  | (v_bool_cake _) =>
   (case size_in_bits_cake (v_struct_cake t) of
    | SOME num' => SOME (1 + num')
    | NONE => NONE
   )
  | _ => NONE
 ) /\
 (size_in_bits_cake _ = NONE)
End

Definition set_bool_cake_def:
 (set_bool_cake [] = NONE) /\
 (set_bool_cake packet_in = SOME (v_bool_cake (HD packet_in), TL packet_in))
End
Definition set_bit_cake_def:
 (set_bit_cake n packet_in =
  case oTAKE n packet_in of
  | SOME res => SOME (v_bit_cake (res, n), DROP n packet_in)
  | NONE => NONE)
End

Definition set_fields_cake_def:
 (set_fields_cake []     acc _ = SOME acc) /\
 (set_fields_cake (h::t) acc packet_in =
  case h of
  | (x:identifier, (v_bool_cake b)) =>
   (case set_bool_cake packet_in of
    | SOME (res, t') => set_fields_cake t (acc++[(x, res)]) t'
    | NONE => NONE)
  | (x, (v_bit_cake (bv, l))) =>
   (case set_bit_cake l packet_in of
    | SOME (res, t') => set_fields_cake t (acc++[(x, res)]) t'
    | NONE => NONE)
  | (x, (v_struct_cake x_v_l)) =>
   (case size_in_bits_cake (v_struct_cake x_v_l) of
    | SOME n =>
     (case oTAKE_DROP n packet_in of
      | SOME (res, t') =>
       (case set_fields_cake x_v_l [] res of
        | SOME acc' =>
         set_fields_cake t (acc++[(x, v_struct_cake acc')]) t'
        | NONE => NONE)
      | NONE => NONE)
    | NONE => NONE)
  | _ => NONE)
End

Definition set_header_cake_def:
 (set_header_cake x_v_l packet_in =
  case set_fields_cake x_v_l [] packet_in of
  | SOME x_v_l' => SOME (v_header_cake T x_v_l')
  | NONE => NONE)
End

Definition set_struct_cake_def:
 (set_struct_cake x_v_l packet_in =
  case set_fields_cake x_v_l [] packet_in of
  | SOME x_v_l' => SOME (v_struct_cake x_v_l')
  | NONE => NONE)
End

Definition set_v_cake_def:
 (set_v_cake (v_bit_cake (bitv, n)) packet_in =
  case set_bit_cake n packet_in of
  | SOME (res, t') => SOME res
  | NONE => NONE) /\
 (set_v_cake (v_bool_cake b)        packet_in =
  case set_bool_cake packet_in of
  | SOME (res, t') => SOME res
  | NONE => NONE) /\
 (set_v_cake (v_struct_cake x_v_l) packet_in = (set_struct_cake x_v_l packet_in)) /\
 (set_v_cake (v_header_cake validity x_v_l) packet_in = (set_header_cake x_v_l packet_in)) /\
 (set_v_cake _ packet_in = NONE)
End

Definition w8_to_v_def:
w8_to_v (w:word8) =
 [128w && w ≠ 0w; 64w && w ≠ 0w; 32w && w ≠ 0w; 16w && w ≠ 0w;
  8w && w ≠ 0w; 4w && w ≠ 0w; 2w && w ≠ 0w; 1w && w ≠ 0w]
End
Theorem w8_to_v_equiv_def:
!w. w8_to_v w = w2v w
Proof
fs[w8_to_v_def, bitstringTheory.w2v_def, wordsTheory.word_bit_test, wordsTheory.word_bit_def, wordsTheory.word_bit]
QED

Definition byte_list_to_bool_list_take_def:
(byte_list_to_bool_list_take l 0 = SOME []) /\ 
(byte_list_to_bool_list_take ((h:word8)::t) (SUC n) =
 case byte_list_to_bool_list_take t n of
   SOME res =>
  SOME (w8_to_v h::res)
  | NONE => NONE) /\
(byte_list_to_bool_list_take [] n = NONE)
End

val packet_in_extract_gen_cake_def =
 if io_optimization
 then Define
  ‘(packet_in_extract_gen_cake ascope_lookup ascope_update ascope_update_v_map (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
    case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME (v_ext_ref_cake i) =>
     (case lookup_lval_header_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "headerLvalue"))) of
      | SOME (valid_bit, x_v_l) =>
       (case lookup_ascope_gen ascope_lookup ascope i of
        | SOME ((INL (core_v_ext_packet_cake packet_in_bl)):(core_v_ext_cake, 'b) sum) =>
         (case size_in_bits_cake (v_header_cake valid_bit x_v_l) of
          | SOME size =>
           (* TODO: Handle non-mod 8 case properly *)
           if size MOD 8 = 0
           then
             if size <= (LENGTH packet_in_bl) * 8
             then
              case byte_list_to_bool_list_take packet_in_bl (size DIV 8) of
               SOME bool_list_list =>
               (case set_header_cake x_v_l (FLAT bool_list_list) of
                | SOME header =>
                 (case assign_cake scope_list header (lval_varname_cake (varn_name_cake ^(get_id "headerLvalue"))) of
                  | SOME scope_list' =>
                   SOME (update_ascope_gen ascope_update ascope i ((INL (core_v_ext_packet_cake (DROP (size DIV 8) packet_in_bl))):(core_v_ext_cake, 'b) sum), scope_list', status_returnv_cake v_bot_cake)
                  | NONE => NONE)
                | NONE => NONE)
              | NONE => NONE
             else
              (* NOTE: Specific serialisation of errors is assumed here - "PacketTooShort" -> 1 *)
              SOME (ascope_update_v_map (update_ascope_gen ascope_update ascope i ((INL (core_v_ext_packet_cake [])):(core_v_ext_cake, 'b) sum)) ^(get_id "parseError") (v_bit_cake (fixwidth 32 (n2v 1), 32)), scope_list, status_trans_cake ^(get_id "reject"))
           else NONE
          | NONE => NONE)
         | _ => NONE)
      | NONE => NONE)
    | _ => NONE
   )’
 else Define
  ‘(packet_in_extract_gen_cake ascope_lookup ascope_update ascope_update_v_map (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
    case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME (v_ext_ref_cake i) =>
     (case lookup_lval_header_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "headerLvalue"))) of
      | SOME (valid_bit, x_v_l) =>
       (case lookup_ascope_gen ascope_lookup ascope i of
        | SOME ((INL (core_v_ext_packet_cake packet_in_bl)):(core_v_ext_cake, 'b) sum) =>
         (case size_in_bits_cake (v_header_cake valid_bit x_v_l) of
          | SOME size =>
           if size <= LENGTH packet_in_bl
           then
             (case set_header_cake x_v_l packet_in_bl of
              | SOME header =>
               (case assign_cake scope_list header (lval_varname_cake (varn_name_cake ^(get_id "headerLvalue"))) of
                | SOME scope_list' =>
                 SOME (update_ascope_gen ascope_update ascope i ((INL (core_v_ext_packet_cake (DROP size packet_in_bl))):(core_v_ext_cake, 'b) sum), scope_list', status_returnv_cake v_bot_cake)
                | NONE => NONE)
              | NONE => NONE)
           else
            (* NOTE: Specific serialisation of errors is assumed here - "PacketTooShort" -> 1 *)
            SOME (ascope_update_v_map (update_ascope_gen ascope_update ascope i ((INL (core_v_ext_packet_cake [])):(core_v_ext_cake, 'b) sum)) ^(get_id "parseError") (v_bit_cake (fixwidth 32 (n2v 1), 32)), scope_list, status_trans_cake ^(get_id "reject"))
          | NONE => NONE)
         | _ => NONE)
      | NONE => NONE)
    | _ => NONE
   )’
;

val packet_in_lookahead_gen_cake_def =
 if io_optimization
 then Define
  ‘(packet_in_lookahead_gen_cake ascope_lookup ascope_update_v_map (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
    case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME (v_ext_ref_cake i) =>
     (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "targ1"))) of
      | SOME dummy_v =>
       (case lookup_ascope_gen ascope_lookup ascope i of
        | SOME ((INL (core_v_ext_packet_cake packet_in_bl)):(core_v_ext_cake, 'b) sum) =>
         (case size_in_bits_cake dummy_v of
          | SOME size =>
           (* TODO: Handle non-mod 8 case properly *)
           if size MOD 8 = 0
           then
            if size <= (LENGTH packet_in_bl) * 8
            then
             case byte_list_to_bool_list_take packet_in_bl (size DIV 8) of
              SOME bool_list_list =>
               (case set_v_cake dummy_v (FLAT bool_list_list) of
                | SOME v =>
                 SOME (ascope, scope_list, status_returnv_cake v)
                | NONE => NONE)
              | NONE => NONE
            else
             (* NOTE: Specific serialisation of errors is assumed here - "PacketTooShort" -> 1 *)
             SOME (ascope_update_v_map ascope ^(get_id "parseError") (v_bit_cake (fixwidth 32 (n2v 1), 32)), scope_list, status_trans_cake ^(get_id "reject"))
           else NONE
          | NONE => NONE)
         | _ => NONE)
      | NONE => NONE)
    | _ => NONE
   )’
 else Define
  ‘(packet_in_lookahead_gen_cake ascope_lookup ascope_update_v_map (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
    case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME (v_ext_ref_cake i) =>
     (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "targ1"))) of
      | SOME dummy_v =>
       (case lookup_ascope_gen ascope_lookup ascope i of
        | SOME ((INL (core_v_ext_packet_cake packet_in_bl)):(core_v_ext_cake, 'b) sum) =>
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
            SOME (ascope_update_v_map ascope ^(get_id "parseError") (v_bit_cake (fixwidth 32 (n2v 1), 32)), scope_list, status_trans_cake ^(get_id "reject"))
          | NONE => NONE)
         | _ => NONE)
      | NONE => NONE)
    | _ => NONE
   )’
;

Definition lookup_lval_bit32_cake_def:
 (lookup_lval_bit32_cake ss bit32_lval =
  case lookup_lval_cake ss bit32_lval of
   | SOME (v_bit_cake (bitv, 32)) => SOME (v2n bitv)
   | _ => NONE
 )
End

val packet_in_advance_gen_cake_def =
 if io_optimization
 then Define
  ‘(packet_in_advance_gen_cake ascope_lookup ascope_update ascope_update_v_map (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
    case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME (v_ext_ref_cake i) =>
     (case lookup_lval_bit32_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "bits"))) of
      | SOME n_bits =>
       (case lookup_ascope_gen ascope_lookup ascope i of
        | SOME ((INL (core_v_ext_packet_cake packet_in_bl)):(core_v_ext_cake, 'b) sum) =>
         (* TODO: Handle non-mod 8 case properly *)
         if n_bits MOD 8 = 0
         then
          if n_bits <= (LENGTH packet_in_bl) * 8
          then
           SOME (update_ascope_gen ascope_update ascope i ((INL (core_v_ext_packet_cake (DROP (n_bits DIV 8) packet_in_bl))):(core_v_ext_cake, 'b) sum), scope_list, status_returnv_cake v_bot_cake)
          else
           (* NOTE: Serialisation of errors is assumed here - "PacketTooShort" -> 1 *)
           SOME (ascope_update_v_map ascope ^(get_id "parseError") (v_bit_cake (fixwidth 32 (n2v 1), 32)), scope_list, status_trans_cake ^(get_id "reject"))
         else NONE
         | _ => NONE)
      | NONE => NONE)
    | _ => NONE
   )’
 else Define
  ‘(packet_in_advance_gen_cake ascope_lookup ascope_update ascope_update_v_map (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
    case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME (v_ext_ref_cake i) =>
     (case lookup_lval_bit32_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "bits"))) of
      | SOME n_bits =>
       (case lookup_ascope_gen ascope_lookup ascope i of
        | SOME ((INL (core_v_ext_packet_cake packet_in_bl)):(core_v_ext_cake, 'b) sum) =>
         if n_bits <= LENGTH packet_in_bl
         then
          SOME (update_ascope_gen ascope_update ascope i ((INL (core_v_ext_packet_cake (DROP n_bits packet_in_bl))):(core_v_ext_cake, 'b) sum), scope_list, status_returnv_cake v_bot_cake)
         else
          (* NOTE: Serialisation of errors is assumed here - "PacketTooShort" -> 1 *)
          SOME (ascope_update_v_map ascope ^(get_id "parseError") (v_bit_cake (fixwidth 32 (n2v 1), 32)), scope_list, status_trans_cake ^(get_id "reject"))
         | _ => NONE)
      | NONE => NONE)
    | _ => NONE
   )’
;

Definition flatten_v_l_cake_def:
 (flatten_v_l_cake [] = SOME []) /\
 (flatten_v_l_cake (h::t) =
  case h of
  | v_struct_cake [] =>
   (case flatten_v_l_cake t of
    | SOME l => SOME l
    | NONE => NONE)
  | v_struct_cake (h'::t') =>
   (case flatten_v_l_cake [SND h'] of
    | SOME l =>
     (case flatten_v_l_cake ((v_struct_cake t')::t) of
      | SOME l' => SOME (l++l')
      | NONE => NONE)
    | NONE => NONE)
  | v_header_cake validity [] =>
   (case flatten_v_l_cake t of
    | SOME l => SOME l
    | NONE => NONE)
  | v_header_cake validity (h'::t') =>
   (case flatten_v_l_cake [SND h'] of
    | SOME l =>
     (case flatten_v_l_cake ((v_struct_cake t')::t) of
      | SOME l' => SOME (l++l')
      | NONE => NONE)
    | NONE => NONE)
  | v_bit_cake (bl, n) =>
   (case flatten_v_l_cake t of
    | SOME l => SOME (bl++l)
    | NONE => NONE)
  | v_bool_cake b =>
   (case flatten_v_l_cake t of
    | SOME l => SOME (b::l)
    | NONE => NONE)
  | _ => NONE
 )
End

val packet_out_emit_gen_cake_def =
 if io_optimization
 then Define
  ‘(packet_out_emit_gen_cake (ascope_lookup:'a -> num -> (core_v_ext_cake + 'b) option) ascope_update (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
    case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME (v_ext_ref_cake i) =>
     (case lookup_ascope_gen ascope_lookup ascope i of
      | SOME (INL (core_v_ext_packet_cake packet_out_bl)) =>
       (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "data"))) of
        | SOME (v_header_cake F x_v_l) => SOME (ascope, scope_list, status_returnv_cake v_bot_cake)
        | SOME (v_header_cake T x_v_l) =>
         (case flatten_v_l_cake (MAP SND x_v_l) of
          | SOME bl =>
           (case bool_list_to_byte_list bl of
            | SOME byte_list =>
             SOME (update_ascope_gen ascope_update ascope i ((INL (core_v_ext_packet_cake (packet_out_bl++ byte_list))):(core_v_ext_cake, 'b) sum), scope_list, status_returnv_cake v_bot_cake)
            | NONE => NONE)
          | NONE => NONE)
        | SOME (v_struct_cake x_v_l) =>
         (case flatten_v_l_cake (MAP SND x_v_l) of
          | SOME bl =>
           (case bool_list_to_byte_list bl of
            | SOME byte_list =>
             SOME (update_ascope_gen ascope_update ascope i ((INL (core_v_ext_packet_cake (packet_out_bl++byte_list))):(core_v_ext_cake, 'b) sum), scope_list, status_returnv_cake v_bot_cake)
            | NONE => NONE)
          | NONE => NONE)
        | SOME _ => NONE
        | NONE => NONE)
      | _ => NONE)
    | _ => NONE
   )’
 else Define
  ‘(packet_out_emit_gen_cake (ascope_lookup:'a -> num -> (core_v_ext_cake + 'b) option) ascope_update (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
    case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME (v_ext_ref_cake i) =>
     (case lookup_ascope_gen ascope_lookup ascope i of
      | SOME (INL (core_v_ext_packet_cake packet_out_bl)) =>
       (case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "data"))) of
        | SOME (v_header_cake F x_v_l) => SOME (ascope, scope_list, status_returnv_cake v_bot_cake)
        | SOME (v_header_cake T x_v_l) =>
         (case flatten_v_l_cake (MAP SND x_v_l) of
          | SOME bl =>
           SOME (update_ascope_gen ascope_update ascope i ((INL (core_v_ext_packet_cake (packet_out_bl++ bl))):(core_v_ext_cake, 'b) sum), scope_list, status_returnv_cake v_bot_cake)
          | NONE => NONE)
        | SOME (v_struct_cake x_v_l) =>
         (case flatten_v_l_cake (MAP SND x_v_l) of
          | SOME bl =>
            SOME (update_ascope_gen ascope_update ascope i ((INL (core_v_ext_packet_cake (packet_out_bl++bl))):(core_v_ext_cake, 'b) sum), scope_list, status_returnv_cake v_bot_cake)
          | NONE => NONE)
        | SOME _ => NONE
        | NONE => NONE)
      | _ => NONE)
    | _ => NONE
   )’
;

(** Implementations **)

Definition header_is_valid_cake_def:
 (header_is_valid_cake (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
  | SOME (v_header_cake valid_bit x_v_l) =>
   SOME (ascope, scope_list, status_returnv_cake (v_bool_cake valid_bit))
  | _ => NONE
 )
End

Definition header_set_valid_cake_def:
 (header_set_valid_cake (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
  | SOME (v_header_cake valid_bit x_v_l) =>
   (case assign_cake scope_list (v_header_cake T x_v_l) (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME scope_list' =>
     SOME (ascope, scope_list', status_returnv_cake v_bot_cake)
    | NONE => NONE)
  | _ => NONE
 )
End

Definition header_set_invalid_cake_def:
 (header_set_invalid_cake (ascope:'a, g_scope_list:g_scope_list_cake, scope_list) =
  case lookup_lval_cake scope_list (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
  | SOME (v_header_cake valid_bit x_v_l) =>
   (case assign_cake scope_list (v_header_cake F x_v_l) (lval_varname_cake (varn_name_cake ^(get_id "this"))) of
    | SOME scope_list' =>             
     SOME (ascope, scope_list', status_returnv_cake v_bot_cake)
    | NONE => NONE)
  | _ => NONE
 )
End

(* Without matching optimization *)
(* TODO: Dummy definitions required for translation file... *)
val (FOLDL_MATCH_cake_def, FOLDL_MATCH_alt_cake_def) = 
 if matching_optimization
 then (Define ‘FOLDL_MATCH_cake = T’, Define ‘FOLDL_MATCH_alt_cake = T’)
 else
  (Define
   ‘(FOLDL_MATCH_cake v_l res [] = res) /\
    (FOLDL_MATCH_cake (v_l:v_cake list) (res_act:identifier # e_cake list, res_prio_opt:num option) (((s_l,prio),v)::t) =
     if match_all_cake (ZIP(v_l, s_l))
     then
      (* TODO: Largest priority wins (like for P4Runtime API) is hard-coded *)
      case res_prio_opt of
      | SOME res_prio =>
       if prio > res_prio
       then
        FOLDL_MATCH_cake v_l (v, SOME prio) t
       else FOLDL_MATCH_cake v_l (res_act, res_prio_opt) t
      | NONE => FOLDL_MATCH_cake v_l (v, SOME prio) t
     else FOLDL_MATCH_cake v_l (res_act, res_prio_opt) t)’,
   Define
    ‘(FOLDL_MATCH_alt_cake v_l res acc [] = res) /\
     (FOLDL_MATCH_alt_cake v_l (res_act, res_prio_opt:num option) acc (((s_l,prio),v)::t) =
      if match_all_cake (ZIP(v_l, s_l))
      then
       (* TODO: Smallest priority wins (like for TDI) is hard-coded,
        *       other than priority zero. *)
       case res_prio_opt of
       | SOME res_prio =>
        let prio' = if (prio = 0) then acc else prio in
        if (prio' < res_prio)
        then
         FOLDL_MATCH_alt_cake v_l (v, SOME prio') (acc+1) t
        else FOLDL_MATCH_alt_cake v_l (res_act, res_prio_opt) (acc+1) t
       | NONE => FOLDL_MATCH_alt_cake v_l (v, SOME prio) (acc+1) t
      else FOLDL_MATCH_alt_cake v_l (res_act, res_prio_opt) (acc+1) t)’
  )
;

(* With matching optimization *)
val (FOLDL_MATCH_cake_words_def, FOLDL_MATCH_alt_cake_words_def) = 
 if matching_optimization
 then
  (Define
   ‘(FOLDL_MATCH_cake_words w_l res [] = res) /\
    (FOLDL_MATCH_cake_words (w_l:(word64 # word64) list) (res_act:identifier # e_cake list, res_prio_opt:num option) (((s_l,prio),v)::t) =
     if match_all_cake_words (ZIP(w_l, s_l))
     then
      (* TODO: Largest priority wins (like for P4Runtime API) is hard-coded *)
      case res_prio_opt of
      | SOME res_prio =>
       if prio > res_prio
       then
        FOLDL_MATCH_cake_words w_l (v, SOME prio) t
       else FOLDL_MATCH_cake_words w_l (res_act, res_prio_opt) t
      | NONE => FOLDL_MATCH_cake_words w_l (v, SOME prio) t
     else FOLDL_MATCH_cake_words w_l (res_act, res_prio_opt) t)’,
   Define
   ‘(FOLDL_MATCH_alt_cake_words w_l res acc [] = res) /\
    (FOLDL_MATCH_alt_cake_words w_l (res_act, res_prio_opt:num option) acc (((s_l,prio),v)::t) =
     if match_all_cake_words (ZIP(w_l, s_l))
     then
      (* TODO: Smallest priority wins (like for TDI) is hard-coded,
       *       other than priority zero. *)
      case res_prio_opt of
      | SOME res_prio =>
       let prio' = if (prio = 0) then acc else prio in
       if (prio' < res_prio)
       then
        FOLDL_MATCH_alt_cake_words w_l (v, SOME prio') (acc+1) t
       else FOLDL_MATCH_alt_cake_words w_l (res_act, res_prio_opt) (acc+1) t
      | NONE => FOLDL_MATCH_alt_cake_words w_l (v, SOME prio) (acc+1) t
     else FOLDL_MATCH_alt_cake_words w_l (res_act, res_prio_opt) (acc+1) t)’)
 else (Define ‘FOLDL_MATCH_cake_words = T’, Define ‘FOLDL_MATCH_alt_cake_words = T’)
;

val _ = export_theory ();
