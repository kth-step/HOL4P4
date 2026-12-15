open HolKernel boolLib Parse bossLib;

val _ = new_theory "p4_cake_transform";

open p4Syntax;
open bitstringSyntax numSyntax pairSyntax;
open p4Theory p4_auxTheory p4_cake_auxTheory p4_cake_exec_semTheory;
open p4_cake_auxLib;
open p4_coreTheory;
open p4_v1modelTheory;

open p4_cake_archTheory;
open p4_cake_arch_v1modelTheory;
open p4_cake_arch_ebpfTheory;

(* This file contains facilities to transform HOL4P4 programs from their regular representation to
 * a CakeML-friendly representation *)

Theorem e1_e3_size:
!xel el.
el = MAP SND xel ==>
e3_size el <= e1_size xel
Proof
Induct >- (
 gs[e_size_def]
) >>
rpt strip_tac >>
Cases_on ‘el’ >> (
 gs[e_size_def]
) >>
subgoal ‘?x e. h = (x,e)’ >- (
 Cases_on ‘h’ >>
 gs[]
) >>
gvs[] >>
ASSUME_TAC $ Q.SPECL [‘x’, ‘e’] e_e2_size_less >>
DECIDE_TAC
QED

(** Adding strings from an actx **)

(* TODO: How should this be handled? Needs the type operator from theory... *)
val new_dict_entry =
 if identifier = “:string”
 then “string:string”
 else if wordsSyntax.is_word_type identifier
 then “(n2w $ LENGTH (dict:(string # identifier) list)):identifier”
 else raise (mk_HOL_ERR "p4_cake_transformScript" "new_dict_entry" ("identifier type not supported:"^(type_to_string identifier)));

Definition add_string_def:
 add_string string (dict: (string, identifier) alist) =
  if IS_NONE $ ALOOKUP dict string
  then p4$AUPDATE dict (string, ^new_dict_entry)
  else dict
End

Definition add_varnames_funn_def:
 add_varnames_funn (dict: (string, identifier) alist) funn =
  case funn of
    funn_name name =>
   add_string name dict
  | funn_inst ext_name =>
   add_string ext_name dict
  | funn_ext ext_name extfun_name =>
   add_string ext_name $
   add_string extfun_name dict
End

Definition add_varnames_varn_def:
 add_varnames_varn (dict: (string, identifier) alist) varn =
  case varn of
    varn_name name =>
   add_string name dict
  | varn_star funn => add_varnames_funn dict funn
End

Definition add_varnames_v_def:
 add_varnames_v dict v =
  case v of
    v_bool boolv => dict
  | v_bit bitv => dict
  | v_str x => dict
  | v_struct x_v_list =>
   (case x_v_list of
    | ((x,v')::t) => add_varnames_v (add_string x $ add_varnames_v dict v') (v_struct t)
    | [] => dict)
  | v_header boolv x_v_list =>
   (case x_v_list of
    | ((x,v')::t) => add_varnames_v (add_string x $ add_varnames_v dict v') (v_header boolv t)
    | [] => dict)
  | v_varbit bitv w => dict
  | v_ext_ref i => dict
  | v_bot => dict
End

Definition add_varnames_s_def:
 add_varnames_s s dict =
  case s of
    s_sing v => add_varnames_v dict v
  | s_range bitv bitv' => dict
  | s_mask bitv bitv' => dict
  | s_univ => dict
End

Definition add_varnames_s_list_def:
 (add_varnames_s_list [] dict = dict) /\
 (add_varnames_s_list (h::t) dict =
  add_varnames_s_list t (add_varnames_s h dict))
End

Definition add_varnames_e_def:
 add_varnames_e dict e =
  case e of
    e_v v => add_varnames_v dict v
  | e_var varn =>
   add_varnames_varn dict varn
  | e_list el =>
   (case el of
    | (h::t) =>
     add_varnames_e (add_varnames_e dict h) (e_list t)
    | [] => dict)
  | e_acc e x =>
   add_string x $ add_varnames_e dict e
  | e_unop unop e =>
   add_varnames_e dict e
  | e_cast cast e =>
   add_varnames_e dict e
  | e_binop e1 binop e2 =>
   add_varnames_e (add_varnames_e dict e1) e2
  | e_concat e1 e2 =>
   add_varnames_e (add_varnames_e dict e1) e2
  | e_slice e1 e2 e3 =>
   add_varnames_e (add_varnames_e (add_varnames_e dict e3) e2) e1
  | e_call funn el =>
   (case el of
    | (h::t) =>
     add_varnames_e (add_varnames_e dict h) (e_call funn t)
    | [] => add_varnames_funn dict funn)
  | e_select e s_list_x_list x =>
   (case s_list_x_list of
    | ((s_list, x')::t) =>
     add_varnames_e (add_string x' $ add_varnames_s_list s_list dict) (e_select e t x)
    | [] => add_string x $ add_varnames_e dict e)
  | e_struct x_e_list =>
   (case x_e_list of
    | ((x,e)::t) =>
     add_varnames_e (add_string x $ add_varnames_e dict e) (e_struct t)
    | [] => dict)
  | e_header validity x_e_list =>
   (case x_e_list of
    | ((x,e)::t) =>
     add_varnames_e (add_string x $ add_varnames_e dict e) (e_header validity t)
    | [] => dict)
  | e_saved e v =>
   add_varnames_v (add_varnames_e dict e) v
End

Definition add_varnames_arch_block_def:
 add_varnames_arch_block arch_block dict =
  case arch_block of
    arch_block_inp => dict
  | arch_block_pbl x el =>
   add_string x $ add_varnames_e dict (e_list el)
  | arch_block_ffbl x => add_string x dict
  | arch_block_out => dict
End

Definition add_varnames_ab_list_def:
 add_varnames_ab_list ab_list dict =
  FOLDR add_varnames_arch_block dict ab_list
End

Definition add_varnames_arg_def:
 add_varnames_arg (string, d) dict =
  if IS_NONE $ ALOOKUP dict string
  then p4$AUPDATE dict (string, ^new_dict_entry)
  else dict
End

Definition add_varnames_args_def:
 add_varnames_args args dict =
  FOLDR add_varnames_arg dict args
End

Definition add_varnames_lval_def:
 add_varnames_lval lval dict =
  case lval of
    lval_varname varn =>
   add_varnames_varn dict varn
  | lval_null => dict
  | lval_field lval' x =>
   add_varnames_lval lval' (add_string x dict)
  | lval_slice lval' e1 e2 =>
   add_varnames_lval lval' $ add_varnames_e (add_varnames_e dict e1) e2
  | lval_paren lval' =>
   add_varnames_lval lval' dict
End

Definition add_varnames_tau_def:
 add_varnames_tau dict tau =
  case tau of
    tau_bool => dict
  | tau_bit num_exp => dict
  | tau_bot => dict
  | tau_xtl struct_ty x_tau_list =>
   (case x_tau_list of
    | ((x,tau')::t) => 
     add_varnames_tau (add_varnames_tau (add_string x dict) tau') (tau_xtl struct_ty t)
    | [] => dict)
  | tau_varbit num_exp => dict
  | tau_ext => dict
End

Definition add_varnames_t_scope_def:
 add_varnames_t_scope (varn, (tau, lval_opt)) dict =
  let dict' = add_varnames_varn dict varn in
  let dict'' = add_varnames_tau dict tau in
  (case lval_opt of
     SOME lval =>
    add_varnames_lval lval dict''
   | NONE => dict'')
End

Definition add_varnames_t_scope_list_def:
 add_varnames_t_scope_list (t_scope_list:t_scope) dict =
  FOLDR add_varnames_t_scope dict t_scope_list
End

Definition add_varnames_stmt_def:
 add_varnames_stmt stmt dict =
  case stmt of
    stmt_empty => dict
  | stmt_ass lval e =>
   add_varnames_lval lval $ add_varnames_e dict e
  | stmt_cond e stmt1 stmt2 =>
   add_varnames_stmt stmt1 $ add_varnames_stmt stmt2 $ add_varnames_e dict e
  | stmt_block t_scope stmt =>
   add_varnames_stmt stmt $ add_varnames_t_scope_list t_scope dict
  | stmt_ret e =>
   add_varnames_e dict e
  | stmt_seq stmt1 stmt2 =>
   add_varnames_stmt stmt1 $ add_varnames_stmt stmt2 dict
  | stmt_trans e =>
   add_varnames_e dict e
  | stmt_app x el =>
   add_string x $ add_varnames_e dict (e_list el)
  | stmt_ext => dict
End

Definition add_varnames_func_def:
 add_varnames_func (x, (body, args)) dict =
  add_string x $ add_varnames_stmt body $ add_varnames_args args dict
End

Definition add_varnames_func_map_def:
 add_varnames_func_map (func_map:func_map) dict =
  FOLDR add_varnames_func dict func_map
End

Definition add_varnames_tbl_def:
 add_varnames_tbl (x1, (mkl, (x2, el))) dict =
  add_string x1 $
  add_string x2 $
  add_varnames_e dict (e_list el)
End

Definition add_varnames_tbl_map_def:
 add_varnames_tbl_map (tbl_map:tbl_map) dict =
  FOLDR add_varnames_tbl dict tbl_map
End

Definition add_varnames_pars_state_def:
 add_varnames_pars_state (x, body) dict =
  add_string x $ add_varnames_stmt body dict
End

Definition add_varnames_pars_map_def:
 add_varnames_pars_map (pars_map:pars_map) dict =
  FOLDR add_varnames_pars_state dict pars_map
End

Definition add_varnames_pblock_def:
 add_varnames_pblock (x, (pbl_type, x_d_l, b_func_map, t_scope, pars_map, tbl_map):pblock) dict =
  add_string x $
  add_varnames_args x_d_l $
  add_varnames_func_map b_func_map $
  add_varnames_t_scope_list t_scope $
  add_varnames_pars_map pars_map $
  add_varnames_tbl_map tbl_map dict
End

Definition add_varnames_pblock_map_def:
 add_varnames_pblock_map (pblock_map:pblock_map) dict =
  FOLDR add_varnames_pblock dict pblock_map
End

Definition add_varnames_ffblock_def:
 add_varnames_ffblock (x, ffblock) dict =
  add_string x dict
End

Definition add_varnames_ffblock_map_def:
 add_varnames_ffblock_map (ffblock_map:'a ffblock_map) dict =
  FOLDR add_varnames_ffblock dict ffblock_map
End

Definition add_varnames_actx_def:
 add_varnames_actx dict ((ab_list, pblock_map, ffblock_map, input_f, output_f, copyin_pbl, copyout_pbl, apply_table_f, ext_map, func_map, get_oracle_index, set_oracle_index, random_oracle):'a actx) =
  add_varnames_ab_list ab_list $
  add_varnames_pblock_map pblock_map $
  add_varnames_ffblock_map ffblock_map $
  (* Note: Variable names from ext map should already be included in dict *)
  add_varnames_func_map func_map dict
End


(** Transforming an actx to an actx' **)

Definition transform_funn_def:
 transform_funn dict funn =
  case funn of
    funn_name name =>
   ALOOKUP dict name >>= \word. SOME $ funn_name_cake word
  | funn_inst ext_obj_name =>
   ALOOKUP dict ext_obj_name >>= \word. 
   SOME $ funn_inst_cake word
  | funn_ext ext_obj_name func_name =>
   ALOOKUP dict ext_obj_name >>= \word.
   ALOOKUP dict func_name >>= \word'. 
   SOME $ funn_ext_cake word word'
End

Definition transform_varn_def:
 transform_varn dict varn =
  case varn of
    varn_name name =>
   ALOOKUP dict name >>= \word. SOME $ varn_name_cake word
  | varn_star funn =>
   transform_funn dict funn >>=
   \funn'. SOME $ varn_star_cake funn'
End

(* TODO: oMAP??? Make better *)
Definition oFOLDR_def:
 (oFOLDR f []     = SOME []) /\
 (oFOLDR f (h::t) =
  f h >>=
  \res. oFOLDR f t >>=
  \res_list. SOME $ res::res_list)
End

Definition oFOLDL_def:
 (oFOLDL f e []     = SOME e) /\
 (oFOLDL f e (h::t) =
  f h >>=
  \res. oFOLDL f (res::e) t)
End

Definition transform_string_list_def:
 (transform_string_list dict []     acc = SOME acc) /\
 (transform_string_list dict (h::t) acc =
  let res_opt = ALOOKUP dict h in
  case res_opt of
    SOME w =>
   transform_string_list dict t (w::acc)
  | NONE => NONE)
End

Definition transform_v_def:
 (transform_v dict v =
  case v of
    v_bool boolv => SOME $ v_bool_cake boolv
  | v_bit bitv => SOME $ v_bit_cake bitv
  | v_str x =>
   ALOOKUP dict x >>= \word.
   SOME $ v_str_cake word
  | v_struct x_v_list =>
   (* Note: Recursing like this is infinitely faster than unzipping x_v_list and
    * transforming each list separately *)
   (case x_v_list of
    | ((x,v')::t) =>
     ALOOKUP dict x >>=
     \w. transform_v dict v' >>=
     \v''.
      (case transform_v dict (v_struct t) of
       | SOME $ v_struct_cake t' => SOME $ v_struct_cake ((w, v'')::t')
       | _ => NONE)
    | [] => SOME $ v_struct_cake [])
  | v_header boolv x_v_list =>
   (case x_v_list of
    | ((x,v')::t) =>
     ALOOKUP dict x >>=
     \w. transform_v dict v' >>=
     \v''.
      (case transform_v dict (v_struct t) of
       | SOME $ v_struct_cake t' => SOME $ v_header_cake boolv ((w, v'')::t')
       | _ => NONE)
    | [] => SOME $ v_header_cake boolv [])
  (* Variable-width bit-strings are not supported by the CakeML-adjusted semantics *)
  | v_varbit bitv w => NONE
  | v_ext_ref i => SOME $ v_ext_ref_cake i
  | v_bot => SOME $ v_bot_cake)
End

(* Note this only permits matching with up to 128 bits *)
(* TODO: Why the tupled width? *)
val transform_s_def = Define
 (if matching_optimization
  then
   ‘transform_s dict s =
    case s of
     s_sing v =>
    (case v of
     | v_bit (bl, n) =>
      if n <= 128
      then if n <= 64
      then SOME (s_sing_cake $ (0w, v2w bl), n)
      else SOME (s_sing_cake $ (v2w $ TAKE (n-64) bl, v2w $ DROP (n-64) bl), n)
      else NONE
     | _ => NONE)
   | s_range (bl1, n1) (bl2, n2) =>
    if n1 <= 128 /\ n2 <= 128
    then
     let w'1 = if n1 <= 64 then 0w else v2w $ TAKE (n1-64) bl1 in
     let w'2 = if n1 <= 64 then v2w bl1 else v2w $ DROP (n1-64) bl1 in
     let w''1 = if n2 <= 64 then 0w else v2w $ TAKE (n2-64) bl2 in
     let w''2 = if n2 <= 64 then v2w bl2 else v2w $ DROP (n2-64) bl2 in
      SOME (s_range_cake (w'1, w'2) (w''1, w''2), n1)
    else NONE
   | s_mask (bl1, n1) (bl2, n2) =>
    if n1 <= 128 /\ n2 <= 128
    then
     let w'1 = if n1 <= 64 then 0w else v2w $ TAKE (n1-64) bl1 in
     let w'2 = if n1 <= 64 then v2w bl1 else v2w $ DROP (n1-64) bl1 in
     let w''1 = if n2 <= 64 then 0w else v2w $ TAKE (n2-64) bl2 in
     let w''2 = if n2 <= 64 then v2w bl2 else v2w $ DROP (n2-64) bl2 in
      SOME (s_mask_cake (w'1, w'2) (w''1, w''2), n1)
    else NONE
   | s_univ => SOME (s_univ_cake, 0)’
  else
   (* Matching compares singleton keys by equality, so they may be any value, such as
    * the booleans of a bool table key; the width is that of a bit vector *)
   ‘transform_s dict s =
    case s of
     s_sing v =>
      transform_v dict v >>=
      \v'. SOME $ (s_sing_cake v', (case v of v_bit (bl, n) => n | v_bool b => 1 | _ => 0))
   | s_range (bl1, n1) (bl2, n2) =>
    SOME $ (s_range_cake (bl1, n1) (bl2, n2), n1)
   | s_mask (bl1, n1) (bl2, n2) =>
    SOME $ (s_mask_cake (bl1, n1) (bl2, n2), n1)
   | s_univ => SOME $ (s_univ_cake, 0)’)
;

Definition transform_e_def:
 (transform_e dict e =
  case e of
    e_v v =>
   transform_v dict v >>=
   \v'. SOME $ e_v_cake v'
  | e_var varn =>
   transform_varn dict varn >>=
   \varn'. SOME $ e_var_cake varn'
  | e_list el =>
   (case el of
      (h::t) =>
     transform_e dict h >>=
     \e'. transform_e dict (e_list t) >>=
     \e''.
      (case e'' of
         e_list_cake t' => SOME $ e_list_cake (e'::t')
       | _ => NONE)
    | [] => SOME $ e_list_cake [])
  | e_acc e x =>
   transform_e dict e >>=
   \e'. ALOOKUP dict x >>= 
   \x'. SOME $ e_acc_cake e' x'
  | e_unop unop e =>
   transform_e dict e >>=
   \e'. SOME $ e_unop_cake unop e'
  | e_cast cast e =>
   transform_e dict e >>=
   \e'. SOME $ e_cast_cake cast e'
  | e_binop e1 binop e2 =>
   transform_e dict e1 >>=
   \e1'. transform_e dict e2 >>=
   \e2'. SOME $ e_binop_cake e1' binop e2'
  | e_concat e1 e2 =>
   transform_e dict e1 >>=
   \e1'. transform_e dict e2 >>=
   \e2'. SOME $ e_concat_cake e1' e2'
  | e_slice e1 e2 e3 =>
   transform_e dict e1 >>=
   \e1'. transform_e dict e2 >>=
   \e2'. transform_e dict e3 >>=
   \e3'. SOME $ e_slice_cake e1' e2' e3'
  | e_call funn el =>
    transform_funn dict funn >>= \funn'.
   (case el of
      (h::t) =>
     transform_e dict h >>=
     \e'. transform_e dict (e_list t) >>=
     \e''.
      (case e'' of
         e_list_cake t' => SOME $ e_call_cake funn' (e'::t')
       | _ => NONE)
    | [] => SOME $ e_call_cake funn' [])
  | e_select e s_list_x_list x =>
   let (s_list_list, x_list) = UNZIP s_list_x_list in
   transform_e dict e >>=
   \e'. (oFOLDR (oFOLDR (transform_s dict))) s_list_list >>=
   \s_n_list_list'. (oFOLDR (ALOOKUP dict)) x_list >>=
   \x_list'. ALOOKUP dict x >>=
   \x'. let (s_list_list', n_list_list) = UNZIP $ MAP UNZIP s_n_list_list' in
    SOME $ e_select_cake e' (ZIP (s_list_list', x_list')) x' n_list_list
  | e_struct x_e_list =>
   (case x_e_list of
      ((x,e)::t) =>
     ALOOKUP dict x >>=
     \x'. transform_e dict e >>=
     \e'. transform_e dict (e_struct t) >>=
     \e''.
      (case e'' of
         e_struct_cake t' => SOME $ e_struct_cake ((x', e')::t')
       | _ => NONE)
    | [] => SOME $ e_struct_cake [])
  | e_header validity x_e_list =>
   (case x_e_list of
      ((x,e)::t) =>
     ALOOKUP dict x >>=
     \x'. transform_e dict e >>=
     \e'. transform_e dict (e_header validity t) >>=
     \e''.
      (case e'' of
         e_header_cake validity' t' => SOME $ e_header_cake validity' ((x', e')::t')
       | _ => NONE)
    | [] => SOME $ e_header_cake validity [])
  (* Saved arguments only arise during execution *)
  | e_saved e v => NONE)
End

(* TODO: Is this the best way of handling lists of e in other dataytypes than e? *)
Definition transform_e_list_def:
 transform_e_list dict el =
  transform_e dict (e_list el) >>=
  \el'.
   case el' of
      e_list_cake el'' =>
     SOME el''
    | _ => NONE
End

Definition transform_arch_block_def:
 transform_arch_block dict arch_block =
  case arch_block of
    arch_block_inp => SOME arch_block_inp_cake
  | arch_block_pbl x el =>
   ALOOKUP dict x >>=
   \x'. transform_e_list dict el >>=
   \el'. SOME $ arch_block_pbl_cake x' el'
  | arch_block_ffbl x =>
   ALOOKUP dict x >>=
   \x'. SOME $ arch_block_ffbl_cake x'
  | arch_block_out =>
   SOME arch_block_out_cake
End

Definition transform_ab_list_def:
 transform_ab_list dict ab_list =
  oFOLDR (transform_arch_block dict) ab_list
End

Definition transform_lval_def:
 transform_lval dict lval =
  case lval of
    lval_varname varn =>
   transform_varn dict varn >>=
   \varn'. SOME $ lval_varname_cake varn'
  | lval_null => SOME $ lval_null_cake
  | lval_field lval' x =>
   transform_lval dict lval' >>=
   \lval''. ALOOKUP dict x >>=
   \word. SOME $ lval_field_cake lval'' word
  | lval_slice lval' e1 e2 =>
   transform_lval dict lval' >>=
   \lval''. transform_e dict e1 >>=
   \e1'. transform_e dict e2 >>=
   \e2'. SOME $ lval_slice_cake lval'' e1' e2'
  | lval_paren lval' =>
   transform_lval dict lval' >>=
   \lval''. SOME $ lval_paren_cake lval''
End

Definition transform_tau_def:
 (transform_tau dict tau =
  case tau of
     tau_bool => SOME $ tau_bool_cake 
   | tau_bit num_exp => SOME $ tau_bit_cake num_exp
   | tau_bot => SOME $ tau_bot_cake
   | tau_xtl struct_ty x_tau_list =>
    (case x_tau_list of
      ((x,tau')::t) =>
     ALOOKUP dict x >>=
     \x'. transform_tau dict tau' >>=
     \tau''.
      (case transform_tau dict (tau_xtl struct_ty t) of
         SOME $ tau_xtl_cake struct_ty' t' =>
         SOME $ tau_xtl_cake struct_ty' ((x', tau'')::t')
       | _ => NONE)
    | [] => SOME $ tau_xtl_cake struct_ty [])
   | tau_varbit num_exp => NONE
   | tau_ext => SOME $ tau_ext_cake)
End

Definition transform_t_scope_def:
 transform_t_scope dict (varn, (tau, lval_opt)) =
  transform_varn dict varn >>=
  \varn'. transform_tau dict tau >>=
  \tau'.
  (case lval_opt of
     SOME lval =>
    transform_lval dict lval >>= 
    \lval'. SOME (varn', (tau', SOME lval'))
   | NONE =>
    SOME (varn', (tau', NONE)))
End

Definition transform_t_scope_list_def:
 (transform_t_scope_list dict (t_scope_list:t_scope) =
   oFOLDR (transform_t_scope dict) t_scope_list)
End

Definition transform_stmt_def:
 transform_stmt dict stmt =
  case stmt of
    stmt_empty => SOME $ stmt_empty_cake
  | stmt_ass lval e =>
   transform_lval dict lval >>=
   \lval'. transform_e dict e >>=
   \e'. SOME $ stmt_ass_cake lval' e'
  | stmt_cond e stmt1 stmt2 =>
   transform_e dict e >>=
   \e'. transform_stmt dict stmt1 >>=
   \stmt1'. transform_stmt dict stmt2 >>=
   \stmt2'. SOME $ stmt_cond_cake e' stmt1' stmt2'
  | stmt_block t_scope stmt =>
   transform_t_scope_list dict t_scope >>=
   \t_scope'. transform_stmt dict stmt >>=
   \stmt'. SOME $ stmt_block_cake t_scope' stmt'
  | stmt_ret e =>
   transform_e dict e >>=
   \e'. SOME $ stmt_ret_cake e'
  | stmt_seq stmt1 stmt2 =>
   transform_stmt dict stmt1 >>=
   \stmt1'. transform_stmt dict stmt2 >>=
   \stmt2'. SOME $ stmt_seq_cake stmt1' stmt2'
  | stmt_trans e =>
   transform_e dict e >>=
   \e'. SOME $ stmt_trans_cake e'
  | stmt_app x el =>
   ALOOKUP dict x >>=
   \w. transform_e_list dict el >>=
   \el'. SOME $ stmt_app_cake w el'
  | stmt_ext => SOME stmt_ext_cake
End

Definition transform_arg_def:
 transform_arg dict (x,d) =
  ALOOKUP dict x >>= \word. SOME (word, d)
End

Definition transform_args_def:
 (transform_args dict args =
   oFOLDR (transform_arg dict) args)
End

Definition transform_func_def:
 transform_func dict (x, (body, args)) =
  ALOOKUP dict x >>=
  \x'. transform_stmt dict body >>=
  \body'. transform_args dict args >>=
  \args. SOME (x', (body', args))
End

Definition transform_func_map_def:
 (transform_func_map dict (func_map:func_map) =
   (oFOLDR (transform_func dict) func_map):func_map_cake option)
End

Definition transform_tbl_def:
 transform_tbl dict (x1, (mkl, (x2, el))) =
  ALOOKUP dict x1 >>=
  \w. ALOOKUP dict x2 >>=
  \w'. transform_e_list dict el >>=
  \el'. SOME (w, (mkl, (w', el')))
End

Definition transform_tbl_map_def:
 (transform_tbl_map dict (tbl_map:tbl_map) =
  (oFOLDR (transform_tbl dict) tbl_map):tbl_map_cake option)
End

Definition transform_pars_state_def:
 transform_pars_state dict (x, body) =
  ALOOKUP dict x >>=
  \w. transform_stmt dict body >>=
  \body'. SOME (w, body')
End

Definition transform_pars_map_def:
 (transform_pars_map dict (pars_map:pars_map) =
  (oFOLDR (transform_pars_state dict) pars_map):pars_map_cake option)
End

Definition transform_pblock_def:
 transform_pblock dict (x, (pbl_type, x_d_l, b_func_map, t_scope, pars_map, tbl_map):pblock) =
  ALOOKUP dict x >>=
  \w. transform_args dict x_d_l >>=
  \args'. transform_func_map dict b_func_map >>=
  \b_func_map'. transform_t_scope_list dict t_scope >>=
  \t_scope'. transform_pars_map dict pars_map >>=
  \pars_map'. transform_tbl_map dict tbl_map >>=
  \tbl_map'. SOME (w, (pbl_type, args', b_func_map', t_scope', pars_map', tbl_map'))
End

Definition transform_pblock_map_def:
 (transform_pblock_map dict (pblock_map:pblock_map) =
  (oFOLDR (transform_pblock dict) pblock_map):pblock_map_cake option)
End

Definition transform_ffblock_def:
 transform_ffblock dict (x, ffblock) =
  ALOOKUP dict x >>=
  \w. SOME (w, ffblock)
End

Definition transform_ffblock_map_def:
 (transform_ffblock_map dict (ffblock_map:'a ffblock_map) =
  (oFOLDR (transform_ffblock dict) ffblock_map):(identifier, 'a ffblock) alist option)
End

Definition transform_ext_map_def:
 transform_ext_map dict (ext_map:v1model_ascope ext_map) =
   SOME ([(^(get_id "header"),NONE,
     [(^(get_id "isValid"),[(^(get_id "this"):identifier,d_in)],header_is_valid_cake);
      (^(get_id "setValid"),[(^(get_id "this"),d_inout)],header_set_valid_cake);
      (^(get_id "setInvalid"),[(^(get_id "this"),d_inout)],header_set_invalid_cake)]);
    (^(get_id ""),NONE,
     [(^(get_id "mark_to_drop"),[(^(get_id "standard_metadata"),d_inout)],v1model_mark_to_drop_cake);
      (^(get_id "verify"),[(^(get_id "condition"),d_in); (^(get_id "err"),d_in)],v1model_verify_cake);

    (^(get_id "verify_checksum"),
     [(^(get_id "condition"),d_in); (^(get_id "data"),d_in); (^(get_id "checksum"),d_in); (^(get_id "algo"),d_none)],
     v1model_verify_checksum_cake);
    (^(get_id "update_checksum"),
     [(^(get_id "condition"),d_in); (^(get_id "data"),d_in); (^(get_id "checksum"),d_inout);
      (^(get_id "algo"),d_none)],v1model_update_checksum_cake);
    (^(get_id "verify_checksum_with_payload"),
     [(^(get_id "condition"),d_in); (^(get_id "data"),d_in); (^(get_id "checksum"),d_in); (^(get_id "algo"),d_none)],
     v1model_verify_checksum_with_payload_cake);
    (^(get_id "update_checksum_with_payload"),
     [(^(get_id "condition"),d_in); (^(get_id "data"),d_in); (^(get_id "checksum"),d_inout);
      (^(get_id "algo"),d_none)],v1model_update_checksum_with_payload_cake);
    (^(get_id "hash"),
     [(^(get_id "result"),d_out); (^(get_id "algo"),d_none); (^(get_id "base"),d_in);
      (^(get_id "data"),d_in); (^(get_id "max"),d_in)],v1model_hash_cake);
    (^(get_id "truncate"),[(^(get_id "length"),d_in)],v1model_truncate_cake);
    (^(get_id "assert"),[(^(get_id "check"),d_in)],v1model_assert_cake);
    (^(get_id "assume"),[(^(get_id "check"),d_in)],v1model_assume_cake)]);
      
    (^(get_id "packet_in"),NONE,
     [(^(get_id "extract"),[(^(get_id "this"),d_in); (^(get_id "headerLvalue"),d_out)],
       v1model_packet_in_extract_cake);

    (^(get_id "lookahead"),[(^(get_id "this"),d_in); (^(get_id "targ1"),d_in)],v1model_packet_in_lookahead_cake);
    (^(get_id "advance"),[(^(get_id "this"),d_in); (^(get_id "bits"),d_in)],v1model_packet_in_advance_cake)

]);
    (^(get_id "packet_out"),NONE,
     [(^(get_id "emit"),[(^(get_id "this"),d_in); (^(get_id "data"),d_in)],v1model_packet_out_emit_cake)]);

  (^(get_id "direct_counter"),
   SOME ([(^(get_id "this"),d_out); (^(get_id "type"),d_none)],v1model_direct_counter_construct_cake),
   [(^(get_id "count"),[(^(get_id "this"),d_out)],v1model_direct_counter_count_cake)]);
  (^(get_id "direct_meter"),
   SOME ([(^(get_id "this"),d_out); (^(get_id "type"),d_none); (^(get_id "targ1"), d_in)],v1model_direct_meter_construct_cake),
   []);
  (^(get_id "action_selector"),
   SOME ([(^(get_id "this"),d_out); (^(get_id "algorithm"),d_none); (^(get_id "size"), d_none); (^(get_id "outputWidth"), d_none)],v1model_action_selector_construct_cake),
   []);
    (^(get_id "register"),
     SOME
       ([(^(get_id "this"),d_out); (^(get_id "size"),d_none); (^(get_id "targ1"),d_in)],register_construct_cake),
     [(^(get_id "read"),[(^(get_id "this"),d_in); (^(get_id "result"),d_out); (^(get_id "index"),d_in)],register_read_cake);
      (^(get_id "write"),[(^(get_id "this"),d_in); (^(get_id "index"),d_in); (^(get_id "value"),d_in)],register_write_cake)]);
    (^(get_id "counter"),
     SOME
       ([(^(get_id "this"),d_out); (^(get_id "size"),d_none); (^(get_id "type"),d_none)],counter_construct_cake),
     [(^(get_id "count"),[(^(get_id "this"),d_in); (^(get_id "index"),d_in)],counter_count_cake)])
 ]):v1model_ascope_cake ext_map_cake option
End

Definition transform_v_map_def:
 transform_v_map dict v_map =
  oFOLDR (\(x, v). case ALOOKUP dict x of SOME w => transform_v dict v >>= \v'. SOME (w, v') | NONE => NONE) v_map
End

val transform_core_v_ext_def =
 if io_optimization
 then Define
 ‘transform_core_v_ext core_ext_obj =
  case core_ext_obj of
  | core_v_ext_packet bl =>
   (case bool_list_to_byte_list bl of
     SOME byte_list =>
      SOME $ core_v_ext_packet_cake byte_list
    | NONE => NONE)’
 else Define
 ‘transform_core_v_ext core_ext_obj =
  case core_ext_obj of
  | core_v_ext_packet bl =>
   SOME $ core_v_ext_packet_cake bl’
;

Definition transform_ext_obj_map_def:
 transform_ext_obj_map ext_obj_map =
  oFOLDR (\(n, ext_obj).
          case ext_obj of
            INL core_ext_obj =>
           (case transform_core_v_ext core_ext_obj of
             SOME core_ext_obj' => SOME $ (n, INL core_ext_obj')
            | NONE => NONE)
          | INR arch_ext_obj => SOME $ (n, INR arch_ext_obj))
         ext_obj_map
End

(*

Definition transform_ctrl_def:
 transform_ctrl dict ctrl =
  oFOLDR (\(x, v). case ALOOKUP dict x of SOME word => SOME (word, v) | NONE => NONE) ctrl
End
(*
“a:v1model_ctrl”
*)

Definition transform_input_f_def:
 transform_input_f dict input_f =
  \arg:v1model_ascope_cake. (input_f $ transform_ascope' dict) arg >>=
  \(io_list, ascope'). transform_ascope dict ascope' >>=
  \ascope''. SOME (io_list, ascope'')
End
*)

Definition transform_tbl_regular_def:
 (transform_tbl_regular dict [] = SOME []) /\
 (transform_tbl_regular dict (((s_l, n:num), str, e_l)::t) =
  oFOLDR (\s. transform_s dict s >>= \s'_n. SOME (FST s'_n)) s_l >>=
  \s'_l. ALOOKUP dict str >>=
  \id. transform_e_list dict e_l >>=
  \e'_l. transform_tbl_regular dict t >>=
  \t'. SOME (((s'_l, n), id, e'_l)::t')
)
End

(* TODO: Do this better now *)
Definition transform_ctrl_empty_def:
 transform_ctrl_empty dict (ctrl:v1model_ctrl) =
  ((oFOLDR (\(x, tbl). ALOOKUP dict x >>= \w. SOME (w, (tbl_regular_cake []):tbl_cake)) (FST ctrl)):v1model_ctrl_cake option)
(*
  (oFOLDR (\(x, v). case ALOOKUP dict x of SOME w => SOME (w, []:(((e_list_cake -> bool) # num), string # e_list_cake) alist) | NONE => NONE) ctrl)
*)
End

Definition transform_ascope_def:
 transform_ascope dict (counter, ext_obj_map, v_map, ctrl, oracle_index:num) ctrl' =
  transform_ext_obj_map ext_obj_map >>=
  \ext_obj_map'. transform_v_map dict v_map >>=
  \v_map'.
  (* transform_ctrl dict ctrl >>=
  \ctrl'. *)
  SOME (counter, ext_obj_map', v_map', ctrl')
End

(* Given an alist of translations from strings to identifier, transforms an actx to an actx'. *)
(* TODO: Change the architectural representation so you can translate input_f and apply_table_f properly also *)
Definition transform_actx_def:
 transform_actx dict ((ab_list, pblock_map, ffblock_map, input_f, output_f, copyin_pbl, copyout_pbl, apply_table_f, ext_map, func_map, get_oracle_index, set_oracle_index, random_oracle):v1model_ascope actx) =
  transform_ab_list dict ab_list >>=
  \ab_list'. transform_pblock_map dict pblock_map >>=
  \pblock_map'. transform_ffblock_map dict ffblock_map >>=
  \ffblock_map'. transform_ext_map dict ext_map >>=
  \ext_map'. transform_func_map dict func_map >>=
  \func_map'. SOME (ab_list':ab_list_cake, pblock_map':pblock_map_cake, ext_map':v1model_ascope_cake ext_map_cake, func_map':func_map_cake)
End
(*
“transform_actx ^actx ^dict”
*)

val transform_io_list_def =
 if io_optimization
 then Define
 ‘transform_io_list io_list =
   oFOLDR (\(bl, p). case bool_list_to_byte_list bl of SOME w => SOME (w, p) | NONE => NONE) io_list’
 else Define
 ‘transform_io_list io_list = SOME io_list’
;

Definition transform_aenv_def:
 transform_aenv dict (i, io_list, io_list', ascope) ctrl' =
  transform_ascope dict ascope ctrl' >>=
  \ascope'. transform_io_list io_list >>=
  \io_list''. transform_io_list io_list' >>=
  \io_list'''. SOME (i, io_list'', io_list''', ascope')
End

Definition transform_scope_entry_def:
 transform_scope_entry dict (varn, (v, lval_opt)) =
  transform_varn dict varn >>=
  \varn'. transform_v dict v >>=
  \v'.
  (case lval_opt of
     SOME lval =>
    transform_lval dict lval >>= 
    \lval'. SOME (varn', (v', SOME lval'))
   | NONE =>
    SOME (varn', (v', NONE)))
End

Definition transform_scope_def:
 (transform_scope dict scope =
   (oFOLDR (transform_scope_entry dict) scope):scope_cake option)
End

Definition transform_scope_list_def:
 (transform_scope_list dict (scope_list:scope_list) =
  (oFOLDR (transform_scope dict) scope_list):scope_list_cake option)
End

Definition transform_status_def:
 transform_status dict status =
  case status of
    status_running => SOME $ status_running_cake
  | status_returnv v =>
   transform_v dict v >>=
   \v'. SOME $ status_returnv_cake v'
  | status_trans x =>
   ALOOKUP dict x >>=
   \w. SOME $ status_trans_cake w
End

Definition transform_astate_def:
 transform_astate dict ((aenv, g_scope_list, arch_frame_list, status):v1model_ascope astate) ctrl' =
  transform_aenv dict aenv ctrl' >>=
  \aenv'. transform_scope_list dict g_scope_list >>=
  (* TODO: arch_frame_list transformation hard-coded, for now *)
  \g_scope_list'. transform_status dict status >>=
  \status'. SOME ((aenv':v1model_ascope_cake aenv_cake, g_scope_list':g_scope_list_cake, arch_frame_list_empty_cake, status'):v1model_ascope_cake astate_cake)
End

(********)
(* eBPF *)
(********)

Definition transform_ebpf_ext_map_def:
 transform_ebpf_ext_map dict (ext_map:ebpf_ascope ext_map) =
   SOME ([(^(get_id "header"),NONE,
     [(^(get_id "isValid"),[(^(get_id "this"):identifier,d_in)],header_is_valid_cake);
      (^(get_id "setValid"),[(^(get_id "this"),d_inout)],header_set_valid_cake);
      (^(get_id "setInvalid"),[(^(get_id "this"),d_inout)],header_set_invalid_cake)]);
    (^(get_id ""),NONE,
     [(^(get_id "verify"),[(^(get_id "condition"),d_in); (^(get_id "err"),d_in)],ebpf_verify_cake)]);      
    (^(get_id "packet_in"),NONE,
     [(^(get_id "extract"),[(^(get_id "this"),d_in); (^(get_id "headerLvalue"),d_out)],
       ebpf_packet_in_extract_cake);
      (^(get_id "lookahead"),[(^(get_id "this"),d_in); (^(get_id "targ1"),d_in)],ebpf_packet_in_lookahead_cake);
      (^(get_id "advance"),[(^(get_id "this"),d_in); (^(get_id "bits"),d_in)],ebpf_packet_in_advance_cake)
     ]);
    (^(get_id "packet_out"),NONE,
     [(^(get_id "emit"),[(^(get_id "this"),d_in); (^(get_id "data"),d_in)],ebpf_packet_out_emit_cake)]);
    (^(get_id "CounterArray"),
     SOME
       ([(^(get_id "this"),d_out); (^(get_id "max_index"),d_none); (^(get_id "sparse"),d_none)],
        CounterArray_construct_cake),
     [(^(get_id "increment"),[(^(get_id "this"),d_in); (^(get_id "index"),d_in)],CounterArray_increment_cake);
      (^(get_id "add"),[(^(get_id "this"),d_in); (^(get_id "index"),d_in); (^(get_id "value"),d_in)],
       CounterArray_add_cake)])
 ]):ebpf_ascope_cake ext_map_cake option
End

(* The hol4p4exe modes of the import tool exclude the programs that use externs
 * outside the list in p4_from_json/hol4p4exe_externs.sml, so the extern maps
 * above must implement exactly the externs listed there *)
local
 (* The (object, method) pairs of the extern map in the definition def, and of
  * the list. A pair (object, NONE) stands for the object itself. *)
 fun pairs_of_def def =
  let
   val objs = fst $ listSyntax.dest_list $ optionSyntax.dest_some $ rhs $ snd $ strip_forall $ concl def;
   fun pairs obj =
    let
     val (obj_id, rest) = dest_pair obj;
     val meths = fst $ listSyntax.dest_list $ snd $ dest_pair rest;
    in
     (obj_id, NONE)::(map (fn meth => (obj_id, SOME (fst $ dest_pair meth))) meths)
    end;
  in
   List.concat (map pairs objs)
  end;
 fun pairs_of_list arch_name =
  List.concat (map (fn (obj, meths) => (get_id obj, NONE)::(map (fn meth => (get_id obj, SOME (get_id meth))) meths))
                   (hol4p4exe_externs.implemented_externs_of arch_name));
 fun pair_eq (obj1, meth_opt1) (obj2, meth_opt2) =
  term_eq obj1 obj2 andalso
  (case (meth_opt1, meth_opt2) of
     (NONE, NONE) => true
   | (SOME meth1, SOME meth2) => term_eq meth1 meth2
   | _ => false);
 fun name_of id =
  case List.find (fn entry => term_eq id (snd $ dest_pair entry)) (fst $ listSyntax.dest_list cake_dict_tm) of
    SOME entry => stringSyntax.fromHOLstring (fst $ dest_pair entry)
  | NONE => term_to_string id;
 fun pair_to_string (obj, NONE) = if name_of obj = "" then "(the externs outside objects)" else name_of obj
   | pair_to_string (obj, SOME meth) = if name_of obj = "" then name_of meth else (name_of obj)^("."^(name_of meth));
 fun minus l1 l2 = List.filter (fn p => not (List.exists (pair_eq p) l2)) l1;
 fun disagreement (arch_name, def) =
  let
   val in_map = pairs_of_def def;
   val in_list = pairs_of_list arch_name;
   fun part (_, []) = []
     | part (descr, pairs) = [descr^(String.concatWith ", " (map pair_to_string pairs))];
  in
   case part ("missing from the map: ", minus in_list in_map)@(part ("missing from the list: ", minus in_map in_list)) of
     [] => []
   | parts => ["the "^(arch_name^(" extern map disagrees with p4_from_json/hol4p4exe_externs.sml ("^((String.concatWith "; " parts)^")")))]
  end;
in
 val _ =
  case List.concat (map disagreement [("v1model", transform_ext_map_def), ("ebpf", transform_ebpf_ext_map_def)]) of
    [] => ()
  | msgs => raise mk_HOL_ERR "p4_cake_transformScript" "extern maps" (String.concatWith ". " msgs);
end

Definition transform_ebpf_actx_def:
 transform_ebpf_actx dict ((ab_list, pblock_map, ffblock_map, input_f, output_f, copyin_pbl, copyout_pbl, apply_table_f, ext_map, func_map, get_oracle_index, set_oracle_index, random_oracle):ebpf_ascope actx) =
  transform_ab_list dict ab_list >>=
  \ab_list'. transform_pblock_map dict pblock_map >>=
  \pblock_map'. transform_ffblock_map dict ffblock_map >>=
  \ffblock_map'. transform_ebpf_ext_map dict ext_map >>=
  \ext_map'. transform_func_map dict func_map >>=
  \func_map'. SOME (ab_list':ab_list_cake, pblock_map':pblock_map_cake, ext_map':ebpf_ascope_cake ext_map_cake, func_map':func_map_cake)
End

(*

val (aenv, g_scope_list, arch_frame_list, status) = dest_astate astate

val (i, io_list, io_list', ascope) = dest_aenv aenv
val (counter, ext_obj_map, v_map, ctrl) = dest_ascope ascope

EVAL “transform_aenv ^dict ^aenv ^ctrl'”
EVAL “(EL 4 ^v_map)”
*)
Definition transform_ebpf_astate_def:
 transform_ebpf_astate dict ((aenv, g_scope_list, arch_frame_list, status):ebpf_ascope astate) ctrl' =
  transform_aenv dict aenv ctrl' >>=
  \aenv'. transform_scope_list dict g_scope_list >>=
  (* TODO: arch_frame_list transformation hard-coded, for now *)
  \g_scope_list'. transform_status dict status >>=
  \status'. SOME ((aenv':ebpf_ascope_cake aenv_cake, g_scope_list':g_scope_list_cake, arch_frame_list_empty_cake, status'):ebpf_ascope_cake astate_cake)
End

val _ = export_theory ();
