open HolKernel boolLib Parse bossLib;

val _ = new_theory "p4_cake_exec_sem";

open p4Theory p4_auxTheory;
open p4_cake_auxLib;

(****************************************)
(* CakeML-adjusted executable semantics *)

(* See p4_cake_auxLib *)
Type identifier = identifier;
Type io_type = if io_optimization then “:word8 list” else “:bool list”;

Datatype:
 funn_cake = 
    funn_name_cake identifier
  | funn_inst_cake identifier
  | funn_ext_cake identifier identifier
End

Datatype:
 varn_cake = 
    varn_name_cake identifier (* CakeML-friendly variable name *)
  | varn_star_cake funn_cake (* function return placeholder *)
End

Datatype:
 v_cake =  
   v_bool_cake boolv
 | v_bit_cake bitv
 | v_str_cake identifier
 | v_struct_cake ((identifier#v_cake) list)
 | v_header_cake boolv ((identifier#v_cake) list)
 | v_ext_ref_cake i
 | v_bot_cake
End

Datatype:
 status_cake =
   status_running_cake
 | status_returnv_cake v_cake
 | status_trans_cake identifier
End

Type v_list_cake = “:(v_cake list)”

(*
Datatype:   
 s_cake =  (* set *)
   s_sing_cake (word64 # word64) (* singleton *)
 | s_range_cake (word64 # word64) (word64 # word64) (* interval *)
 | s_mask_cake (word64 # word64) (word64 # word64) (* bit mask *)
 | s_univ_cake (* universal *)
End
*)
(* Note the optimized version limits matching to 128 bits, same as in the regular executable semantics *)
val _ = Datatype
 (if matching_optimization
  then
   ‘s_cake =  (* set *)
      s_sing_cake (word64 # word64) (* singleton *)
    | s_range_cake (word64 # word64) (word64 # word64) (* interval *)
    | s_mask_cake (word64 # word64) (word64 # word64) (* bit mask *)
    | s_univ_cake (* universal *)’
  else
   ‘s_cake =  (* set *)
      s_sing_cake v_cake (* singleton *)
    | s_range_cake bitv bitv (* interval *)
    | s_mask_cake bitv bitv (* bit mask *)
    | s_univ_cake (* universal *)’);


Type s_list_cake = “:(s_cake list)”

Datatype:
e_cake =
 | e_v_cake v_cake
 | e_var_cake varn_cake
 | e_list_cake (e_cake list)
 | e_acc_cake e_cake identifier
 | e_unop_cake unop e_cake
 | e_cast_cake cast e_cake
 | e_binop_cake e_cake binop e_cake
 | e_concat_cake e_cake e_cake
 | e_slice_cake e_cake e_cake e_cake
 | e_call_cake funn_cake (e_cake list)
 (* The num list list holds the widths of the bitstrings in the sets.
  * This is needed for translating back to regular format *)
 | e_select_cake e_cake ((s_list_cake#identifier) list) identifier (num list list)
 | e_struct_cake ((identifier#e_cake) list)
 | e_header_cake boolv ((identifier#e_cake) list)
End

Datatype:   
 lval_cake = 
   lval_varname_cake varn_cake (* variable name *)
 | lval_null_cake (* null variable *)
 | lval_field_cake lval_cake identifier (* field access *)
 | lval_slice_cake lval_cake e_cake e_cake (* slice array *)
 | lval_paren_cake lval_cake
End

Type e_list_cake = “:(e_cake list)”

Type scope_cake = “:((varn_cake, (v_cake # lval_cake option)) alist)”

Type g_scope_cake = “:scope_cake”

Datatype:   
 tau_cake =  (* type *)
   tau_bool_cake (* boolean *)
 | tau_bit_cake num_exp (* bit-string *)
 | tau_bot_cake (* no value *)
 | tau_xtl_cake struct_ty ((identifier#tau_cake) list) (* struct *)
 | tau_ext_cake (* extern *)
End

Type g_scope_list_cake = “:(scope_cake list)”

Type scope_list_cake = “:(scope_cake list)”

Type ext_fun_cake = “:(('a # g_scope_list_cake # scope_list_cake) -> (('a # scope_list_cake # status_cake) option))”

Type t_scope_cake = “:((varn_cake, (tau_cake # lval_cake option)) alist)”

Datatype:   
 stmt_cake =  (* statement *)
   stmt_empty_cake (* empty statement *)
 | stmt_ass_cake lval_cake e_cake (* assignment *)
 | stmt_cond_cake e_cake stmt_cake stmt_cake (* conditional *)
 | stmt_block_cake t_scope_cake stmt_cake (* block *)
 | stmt_ret_cake e_cake (* return *)
 | stmt_seq_cake stmt_cake stmt_cake (* sequence *)
 | stmt_trans_cake e_cake (* transition *)
 | stmt_app_cake identifier (e_cake list) (* apply *)
 | stmt_ext_cake (* extern *)
End

Type b_func_map_cake = “:((identifier, (stmt_cake # (identifier # d) list)) alist)”

Type func_map_cake = “:((identifier, (stmt_cake # (identifier # d) list)) alist)”

Type ext_fun_map_cake = “:((identifier, ((identifier # d) list # 'a ext_fun_cake)) alist)”

Type pars_map_cake = “:((identifier, stmt_cake) alist)”

Type ext_map_cake = “:((identifier, ((((identifier # d) list # 'a ext_fun_cake) option) # 'a ext_fun_map_cake)) alist)”

Type tbl_map_cake = “:((identifier, ((mk list) # (identifier # e_list_cake))) alist)”

Type in_out_cake = “:(io_type # num)”

Type in_out_list_cake = “:(in_out_cake list)”

Type pblock_cake = “:(pbl_type # ((identifier # d) list) # b_func_map_cake # t_scope_cake # pars_map_cake # tbl_map_cake)”

Type pblock_map_cake = “:((identifier, pblock_cake) alist)”

(* The fixed-function blocks of the CakeML-adjusted semantics operate on the
 * architectural scope only *)
Datatype:
 ffblock_cake = ffblock_ff_cake ('a -> 'a option)
End

Type ffblock_map_cake = “:((identifier, 'a ffblock_cake) alist)”

Type pblock_list_cake = “:(pblock_cake list)”

Datatype:   
 arch_block_cake =  (* architectural block *)
   arch_block_inp_cake
 | arch_block_pbl_cake identifier (e_cake list)
 | arch_block_ffbl_cake identifier
 | arch_block_out_cake
End

Type apply_table_f_cake = “:((identifier # e_cake list # mk_list # (identifier # e_list_cake) # 'a) -> (identifier # e_list_cake) option)”

Type copyout_pbl_cake = “:((g_scope_cake list # 'a # d list # identifier list # status_cake) -> 'a option)”

Type copyin_pbl_cake = “:((identifier list # d list # e_cake list # 'a) -> scope_cake option)”

Type output_f_cake = “:((in_out_list_cake # 'a) -> (in_out_list_cake # 'a) option)”

Type input_f_cake = “:((in_out_list_cake # 'a) -> (in_out_list_cake # 'a) option)”

Type ab_list_cake = “:(arch_block_cake list)”

(* New to executable semantics *)
Type e_ctx = “:('a ext_map_cake # func_map_cake # b_func_map_cake)”;

Type ctx_cake = “:('a apply_table_f_cake # 'a ext_map_cake # func_map_cake # b_func_map_cake # pars_map_cake # tbl_map_cake)”

Type actx_cake = “:(ab_list_cake # pblock_map_cake # 'a ffblock_map_cake # 'a input_f_cake # 'a output_f_cake # 'a copyin_pbl_cake # 'a copyout_pbl_cake # 'a apply_table_f_cake # 'a ext_map_cake # func_map_cake)”

Type stmt_stack_cake = “:(stmt_cake list)”

Type frame_cake = “:(funn_cake # stmt_stack_cake # scope_list_cake)”

Type frame_list_cake = “:(frame_cake list)”

Type state_cake = “:('a # g_scope_list_cake # frame_list_cake # status_cake)”

Type aenv_cake = “:(num # in_out_list_cake # in_out_list_cake # 'a)”

Datatype:   
 arch_frame_list_cake =  (* architecture-level frame list *)
   arch_frame_list_empty_cake (* empty architecture-level frame list *)
 | arch_frame_list_regular_cake frame_list_cake (* regular frame list *)
End

Type astate_cake = “:('a aenv_cake # g_scope_list_cake # arch_frame_list_cake # status_cake)”

(**********************************)
(* Semantics function definitions *)

Definition is_const_cake_def:
  (is_const_cake (e_v_cake _) = T) /\
  (is_const_cake _ = F)
End

Definition is_consts_cake_def:
  is_consts_cake el = ~(EXISTS (\e. ~(is_const_cake e)) el)
End

Definition acc_f_cake_def:
  (acc_f_cake (v_struct_cake s) f =
    case FIND (\(f', v). f' = f) s of
    | SOME (f'', v) => SOME v
    | _ => NONE) /\
  (acc_f_cake (v_header_cake _ s) f =
    case FIND (\(f', v). f' = f) s of
    | SOME (f'', v) => SOME v
    | _ => NONE) /\
  (acc_f_cake _ f = NONE)
End

Definition slice_lval_cake_def:
 slice_lval_cake v e1 e2 =
  case v of
  | (v_bit_cake (v, bl)) =>
   (case e1 of
    | (e_v_cake (v_bit_cake (v1, bl1))) =>
     (case e2 of
      | (e_v_cake (v_bit_cake (v2, bl2))) =>
       (case slice_exec (v, bl) (v1, bl1) (v2, bl2) of
        | SOME bitv => SOME $ v_bit_cake bitv
        | NONE => NONE)
      | _ => NONE)
    | _ => NONE)
  | _ => NONE
End

Definition is_var_cake_def:
 (is_var_cake (e_var_cake x) = T) /\
 (is_var_cake _ = F)
End

Definition varname_of_e_cake_def:
  (varname_of_e_cake (e_var_cake varn) = SOME varn) /\
  (varname_of_e_cake _ = NONE)
End

Definition v_of_e_cake_def:
  (v_of_e_cake (e_v_cake v) = SOME v) /\
  (v_of_e_cake _ = NONE)
End

Definition vl_of_el_cake_def:
 (vl_of_el_cake [] = SOME []) /\
 (vl_of_el_cake (h::t) =
   case v_of_e_cake h of
    | SOME v =>
     (case vl_of_el_cake t of
      | SOME v_l => SOME (v::v_l)
      | NONE => NONE)
    | NONE => NONE)
End

(* TODO: These two are probably overkill... *)        
Definition MAP_FST_def:
 (MAP_FST [] = []) /\
 (MAP_FST (h::t) =
  ((FST h)::MAP_FST t))
End
Definition MAP_SND_def:
 (MAP_SND [] = []) /\
 (MAP_SND (h::t) =
  ((SND h)::MAP_SND t))
End
Theorem MAP_FST_EQ:
!l. MAP_FST l = MAP FST l 
Proof
Induct \\ (
 fs[MAP_FST_def]
)
QED
Theorem MAP_SND_EQ:
!l. MAP_SND l = MAP SND l 
Proof
Induct \\ (
 fs[MAP_SND_def]
)
QED

Definition index_not_const_cake_def:
  index_not_const_cake elist =
    case INDEX_FIND 0 (\e. ~(is_const_cake e)) elist of
    |SOME (i, e) => SOME i
    |_ => NONE
End

(* TODO: Changed from CakeML-exportable exec sem *)
Definition find_topmost_map_cake_def:
 (find_topmost_map_cake ([]:scope_cake list) (x:varn_cake) = NONE) /\
 (find_topmost_map_cake (h::t) x =
    if IS_SOME $ ALOOKUP h x
    then SOME (0:num, h)
    else
     (case find_topmost_map_cake t x of
      | SOME (i, scope) => SOME (i+1, scope)
      | NONE => NONE))
End
Definition lookup_map_cake_def:
  lookup_map_cake (ss:scope_cake list) (x:varn_cake) =
    case find_topmost_map_cake ss x of
    | SOME (i, sc) => 
      (case ALOOKUP sc x of
       | SOME y => SOME y
       | _ => NONE)
    | _ => NONE
End

Definition lookup_v_cake_def:
  lookup_v_cake (ss:scope_cake list) x =
    case lookup_map_cake ss x of
    | SOME (v, str_opt) => SOME v
    | _ => NONE
End

Definition lookup_out_cake_def:
  lookup_out_cake (ss:scope_cake list) x =
    case lookup_map_cake ss x of
    | SOME (v, str_opt) => SOME str_opt
    | _ => NONE
End

Definition lookup_vexp2_cake_def:
  lookup_vexp2_cake (ss:scope_cake list) (g_scope_list:scope_cake list) x =
    case lookup_map_cake (ss++g_scope_list) x of
    | SOME (v, str_opt) => SOME v
    | _ => NONE
End

val v_cake_size_def = DB.fetch "-" "v_cake_size_def";

(* Datatype no longer generates numbered size functions for nested types: these
 * overloads name the corresponding list_size/pair_size terms *)
Overload v_cake1_size = “list_size (pair_size w2n v_cake_size)”

Theorem v_cake1_size_append:
 !v_l1 v_l2. v_cake1_size (v_l1 ++ v_l2) = (v_cake1_size v_l1 + v_cake1_size v_l2)
Proof
 Induct_on `v_l1` >> (
  fs [v_cake_size_def]
 )
QED

Theorem v_cake1_size_mem:
 !x v t. MEM (x,v) t ==> v_cake_size v < v_cake1_size t
Proof
 REPEAT STRIP_TAC >>
 fs [listTheory.MEM_SPLIT, v_cake1_size_append, v_cake_size_def]
QED

(* Initialisation of out parameters with zeroes. HOL4P4's semantics takes the
 * initial values from its random oracle; this semantics has no oracle and
 * always makes the choice of the all-false oracle (K F). See README.md.
 * TODO: Can this be generalised and merged with the regular exec sem definition? *)
Definition init_out_v_cake_def:
 (init_out_v_cake (v_bool_cake boolv) = v_bool_cake F) /\
 (init_out_v_cake (v_bit_cake (bl, n)) = v_bit_cake (extend F n [], n)) /\
 (init_out_v_cake (v_str_cake x) = v_str_cake ^(get_id "")) /\
 (init_out_v_cake (v_struct_cake ((x,v)::t)) = v_struct_cake (((x, init_out_v_cake v))::(MAP (\(x',v'). (x', init_out_v_cake v')) t))) /\
 (init_out_v_cake (v_struct_cake []) = v_struct_cake []) /\
 (init_out_v_cake (v_header_cake boolv ((x,v)::t)) =
   v_header_cake F (( (x, init_out_v_cake v) )::(MAP (\(x',v'). (x', init_out_v_cake v')) t))) /\
 (init_out_v_cake (v_header_cake boolv []) = v_header_cake F []) /\
 (init_out_v_cake (v_ext_ref_cake i) = v_ext_ref_cake i) /\
 (init_out_v_cake v_bot_cake = v_bot_cake)
Termination
 WF_REL_TAC ‘measure v_cake_size’ \\
 gs[v_cake_size_def] \\
 rpt strip_tac \\
 ‘v_cake_size v' < v_cake1_size t’ suffices_by (
  gs[]
 ) \\
 metis_tac[v_cake1_size_mem]
End

Definition lookup_lval_cake_def:
  (lookup_lval_cake (ss:scope_cake list) (lval_varname_cake x) = lookup_v_cake ss x) /\
  (lookup_lval_cake ss (lval_field_cake lval f) =
     case lookup_lval_cake ss lval of
     | SOME v => acc_f_cake v f
     | NONE => NONE) /\
 (lookup_lval_cake ss (lval_slice_cake lval e1 e2) =
    case lookup_lval_cake ss lval of
     | SOME (v_bit_cake (v, bl)) => (slice_lval_cake (v_bit_cake (v, bl)) e1 e2)
     | _ => NONE
     ) /\
 (lookup_lval_cake ss (lval_null_cake) = NONE ) /\
 (lookup_lval_cake ss (lval_paren_cake lval) = lookup_lval_cake ss lval)
End

Definition get_lval_of_e_cake_def:
  (get_lval_of_e_cake (e_var_cake x) = SOME (lval_varname_cake x)) /\
  (get_lval_of_e_cake (e_acc_cake e x) =
   case get_lval_of_e_cake e of
   | SOME lval => SOME (lval_field_cake lval x)
   | NONE => NONE) /\
   (get_lval_of_e_cake (e_slice_cake e ev1 ev2) =
   case get_lval_of_e_cake e of
   | SOME lval => SOME (lval_slice_cake lval ev1 ev2)
   | NONE => NONE) /\
  (get_lval_of_e_cake _ = NONE)
End

Definition is_e_lval_cake_def:
  (is_e_lval_cake e =
    case get_lval_of_e_cake e of
    | SOME lval => T
    | NONE => F)
End

Definition unred_mem_cake_def:
  unred_mem_cake elist = 
    INDEX_FIND 0 (\e. ~(is_const_cake e)) elist
End

Definition unred_mem_index_cake_def:
  unred_mem_index_cake elist = 
    case unred_mem_cake elist of
    | SOME (i, e) => SOME i
    | _ => NONE
End

Definition is_arg_red_cake_def:
  is_arg_red_cake d e =
   ((~(is_d_out d) ==> is_const_cake e) /\ (is_d_out d ==> is_e_lval_cake e))
End

Definition find_unred_arg_cake_def:
  find_unred_arg_cake dlist elist = 
    (INDEX_FIND 0 (\(d, e). ~(is_arg_red_cake d e)) (ZIP (dlist, elist)))
End

Definition unred_arg_index_cake_def:
  unred_arg_index_cake dlist elist  = 
    case find_unred_arg_cake dlist elist of
    | SOME (i, de) => SOME i
    | _ => NONE
End

Definition check_arg_red_cake_def:
  check_arg_red_cake dlist e i =
    is_arg_red_cake (EL i dlist) e
End

Definition check_args_red_cake_def:
  check_args_red_cake dlist elist = EVERY (\(d, e). is_arg_red_cake d e) (ZIP(dlist, elist))
End

Definition one_arg_val_for_newscope_cake_def:
 one_arg_val_for_newscope_cake d e ss =
  if is_d_out d
  then
   (case get_lval_of_e_cake e of
    | SOME lval =>
     (case lookup_lval_cake ss lval of
      | SOME v =>
       if is_d_in d
       then SOME (v, SOME lval)
       else SOME (init_out_v_cake v, SOME lval)
      | NONE => NONE)
    | NONE => NONE)
  else
   (case v_of_e_cake e of
    | SOME v => SOME (v, NONE)
    | NONE => NONE)
End

Definition update_arg_for_newscope_cake_def:
 update_arg_for_newscope_cake ss f_opt (d, x, e) =
  case f_opt of
  | SOME f =>
   (case one_arg_val_for_newscope_cake d e ss of
    | SOME (v, lval_opt) => SOME (p4$AUPDATE f (varn_name_cake x, (v, lval_opt)))
    | NONE => NONE)
  | NONE => NONE
End

Definition all_arg_update_for_newscope_cake_def:
 all_arg_update_for_newscope_cake xlist dlist elist ss = 
  FOLDL (update_arg_for_newscope_cake ss) (SOME []) (ZIP (dlist, ZIP(xlist, elist)))
End

Definition copyin_cake_def:
 copyin_cake xlist dlist elist gsl ss_curr = 
  all_arg_update_for_newscope_cake xlist dlist elist (ss_curr++gsl)
End

Definition assign_to_slice_cake_def:
 assign_to_slice_cake vb vb' ev1 ev2 =
  (case ev1 of
   | (e_v_cake (v_bit_cake (bl1, n1))) =>
    (case ev2 of
     | (e_v_cake (v_bit_cake (bl2, n2))) =>
      (case replace_bits vb vb' (v2n bl1) (v2n bl2) of
       | SOME bitv =>
        SOME $ v_bit_cake (bitv, SND vb')
       | NONE => NONE)
     | _ => NONE)
   | _ => NONE)
End

(* TODO: Problematic, since a different assign_cake is defined in p4_auxScript.sml *)
Definition assign_cake_def:
 (assign_cake ss v (lval_varname_cake x) =
  case find_topmost_map_cake ss x of
  | SOME (i, sc) =>
   (case lookup_out_cake ss x of
    | SOME str_opt =>
      SOME (LUPDATE (AUPDATE sc (x, (v, str_opt))) i ss)
    | NONE => NONE)
  | _ => NONE) /\
 (assign_cake ss v (lval_field_cake lval f) =
  case lookup_lval_cake ss lval of
  | SOME (v_struct_cake f_v_l) =>
   (case INDEX_OF f (MAP FST f_v_l) of
    | SOME i => assign_cake ss (v_struct_cake (LUPDATE (f, v) i f_v_l)) lval
    | NONE => NONE)
  | SOME (v_header_cake validity f_v_l) =>
   (case INDEX_OF f (MAP FST f_v_l) of
    | SOME i => assign_cake ss (v_header_cake validity (LUPDATE (f, v) i f_v_l)) lval
    | NONE => NONE)
   | _ => NONE) /\    
 (assign_cake ss v (lval_slice_cake lval ev1 ev2) =
  case v of
  | v_bit_cake vb =>
   (case lookup_lval_cake ss lval of
    | SOME (v_bit_cake vb') =>
     (case assign_to_slice_cake vb vb' ev1 ev2 of
      | SOME v_res => assign_cake ss v_res lval
      | _ => NONE)
    | _ => NONE)
  | _ => NONE) /\
 (assign_cake ss v lval_null_cake = SOME ss) /\
 (assign_cake ss v (lval_paren_cake lval) = assign_cake ss v lval)
End

Definition initialise_cake_def:
 (initialise_cake (ss:scope_list_cake) varn v =
   LUPDATE (AUPDATE (LAST ss) (varn, (v, NONE))) (LENGTH ss - 1) ss
 )
End

Definition var_star_updates_of_func_map_cake_def:
 (var_star_updates_of_func_map_cake (func_map:func_map_cake) =
  let varnames = (MAP FST func_map) in
  MAP ( \x. (varn_star_cake (funn_name_cake x), (v_bot_cake, (NONE:lval_cake option)))) varnames
 )
End

Definition var_star_updates_of_ext_map_cake_def:
  (var_star_updates_of_ext_map_cake ([]:'a ext_map_cake) = []) /\
 (var_star_updates_of_ext_map_cake (((ext_obj_name, ext_obj_funs)::t):'a ext_map_cake) =
  case ext_obj_funs of
  | (SOME _, ext_fun_map) =>
   ((varn_star_cake (funn_inst_cake ext_obj_name), (v_bot_cake, (NONE:lval_cake option)))::(MAP ( \x. (varn_star_cake (funn_ext_cake ext_obj_name x), (v_bot_cake, (NONE:lval_cake option)))) (MAP FST ext_fun_map)))++(var_star_updates_of_ext_map_cake t)
  | (NONE, ext_fun_map) =>
   MAP ( \x. (varn_star_cake (funn_ext_cake ext_obj_name x), (v_bot_cake, (NONE:lval_cake option)))) (MAP FST ext_fun_map)++(var_star_updates_of_ext_map_cake t)
 )
End

Definition initialise_var_stars_cake_def:
  (initialise_var_stars_cake func_map b_func_map ext_map g_scope_list =
   case g_scope_list of
   | [bg_scope; gg_scope] =>
    SOME ([AUPDATE_LIST bg_scope (var_star_updates_of_func_map_cake b_func_map); AUPDATE_LIST gg_scope ((var_star_updates_of_func_map_cake func_map)++(var_star_updates_of_ext_map_cake ext_map))])
   | _ => NONE
  )
End

(* TODO: Can this be generalised and merged with the regular exec sem definition? *)
Definition init_v_from_tau_cake_def:
 (init_v_from_tau_cake tau_bool_cake = v_bool_cake F) /\
 (init_v_from_tau_cake (tau_bit_cake w) = v_bit_cake (GENLIST (\x. F) w, w)) /\
 (init_v_from_tau_cake tau_bot_cake = v_bot_cake) /\
 (init_v_from_tau_cake tau_ext_cake = v_ext_ref_cake 0) /\
 (init_v_from_tau_cake (tau_xtl_cake struct_ty_struct []) = v_struct_cake []) /\
 (init_v_from_tau_cake (tau_xtl_cake struct_ty_struct ((x0,t0)::xtl)) =
  v_struct_cake ((x0, init_v_from_tau_cake t0)::(MAP (\(x,t). (x, init_v_from_tau_cake t)) xtl))) /\
 (init_v_from_tau_cake (tau_xtl_cake struct_ty_header [] ) = v_header_cake F [] ) /\
 (init_v_from_tau_cake (tau_xtl_cake struct_ty_header ((x0,t0)::xtl)) =
   v_header_cake F ((x0, init_v_from_tau_cake t0)::(MAP (\(x,t). (x, init_v_from_tau_cake t)) xtl)))
Termination
WF_REL_TAC `measure tau_cake_size`
End

Definition declare_list_in_scope_cake_def:
 declare_list_in_scope_cake (t_scope:t_scope_cake, scope:scope_cake) =
  FOLDR (\(x, (t, lvalop)) f. p4$AUPDATE f (x, (init_v_from_tau_cake t, NONE))) scope t_scope
End

Definition declare_list_in_fresh_scope_cake_def:
 declare_list_in_fresh_scope_cake (t_scope:t_scope_cake) =
  MAP (\(x, (t, lvalop)). (x, (init_v_from_tau_cake t, NONE))) t_scope
End

Definition lookup_funn_sig_body_cake_def:
  (lookup_funn_sig_body_cake (funn:funn_cake) (func_map:func_map_cake) (b_func_map:b_func_map_cake) (ext_map:'a ext_map_cake) =
    case funn of
    | (funn_name_cake x) =>
     (case ALOOKUP b_func_map x of
      | SOME (stmt, x_d_l) => SOME (stmt, x_d_l)
      | NONE =>
       (case ALOOKUP func_map x of
        | SOME (stmt, x_d_l) => SOME (stmt, x_d_l)
        | NONE => NONE
       )
     )
    | (funn_inst_cake x) =>
     (case ALOOKUP ext_map x of
      | SOME (SOME (x_d_l, _), _) => SOME (stmt_ext_cake, x_d_l)
      | _ => NONE)
    | (funn_ext_cake x x') =>
     (case ALOOKUP ext_map x of
      | SOME (_, ext_fun_map) =>
       (case ALOOKUP ext_fun_map x' of
	      | SOME (x_d_l, _) => SOME (stmt_ext_cake, x_d_l)
	      | _ => NONE)
      | _ => NONE)
  )
End

Definition lookup_funn_sig_cake_def:
  (lookup_funn_sig_cake funn func_map b_func_map ext_map =
    case lookup_funn_sig_body_cake funn func_map b_func_map ext_map of
    | SOME (_, x_d_l) => SOME x_d_l
    | NONE => NONE
  )
End

Definition update_return_frame_cake_def:
 update_return_frame_cake xlist dlist ss ss_curr = 
  FOLDL
   (\ss_temp_opt (x,d).
    if (is_d_none_in d)
    then ss_temp_opt
    else
     case ss_temp_opt of
     | SOME ss_temp =>
      (case lookup_map_cake ss_curr (varn_name_cake x) of
       | SOME (v, stret_opt) =>
        (case stret_opt of
         | SOME stret => assign_cake ss_temp v stret
         | NONE => NONE)
       | _ => NONE)
     | NONE => NONE
   )
   (SOME ss)
   (ZIP(xlist, dlist))
End

Definition copyout_cake_def:
 copyout_cake xlist dlist gsl ss ss_curr =
  if ss_curr <> []
  then
   (case update_return_frame_cake xlist dlist (ss++gsl) [LAST ss_curr] of
    | SOME updated_return_ss =>
     let i = LENGTH updated_return_ss in
     if i >= 2
     then SOME (DROP (i-2) updated_return_ss, TAKE (i-2) updated_return_ss)
     else NONE
    | NONE => NONE)
  else NONE
End

Definition fully_reduced_cake_def:
  fully_reduced_cake e =
    case e of
    | (e_v_cake (v_str_cake _)) => T
    | _ => F
End

Definition state_fin_cake_def:
  state_fin_cake status frame_list =
  ((status = status_trans_cake ^(get_id "accept")) \/
   (status = status_trans_cake ^(get_id "reject")) \/
   (?v. status = status_returnv_cake v) \/
   (?funn scope_list. frame_list = [(funn, [stmt_empty_cake], scope_list)] /\
    ((?state_name. status = status_trans_cake state_name) ==>
     ((status = status_trans_cake ^(get_id "accept")) \/
      (status = status_trans_cake ^(get_id "reject")))))
  )
End

Definition set_fin_status_cake_def:
  set_fin_status_cake pbl_type status =
    case pbl_type of
    | pbl_type_parser =>
     (case status of
      | status_running_cake => (status_trans_cake ^(get_id "reject"))
      | _ => status)
    | pbl_type_control => status
End

Definition not_top_return_cake_def:
  not_top_return_cake frame_list =
    case frame_list of
    | [(funn, stmt, scope_list)] =>
      (case stmt of
      | stmt_ret_cake e => T
      | stmt_seq_cake (stmt_ret_cake e) _ => T
      | _ => F)
    | _ => F
End

Definition decl_init_star_cake_def:
  decl_init_star_cake scope_list v (varn_star_cake funn) =
    AUPDATE (HD scope_list) ((varn_star_cake funn), (v , NONE))
End

Definition init_in_highest_scope_cake_def:
  init_in_highest_scope_cake scope_list v (varn_star_cake funn) =
    LUPDATE (decl_init_star_cake scope_list v (varn_star_cake funn)) 0 scope_list
End

Definition lookup_ext_fun_cake_def:
  (lookup_ext_fun_cake (funn_ext_cake f f') (ext_map:'a ext_map_cake) =
   case ALOOKUP ext_map f of
   | SOME (_, ext_fun_map) =>
    (case ALOOKUP ext_fun_map f' of
     | SOME (_, ext_fun) => SOME ext_fun
     | NONE => NONE)
   | NONE => NONE) /\
  (lookup_ext_fun_cake (funn_inst_cake f) ext_map =
   case ALOOKUP ext_map f of
   | SOME (SOME (_, ext_fun), _) => SOME ext_fun
   | _ => NONE) /\
  (lookup_ext_fun_cake (funn_name_cake f) ext_map = NONE)
End

Definition scopes_to_pass_cake_def:
 scopes_to_pass_cake (funn:funn_cake) (func_map_g:func_map_cake) (b_func_map:b_func_map_cake) (g_scope_list:g_scope_list_cake) =
  case g_scope_list of
  | [block_scope; global_scope] =>
   (case funn of
    | (funn_name_cake x) =>
     (case ALOOKUP b_func_map x of
      | SOME (stmt, x_d_l) => SOME [block_scope; global_scope]
      | NONE =>
       (case ALOOKUP func_map_g x of
        | SOME (stmt, x_d_l) => SOME ([[]; global_scope])
        | NONE => SOME [block_scope; global_scope]
       )
     )
    | _ => SOME ([[]; global_scope]))
  | _ => NONE
End

Definition scopes_to_retrieve_cake_def:
 scopes_to_retrieve_cake (funn:funn_cake) (func_map_g:func_map_cake) (b_func_map:b_func_map_cake) (g_scope_list_og:g_scope_list_cake) (g_scope_list:g_scope_list_cake) =
  case g_scope_list_og of
   | [block_scope_og; global_scope_og] =>
    (case g_scope_list of
     | [block_scope; global_scope] =>
      (case funn of
       | (funn_name_cake x) =>
        (case ALOOKUP b_func_map x of
         | SOME (stmt, x_d_l) => SOME [block_scope; global_scope]
         | NONE =>
          (case ALOOKUP func_map_g x of
           | SOME (stmt, x_d_l) => SOME [block_scope_og; global_scope]
           | NONE => SOME [block_scope; global_scope]))
       | _ => SOME [block_scope_og; global_scope])
     | _ => NONE)
   | _ => NONE
End


Definition map_to_pass_cake_def:
  map_to_pass_cake (funn:funn_cake) (b_func_map:b_func_map_cake) =
  case funn of
   | (funn_name_cake x) =>
    (case ALOOKUP b_func_map x of
     | SOME (stmt, x_d_l) => SOME b_func_map
     | NONE => SOME []
    )
   | _ => SOME []
End

Definition tbl_to_pass_cake_def:
  tbl_to_pass_cake (funn:funn_cake) (b_func_map:b_func_map_cake) (tbl_map:tbl_map_cake) = 
  case funn of
   | (funn_name_cake x) =>
    (case ALOOKUP b_func_map x of
     | SOME (stmt, x_d_l) => SOME tbl_map
     | NONE => SOME []
    )
   | _ => SOME []
End


(**********************************************************************)
(* Expression-related shorthands (from original executable semantics) *)

Definition is_v_cake_def:
 (is_v_cake (e_v_cake v) = T) /\
 (is_v_cake _ = F)
End

Definition get_v_cake_def:
 (get_v_cake (e_v_cake v) = SOME v) /\
 (get_v_cake _ = NONE)
End

Definition is_v_bool_cake_def:
 (is_v_bool_cake (e_v_cake (v_bool_cake b)) = T) /\
 (is_v_bool_cake _ = F)
End

Definition is_v_bit_cake_def:
 (is_v_bit_cake (e_v_cake (v_bit_cake bitv)) = T) /\
 (is_v_bit_cake _ = F)
End

(* NOTE: Error messages serialised using 32 bits *)
Definition is_v_err_cake_def:
 (is_v_err_cake (e_v_cake (v_bit_cake (bl, 32))) = T) /\
 (is_v_err_cake _ = F)
End

Definition is_v_str_cake_def:
 (is_v_str_cake (e_v_cake (v_str_cake x)) = T) /\
 (is_v_str_cake _ = F)
End

Definition to_bool_cast_exec_def:
 to_bool_cast_exec bitv =
  case oHD $ REVERSE $ FST bitv of
  | SOME bit => SOME $ v_bool_cake bit
  | NONE => NONE
End


Definition unop_exec_cake_def:
 (unop_exec_cake unop_neg (v_bool_cake b) = SOME (v_bool_cake ~b))
 /\
 (unop_exec_cake unop_compl (v_bit_cake (bl,n)) = SOME (v_bit_cake (bitv_1comp bl, n)))
 /\
 (unop_exec_cake unop_neg_signed (v_bit_cake (bl,n)) =
  SOME (v_bit_cake (bitv_2comp bl, n)))
 /\
 (unop_exec_cake unop_un_plus (v_bit_cake bitv) = SOME (v_bit_cake bitv))
 /\
 (unop_exec_cake unop v = NONE)
End

Definition e_exec_unop_cake_def:
 (e_exec_unop_cake unop (e_v_cake v) = unop_exec_cake unop v)
  /\
 (e_exec_unop_cake _ _ = NONE)
End

Definition cast_exec_def:
 (cast_exec (cast_unsigned n) (v_bit_cake bitv) = SOME (v_bit_cake $ bitv_cast n bitv))
 /\
 (cast_exec (cast_unsigned n) (v_bool_cake b) = SOME (v_bit_cake $ bool_cast n b))
 /\
 (cast_exec cast_bool (v_bit_cake bitv) = to_bool_cast_exec bitv)
 /\
 (cast_exec _ _ = NONE)
End

Definition e_exec_cast_cake_def:
 (e_exec_cast_cake (cast_unsigned n) (e_v_cake v) = cast_exec (cast_unsigned n) v)
  /\
 (e_exec_cast_cake (cast_bool) (e_v_cake v) = cast_exec (cast_bool) v)
  /\
 (e_exec_cast_cake _ _ = NONE)
End

Definition binop_exec_cake_def:
 (binop_exec_cake binop_mul (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binop binop_mul bitv1 bitv2 of
  | SOME bitv3 => SOME (v_bit_cake bitv3)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_div (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binop binop_div bitv1 bitv2 of
  | SOME bitv3 => SOME (v_bit_cake bitv3)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_mod (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binop binop_mod bitv1 bitv2 of
  | SOME bitv3 => SOME (v_bit_cake bitv3)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_add (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binop binop_add bitv1 bitv2 of
  | SOME bitv3 => SOME (v_bit_cake bitv3)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_sat_add (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binop binop_sat_add bitv1 bitv2 of
  | SOME bitv3 => SOME (v_bit_cake bitv3)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_sub (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binop binop_sub bitv1 bitv2 of
  | SOME bitv3 => SOME (v_bit_cake bitv3)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_sat_sub (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binop binop_sat_sub bitv1 bitv2 of
  | SOME bitv3 => SOME (v_bit_cake bitv3)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_shl (v_bit_cake bitv1) (v_bit_cake bitv2) =
  SOME (v_bit_cake (bitv_shl bitv1 bitv2)))
 /\
 (binop_exec_cake binop_shr (v_bit_cake (bl, n)) (v_bit_cake (bl',n')) =
  let l = LENGTH bl in
  let m = v2n bl' in
  if m ≤ l
  then SOME $ v_bit_cake $ (fixwidth n $ TAKE (l - m) bl, n)
  else SOME $ v_bit_cake $ (fixwidth n [], n))
 /\
 (binop_exec_cake binop_le (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binpred binop_le bitv1 bitv2 of
  | SOME b => SOME (v_bool_cake b)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_ge (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binpred binop_ge bitv1 bitv2 of
  | SOME b => SOME (v_bool_cake b)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_lt (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binpred binop_lt bitv1 bitv2 of
  | SOME b => SOME (v_bool_cake b)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_gt (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binpred binop_gt bitv1 bitv2 of
  | SOME b => SOME (v_bool_cake b)
  | NONE => NONE)
 /\
 (* TODO: This would generalize easily in theory, but
  * gives rise to enormously many autogenerated cases *)
 (binop_exec_cake binop_neq (v_bit_cake bitv1) (v_bit_cake bitv2) =
  SOME (v_bool_cake (bitv1 <> bitv2)))
 /\
 (binop_exec_cake binop_neq (v_bool_cake b1) (v_bool_cake b2) =
  SOME (v_bool_cake (b1 <> b2)))
 /\
 (binop_exec_cake binop_eq (v_bit_cake bitv1) (v_bit_cake bitv2) =
  SOME (v_bool_cake (bitv1 = bitv2)))
 /\
 (binop_exec_cake binop_eq (v_bool_cake b1) (v_bool_cake b2) =
  SOME (v_bool_cake (b1 = b2)))
 /\
 (binop_exec_cake binop_and (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binop binop_and bitv1 bitv2 of
  | SOME bitv3 => SOME (v_bit_cake bitv3)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_xor (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binop binop_xor bitv1 bitv2 of
  | SOME bitv3 => SOME (v_bit_cake bitv3)
  | NONE => NONE)
 /\
 (binop_exec_cake binop_or (v_bit_cake bitv1) (v_bit_cake bitv2) =
  case bitv_binop binop_or bitv1 bitv2 of
  | SOME bitv3 => SOME (v_bit_cake bitv3)
  | NONE => NONE)
 /\
 (binop_exec_cake binop v1 v2 = NONE)
End

Definition e_exec_binop_cake_def:
 (e_exec_binop_cake (e_v_cake v1) binop (e_v_cake v2) = binop_exec_cake binop v1 v2)
  /\
 (e_exec_binop_cake _ _ _ = NONE)
End

Definition e_exec_short_circuit_cake_def:
 (e_exec_short_circuit_cake (v_bool_cake T) binop_bin_and e = SOME e)
  /\
 (e_exec_short_circuit_cake (v_bool_cake F) binop_bin_and e = SOME (e_v_cake (v_bool_cake F)))
  /\
 (e_exec_short_circuit_cake (v_bool_cake T) binop_bin_or e = SOME (e_v_cake (v_bool_cake T)))
  /\
 (e_exec_short_circuit_cake (v_bool_cake F) binop_bin_or e = SOME e)
  /\
 (e_exec_short_circuit_cake _ _ _ = NONE)
End

(* Field access *)
Definition e_exec_acc_cake_def:
 (e_exec_acc_cake (e_acc_cake (e_v_cake (v_struct_cake f_v_list)) f) =
  case ALOOKUP f_v_list f of
  | SOME v => SOME (e_v_cake v)
  | NONE => NONE)
  /\
 (e_exec_acc_cake (e_acc_cake (e_v_cake (v_header_cake boolv f_v_list)) f) =
  case ALOOKUP f_v_list f of
  | SOME v => SOME (e_v_cake v)
  | NONE => NONE)
  /\
 (e_exec_acc_cake _ = NONE)
End

(* Matching functions without word64 optimization *)
(* TODO: A bit of a hack: if optimization is enabled, then old definitions will
 * just get dummy values, since they won't be used anywhere anyway.
 * Defining them if you're using optimizations is an issue due to the s' type. *)
val (p4_match_mask_cake_def, p4_match_range_cake_def, match_cake_def, match_all_cake_def, pre_match_check_cake_def) =
if matching_optimization
then
 (Define ‘p4_match_mask_cake = T’,
  Define ‘p4_match_range_cake = T’,
  Define ‘match_cake = T’,
  Define ‘match_all_cake = T’,
  Define ‘pre_match_check_cake = T’)
else
 (Define
  ‘p4_match_mask_cake val mask k =
   (case k of
    | v_bit_cake (v', n') =>
     (case bitv_binop binop_and (v', n') mask of
      | SOME res =>
       (case bitv_binop binop_and val mask of
        | SOME res' => 
         res = res'
        | NONE => F)
      | NONE => F)
    | _ => F)’,
  Define
  ‘p4_match_range_cake lo hi k =
   case k of
    | v_bit_cake (v', n') =>
     (case bitv_binpred binop_ge (v', n') lo of
      | SOME T =>
       (case bitv_binpred binop_le (v', n') hi of
        | SOME T => T
        | _ => F)
      | _ => F)
    | _ => F’,
  Define
  ‘match_cake v s =
   case s of
   | s_sing_cake v' => (v = v')
   | s_range_cake bitv bitv' => p4_match_range_cake bitv bitv' v
   | s_mask_cake bitv bitv' => p4_match_mask_cake bitv bitv' v
   | s_univ_cake => T’,
  Define
  ‘(match_all_cake [] = T) /\
   (match_all_cake ((h, h')::t) =
     if match_cake h h'
     then match_all_cake t
     else F)’,
   Define
   ‘(pre_match_check_cake [] = T) /\
    (pre_match_check_cake ((x,v)::t) =
     case v of
     | v_bool_cake _ => pre_match_check_cake t
     | v_bit_cake _ => pre_match_check_cake t
     | _ => F)’)
;

(*
(* TODO: This is a bit of a hack to fix the CakeML export, but it shouldn't have any effect on the end
 * result of execution: the semantics guarantee that all expressions will be values when this is used *)
Definition v_cake_of_e_cake_def:
 (v_cake_of_e_cake (e_v_cake v_cake) = v') /\
 (v_cake_of_e_cake _ = v_bot_cake)
End

Definition match_all_e_alt_cake_def:
 match_all_e_alt_cake s_l e_l = match_all_cake (ZIP(MAP v_cake_of_e_cake e_l, s_l))
End

Definition match_all_first_cake_def:
 (match_all_first_cake i v_list ([]:(s_cake list # identifier) list) = NONE) /\
 (match_all_first_cake i v_list (h::t) =
  if (match_all_cake (ZIP(v_list, FST h)))
  then SOME (SND h)
  else match_all_first_cake (SUC i) v_list t)
End
Definition match_all_first_def:
 match_all_first v_list s_l_x_l = match_all_first_cake 0 v_list s_l_x_l
End
*)

val (e_list_to_word64s_list_def,
     v_list_to_word64s_list_def,
     p4_match_mask_cake_words_def,
     p4_match_range_cake_words_def,
     match_cake_words_def,
     match_all_cake_words_def,
(*
     match_all_e_alt_cake_words_def,
*)
     match_all_first_cake_words_def,
     match_all_first_def
     ) =
if matching_optimization
then
 (Define
  ‘(e_list_to_word64s_list [] = SOME ([]:(word64 # word64) list)) /\
   (e_list_to_word64s_list (h::t) =
     case h of
     | e_v_cake $ v_bit_cake (bl, n) =>
      (case e_list_to_word64s_list t of
       | SOME res =>
        if n > 64
        then SOME ((v2w $ TAKE (n-64) bl, v2w $ DROP (n-64) bl)::res)
        else SOME ((0w, v2w bl)::res)
       | NONE => NONE)
     | e_v_cake $ v_bool_cake b =>
      (case e_list_to_word64s_list t of
       | SOME res => SOME ((0w, v2w [b])::res)
       | NONE => NONE)
     | _ => NONE)’,
Define
‘(v_list_to_word64s_list [] = SOME ([]:(word64 # word64) list)) /\
 (v_list_to_word64s_list (h::t) =
   case h of
   | v_bit_cake (bl, n) =>
    (case v_list_to_word64s_list t of
     | SOME res =>
      if n > 64
      then SOME ((v2w $ TAKE (n-64) bl, v2w $ DROP (n-64) bl)::res)
      else SOME ((0w, v2w bl)::res)
     | NONE => NONE)
   | v_bool_cake b =>
    (case v_list_to_word64s_list t of
     | SOME res => SOME ((0w, v2w [b])::res)
     | NONE => NONE)
   | _ => NONE)’,
Define
‘p4_match_mask_cake_words (val1, val2) (mask1, mask2) (w1:word64, w2:word64) =
  if (word_and w2 mask2) = (word_and val2 mask2)
  then (word_and w1 mask1) = (word_and val1 mask1)
  else F’,
Define
‘p4_match_range_cake_words (lo1, lo2) (hi1, hi2) (w1:word64, w2:word64) =
  if w1 <+ lo1 then F
  else if hi1 <+ w1 then F
  else if w1 = lo1 then
    if w1 = hi1 then
      lo2 <=+ w2 /\ w2 <=+ hi2
    else
      lo2 <=+ w2
  else if w1 = hi1 then
    w2 <=+ hi2
  else T’,
Define
‘match_cake_words w s =
  case s of
  | s_sing_cake w' => (w = w')
  | s_range_cake w' w'' => p4_match_range_cake_words w' w'' w
  | s_mask_cake w' w'' => p4_match_mask_cake_words w' w'' w
  | s_univ_cake => T’,
Define
‘(match_all_cake_words [] = T) /\
 (match_all_cake_words ((w, s)::t) =
   if match_cake_words w s
   then match_all_cake_words t
   else F)’,
(*
Define
‘match_all_e_alt_cake_words s_l w_l = match_all_cake_words (ZIP(w_l, s_l))’,
*)
Define
‘(match_all_first_cake_words i w_list ([]:(s_cake list # identifier) list) = NONE) /\
 (match_all_first_cake_words i w_list (h::t) =
  if (match_all_cake_words (ZIP(w_list, FST h)))
  then SOME (SND h)
  else match_all_first_cake_words (SUC i) w_list t)’,
Define
‘match_all_first v_list s_l_x_l =
  case v_list_to_word64s_list v_list of
  | SOME w_list => match_all_first_cake_words 0 w_list s_l_x_l
  | NONE => NONE’
)
else
 (Define ‘e_list_to_word64s_list = T’,
  Define ‘v_list_to_word64s_list = T’,
  Define ‘p4_match_mask_cake_words = T’,
  Define ‘p4_match_range_cake_words = T’,
  Define ‘match_cake_words = T’,
  Define ‘match_all_cake_words = T’,
(*
  Define ‘match_all_e_alt_cake_words = T’,
*)
  Define ‘match_all_first_cake_words = T’,
  Define ‘match_all_first = T’
  )
;

(* Sanity check for optimized version *)
val _ =
 if matching_optimization
 then
  let
   val p4_match_mask_word128_def = Define
    ‘p4_match_mask_word128 (val1:word64, val2:word64) (mask1:word64, mask2:word64) (w1:word64, w2:word64) =
  ((word_and ((w1@@w2):word128) ((mask1@@mask2):word128)) = (word_and ((val1@@val2):word128) ((mask1@@mask2):word128)))’
   val p4_match_range_word128_def = Define
    ‘p4_match_range_word128 (lo1, lo2) (hi1, hi2) (w1:word64, w2:word64) =
      let w128 = (w1 @@ w2):word128 in
      let lo128 = (lo1 @@ lo2):word128 in  
      let hi128 = (hi1 @@ hi2):word128 in
      lo128 <=+ w128 /\ w128 <=+ hi128’
   val sanity1 =
    Q.prove (‘!w1 w2 lo1 lo2 hi1 hi2.
              p4_match_mask_word128 (lo1, lo2) (hi1, hi2) (w1:word64, w2:word64) <=>
              p4_match_mask_cake_words (lo1, lo2) (hi1, hi2) (w1:word64, w2:word64)’,
      gvs[p4_match_mask_word128_def, p4_match_mask_cake_words_def] >>
     blastLib.FULL_BBLAST_TAC
    )
   val sanity2 =
    Q.prove (‘!w1 w2 lo1 lo2 hi1 hi2.
 p4_match_range_word128 (lo1, lo2) (hi1, hi2) (w1:word64, w2:word64) <=>
  p4_match_range_cake_words (lo1, lo2) (hi1, hi2) (w1:word64, w2:word64)’,
 gvs[p4_match_range_word128_def, p4_match_range_cake_words_def] >>
 blastLib.FULL_BBLAST_TAC
 )
  in
   ()
  end
 else ()
;

val e_exec_select_cake_def = Define
 (if matching_optimization
 then
  ‘(e_exec_select_cake (e_v_cake v) s_l_x_l x =
   case v of
   | v_struct_cake x_v_l =>
    (case match_all_first (SND $ UNZIP x_v_l) s_l_x_l of
     | SOME x' => SOME x'
     | NONE => SOME x)
   | _ => SOME x) /\
  (e_exec_select_cake _ _ _ = NONE)’
 else
  ‘(e_exec_select_cake (e_v_cake v) s_l_x_l x =
    case v of
    | v_struct_cake x_v_l =>
     if pre_match_check_cake x_v_l
     then
      (case (FIND (\ (s_list, x'). match_all_cake (ZIP(SND $ UNZIP x_v_l, s_list))) s_l_x_l) of
       | SOME (s_list, x') => SOME x'
       | NONE => SOME x)
     else NONE
    | _ => SOME x) /\
   (e_exec_select_cake _ _ _ = NONE)’)
;

Definition e_exec_concat_cake_def:
 (e_exec_concat_cake (e_v_cake (v_bit_cake bitv1)) (e_v_cake (v_bit_cake bitv2)) =
  SOME (v_bit_cake (bitv_concat bitv1 bitv2)))
  /\
 (e_exec_concat_cake _ _ = NONE)
End

Definition e_exec_slice_cake_def:
 (e_exec_slice_cake (e_v_cake (v_bit_cake bitv1)) (e_v_cake (v_bit_cake bitv2)) (e_v_cake (v_bit_cake bitv3)) =
  case slice_exec bitv1 bitv2 bitv3 of
  | SOME bitv => SOME $ v_bit_cake bitv
  | NONE => NONE)
  /\
 (e_exec_slice_cake _ _ _ = NONE)
End

(********************************)
(* Statement-related shorthands *)

Definition is_empty_cake_def:
 (is_empty_cake stmt_empty_cake = T) /\
 (is_empty_cake _ = F)
End

Definition is_empty_singleton_cake_def:
 (is_empty_singleton_cake [stmt_empty_cake] = T) /\
 (is_empty_singleton_cake _ = F)
End

Definition get_ret_v_cake_def:
 (get_ret_v_cake (stmt_ret_cake (e_v_cake v)) = SOME v) /\
 (get_ret_v_cake (stmt_seq_cake (stmt_ret_cake (e_v_cake v)) stmt) = SOME v) /\
 (get_ret_v_cake _ = NONE)
End

Definition stmt_exec_ass_cake_def:
 (stmt_exec_ass_cake lval (e_v_cake v) ss =
  assign_cake ss v lval)
  /\
 (stmt_exec_ass_cake _ _ _ = NONE)
End

Definition stmt_exec_init_cake_def:
 (stmt_exec_init_cake varn (e_v_cake v) ss = initialise_cake ss varn v)
End

Definition stmt_exec_trans_cake_def:
 (stmt_exec_trans_cake (e_v_cake (v_str_cake x)) = SOME (status_trans_cake x))
  /\
 (stmt_exec_trans_cake _ = NONE)
End

Definition stmt_exec_cond_cake_def:
 (stmt_exec_cond_cake (e_v_cake (v_bool_cake T)) =
  SOME T)
  /\
 (stmt_exec_cond_cake (e_v_cake (v_bool_cake F)) =
  SOME F)
  /\
 (stmt_exec_cond_cake _ = NONE)
End

(************************)
(* Expression semantics *)

Definition e_state_size_cake_def:
 (e_state_size_cake ((ctx:'a e_ctx), (g_scope_list:g_scope_list_cake), (scope_list:scope_list_cake), (e:e_cake)) = e_cake_size e)
End

val e_cake_size_def = DB.fetch "-" "e_cake_size_def";

Overload e_cake3_size = “list_size e_cake_size”
Overload e_cake2_size = “pair_size w2n e_cake_size”
Overload e_cake1_size = “list_size (pair_size w2n e_cake_size)”
(*
Theorem unred_arg_index_cake_in_range:
 !d_l e_l i. unred_arg_index_cake d_l e_l = SOME i ==> i < LENGTH e_l
Proof
 REPEAT STRIP_TAC >>
 fs [unred_arg_index_cake_def, find_unred_arg_cake_def] >>
 Cases_on `INDEX_FIND 0 (\(d,e). ~is_arg_red_cake d e) (ZIP (d_l,e_l))` >> (
  fs []
 ) >>
 Cases_on `x` >>
 IMP_RES_TAC index_find_length >>
 fs []
QED
*)

Theorem e_cake3_size_append:
 !e_l1 e_l2. e_cake3_size (e_l1 ++ e_l2) = (e_cake3_size e_l1 + e_cake3_size e_l2)
Proof
 Induct_on `e_l1` >> (
  fs [e_cake_size_def]
 )
QED

Theorem e_cake3_size_mem:
 !e e_l. MEM e e_l ==> e_cake_size e < e_cake3_size e_l
Proof
 REPEAT STRIP_TAC >>
 fs [listTheory.MEM_SPLIT, e_cake3_size_append, e_cake_size_def]
QED

Theorem e_cake_e_cake2_size_less:
 !x e. e_cake_size e < e_cake2_size (x,e)
Proof
 fs [e_cake_size_def]
QED

Theorem e_cake1_size_append:
 !x_e_l1 x_e_l2. e_cake1_size (x_e_l1 ++ x_e_l2) = (e_cake1_size x_e_l1 + e_cake1_size x_e_l2)
Proof
 Induct_on `x_e_l1` >> (
  fs [e_cake_size_def]
 )
QED

Theorem e_cake1_size_mem:
 !x_e x_e_l. MEM x_e x_e_l ==> e_cake2_size x_e < e_cake1_size x_e_l
Proof
 REPEAT STRIP_TAC >>
 fs [listTheory.MEM_SPLIT, e_cake1_size_append, e_cake_size_def]
QED

Definition e_exec_cake_def:
 (********************)
 (* Variable look-up *)
 (e_exec_cake (ctx:'a e_ctx) (g_scope_list:g_scope_list_cake) (scope_list:scope_list_cake) (e_var_cake x) =
  case lookup_vexp2_cake scope_list g_scope_list x of
  | SOME v => SOME (e_v_cake v, [])
  | NONE => NONE)
  /\
 (******************************)
 (* Struct/header field access *)
 (e_exec_cake ctx g_scope_list scope_list (e_acc_cake e_v_struct x) =
  if is_v_cake e_v_struct
  then
   (case e_exec_acc_cake (e_acc_cake e_v_struct x) of
    | SOME v => SOME (v, [])
    | NONE => NONE)
   else
    (case e_exec_cake ctx g_scope_list scope_list e_v_struct of
     | SOME (e_v_struct', frame_list) =>
      SOME (e_acc_cake e_v_struct' x, frame_list)
     | NONE => NONE))
  /\
 (*********************************)
 (* Struct/header field reduction *)
 (e_exec_cake ctx g_scope_list scope_list (e_struct_cake x_e_l) =
  case unred_mem_index_cake (MAP_SND x_e_l) of
  | SOME i =>
   (case oEL i (MAP_SND x_e_l) of
    | SOME x_e =>
     (case e_exec_cake ctx g_scope_list scope_list x_e of
      | SOME (e', frame_list) => SOME (e_struct_cake (ZIP (MAP_FST x_e_l, (LUPDATE e' i (MAP_SND x_e_l)))), frame_list)
      | NONE => NONE)
    | NONE => NONE)
  | NONE =>
   (case vl_of_el_cake (MAP_SND x_e_l) of
    | SOME v_l => SOME (e_v_cake (v_struct_cake (ZIP (MAP_FST x_e_l, v_l))), [])
    | NONE => NONE))
  /\
 (************************)
 (* Function/extern call *)
 (e_exec_cake (ext_map, func_map, b_func_map) g_scope_list scope_list (e_call_cake funn e_l) =
  (case lookup_funn_sig_body_cake funn func_map b_func_map ext_map of
    | SOME (stmt, x_d_l) =>
     if LENGTH x_d_l = LENGTH e_l
     then
      (case unred_arg_index_cake (MAP SND x_d_l) e_l of
       | SOME i =>
        (case oEL i e_l of
         | SOME elem =>
          (case e_exec_cake (ext_map, func_map, b_func_map) g_scope_list scope_list elem of
           | SOME (e', frame_list) => SOME (e_call_cake funn (LUPDATE e' i e_l), frame_list)
           | NONE => NONE)
         | NONE => NONE)
       | NONE =>
        (case copyin_cake (MAP FST x_d_l) (MAP SND x_d_l) e_l g_scope_list scope_list of
         | SOME scope => 
          SOME (e_var_cake (varn_star_cake funn), [(funn, [stmt], [scope])])
         | NONE => NONE))
     else NONE
    | NONE => NONE))
  /\
 (********)
 (* Cast *)
 (e_exec_cake ctx g_scope_list scope_list (e_cast_cake cast e) =
  if is_v_cake e
  then
   (case e_exec_cast_cake cast e of
    | SOME v => SOME (e_v_cake v, [])
    | NONE => NONE)
  else
   (case e_exec_cake ctx g_scope_list scope_list e of
    | SOME (e', frame_list) => SOME (e_cast_cake cast e', frame_list)
    | NONE => NONE))
  /\
 (********************)
 (* Unary arithmetic *)
 (e_exec_cake ctx g_scope_list scope_list (e_unop_cake unop e) =
  if is_v_cake e
  then 
   (case e_exec_unop_cake unop e of
    | SOME v => SOME (e_v_cake v, [])
    | NONE => NONE)
  else
   (case e_exec_cake ctx g_scope_list scope_list e of
    | SOME (e', frame_list) => SOME (e_unop_cake unop e', frame_list)
    | NONE => NONE))
  /\
 (*********************)
 (* Binary arithmetic *)
 (e_exec_cake ctx g_scope_list scope_list (e_binop_cake e1 binop e2) =
  (case e1 of
   | (e_v_cake v) =>
    if is_short_circuitable binop
    then
     (case e_exec_short_circuit_cake v binop e2 of
      | SOME e' => SOME (e', [])
      | NONE => NONE)
    else if is_v_cake e2
    then
     (case e_exec_binop_cake e1 binop e2 of
      | SOME v' => SOME (e_v_cake v', [])
      | NONE => NONE)
    else
     (case e_exec_cake ctx g_scope_list scope_list e2 of
      | SOME (e2', frame_list) => SOME (e_binop_cake e1 binop e2', frame_list)
      | NONE => NONE)
   | _ =>
    (case e_exec_cake ctx g_scope_list scope_list e1 of
     | SOME (e1', frame_list) => SOME (e_binop_cake e1' binop e2, frame_list)
     | NONE => NONE)))
  /\
 (**********)
 (* Select *)
 (e_exec_cake ctx g_scope_list scope_list (e_select_cake e s_l_x_l x n_ll) =
  if is_v_cake e
  then
   (case e_exec_select_cake e s_l_x_l x of
    | SOME x' => SOME (e_v_cake (v_str_cake x'), [])
    | NONE => NONE)
  else
   (case e_exec_cake ctx g_scope_list scope_list e of
    | SOME (e', frame_list) => SOME (e_select_cake e' s_l_x_l x n_ll, frame_list)
    | NONE => NONE))
  /\
 (*****************)
 (* Concatenation *)
 (e_exec_cake ctx g_scope_list scope_list (e_concat_cake e1 e2) =
  if is_v_bit_cake e1
  then 
   (if is_v_bit_cake e2
    then 
     (case e_exec_concat_cake e1 e2 of
      | SOME v => SOME (e_v_cake v, [])
      | NONE => NONE)
    else
     (case e_exec_cake ctx g_scope_list scope_list e2 of
      | SOME (e2', frame_list) => SOME (e_concat_cake e1 e2', frame_list)
      | NONE => NONE))
  else
   (case e_exec_cake ctx g_scope_list scope_list e1 of
    | SOME (e1', frame_list) => SOME (e_concat_cake e1' e2, frame_list)
    | NONE => NONE))
  /\
 (***********)
 (* Slicing *)
 (e_exec_cake ctx g_scope_list scope_list (e_slice_cake e1 e2 e3) =
  if (is_v_bit_cake e2 /\ is_v_bit_cake e3)
  then
   (if is_v_bit_cake e1
    then 
     (case e_exec_slice_cake e1 e2 e3 of
      | SOME v => SOME (e_v_cake v, [])
      | NONE => NONE)
    else
     (case e_exec_cake ctx g_scope_list scope_list e1 of
      | SOME (e1', frame_list) => SOME (e_slice_cake e1' e2 e3, frame_list)
      | NONE => NONE))
   else NONE)
  /\
 (e_exec_cake _ _ _ _ = NONE)
Termination
WF_REL_TAC `measure e_state_size_cake` \\
fs [e_state_size_cake_def, e_cake_size_def, MAP_SND_EQ, listTheory.oEL_EQ_EL] \\
rpt strip_tac >| [
  (* imp_res_tac unred_arg_index_cake_in_range \\ *)
  imp_res_tac rich_listTheory.EL_MEM \\
  imp_res_tac e_cake3_size_mem \\
  fs [],

  (* imp_res_tac unred_mem_index_cake_in_range \\ *)
  imp_res_tac rich_listTheory.EL_MEM \\
  `e_cake_size (EL i (MAP SND x_e_l)) < e_cake1_size x_e_l` suffices_by (
   fs []
  ) \\
  `e_cake2_size (EL i (MAP FST x_e_l), EL i (MAP SND x_e_l)) < e_cake1_size x_e_l` suffices_by (
   rpt strip_tac \\
   irule arithmeticTheory.LESS_TRANS \\
   qexists_tac `e_cake2_size (EL i (MAP FST x_e_l),EL i (MAP SND x_e_l))` \\
   fs [e_cake_e_cake2_size_less]
  ) \\
  subgoal `MEM (EL i x_e_l) x_e_l` >- (
   irule rich_listTheory.EL_MEM \\
   fs [listTheory.LENGTH_MAP]
  ) \\
  imp_res_tac e_cake1_size_mem \\
  metis_tac [EL_pair_list, listTheory.LENGTH_MAP]
]
End

(******************************************)
(* Statement-related function definitions *)

Definition get_e_ctx_def:
 get_e_ctx ((apply_table_f, ext_map, func_map, b_func_map, pars_map, tbl_map):'a ctx_cake) = (ext_map, func_map, b_func_map)
End

Definition is_consts_exec_cake_def:
 (is_consts_exec_cake [] = T) /\
 (is_consts_exec_cake (h::t) = (is_const_cake h /\ is_consts_exec_cake t))
End

Definition separate_cake_def:
 separate_cake scope_list =
  let i = LENGTH scope_list in
  if i >= 2
  then
   SOME (DROP (i − 2) scope_list, TAKE (i − 2) scope_list)
  else NONE
End

Definition stmt_exec_cake_def:
 (******************************************)
 (* Catch-all clauses for special statuses *)
 (stmt_exec_cake (ctx:'a ctx_cake) ((ascope:'a, g_scope_list:g_scope_list_cake, frame_list:frame_list_cake, status_returnv_cake v):'a state_cake) = NONE)
  /\
 (stmt_exec_cake _ (_, _, _, status_trans_cake x) = NONE)
  /\
 (* Empty frame list *)
 (stmt_exec_cake _ (_, _, [], _) = NONE)
  /\
 (* Empty scope stack *)
 (stmt_exec_cake _ (_, _, [(funn, stmt_stack, [])], _) = NONE)
  /\
 (**************)
 (* Assignment *)
 (stmt_exec_cake ctx (ascope, g_scope_list, [(funn, [stmt_ass_cake lval e], scope_list)], status_running_cake) =
  if is_v_cake e
  then
   (case stmt_exec_ass_cake lval e (scope_list++g_scope_list) of
    | SOME scope_list'' =>
     (case separate_cake scope_list'' of
      | SOME (g_scope_list', scope_list') =>
       SOME (ascope, g_scope_list', [(funn, [stmt_empty_cake], scope_list')], status_running_cake)
      | _ => NONE)
    | NONE => NONE)
  else
   (case e_exec_cake (get_e_ctx ctx) g_scope_list scope_list e of
    | SOME (e', frame_list) =>
     SOME (ascope, g_scope_list, frame_list++[(funn, [stmt_ass_cake lval e'], scope_list)], status_running_cake)
    | _ => NONE))
  /\
 (**************)
 (* Transition *)
 (stmt_exec_cake ctx (ascope, g_scope_list, [(funn, [stmt_trans_cake e], scope_list)], status_running_cake) =
  if is_v_cake e
  then
   if is_v_str_cake e
   then
    (case stmt_exec_trans_cake e of
     | SOME status' => SOME (ascope, g_scope_list, [(funn, [stmt_empty_cake], scope_list)], status')
     | NONE => NONE)
    else NONE
  else
   (case e_exec_cake (get_e_ctx ctx) g_scope_list scope_list e of
    | SOME (e', frame_list) =>
     SOME (ascope, g_scope_list, frame_list++[(funn, [stmt_trans_cake e'], scope_list)], status_running_cake)
    | NONE => NONE))
  /\
 (***************)
 (* Conditional *)
 (stmt_exec_cake ctx (ascope, g_scope_list, [(funn, [stmt_cond_cake e stmt1 stmt2], scope_list)], status_running_cake) =
  (* TODO: Make this more efficient by using a single get_v_bool e *)
  if is_v_bool_cake e
  then
   (case stmt_exec_cond_cake e of
    | SOME T => SOME (ascope, g_scope_list, [(funn, [stmt1], scope_list)], status_running_cake)
    | SOME F => SOME (ascope, g_scope_list, [(funn, [stmt2], scope_list)], status_running_cake)
    | NONE => NONE)
  else
   (case e_exec_cake (get_e_ctx ctx) g_scope_list scope_list e of
    | SOME (e', frame_list) =>
     SOME (ascope, g_scope_list, frame_list++[(funn, [stmt_cond_cake e' stmt1 stmt2], scope_list)], status_running_cake)
    | NONE => NONE))
  /\
 (*********************)
 (* Table application *)
 (stmt_exec_cake (apply_table_f, ext_map, func_map, b_func_map, pars_map, tbl_map) (ascope, g_scope_list, [(funn, [stmt_app_cake t_name e_l], scope_list)], status_running_cake) =
  (case index_not_const_cake e_l of
   | SOME i =>
    (case oEL i e_l of
     | SOME elem =>
      (case e_exec_cake (ext_map, func_map, b_func_map) g_scope_list scope_list elem of
       | SOME (e', frame_list) =>
        SOME (ascope, g_scope_list, frame_list++[(funn, [stmt_app_cake t_name (LUPDATE e' i e_l)], scope_list)], status_running_cake)
       | NONE => NONE)
     | NONE => NONE)
   | NONE =>
    (case ALOOKUP tbl_map t_name of
     | SOME (mk_l, (default_f, default_f_args)) =>
      (if LENGTH mk_l = LENGTH e_l
       then
        (case apply_table_f (t_name, e_l, mk_l, (default_f, default_f_args), ascope) of
         | SOME (f, f_args) =>
          (* TODO: This has been relaxed to allow non-constant function arguments *)
          SOME (ascope, g_scope_list, [(funn, [stmt_ass_cake lval_null_cake (e_call_cake (funn_name_cake f) f_args)], scope_list)], status_running_cake)
         | NONE => NONE)
       else NONE)
     | NONE => NONE)))
  /\
 (**********)
 (* Return *)
 (stmt_exec_cake ctx (ascope, g_scope_list, [(funn, [stmt_ret_cake e], scope_list)], status_running_cake) =
  (case get_v_cake e of
   | SOME v => SOME (ascope, g_scope_list, [(funn, [stmt_empty_cake], scope_list)], status_returnv_cake v)
   | NONE => 
    (case e_exec_cake (get_e_ctx ctx) g_scope_list scope_list e of
     | SOME (e', frame_list) =>
      SOME (ascope, g_scope_list, frame_list++[(funn, [stmt_ret_cake e'], scope_list)], status_running_cake)
     | NONE => NONE)))
  /\
 (**********)
 (* Extern *)
 (stmt_exec_cake (apply_table_f, ext_map, func_map, b_func_map, pars_map, tbl_map) (ascope, g_scope_list, [(funn, [stmt_ext_cake], scope_list)], status_running_cake) =
  (case lookup_ext_fun_cake funn ext_map of
   | SOME ext_fun =>
    (case ext_fun (ascope, g_scope_list, scope_list) of
     | SOME (ascope', scope_list', status') =>
      SOME (ascope', g_scope_list, [(funn, [stmt_empty_cake], scope_list')], status')
     | NONE => NONE)
   | NONE => NONE))
  /\
 (*********)
 (* Block *)
 (stmt_exec_cake ctx (ascope, g_scope_list, [(funn, [stmt_block_cake decl_list stmt], scope_list)], status_running_cake) =
   SOME (ascope, g_scope_list, [(funn, [stmt]++[stmt_empty_cake], ((declare_list_in_fresh_scope_cake decl_list)::scope_list))], status_running_cake))
  /\
 (************)
 (* Sequence *)
 (stmt_exec_cake ctx (ascope, g_scope_list, [(funn, [stmt_seq_cake stmt1 stmt2], scope_list)], status_running_cake) =
  if is_empty_cake stmt1
  then SOME (ascope, g_scope_list, [(funn, [stmt2], scope_list)], status_running_cake)
  else
   (* Note: this only allows for 0 or 1 frame being added, or (exclusively) 1 stmt element *)
   (case stmt_exec_cake ctx (ascope, g_scope_list, [(funn, [stmt1], scope_list)], status_running_cake) of
    | SOME (ascope', g_scope_list', [(funn, [stmt1'], scope_list')], status') =>
     (case status' of 
      | status_running_cake =>
       SOME (ascope', g_scope_list', [(funn, [stmt_seq_cake stmt1' stmt2], scope_list')], status_running_cake)
      | _ =>
       SOME (ascope', g_scope_list', [(funn, [stmt1'], scope_list')], status'))
    | SOME (ascope', g_scope_list', [(funn, stmt1''::[stmt1'], scope_list')], status_running_cake) =>
     SOME (ascope', g_scope_list', [(funn, [stmt1'']++[stmt_seq_cake stmt1' stmt2], scope_list')], status_running_cake)
    | SOME (ascope', g_scope_list', (frame::[(funn, [stmt1'], scope_list')]), status_running_cake) =>
     SOME (ascope', g_scope_list', (frame::[(funn, [stmt_seq_cake stmt1' stmt2], scope_list')]), status_running_cake)
    | _ => NONE))
  /\
 (*********************)
 (* Stmt stack clause *)
 (*********************)
 (* TODO: Should the case statement be handled by better matching in the clause? *)
 (stmt_exec_cake ctx (ascope, g_scope_list, [(funn, stmt_empty_cake::stmt_stack, scope_list)], status) =
  case stmt_stack of
  | [] => NONE
  | _ =>
   (case scope_list of
    | [] => NONE
    | (h_scope::scope_list') => SOME (ascope, g_scope_list, [(funn, stmt_stack, TL (h_scope::scope_list'))], status)))
  /\
 (* TODO: This clause gets expanded into multiple clauses to account for all different
  *       statements. An alternative solution, which may be even more convoluted,
  *       could be to make mutually recursive functions *)
 (stmt_exec_cake ctx (ascope, g_scope_list, [(funn, stmt::stmt_stack, scope_list)], status) =
   (case stmt_exec_cake ctx (ascope, g_scope_list, [(funn, [stmt], scope_list)], status) of
   | SOME (ascope', g_scope_list', frame_list', status') =>
    (case frame_list' of
     (* Regular case *)
     | [(funn, [stmt'], scope_list')] =>
      SOME (ascope', g_scope_list', [(funn, stmt'::stmt_stack, scope_list')], status')
     (* Block entry *)
     | [(funn, stmt''::[stmt'], scope_list')] =>
      SOME (ascope', g_scope_list', [(funn, stmt''::(stmt'::stmt_stack), scope_list')], status')
     (* Function call *)
     | ((funn', [stmt'], scope_list')::[(funn, [stmt''], scope_list)]) =>
      SOME (ascope', g_scope_list', ((funn', [stmt'], scope_list')::[(funn, stmt''::stmt_stack, scope_list)]), status')
     (* TODO: What can happen here? *)
     | _ => NONE)
   | NONE => NONE))
  /\
 (stmt_exec_cake _ _ = NONE)
End

(**************************)
(*  Frame list semantics  *)
(**************************)

Definition frames_exec_cake_def:
 (******************************************)
 (* Catch-all clauses for special statuses *)
 (frames_exec_cake (ctx:'a ctx_cake) ((ascope:'a, g_scope_list:g_scope_list_cake, frame_list:frame_list_cake, status_returnv_cake v):'a state_cake) = NONE)
  /\
 (frames_exec_cake _ (_, _, _, status_trans_cake x) = NONE)
  /\
 (* Empty frame list *)
 (frames_exec_cake _ (_, _, [], _) = NONE)
  /\
 (*********)
 (* Comp2 + Comp1 case of multiple frames *)
 (frames_exec_cake (apply_table_f, ext_map, func_map, b_func_map, pars_map, tbl_map) (ascope, g_scope_list, ((funn, stmt_stack, scope_list)::((funn', stmt_stack', scope_list')::frame_list'')), status_running_cake) =
  (case scopes_to_pass_cake funn func_map b_func_map g_scope_list of
   | SOME g_scope_list' =>
    (case map_to_pass_cake funn b_func_map of
     | SOME b_func_map' =>
      (case tbl_to_pass_cake funn b_func_map tbl_map of
       | SOME tbl_map' =>
        (case stmt_exec_cake (apply_table_f, ext_map, func_map, b_func_map', pars_map, tbl_map') (ascope, g_scope_list', [(funn, stmt_stack, scope_list)], status_running_cake) of
         | SOME (ascope', g_scope_list'', frame_list', status') =>
          (case status' of
           | status_returnv_cake v =>
            (* Comp2 *)
            (case frame_list' of
             | [(funn, stmt_stack'', scope_list'')] =>
              (case assign_cake g_scope_list'' v (lval_varname_cake (varn_star_cake funn)) of
               | SOME g_scope_list''' =>
                (case scopes_to_retrieve_cake funn func_map b_func_map g_scope_list g_scope_list''' of
                 | SOME g_scope_list'''' =>
                  (case lookup_funn_sig_body_cake funn func_map b_func_map ext_map of
                   | SOME (stmt'', x_d_l) =>
                    (case scopes_to_pass_cake funn' func_map b_func_map g_scope_list'''' of
                     | SOME g_scope_list''''' =>
                      (case copyout_cake (MAP FST x_d_l) (MAP SND x_d_l) g_scope_list''''' scope_list' scope_list'' of
                       | SOME (g_scope_list'''''', scope_list''') =>
                        (case scopes_to_retrieve_cake funn' func_map b_func_map g_scope_list'''' g_scope_list'''''' of
                         | SOME g_scope_list''''''' =>
                          SOME (ascope', g_scope_list''''''', ((funn', stmt_stack', scope_list''')::frame_list''), status_running_cake)
                         | _ => NONE)
                       | _ => NONE)
                     | _ => NONE)
                   | _ => NONE)
                 | _ => NONE)
               | NONE => NONE)
             | _ => NONE)
           | _ => 
            (* Comp1 *)
            (case scopes_to_retrieve_cake funn func_map b_func_map g_scope_list g_scope_list'' of
             | SOME g_scope_list''' =>
              SOME (ascope', g_scope_list''', frame_list'++((funn', stmt_stack', scope_list')::frame_list''), status')
             | _ => NONE))
         | _ => NONE)
       | _ => NONE)
     | _ => NONE)
   | _ => NONE))
  /\
 (*********)
 (* Comp1, remaining cases *)
 (frames_exec_cake (apply_table_f, ext_map, func_map, b_func_map, pars_map, tbl_map) (ascope, g_scope_list, [(funn, stmt_stack, scope_list)], status_running_cake) =
  (case scopes_to_pass_cake funn func_map b_func_map g_scope_list of
   | SOME g_scope_list' =>
    (case map_to_pass_cake funn b_func_map of
     | SOME b_func_map' =>
      (case tbl_to_pass_cake funn b_func_map tbl_map of
       | SOME tbl_map' =>
        (case stmt_exec_cake (apply_table_f, ext_map, func_map, b_func_map', pars_map, tbl_map') (ascope, g_scope_list', [(funn, stmt_stack, scope_list)], status_running_cake) of
         | SOME (ascope', g_scope_list'', frame_list', status') =>
          (case scopes_to_retrieve_cake funn func_map b_func_map g_scope_list g_scope_list'' of
           | SOME g_scope_list''' =>
            SOME (ascope', g_scope_list''', frame_list', status')
           | _ => NONE)
         | _ => NONE)
       | _ => NONE)
     | _ => NONE)
   | _ => NONE))
 /\
 (frames_exec_cake _ _ = NONE)
End

(***********************************)
(*  Architectural-level semantics  *)
(***********************************)

Definition state_fin_exec_def:
 state_fin_exec status (frame_list:frame_list_cake) =
  case frame_list of
  | [(funn, [stmt_empty_cake], scope_list)] =>
   (case status of
    | status_trans_cake x =>
     if x = ^(get_id "accept") \/ x = ^(get_id "reject")
     then T
     else F
    | _ => T)
  | _ =>
   (case status of
    | status_returnv_cake v => T
    | status_trans_cake x =>
     if x = ^(get_id "accept") \/ x = ^(get_id "reject")
     then T
     else F
    | _ => F)
End

(* TODO: Outsource the stuff that causes too many case splits to other functions?
 *       i.e. exec_arch_e, exec_arch_update_return_frame, exec_arch_assign, ... *)
Definition arch_exec_cake_def:
 (arch_exec_cake ((ab_list, pblock_map, ffblock_map, input_f, output_f, copyin_pbl, copyout_pbl, apply_table_f, ext_map, func_map):'a actx_cake)
            (((i, in_out_list, in_out_list', scope):'a aenv_cake), g_scope_list:g_scope_list_cake, arch_frame_list_regular_cake frame_list, status:status_cake) =
  (case oEL i ab_list of
   | SOME (arch_block_pbl_cake x e_l) =>
    (case ALOOKUP pblock_map x of
     | SOME (pbl_type, x_d_list, b_func_map, decl_list, pars_map, tbl_map) =>
      if state_fin_exec status frame_list
      then
       (case lookup_block_body x b_func_map of
        | SOME stmt =>
         (* TODO: The below LENGTH check is only used for proofs (e.g. soundness proof) *)
         (if LENGTH e_l = LENGTH x_d_list
          then
           (* pbl_ret *)
           (* TODO: OK to only copy out from block-global scope here? *)
           (case copyout_pbl (g_scope_list, scope, MAP SND x_d_list, MAP FST x_d_list, set_fin_status_cake pbl_type status) of
            | SOME scope' =>
             (case oLASTN 1 g_scope_list of
              | SOME g_scope_sing =>
               SOME ((i+1, in_out_list, in_out_list', scope'), g_scope_sing,
                     arch_frame_list_empty_cake, status_running_cake)
              | NONE => NONE)
            | _ => NONE)
          else NONE)
        | NONE => NONE)
      else
       (case status of
        | status_trans_cake x' =>
         (* parser_trans *)
         (case pbl_type of
          | pbl_type_parser =>
           (case ALOOKUP pars_map x' of
            | SOME stmt' =>
             SOME ((i, in_out_list, in_out_list', scope), g_scope_list, (arch_frame_list_regular_cake [(funn_name_cake x', [stmt'], [ [] ])]), status_running_cake)
            | _ => NONE)
          | _ => NONE)
        | status_running_cake =>
         (* pbl_exec *)
         (case frames_exec_cake (apply_table_f, ext_map, func_map, b_func_map, pars_map, tbl_map) (scope, g_scope_list, frame_list, status) of
          | SOME (scope', g_scope_list', frame_list', status') =>
           SOME ((i, in_out_list, in_out_list', scope'), g_scope_list', (arch_frame_list_regular_cake frame_list'), status')
          | _ => NONE)
        | _ => NONE)
     | _ => NONE)
   | _ => NONE)
 )
 /\
 (arch_exec_cake (ab_list, pblock_map, ffblock_map, input_f, output_f, copyin_pbl, copyout_pbl, apply_table_f, ext_map, func_map)
            ((i, in_out_list, in_out_list', scope), g_scope_list,
             arch_frame_list_empty_cake, status_running_cake) =
  (case oEL i ab_list of
   (* in *)
   | SOME arch_block_inp_cake =>
    (case input_f (in_out_list, scope) of
     | SOME (in_out_list'', scope') => 
      SOME ((i+1, in_out_list'', in_out_list', scope'), g_scope_list, arch_frame_list_empty_cake,
             status_running_cake)
     | NONE => NONE)
   | SOME (arch_block_pbl_cake x e_l) =>
    (case ALOOKUP pblock_map x of
     (* pbl_init *)
     | SOME (pbl_type, x_d_list, b_func_map, decl_list, pars_map, tbl_map) =>
      (case lookup_block_body x b_func_map of
       | SOME stmt =>
        (* TODO: The below LENGTH check is only used for proofs (e.g. soundness proof) *)
        (if LENGTH e_l = LENGTH x_d_list
         then
          (case copyin_pbl ((MAP FST x_d_list), (MAP SND x_d_list), e_l, scope) of
           | SOME scope' =>
            (case oLASTN 1 g_scope_list of
             | SOME [g_scope] =>
              let g_scope_list' = ([declare_list_in_scope_cake (decl_list, scope')]++[g_scope]) in
               (case initialise_var_stars_cake func_map b_func_map ext_map g_scope_list' of
                | SOME g_scope_list'' =>
                 SOME ((i, in_out_list, in_out_list', scope), g_scope_list'',
                       arch_frame_list_regular_cake [(funn_name_cake x, [stmt], [ [] ])], status_running_cake)
                | NONE => NONE)
             | _ => NONE)
           | _ => NONE)
         else NONE)
       | NONE => NONE)
     | _ => NONE)
   (* ffbl *)
   | SOME (arch_block_ffbl_cake x) =>
    (case ALOOKUP ffblock_map x of
     | SOME (ffblock_ff_cake ff) =>
      (case ff scope of
       | SOME scope' =>
        SOME ((i+1, in_out_list, in_out_list', scope'), g_scope_list, arch_frame_list_empty_cake, status_running_cake)
       | NONE => NONE)
     | NONE => NONE)
   (* out *)
   | SOME arch_block_out_cake =>
    (case output_f (in_out_list', scope) of
     | SOME (in_out_list'', scope') =>
      SOME ((0, in_out_list, in_out_list'', scope'), g_scope_list, arch_frame_list_empty_cake,
            status_running_cake)
     | NONE => NONE)
   | NONE => NONE
  )
 )
/\
(arch_exec_cake _ _ = NONE)
End

(* Fuel-powered multi-step architectural-level executable semantics *)
Definition arch_multi_exec_total_cake_def:
 (arch_multi_exec_total_cake actx ((aenv, g_scope_list, arch_frame_list, status):'a astate_cake) 0 =
  SOME (aenv, g_scope_list, arch_frame_list, status))
  /\
 (arch_multi_exec_total_cake actx (aenv, g_scope_list, arch_frame_list, status) (SUC fuel) =
  case arch_exec_cake actx (aenv, g_scope_list, arch_frame_list, status) of
  | SOME (aenv', g_scope_list', arch_frame_list', status') =>
   arch_multi_exec_total_cake actx (aenv', g_scope_list', arch_frame_list', status') fuel
  | NONE => SOME (aenv, g_scope_list, arch_frame_list, status))
End

Definition v2w8_def:
(v2w8 [b0;b1;b2;b3;b4;b5;b6;b7] = SOME (
 let acc0 = if b7 then 1w else 0w in
 let acc1 = if b6 then acc0 + (word_lsl 1w 1) else acc0 in
 let acc2 = if b5 then acc1 + (word_lsl 1w 2) else acc1 in
 let acc3 = if b4 then acc2 + (word_lsl 1w 3) else acc2 in
 let acc4 = if b3 then acc3 + (word_lsl 1w 4) else acc3 in
 let acc5 = if b2 then acc4 + (word_lsl 1w 5) else acc4 in
 let acc6 = if b1 then acc5 + (word_lsl 1w 6) else acc5 in
 let acc7 = if b0 then acc6 + (word_lsl 1w 7) else acc6 in
acc7:word8
)) /\
(v2w8 _ = NONE)
End

Definition bool_list_to_byte_list_def:
 (bool_list_to_byte_list [] = SOME []) /\
 (bool_list_to_byte_list l =
  case oTAKE_DROP 8 l of
   | SOME (take,rest) =>
    (case v2w8 take of
     | SOME w =>
      (case bool_list_to_byte_list rest of
       | SOME res =>
        SOME (w::res)
       | NONE => NONE)
     | NONE => NONE)
   | NONE => NONE)
Termination
WF_REL_TAC ‘measure LENGTH’ >>
rpt strip_tac >>
imp_res_tac oTAKE_DROP_SOME >>
imp_res_tac oDROP_LENGTH >>
gvs[]
End

(* Note this takes a bool list list and will append word8 lists to the input lists *)
val p4_append_input_bool_list_cake_def =
 if io_optimization
 then Define
  ‘(p4_append_input_bool_list_cake [] (astate:'a astate_cake) = SOME astate) /\
   (p4_append_input_bool_list_cake ((h1,h2)::t) astate =
    case bool_list_to_byte_list h1 of
     | SOME io =>
     (case p4_append_input_bool_list_cake t astate of
      | SOME ((ab_index', inputl', outputl', ascope'), gscope', afl', status') =>
       SOME ((ab_index', (io,h2)::inputl', outputl', ascope'), gscope', afl', status')
      | NONE => NONE)
     | NONE => NONE)’
 else Define ‘p4_append_input_bool_list_cake = T’
;


(* TODO: Below functions are used for wrapper *)
Definition p4_append_input_list_cake_def:
 (p4_append_input_list_cake [] (astate:'a astate_cake) = astate) /\
 (p4_append_input_list_cake (h::t) astate =
   case astate of
   | (aenv, gscope, afl, status) =>
    p4_append_input_list_cake t
     (case aenv of
      | (ab_index, inputl, outputl, ascope) => 
       ((ab_index, inputl++[h], outputl, ascope), gscope, afl, status)))
End

Definition p4_get_output_list_cake_def:
 p4_get_output_list_cake (((i, io_list, io_list', ascope), g_scope_list, arch_frame_list, status):'a astate_cake) =
  io_list'
End

val _ = export_theory ();
