structure p4_symb_execLib :> p4_symb_execLib = struct

open HolKernel boolLib liteLib simpLib Parse bossLib;

open pairSyntax listSyntax numSyntax optionSyntax stringSyntax computeLib markerLib;

open listTheory p4_auxTheory optionTheory pairTheory;

open p4Theory p4_exec_semTheory;
open symb_execTheory p4_symb_execTheory p4_bigstepTheory;

open p4Syntax p4_exec_semSyntax evalwrapLib p4_testLib symb_execSyntax p4_symb_execSyntax;
open auxLib symb_execLib p4_bigstepSyntax;

open p4_convLib p4_symb_exec_coreLib p4_symb_exec_v1modelLib;

val ERR = mk_HOL_ERR "p4_symb_exec"

(* Prefix used by the symbolic execution when inserting free HOL4 variables *)
val p4_symb_arg_prefix = "a";

(* Decides the oracle index comparisons of runs from a symbolic oracle index *)
val _ = computeLib.add_funs [num_eq_add_numeral_F];
val _ = add_HOL4P4_thms [num_eq_add_numeral_F];

fun get_b_func_map i ab_list pblock_map =
 let
  val arch_block = el ((int_of_term i) + 1) (fst $ dest_list ab_list)
 in
  if is_arch_block_pbl arch_block
  then
   let
    val arch_block_name = fst $ dest_arch_block_pbl arch_block
   in
    case List.find (fn (name, data) => term_eq name arch_block_name) ((map dest_pair) $ fst $ dest_list pblock_map) of
      SOME (_, pblock) =>
     SOME $ #3 $ dest_pblock pblock
    | NONE => NONE
   end
  else NONE
 end
;

(********************)
(* p4_should_branch *)

fun p4_should_branch_get_err_msg step_thm =
 let
  (* Get number of steps *)
  val (assl, exec_thm) = dest_imp $ concl step_thm
  val (exec_tm, res_opt) = dest_eq exec_thm
  val (_, _, nsteps) = dest_arch_multi_exec exec_tm

  val _ = print "\n\nstep_thm prior to failure:\n";
  val _ = print $ term_to_string $ concl step_thm;
  val _ = print "\n\n";

 in
  (("error encountered during branch decision or disjunction theorem proof, after (regular) step "^(term_to_string nsteps))^".")
 end
;

fun stmt_get_next stmt =
 if is_stmt_empty stmt
 then stmt
 else if is_stmt_ass stmt
 then stmt
 else if is_stmt_cond stmt
 then stmt
 else if is_stmt_block stmt
 then stmt_get_next $ snd $ dest_stmt_block stmt
 else if is_stmt_ret stmt
 then stmt
 else if is_stmt_seq stmt
 then stmt_get_next $ fst $ dest_stmt_seq stmt
 else if is_stmt_trans stmt
 then stmt
 else if is_stmt_app stmt
 then stmt
 else if is_stmt_ext stmt
 then stmt
 else raise (ERR "stmt_get_next" ("Unsupported statement: "^(term_to_string stmt)))
;

fun astate_get_top_stmt astate =
 let
  val (_, _, arch_frame_list, _) = dest_astate astate
 in
  if is_arch_frame_list_empty arch_frame_list
  then NONE
  else SOME $ el 1 $ fst $ dest_list $ #2 $ dest_frame $ el 1 $ fst $ dest_list $ dest_arch_frame_list_regular arch_frame_list
 end
;

fun arch_frame_list_get_top_funn_stmt arch_frame_list =
 if is_arch_frame_list_empty arch_frame_list
 then NONE
 else
  let
   val top_frame = el 1 $ fst $ dest_list $ dest_arch_frame_list_regular arch_frame_list
   val (funn, stmt_stack, _) = dest_frame top_frame
  in
   SOME (funn, el 1 $ fst $ dest_list stmt_stack)
  end
;

datatype branch_data =
   no_branch
 | extern
 | conditional of term
 | select of term * (term list) * term
 | apply of term * term
 | traffic_manager of term * term
 | output of term;

(* Looks up the ML string string in the HOL4 alist term alist,
 * returning the corresponding value *)
fun alookup_str alist string =
 let
  val alist_ml = map (fn (a,b) => (stringLib.fromHOLstring a, b)) $ map dest_pair $ fst $ dest_list alist
 in
  (case List.find (fn (a,b) => a = string) alist_ml of
    SOME (_, value) =>
      value
   | NONE => raise (ERR "alookup_str" ((string^" not found in alist"))))
 end
;

(* Whether the HOL4 alist term alist has the ML string string as a key *)
fun alist_has_str alist string =
 List.exists (fn kv => stringLib.fromHOLstring (fst $ dest_pair kv) = string) $ fst $ dest_list alist
;

(* The bits of a bit field of the v1model standard_metadata *)
fun v1model_get_sm_field v_map fld =
 let
  val v = alookup_str v_map "standard_metadata"
 in
  fst $ dest_pair $ dest_v_bit $ alookup_str (dest_v_struct v) fld
 end
;

val arch_block_out_tm = prim_mk_const {Thy = "p4", Name = "arch_block_out"};
val v1model_traffic_manager_block_tm = mk_comb (prim_mk_const {Thy = "p4", Name = "arch_block_ffbl"}, fromMLstring "traffic_manager");
val v1model_next_copy_block_tm = mk_comb (prim_mk_const {Thy = "p4", Name = "arch_block_ffbl"}, fromMLstring "next_copy");

(* Folded only until the path condition rewrites a step after a branch on them *)
val branch_stop_consts = [prim_mk_const {Thy = "p4_v1model", Name = "v1model_is_drop_port"},
                          prim_mk_const {Thy = "p4_v1model", Name = "v1model_random_inner"}];

(* Returns the information needed to perform a branch *)
fun astate_get_branch_data ab_list astate =
 case astate_get_top_stmt astate of
   SOME stmt =>
  let
   val stmt' = stmt_get_next stmt
  in
   if is_stmt_cond stmt'
   then conditional $ #1 $ dest_stmt_cond stmt'
   else if is_stmt_trans stmt'
   then
    let
     val e = dest_stmt_trans stmt'
    in
     if is_e_select e
     then select $ (fn (a,b,c) => (a,fst $ dest_list b,c)) $ dest_e_select e
     else no_branch
    end
   else if is_stmt_app stmt'
   then apply $ dest_stmt_app stmt'
   else if is_stmt_ext stmt'
   then extern
   else no_branch
  end
 | NONE =>
  (* TODO: Extend this to other architectures *)
 let
  val (i, _, _, ascope) = dest_aenv $ #1 $ dest_astate astate
 in
  if type_of ascope = p4_v1modelLib.v1model_arch_ty
  then
   let
    val block = List.nth (ab_list, int_of_term i)
    val (_, _, v_map, _, _) = p4_v1modelLib.dest_v1model_ascope ascope
   in
    if term_eq block arch_block_out_tm
    then output $ v1model_get_sm_field v_map "egress_spec"
    else if term_eq block v1model_traffic_manager_block_tm
    then traffic_manager (v1model_get_sm_field v_map "egress_spec", v1model_get_sm_field v_map "mcast_grp")
    (* next_copy emits a pending multicast copy as the output block does *)
    else if term_eq block v1model_next_copy_block_tm andalso alist_has_str v_map "copies$"
    then output $ v1model_get_sm_field v_map "egress_spec"
    else no_branch
   end
  else no_branch
 end
;

(* TODO: Get rid of term parsing *)
val b_func_map_entry_ty = “:(string # stmt # (string # d) list)”;

(* TODO: OPTIMIZE: This should be done once in pre-processing, not at every step *)
fun get_f_maps (astate, actx) =
 let
  val (ab_list, pblock_map, _, _, _, _, _, _, ext_fun_map, func_map, _, _, _) = dest_actx actx
  val (aenv, _, _, _) = dest_astate astate
  val (i, _, _, _) = dest_aenv aenv
  val b_func_map_opt = get_b_func_map i ab_list pblock_map
 in
  case get_b_func_map i ab_list pblock_map of
    SOME b_func_map => (func_map, b_func_map, ext_fun_map)
  | NONE => (func_map, mk_list ([], b_func_map_entry_ty), ext_fun_map)
 end
;

fun get_funn_dirs funn (func_map, b_func_map, ext_fun_map) =
 let
  val funn_sig_opt = rhs $ concl $ HOL4P4_CONV $ mk_lookup_funn_sig (funn, func_map, b_func_map, ext_fun_map)
 in
  if is_some funn_sig_opt
  then
   (map (snd o dest_pair)) $ fst $ dest_list $ dest_some funn_sig_opt
  else raise (ERR "get_funn_dirs" ("Signature of funn not found in function maps: "^(term_to_string funn)))
 end
;

(* The expression that denotes an l-value, as lval_to_e *)
fun lval_to_e_syntax lval =
 if is_lval_varname lval
 then mk_e_var (dest_lval_varname lval)
 else if is_lval_field lval
 then
  let
   val (lval', x) = dest_lval_field lval
  in
   list_mk_comb (e_acc_tm, [lval_to_e_syntax lval', x])
  end
 else if is_lval_slice lval
 then
  let
   val (lval', e1, e2) = dest_lval_slice lval
  in
   mk_e_slice (lval_to_e_syntax lval', e1, e2)
  end
 else if is_lval_index lval
 then
  let
   val (lval', e) = dest_lval_index lval
  in
   mk_e_index (lval_to_e_syntax lval', e)
  end
 else if is_lval_next lval
 then mk_e_next (lval_to_e_syntax (dest_lval_next lval))
 else if is_lval_paren lval
 then lval_to_e_syntax (dest_lval_paren lval)
 else raise (ERR "lval_to_e_syntax" ("Unsupported l-value: "^(term_to_string lval)))
;

(* The index of hs.next: the call of the extern method next_index on hs *)
fun mk_next_index_call e =
 mk_e_call (mk_funn_ext ("stack", "next_index"), listSyntax.mk_list ([e], e_ty))
;

(* The first stack index of an l-value that is not a value, as lval_unred_index; hs.next becomes hs[i] *)
fun lval_unred_index_syntax_f lval =
 if is_lval_next lval
 then
  (case lval_unred_index_syntax_f (dest_lval_next lval) of
     SOME f => SOME (f o dest_lval_next)
   | NONE =>
    SOME (fn lval' =>
     if is_lval_next lval'
     then mk_next_index_call (lval_to_e_syntax (dest_lval_next lval'))
     else snd (dest_lval_index lval')))
 else if is_lval_index lval
 then
  let
   val (lval', e) = dest_lval_index lval
  in
   (case lval_unred_index_syntax_f lval' of
      SOME f => SOME (f o fst o dest_lval_index)
    | NONE => if is_e_v e then NONE else SOME (snd o dest_lval_index))
  end
 else if is_lval_field lval
 then
  (case lval_unred_index_syntax_f (fst $ dest_lval_field lval) of
     SOME f => SOME (f o fst o dest_lval_field)
   | NONE => NONE)
 else if is_lval_slice lval
 then
  (case lval_unred_index_syntax_f (#1 $ dest_lval_slice lval) of
     SOME f => SOME (f o #1 o dest_lval_slice)
   | NONE => NONE)
 else if is_lval_paren lval
 then
  (case lval_unred_index_syntax_f (dest_lval_paren lval) of
     SOME f => SOME (f o dest_lval_paren)
   | NONE => NONE)
 else NONE
;

(* Does the expression contain a header stack access (also as hs.size, hs.lastIndex, hs.last)? *)
fun contains_e_index e =
 if is_e_v e orelse is_e_var e
 then false
 else if is_e_index e orelse is_e_next e
 then true
 else if is_e_acc e
 then
  let
   val (e', x) = dest_e_acc e
  in
   (can fromHOLstring x andalso mem (fromHOLstring x) ["size", "lastIndex", "last"])
   orelse contains_e_index e'
  end
 else if is_e_cast e
 then contains_e_index $ snd $ dest_e_cast e
 else if is_e_unop e
 then contains_e_index $ snd $ dest_e_unop e
 else if is_e_binop e
 then (contains_e_index $ #1 $ dest_e_binop e) orelse (contains_e_index $ #3 $ dest_e_binop e)
 else if is_e_concat e
 then (contains_e_index $ fst $ dest_e_concat e) orelse (contains_e_index $ snd $ dest_e_concat e)
 else if is_e_slice e
 then contains_e_index $ #1 $ dest_e_slice e
 else if is_e_call e
 then exists contains_e_index $ fst $ dest_list $ snd $ dest_e_call e
 else if is_e_struct e
 then exists contains_e_index $ ((map (snd o dest_pair)) o fst o dest_list) $ dest_e_struct e
 else if is_e_header e
 then exists contains_e_index $ ((map (snd o dest_pair)) o fst o dest_list) $ snd $ dest_e_header e
 else if is_e_select e
 then contains_e_index $ #1 $ dest_e_select e
 else if is_e_saved e
 then contains_e_index $ fst $ dest_e_saved e
 else false
;

fun is_arg_red (arg, dir) =
 if (is_d_out dir orelse is_d_inout dir)
 then is_e_saved arg (* Must be saved *)
 else is_e_v arg (* Must be constant *)
;

(* Is the next argument to reduce an unsaved out- or inout-directed one? *)
fun next_arg_is_unsaved_out (func_map, b_func_map, ext_fun_map) e =
 let
  val (funn, e_list) = dest_e_call e
  val d_list = get_funn_dirs funn (func_map, b_func_map, ext_fun_map)
 in
  case List.find (not o is_arg_red) (zip (fst $ dest_list e_list) d_list) of
    SOME (arg, dir) => is_d_out dir orelse is_d_inout dir
  | NONE => false
 end
;

fun is_short_circuit_binop binop =
 term_eq binop binop_bin_and_tm orelse term_eq binop binop_bin_or_tm
;

val e_v_bool_T_tm = mk_e_v (mk_v_bool T);
val e_v_bool_F_tm = mk_e_v (mk_v_bool F);

(* A short-circuit operation whose first operand is not a literal T or F *)
fun is_unresolved_short_circuit e =
 is_e_binop e andalso
 (let
   val (e', binop, _) = dest_e_binop e
  in
   is_short_circuit_binop binop andalso
   not (term_eq e' e_v_bool_T_tm orelse term_eq e' e_v_bool_F_tm)
  end)
;

fun has_unresolved_short_circuit tm = can (find_term is_unresolved_short_circuit) tm;

fun e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e =
 if is_e_v e orelse is_e_saved e
 then NONE
 else if is_e_var e
 then SOME (fn e => e)
 else if is_e_list e
 then
  let
   val e_list = dest_e_list e
  in
   (case e_get_next_subexp_syntax_f_list (func_map, b_func_map, ext_fun_map) (fst $ dest_list e_list) 0 of
      SOME (f, i) => SOME (f o el (i+1) o fst o dest_list o dest_e_list)
    | NONE => NONE)
  end
 else if is_e_acc e
 then
  let
   val (e', x) = dest_e_acc e
  in
   if is_e_v e'
   then SOME (fn e => e)
   else
    (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e' of
       SOME f => SOME (f o fst o dest_e_acc)
     | NONE => NONE)
  end
 else if is_e_unop e
 then
  let
   val (unop, e') = dest_e_unop e
  in
   if is_e_v e'
   then SOME (fn e => e)
   else
    (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e' of
       SOME f => SOME (f o snd o dest_e_unop)
     | NONE => NONE)
  end
 else if is_e_cast e
 then
  let
   val (cast, e') = dest_e_cast e
  in
   if is_e_v e'
   then SOME (fn e => e)
   else
    (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e' of
       SOME f => SOME (f o snd o dest_e_cast)
     | NONE => NONE)
  end
 else if is_e_binop e
 then
  let
   val (e', binop, e'') = dest_e_binop e
  in
   if is_e_v e'
   then
    (* A short-circuit operator reduces at the binop node *)
    if is_e_v e'' orelse is_short_circuit_binop binop
    then SOME (fn e => e)
    else
     (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e'' of
        SOME f => SOME (f o #3 o dest_e_binop)
      | NONE => NONE)
   else
    (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e' of
       SOME f => SOME (f o #1 o dest_e_binop)
     | NONE => NONE)
  end
 else if is_e_concat e
 then
  let
   val (e', e'') = dest_e_concat e
  in
   if is_e_v e'
   then
    if is_e_v e''
    then SOME (fn e => e)
    else
     (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e'' of
        SOME f => SOME (f o snd o dest_e_concat)
      | NONE => NONE)
   else
    (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e' of
       SOME f => SOME (f o fst o dest_e_concat)
     | NONE => NONE)
  end
 else if is_e_index e
 then
  let
   val (e', e'') = dest_e_index e
  in
   if is_e_v e'
   then
    if is_e_v e''
    then SOME (fn e => e)
    else
     (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e'' of
        SOME f => SOME (f o snd o dest_e_index)
      | NONE => NONE)
   else
    (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e' of
       SOME f => SOME (f o fst o dest_e_index)
     | NONE => NONE)
  end
 else if is_e_next e
 then
  let
   val e' = dest_e_next e
  in
   if is_e_v e'
   then SOME (fn e => e)
   else
    (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e' of
       SOME f => SOME (f o dest_e_next)
     | NONE => NONE)
  end
 else if is_e_slice e
 then
  let
   val (e', e'', e''') = dest_e_slice e
  in
   if is_e_v e'
   then
    if is_e_v e''
    then
     if is_e_v e'''
     then SOME (fn e => e)
     else
      (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e''' of
         SOME f => SOME (f o #3 o dest_e_slice)
       | NONE => NONE)
    else
     (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e'' of
        SOME f => SOME (f o #2 o dest_e_slice)
      | NONE => NONE)
   else
    (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e' of
       SOME f => SOME (f o #1 o dest_e_slice)
     | NONE => NONE)
  end
 else if is_e_call e
 then
  let
   val (funn, e_list) = dest_e_call e
   val d_list = get_funn_dirs funn (func_map, b_func_map, ext_fun_map)
  in
   (case e_get_next_subexp_syntax_f_args (func_map, b_func_map, ext_fun_map) (zip (fst $ dest_list e_list) d_list) 0 of
      SOME (f, i) => SOME (f o el (i+1) o fst o dest_list o snd o dest_e_call)
    | NONE => SOME (fn e => e))
  end
 else if is_e_select e
 then
  let
   val (e', v_x_list, x) = dest_e_select e
  in
   if is_e_v e'
   then SOME (fn e => e)
   else
    (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e' of
       SOME f => SOME (f o #1 o dest_e_select)
     | NONE => NONE)
  end
 else if is_e_struct e
 then
  let
   val x_e_list = dest_e_struct e
  in
   (case e_get_next_subexp_syntax_f_list (func_map, b_func_map, ext_fun_map) ((map (snd o dest_pair)) $ fst $ dest_list x_e_list) 0 of
      SOME (f, i) => SOME (f o el (i+1) o (map (snd o dest_pair)) o fst o dest_list o dest_e_struct)
    | NONE => NONE)
  end
 else if is_e_header e
 then
  let
   val (boolv, x_e_list) = dest_e_header e
  in
   (case e_get_next_subexp_syntax_f_list (func_map, b_func_map, ext_fun_map) ((map (snd o dest_pair)) $ fst $ dest_list x_e_list) 0 of
      SOME (f, i) => SOME (f o el (i+1) o (map (snd o dest_pair)) o fst o dest_list o snd o dest_e_header)
    | NONE => NONE)
  end
 else raise (ERR "e_get_next_subexp_syntax_f" ("Unsupported expression: "^(term_to_string e)))

and e_get_next_subexp_syntax_f_list (func_map, b_func_map, ext_fun_map) []     _ = NONE
  | e_get_next_subexp_syntax_f_list (func_map, b_func_map, ext_fun_map) (h::t) i =
   (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) h of
      SOME f => SOME (f, i)
    | NONE => e_get_next_subexp_syntax_f_list (func_map, b_func_map, ext_fun_map) t (i+1))
and e_get_next_subexp_syntax_f_args (func_map, b_func_map, ext_fun_map) []     _ = NONE
  | e_get_next_subexp_syntax_f_args (func_map, b_func_map, ext_fun_map) ((arg, dir)::t) i =
   if is_arg_red (arg, dir)
   then e_get_next_subexp_syntax_f_args (func_map, b_func_map, ext_fun_map) t (i+1)
   (* Saving an argument is a step of the call itself *)
   else if is_d_out dir orelse is_d_inout dir
   then NONE
   else
    (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) arg of
       SOME f => SOME (f, i)
     | NONE => e_get_next_subexp_syntax_f_args (func_map, b_func_map, ext_fun_map) t (i+1))
;

fun get_next_subexp (func_map, b_func_map, ext_fun_map) e =
 case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e of
   SOME f => SOME (f e)
 | NONE => NONE
;

(* Can use the SML function "free_vars" to check if expression to be
 * reduced contains any free variables. We should probably only perform
 * a branch if the next smallest subexpression to be reduced includes
 * a free variable. But even this subexpression reduction should be OK for
 * certain expressions: for example, bit slicing and casting if all
 * free variables involved are Booleans. *)
(* TODO: Check for exceptions *)
fun next_subexp_has_free_vars (func_map, b_func_map, ext_fun_map) e =
 case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) e of
   SOME f => not $ null $ free_vars $ f e
 | NONE => false
;

(* (debugging from astate_get_next_e_syntax_f)
val stmt = (el 1 stmt_stack')
*)
(* This returns the next expression to be reduced - note that this here means
 * the whole expression, not the exact minimal subexpression that is next to be reduced. *)
fun stmt_get_next_e_syntax_f (func_map, b_func_map, ext_fun_map) stmt =
 if is_stmt_empty stmt
 then NONE
 else if is_stmt_ass stmt
 then 
  let
   val (lval, e) = dest_stmt_ass stmt
  in
   (* The stack indices of the l-value are reduced before the right-hand side *)
   (case lval_unred_index_syntax_f lval of
      SOME f => SOME (f o fst o dest_stmt_ass)
    | NONE =>
     if is_e_v e
     then NONE
     else SOME (snd o dest_stmt_ass))
  end
 else if is_stmt_cond stmt
 then
  let
   val (e, stmt', stmt'') = dest_stmt_cond stmt
  in
   if is_e_v e
   then NONE
   else SOME (#1 o dest_stmt_cond)
  end
 else if is_stmt_block stmt
 then NONE
 else if is_stmt_ret stmt
 then 
  let
   val e = dest_stmt_ret stmt
  in
   if is_e_v e
   then NONE
   else SOME dest_stmt_ret
  end
 else if is_stmt_seq stmt
 then
  let
   val (stmt', stmt'') = dest_stmt_seq stmt
  in
   (case stmt_get_next_e_syntax_f (func_map, b_func_map, ext_fun_map) stmt' of
      SOME f => SOME (f o fst o dest_stmt_seq)
    | NONE => NONE)
  end
 else if is_stmt_trans stmt
 then 
  let
   val e = dest_stmt_trans stmt
  in
   if is_e_v e
   then NONE
   else SOME dest_stmt_trans
  end
 else if is_stmt_app stmt
 then
  let
   val (x, e_list) = dest_stmt_app stmt
  in
   (* TODO: A little overkill. Make a stmt_get_next_e_syntax_f_list instead *)
   (case e_get_next_subexp_syntax_f_list (func_map, b_func_map, ext_fun_map) (fst $ dest_list e_list) 0 of
      SOME (f, i) => SOME (el (i+1) o fst o dest_list o snd o dest_stmt_app)
    | NONE => NONE)
  end
 else if is_stmt_ext stmt
 then NONE
 else raise (ERR "stmt_get_next_e_syntax_f" ("Unsupported statement: "^(term_to_string stmt)))
;


fun get_next_e (func_map, b_func_map, ext_fun_map) stmt =
 case stmt_get_next_e_syntax_f (func_map, b_func_map, ext_fun_map) stmt of
   SOME f => SOME (f stmt)
 | NONE => NONE
;

fun get_first_frame_components frame_list =
 (* To avoid warnings *)
  case strip_pair (el 1 frame_list) of
    [funn, stmt_stack, scope_list] => (funn, stmt_stack, scope_list)
  | _ => raise (ERR "astate_get_next_e_syntax_f" ("Unknown frame format: "^(term_to_string (el 1 frame_list))))
;

fun astate_get_next_e_syntax_f (func_map, b_func_map, ext_fun_map) astate =
 let
  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate astate
 in
  if is_arch_frame_list_empty arch_frame_list
  then NONE
  else
   let
    val frame_list = fst $ dest_list $ dest_arch_frame_list_regular arch_frame_list
   in
    if null frame_list
    then NONE
    else
     let
      val (funn, stmt_stack, scope_list) = get_first_frame_components frame_list
      val stmt_stack' = fst $ dest_list stmt_stack
     in
      if null stmt_stack'
      then NONE
      else
      (case stmt_get_next_e_syntax_f (func_map, b_func_map, ext_fun_map) (el 1 stmt_stack') of
(* DEBUG
val SOME next_e_syntax_f = stmt_get_next_e_syntax_f (func_map, b_func_map, ext_fun_map) (el 1 stmt_stack')
*)
         SOME next_e_syntax_f =>
        SOME (next_e_syntax_f o (el 1) o fst o dest_list o (el 2) o strip_pair o (el 1) o fst o dest_list o dest_arch_frame_list_regular o #3 o dest_astate)
       | NONE => NONE)
     end
   end
 end
;


fun astate_get_next_e (func_map, b_func_map, ext_fun_map) astate =
 let
  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate astate
 in
  if is_arch_frame_list_empty arch_frame_list
  then NONE
  else
   let
    val frame_list = fst $ dest_list $ dest_arch_frame_list_regular arch_frame_list
   in
    if null frame_list
    then NONE
    else
     let
      val (funn, stmt_stack, scope_list) = get_first_frame_components frame_list
      val stmt_stack' = fst $ dest_list stmt_stack
     in
      if null stmt_stack'
      then NONE
      else get_next_e (func_map, b_func_map, ext_fun_map) (el 1 stmt_stack')
     end
   end
 end
;

(* The first operand of the next redex if that is an unresolved short-circuit operation *)
fun astate_get_short_circuit_operand (func_map, b_func_map, ext_fun_map) astate =
 case astate_get_next_e (func_map, b_func_map, ext_fun_map) astate of
   SOME e =>
  if has_unresolved_short_circuit e
  then
   (case get_next_subexp (func_map, b_func_map, ext_fun_map) e of
      SOME e' =>
     if is_unresolved_short_circuit e'
     then SOME (#1 $ dest_e_binop e')
     else NONE
    | NONE => NONE)
  else NONE
 | NONE => NONE
;

(* This simplifies a key until only the match_all application can be reduced next *)
val key_conv = rhs o concl o (SIMP_CONV std_ss [MAP, THE_DEF, BETA_THM, ZIP, v_of_e_def]);


(* TODO: Fix code duplication *)
fun get_fv_arg_of_tau tau fv_index =
 if is_tau_bool tau
 then (mk_e_v $ mk_v_bool $ mk_var (p4_symb_arg_prefix^(Int.toString fv_index), bool),
       fv_index + 1)
 else if is_tau_bit tau
 then
  let
   val width = dest_tau_bit tau
  in
   (mk_e_v $ mk_v_bit (mk_pair (fixedwidth_freevars_fromindex (p4_symb_arg_prefix, fv_index, width), term_of_int width)), fv_index + width)
  end
 (* A varbit is empty, as init_from_tau makes it; a symbolic length is not supported *)
 else if is_tau_varbit tau
 then (mk_e_v $ mk_v_varbit (mk_pair (mk_list ([], bool), zero_tm), term_of_int (dest_tau_varbit tau)), fv_index)
 else if is_tau_xtl tau
 then
  let
   val (struct_ty_tm, x_tau'_l) = (fn (a,b) => (a, map dest_pair $ fst $ dest_list b)) $ dest_tau_xtl tau
  in
   if is_struct_ty_struct struct_ty_tm
   then
    let
     val (x_v_l', new_fv_index) = foldl (fn (x_tau', (x_v_list, fv_index')) => ((fn (v', fv_index'') => ((fst x_tau', v')::x_v_list, fv_index'')) (get_fv_arg_of_tau (snd x_tau') fv_index'))) ([],fv_index) x_tau'_l
    in
     (mk_e_v $ mk_v_struct_list x_v_l', new_fv_index)
    end
   else if is_struct_ty_header struct_ty_tm
   then
    let
     val (x_v_l', new_fv_index) = foldl (fn (x_tau', (x_v_list, fv_index')) => ((fn (v', fv_index'') => ((fst x_tau', v')::x_v_list, fv_index'')) (get_fv_arg_of_tau (snd x_tau') fv_index'))) ([],fv_index+1) x_tau'_l
    in
     (mk_e_v $ mk_v_header_list (mk_v_bool $ mk_var (p4_symb_arg_prefix^(Int.toString fv_index), bool)) x_v_l', new_fv_index)
    end
   else raise (ERR "get_fv_arg_of_tau" ("Unsupported struct_ty subtype: "^(term_to_string struct_ty_tm)))
  end
 else raise (ERR "get_fv_arg_of_tau" ("Unsupported tau subtype: "^(term_to_string tau)))
;

fun get_fv_args fv_index ftys =
 let
  val (args, fv_index') = (fn (a, b) => (listSyntax.mk_list(a,e_ty),b)) (foldl (fn (argty, (args, fv_index')) => ((fn (arg', fv_index'') => (args@[arg'], fv_index'')) (get_fv_arg_of_tau argty fv_index'))) ([],fv_index) ftys)
 in
  (args, fv_index')
 end
;

fun get_freevars_call (fty_map,b_fty_map) funn block_name fv_index =
 let
  val b_fty_map_lookup_opt = rhs $ concl $ HOL4P4_CONV $ mk_alookup (b_fty_map, block_name)
  (* TODO: b_fty_map_lookup *)
 in
  if is_some b_fty_map_lookup_opt
  then
   let
    val local_fty_map = dest_some b_fty_map_lookup_opt
    val local_fty_map_lookup_opt = rhs $ concl $ HOL4P4_CONV $ mk_alookup (local_fty_map, funn)
   in
    if is_some local_fty_map_lookup_opt
    then
     let
      val ftys = fst $ dest_list $ fst $ dest_pair $ dest_some local_fty_map_lookup_opt
     in
      get_fv_args fv_index ftys
     end
    else
     let
      val fty_map_lookup_opt = rhs $ concl $ HOL4P4_CONV $ mk_alookup (fty_map, funn)
     in
      if is_some fty_map_lookup_opt
      then
       let
	val ftys = fst $ dest_list $ fst $ dest_pair $ dest_some fty_map_lookup_opt
       in
	get_fv_args fv_index ftys
       end
      else raise (ERR "get_freevars_call" ("Function not found in any function map: "^(term_to_string funn)))
     end
   end
  else raise (ERR "get_freevars_call" ("Block not found in blftymap: "^(term_to_string block_name)))
 end
;

(* TODO: Move *)
val (v_to_tau_tm,  mk_v_to_tau, dest_v_to_tau, is_v_to_tau) =
  syntax_fns1 "p4_aux" "v_to_tau";

val get_bitv_bits_tac =
 qpat_x_assum ‘v_to_tau _ = SOME (tau_bit _)’
  (fn v_to_tau_thm => 
   let
    val tm = concl v_to_tau_thm
    val v_tm = dest_v_to_tau $ lhs tm
    val n_bits = dest_tau_bit $ dest_some $ rhs tm
    val bit_list = fixedwidth_freevars ("b", n_bits)
   in
    qpat_assum ‘^v_tm = v_bit (_, ^(term_of_int n_bits))’
     (fn v_bit_thm => 
      let
       val v_bit_tm = concl v_bit_thm
       val bitvector_tm = fst $ dest_pair $ dest_v_bit $ rhs v_bit_tm
      in
       assume_tac
	(prove(boolSyntax.list_mk_exists ((fst $ dest_list bit_list), (mk_eq (bitvector_tm, bit_list))),
	  assume_tac v_to_tau_thm >>
	  assume_tac v_bit_thm >>
          subgoal ‘LENGTH ^bitvector_tm = ^(term_of_int n_bits)’ >- (
           imp_res_tac v_to_tau_bit >>
           gs[]
          ) >>
	  (* TODO: This below is still a bit inefficient... *)
	  rpt $ goal_term (fn tm => tmCases_on (lhs $ snd $ strip_exists tm) []
	  (* Need to have LENGTH and rewrite that can resolve e.g. SUC (SUC 0) = 160. *)
				    >- (
				     FULL_SIMP_TAC pure_ss [LENGTH] >>
				     qpat_x_assum ‘n = n'’ (fn thm => assume_tac (SIMP_RULE std_ss [] thm)) >>
				     FULL_SIMP_TAC pure_ss [])
				    >> goal_term (fn tm => exists_tac (fst $ dest_cons $ lhs $ snd $ strip_exists tm) >> SIMP_TAC pure_ss [Once CONS_11, Once REFL_CLAUSE, Once AND_CLAUSES])) >>

	  goal_term (fn tm => tmCases_on (lhs tm) [] >> gs[])
	))
      end
     )
   end)
;

fun get_freevars_list (prefix, n) =
 List.tabulate (n, (fn n' => mk_var (prefix^(Int.toString (n')), bool)))
;

fun mk_n_disj n =
 list_mk_disj $ get_freevars_list ("d", n)
;

fun mk_n_filter_disj bool_list =
 list_mk_disj $ map fst $ filter (fn (a,b) => b) $ zip (get_freevars_list ("d", length bool_list)) bool_list
;
(* TODO: Upstream tactic that selects disjuncts based on patterns? *)
fun get_disj_thm bool_list = 
 prove(mk_imp(mk_n_filter_disj bool_list, mk_n_disj (length bool_list)), metis_tac[])
;

(* Function that decides whether to branch or not: returns NONE if no branch should
 * be performed, otherwise SOME of a list of cases and a theorem stating the disjunction
 * between them *)
(* With this trace set, assume adds its condition to the path condition and assert must
 * follow from the path condition; otherwise both have no effect, as in the semantics *)
val p4_symb_exec_assertions = ref false;
val _ = register_btrace ("p4_symb_exec_assertions", p4_symb_exec_assertions);

(* The condition passed to assert or assume *)
fun get_check_arg scope_list =
 dest_v_bool $ dest_some $ rhs $ concl $ HOL4P4_CONV (mk_lookup_lval (scope_list, mk_lval_varname "check"))
;

fun p4_check_assert path_tm scope_list =
 let
  val b = get_check_arg scope_list
 in
  if Teq $ rhs $ concl $ EVAL b
  then NONE
  else
   let
    val goal_tm = mk_imp (path_tm, b)
    (* Bit-level properties, then arithmetic on the numbers of bit-strings *)
    val _ =
     blastLib.BBLAST_PROVE goal_tm
     handle HOL_ERR _ =>
      prove(goal_tm,
       CONV_TAC (REWRITE_CONV [bitstringTheory.v2n_def, numposrepTheory.num_from_bin_list_def] THENC EVAL) >>
       STRIP_TAC >>
       FULL_SIMP_TAC arith_ss [arithmeticTheory.LESS_MOD])
   in
    NONE
   end
   handle HOL_ERR _ => raise (ERR "p4_should_branch" ("assert may fail: "^((term_to_string b)^(" does not follow from the path condition "^(term_to_string path_tm)))))
 end
;

(* Branches on the hypothesis p4_assumption (!vs. path_tm ==> b), vs the fresh variables of the executor *)
fun p4_assume_branch path_tm fv_index scope_list =
 let
  val b = get_check_arg scope_list
 in
  if Teq $ rhs $ concl $ EVAL b
  then NONE
  else
   let
    val fvs = List.filter (String.isPrefix p4_symb_arg_prefix o fst o dest_var) $ free_vars $ mk_conj (path_tm, b)
    val assumption_tm = mk_p4_assumption (list_mk_forall (fvs, mk_imp (path_tm, b)))
    val thm = SPECL fvs $ EQ_MP (ISPEC (dest_p4_assumption assumption_tm) p4_assumption_def) (ASSUME assumption_tm)
   in
    SOME (CONV_RULE (RAND_CONV (REWR_CONV (SYM $ ISPEC b disj_list_sing))) thm, [fv_index])
   end
 end
;

val v1model_traffic_manager_tm = prim_mk_const {Thy = "p4_v1model", Name = "v1model_traffic_manager"};
val v1model_mcast_copies_tm = prim_mk_const {Thy = "p4_v1model", Name = "v1model_mcast_copies"};
val all_perms_tm = prim_mk_const {Thy = "p4_symb_exec", Name = "all_perms"};
val v1model_wf_ordering_tm = prim_mk_const {Thy = "p4_symb_exec", Name = "v1model_wf_ordering"};

(* The copy ordering X of the V1Model traffic manager v1model_traffic_manager _ X in actx, if any *)
fun v1model_ctx_ordering actx =
 let
  fun is_tm_ordering tm =
   case strip_comb tm of
     (f, [_, _]) => same_const f v1model_traffic_manager_tm
   | _ => false
 in
  SOME (rand $ find_term is_tm_ordering actx)
  handle HOL_ERR _ => NONE
 end
;

(* path_cond with v1model_wf_ordering order_f conjoined, when the ordering in actx is a variable order_f *)
fun v1model_add_wf_ordering actx path_cond =
 case v1model_ctx_ordering actx of
   SOME order_f =>
  if is_var order_f
  then ASSUME (mk_conj (concl path_cond, mk_comb (v1model_wf_ordering_tm, order_f)))
  else path_cond
 | NONE => path_cond
;

(* |- t from |- e_1 \/ ... \/ e_n \/ F, where t is a disjunction ending in F with every e_i as a disjunct *)
fun disj_weaken t thm =
 let
  fun intro th tm =
   let
    val (l, r) = dest_disj tm
   in
    if aconv l (concl th) then DISJ1 th r else DISJ2 l (intro th r)
   end
  fun elim th =
   if Feq $ concl th
   then CONTR t th
   else
    let
     val (l, r) = dest_disj $ concl th
    in
     DISJ_CASES th (intro (ASSUME l) t) (elim (ASSUME r))
    end
 in
  elim thm
 end
;

(* |- v1model_wf_ordering order_f ==> disj_list [order_f oracle_index copies = p; ...] over the distinct permutations p *)
fun v1model_ordering_disj_thm order_f oracle_index copies =
 let
  val wf_tm = mk_comb (v1model_wf_ordering_tm, order_f)
  val mem_thm = MP (SPECL [order_f, oracle_index, copies] v1model_wf_ordering_all_perms) (ASSUME wf_tm)
  val perms_thm = EVAL (mk_icomb (all_perms_tm, copies))
  fun distinct [] = []
    | distinct (h::t) = h::(distinct $ List.filter (fn tm => not $ term_eq h tm) t)
  val perms = distinct $ fst $ dest_list $ rhs $ concl perms_thm
  val order_tm = list_mk_comb (order_f, [oracle_index, copies])
  val goal_tm = mk_disj_list $ map (fn perm => mk_eq (order_tm, perm)) perms
  val goal_def_thm = PURE_REWRITE_CONV [disj_list_def] goal_tm
  val mem_thm' = PURE_REWRITE_RULE [perms_thm, listTheory.MEM] mem_thm
 in
  DISCH wf_tm $ EQ_MP (SYM goal_def_thm) (disj_weaken (rhs $ concl goal_def_thm) mem_thm')
 end
;

(* Branch on the copy ordering of a multicast to group mcast_bl, when the context leaves it free *)
fun v1model_mcast_branch actx ascope mcast_bl fv_index =
 let
  val (_, _, _, ctrl, oracle_index) = p4_v1modelLib.dest_v1model_ascope ascope
  val copies_opt = rhs $ concl $ HOL4P4_CONV $ list_mk_comb (v1model_mcast_copies_tm, [mk_snd ctrl, mcast_bl])
 in
  if is_none copies_opt
  then NONE
  else if not (is_some copies_opt andalso is_list (dest_some copies_opt))
  then raise (ERR "v1model_mcast_branch" ("The copies of the multicast group are not a list: "^(term_to_string copies_opt)))
  else
   (case v1model_ctx_ordering actx of
      SOME order_f =>
     if is_var order_f
     then
      let
       val disj_thm = v1model_ordering_disj_thm order_f oracle_index (dest_some copies_opt)
      in
       SOME (disj_thm, List.tabulate (length $ dest_disj_list $ snd $ dest_imp $ concl disj_thm, K fv_index))
      end
     else if null $ free_vars order_f
     then NONE
     else raise (ERR "v1model_mcast_branch" ("The copy ordering of the traffic manager is neither a variable nor a closed term: "^(term_to_string order_f)))
    | NONE => NONE)
 end
;

fun p4_should_branch (fty_map, b_fty_map, pblock_action_names_map) const_actions_tables path_cond_defs (debug_flag, ctx_def) (fv_index, step_thm) =
 let
  (* DEBUG *)
  val time_start = Time.now();
  val _ = dbg_print debug_flag (String.concat ["\nComputing whether symbolic branch should take place...\n"])

  val (path_tm, astate) = the_final_state_hyp_imp step_thm
  val ab_list = fst $ dest_list $ #1 $ dest_actx $ rhs $ snd $ strip_forall $ concl ctx_def

  (* A short-circuit operation is branched on its first operand like a condition *)
  val branch_data =
   case astate_get_short_circuit_operand (get_f_maps (astate, rhs $ snd $ strip_forall $ concl ctx_def)) astate of
     SOME e => conditional e
   | NONE => astate_get_branch_data ab_list astate

  val res =
   (case branch_data of
    (* Branch point: conditional statement *)
    conditional branch_cond =>
   if is_e_v branch_cond andalso not $ null $ free_vars branch_cond
   then
    let
     val branch_cond' = dest_v_bool $ dest_e_v branch_cond
    in
     SOME (SPEC branch_cond' disj_list_EXCLUDED_MIDDLE, [fv_index, fv_index])
    end
   else NONE
    (* Branch point: select expression (in transition statement) *)
  | select (e, keys, def) =>
    if is_e_v e andalso not $ null $ free_vars e
    then
     if is_v_struct $ dest_e_v e
     then
      let
       val struct_list = dest_v_struct_fields $ dest_e_v e
       (* TODO: Use syntax function for match_all *)
       val key_branch_conds = map (fn key => key_conv (mk_match_all (mk_zip (mk_list(struct_list, v_ty), mk_fst key)))) keys
       val key_branch_conds_neg = map mk_neg $ rev key_branch_conds

       val key_branch_conds' = snd $ foldl (fn (a,(b,c)) => (if null b then b else tl b , (if length b = 1 then a else mk_conj ((list_mk_conj (tl b)), a))::c) ) (key_branch_conds_neg, []) (rev key_branch_conds)

       (* 4. Construct default branch case: i.e., neither of the above hold *)
       val def_branch_cond = list_mk_conj key_branch_conds_neg
       (* Check is default case is even possible to reach *)
       val def_branch_cond_thm = SIMP_CONV bool_ss [match_all_def, match_def, s_case_def, CLOSED_PAIR_EQ, v_11, CONS_11, satTheory.AND_INV] def_branch_cond

       (* 5. Construct disjunction theorem, which now is not a strict disjunction *)
       (* TODO: OPTIMIZE: Prove this nchotomy theorem using a template theorem and simple
	* specialisation or rewrites, and not in-place with tactics *)
       val (disj_thm, fv_indices) =
        if Feq $ snd $ dest_eq $ concl def_branch_cond_thm
        then
         (prove(mk_disj_list (key_branch_conds'), REWRITE_TAC [disj_list_def] >> metis_tac[def_branch_cond_thm]),
          List.tabulate (length key_branch_conds', fn n => fv_index))
        else
         (prove(mk_disj_list (key_branch_conds'@[def_branch_cond]), REWRITE_TAC [disj_list_def] >> metis_tac[]),
          List.tabulate ((length key_branch_conds') + 1, fn n => fv_index))
       in
        SOME (disj_thm, fv_indices)
       end
     else raise (ERR "p4_should_branch" ("Unsupported select value type: "^(term_to_string e)))
    else NONE
    (* Branch point: table application *)
  | apply (tbl_name, e) =>
(*
val apply (tbl_name, e) = apply (“"t2"”, “[e_v (v_bit ([e1; e2; e3; e4; e5; e6; e7; T],8))]”);

*)
    if (hurdUtils.forall is_e_v) (fst $ dest_list e) andalso
       (* Perform a symbolic branch if the apply expression (list) contains
        * free variables or ARBs (hack) *)
       (not $ null $ free_vars e orelse HOLset.member (all_atoms e, mk_arb bool))
    then
     let
      (* 1. Extract ctrl from ascope *)
      val ascope = #4 $ dest_aenv $ #1 $ dest_astate astate
      val ctrl = #4 $ dest_ascope ascope
      (* The tables are the first component of the V1Model ctrl *)
      val tbls = if type_of ascope = p4_v1modelLib.v1model_arch_ty then mk_fst ctrl else ctrl
      (* 2. Extract key sets from ascope using tbl_name *)
      val tbl_opt = rhs $ concl $ HOL4P4_CONV $ mk_alookup (tbls, tbl_name)
     in
      if is_some tbl_opt
      then
       if exists (fn el => term_eq el tbl_name) const_actions_tables
       then
	let
	 val tbl = dest_some tbl_opt
	 (* 3. Construct different branch cases for all the key sets
	  *    N.B.: Can now be logically overlapping! *)
	 (* The branch cases for equality with the different table entry keys *)
	 (* TODO: Ensure this obtains the entries in correct order - here be dragons in case of
	  * funny priorities in the table *)
         val keys = fst $ dest_list $ rhs $ concl $ HOL4P4_CONV “MAP FST $ MAP FST ^tbl”
(* TODO: For some reason, changing the line above to the one below causes infinite looping...
	 val keys = fst $ dest_list $ rhs $ concl $ HOL4P4_CONV “MAP FST $ (^(mk_map (fst_tm, tbl)))”
*)
	 val key_branch_conds = map (fn key => key_conv $ mk_comb (key, e)) keys
	 val key_branch_conds_neg = map mk_neg $ rev key_branch_conds

	 val key_branch_conds' = snd $ foldl (fn (a,(b,c)) => (if null b then b else tl b , (if length b = 1 then a else mk_conj ((list_mk_conj (tl b)), a))::c) ) (key_branch_conds_neg, []) (rev key_branch_conds)

	 (* 4. Construct default branch case: i.e., neither of the above hold *)
	 val def_branch_cond = list_mk_conj key_branch_conds_neg
	 (* 5. Construct disjunction theorem, which now is not a strict disjunction *)
	  (* TODO: OPTIMIZE: Prove this nchotomy theorem using a template theorem and simple
	   * specialisation or rewrites, and not in-place with tactics *)
	 val disj_thm = prove(mk_disj_list (key_branch_conds'@[def_branch_cond]), REWRITE_TAC [disj_list_def] >> metis_tac[])
         val fv_indices = List.tabulate ((length key_branch_conds') + 1, fn n => fv_index)

	in
	 SOME (disj_thm, fv_indices)
	end
      else
       (* Table with unknown entries *)
       let
	val tbl = dest_some tbl_opt

(* For debugging symb_exec6:
 val i = “4:num”;

basic:
 val i = “4:num”;
*)
        val i = #1 $ dest_aenv $ #1 $ dest_astate astate
        (* TODO: Unify with the syntactic function obtaining the state above? *)
        val (ab_list, pblock_map, _, _, _, _, _, _, _, _, _, _, _) = dest_actx $ rhs $ snd $ strip_forall $ concl ctx_def
        val (curr_block, _) = dest_arch_block_pbl $ rhs $ concl $ HOL4P4_CONV $ mk_el (i, ab_list)

        (* TODO: All of the information extracted from the ctx below could be
         * pre-computed *)

        (* TODO: handle Exceptions if result is not SOME *)
        val (pbl_type, params, b_func_map, decl_list, pars_map, tbl_map) = dest_pblock $ dest_some $ rhs $ concl $ HOL4P4_CONV $ mk_alookup (pblock_map, curr_block)
        val action_names_map = dest_some $ rhs $ concl $ HOL4P4_CONV $ mk_alookup (pblock_action_names_map, curr_block)
        val action_names = dest_some $ rhs $ concl $ HOL4P4_CONV $ mk_alookup (action_names_map, tbl_name)
        val (mk_l, default_action) = dest_pair $ dest_some $ rhs $ concl $ HOL4P4_CONV $ mk_alookup (tbl_map, tbl_name)
        val (default_action_name, default_action_args) = dest_pair default_action
        (* NOTE: We shouldn't filter out the default action name here - it will have
         * different "hit" dummy arg if it resulted from a hit or a default case. *)

        (* TODO: CURRENTLY ONLY WORKS FOR V1MODEL, FIX! *)
        val mk_list = fst $ dest_pair $ dest_some $ rhs $ concl $ HOL4P4_CONV $ mk_alookup (tbl_map, tbl_name)
        (* The priority rule of the control-plane API in the context's v1model_apply_table_f *)
        val largest_wins =
         let
          val (apply_table_f, args) = strip_comb $ #8 $ dest_actx $ rhs $ snd $ strip_forall $ concl ctx_def
         in
          if same_const apply_table_f (prim_mk_const {Thy = "p4_v1model", Name = "v1model_apply_table_f"}) andalso length args = 1
          (* TODO: The below doesn't work with HOL4P4_CONV *)
          then Teq $ rhs $ concl $ EVAL (list_mk_comb (prim_mk_const {Thy = "p4_v1model", Name = "v1model_largest_wins"}, [hd args, mk_list]))
          else raise (ERR "p4_should_branch" ("Unsupported table application function: "^(term_to_string apply_table_f)))
         end
	val case_lhs =
         if largest_wins
         then “FST $ FOLDL_MATCH ^e (^default_action, NONE) ^tbl”
         else “FST $ FOLDL_MATCH_alt ^e (^default_action, NONE) (1:num) ^tbl”

        (* TODO: This map should be a foldl, so that the same free variables don't appear in
         * different disjuncts *)
(*
        val (disj_tms, fv_indices) = unzip $ map (fn action_name =>
         let
	  val (action_args, fv_index') = get_freevars_call (fty_map,b_fty_map) “funn_name ^action_name” curr_block fv_index
	  val action_args' = rhs $ concl $ HOL4P4_CONV (mk_append (“[e_v (v_bool T); e_v (v_bool T)]”, (action_args)))
	  val action = mk_pair (action_name, action_args')
	  val res_case = list_mk_exists (rev $ free_vars action_args, mk_eq (case_lhs, action))
         in
          (res_case, fv_index')
         end) (fst $ dest_list action_names)
*)
        val (fv_index''', disj_tms) = foldl (fn (action_name, (fv_index', res_list)) =>
         let
	  val (action_args, fv_index'') = get_freevars_call (fty_map,b_fty_map) “funn_name ^action_name” curr_block fv_index'
	  val action_args' = rhs $ concl $ HOL4P4_CONV (mk_append (“[e_v (v_bool T); e_v (v_bool T)]”, action_args))
	  val action = mk_pair (action_name, action_args')
	  val res_case = boolSyntax.list_mk_exists (free_vars_lr action_args, mk_eq (case_lhs, action))
         in
          (fv_index'', (res_case::res_list))
         end) (fv_index, []) (fst $ dest_list action_names)
        (* Reverse order of disj_tms to get free variables in order of increasing index *)
        val disj_tms' = rev disj_tms
        val fv_indices = (replicate (fv_index''', length disj_tms'))

        val fv_indices' = fv_indices@[fv_index]
        val disj_tms'' = disj_tms'@[mk_eq (case_lhs, default_action)]

        fun v_list_case_tac thm =
	 let
	  val list = snd $ dest_comb $ lhs $ concl thm
	 in
	  if is_nil list
	  then (* FULL_SIMP_TAC bool_ss [p4_auxTheory.v_to_tau_list_empty] *) ALL_TAC
	  else tmCases_on list [] >> ( gs[v_to_tau_list_def, AllCaseEqs()] )
	 end

(* DEBUG:
	val _ = dbg_print debug_flag (String.concat ["\nWell-formedness assumption is:\n\n",
				      term_to_string $ concl wf_assumption,
				      "\n\n",
				      "table is: ", term_to_string tbl_name, "\n\n",
				      "proof goal is:\n\n",
				      term_to_string (mk_disj_list disj_tms''),
				      "\n\n"])

*)
(*
val (fty_map, b_fty_map) = preprocess_ftymaps (basic_ftymap, basic_blftymap)
*)

        val wf_conj =
         case List.find (fn tm => is_v1model_tbl_is_well_formed tm andalso term_eq (#3 $ dest_v1model_tbl_is_well_formed tm) (mk_pair (tbl_name, tbl))) (strip_conj path_tm) of
           SOME tm => tm
         | NONE => raise (ERR "p4_should_branch" ("No v1model_tbl_is_well_formed conjunct for table "^((term_to_string tbl_name)^" in the path condition")))
        (* The lookup result is the default action or the action of a well-formed entry *)
        val wf_cases_thm =
         let
          val wf_thm = PURE_REWRITE_RULE path_cond_defs (ASSUME wf_conj)
          val (ty_ctx, wf_pblock_map, _) = dest_v1model_tbl_is_well_formed $ concl wf_thm
          val (wf_ftymap, wf_blftymap, wf_pblock_action_names_map) = (fn (a, (b, c)) => (a, b, c)) $ (I ## dest_pair) $ dest_pair ty_ctx
          val inst_tms = [wf_ftymap, wf_blftymap, wf_pblock_action_names_map, wf_pblock_map, tbl_name, tbl, curr_block, pbl_type, params, b_func_map, decl_list, pars_map, tbl_map, action_names_map, mk_l, default_action, action_names, e]
          val cases_thm =
           if largest_wins
           then ISPECL inst_tms v1model_tbl_is_well_formed_FOLDL_MATCH
           else ISPECL (inst_tms@[term_of_int 1]) v1model_tbl_is_well_formed_FOLDL_MATCH_alt
          val lookups_thm = funpow 4 (fn thm => MP thm (EQT_ELIM $ HOL4P4_CONV $ fst $ dest_imp_only $ concl thm)) (MP cases_thm wf_thm)
         in
          SIMP_RULE (srw_ss()) [] $ HOL4P4_RULE $ PURE_REWRITE_RULE [v1model_tbl_entry_is_well_formed_def] lookups_thm
         end

        val disj_thm = prove (mk_imp (path_tm, mk_disj_list disj_tms''),
	 strip_tac >>
         rpt (pop_assum (K ALL_TAC)) >>
         assume_tac wf_cases_thm >>
         REWRITE_TAC [disj_list_def] >>
         pop_assum (fn thm => DISJ_CASES_TAC thm) >- (
          (* Miss: the last disjunct *)
          ASM_REWRITE_TAC []
         ) >>

	 (goal_term (fn tm => ABBREV_TAC “goal:bool = ^tm”) >>
	  qpat_x_assum ‘Abbrev (goal <=> _)’ (fn thm => hide_tac "goal" thm) >>

	  gs[] >>

	  unhide_tac "goal" >>
	  UNABBREV_TAC "goal") >> (
           (fn (asl, tm) =>
	    let
	     (* The action name, from the lookup equation or from f = name if a variable is left *)
	     val name = fst $ dest_pair $ rhs $ valOf $ List.find (fn a => is_eq a andalso term_eq (lhs a) case_lhs) asl
	     val fname = if is_var name then rhs $ valOf $ List.find (fn a => is_eq a andalso term_eq (lhs a) name) asl else name
	     (* A hit never gives the miss disjunct, which is the last one *)
	     val disj_bool_list = (map (fn tm' => term_eq (fst $ dest_pair $ rhs $ snd $ boolSyntax.strip_exists tm') fname) $ butlast $ boolSyntax.strip_disj tm)@[false]
	    in
	     irule (get_disj_thm disj_bool_list) (asl, tm)
	    end)
          ) >>
          (* Below this point, each resulting action is a separate subgoal. *)
          (
           (* TODO: Doesn't seem like it's worth it to use markerLib to hide and abbreviate the goal
            * anywhere in this step. *)
	   (* 1. Hard-coded additional arguments (with Booleans stating result from table match,
	    * default match) treated first *)
	   subgoal ‘?f_args' b. f_args = [e_v (v_bool T); e_v (v_bool b)]++f_args'’ >- (
	    Cases_on ‘f_args’ >> (
	     fs [oEL_def]
	    ) >>
	    Cases_on ‘t’ >> (
	     fs [oEL_def, v_to_tau_list_empty]
	    ) >>
	    fs[]
	   ) >>
           (* Needs to use goal, since this might finish the proof in the case of
            * function with no real args - should you check goal? *)
	   gs[oEL_def, v_to_tau_list_empty] >>

	   (* 2. Break apart the v_to_tau_list into separate v_to_tau premises *)
           (* TODO: This is the greatest bottleneck... *)
	   goal_term (fn tm => ABBREV_TAC “f_args_temp:e list = f_args'”) >>
	   goal_term (fn tm => ABBREV_TAC “goal:bool = ^tm”) >>
	   qpat_x_assum ‘Abbrev (goal <=> _)’ (fn thm => hide_tac "goal" thm) >>
	   goal_term (fn tm => ABBREV_TAC “f_args_temp':e list = f_args_temp”) >>
	   rpt (
	    qpat_assum ‘v_to_tau_list l = SOME taus’ (fn thm => v_list_case_tac thm)
	   ) >>
	   unhide_tac "goal" >>
	   UNABBREV_TAC "goal" >>
	   FULL_SIMP_TAC list_ss [v_to_tau_def, AllCaseEqs(), e_11] >>

	   (* TODO: Make this work for Booleans in arguments too *)
	   (* 3. Obtain the bits in the bitstrings of the individual v_to_tau premises *)
	   imp_res_tac v_to_tau_bit >>
	   rpt get_bitv_bits_tac >>
           FULL_SIMP_TAC pure_ss [] >>
	   goal_term (fn tm =>
	    let
	     val vars = flatten $ map (free_vars_lr o lhs) $ boolSyntax.strip_conj $ snd $ boolSyntax.strip_exists tm
	    in
	     (map_every $ exists_tac) vars
	    end) >>
           SIMP_TAC bool_ss []
        )
        )
       in
	SOME (disj_thm, fv_indices')
       end
      else raise (ERR "p4_should_branch" ("Table not found in ctrl: "^(term_to_string tbl_name)))
     end
    else NONE
  (* Branch point: extern *)
  | extern =>
   let
    (* TODO: Fix the hard-coded: let user supply list of externs *)
    (* We can evade some checks since we know we're executing an extern *)
    val (aenv, _, arch_frame_list, _) = dest_astate astate
    val top_frame = hd $ fst $ dest_list $ dest_arch_frame_list_regular $ arch_frame_list
    val (funn, stmt_stack, scope_list) = dest_frame top_frame
    val ascope = #4 $ dest_aenv aenv
   in
    if is_funn_inst funn
    then
     let
      val ext_obj_tm = dest_funn_inst funn
      val ext_obj = stringSyntax.fromHOLstring ext_obj_tm
     in
      if (ext_obj = "register")
      then approx_v1model_register_construct p4_symb_arg_prefix fv_index scope_list ascope
      else NONE
     end
    else if is_funn_ext funn
    then
     let
      val (ext_obj_tm, ext_method_tm) = dest_funn_ext funn
      val ext_obj = stringSyntax.fromHOLstring ext_obj_tm
      val ext_method = stringSyntax.fromHOLstring ext_method_tm
     in
      if (ext_obj = "register") andalso (ext_method = "read")
      then approx_v1model_register_read p4_symb_arg_prefix fv_index scope_list ascope
      else if (ext_obj = "") andalso (ext_method = "update_checksum")
      then approx_v1model_update_checksum p4_symb_arg_prefix fv_index scope_list
      else if (ext_obj = "") andalso (ext_method = "random")
      then approx_v1model_random p4_symb_arg_prefix fv_index scope_list ascope
      else if (ext_obj = "") andalso (ext_method = "assume") andalso !p4_symb_exec_assertions
      then p4_assume_branch path_tm fv_index scope_list
      else if (ext_obj = "") andalso (ext_method = "assert") andalso !p4_symb_exec_assertions
      then p4_check_assert path_tm scope_list
      else if (ext_obj = "packet_in") andalso (ext_method = "extract")
      then SOME (approx_packet_in_extract fv_index path_tm scope_list ascope)
      else if (ext_obj = "packet_in") andalso (ext_method = "extract_varbit")
      then SOME (approx_packet_in_extract_varbit fv_index path_tm scope_list ascope)
      else if (ext_obj = "packet_in") andalso (ext_method = "extract_next")
      then approx_packet_in_extract_next fv_index path_tm scope_list ascope
      else if (ext_obj = "packet_in") andalso (ext_method = "extract_varbit_next")
      then approx_packet_in_extract_varbit_next fv_index path_tm scope_list ascope
      else if (ext_obj = "packet_in") andalso (ext_method = "lookahead")
      then SOME (approx_packet_in_lookahead fv_index path_tm scope_list ascope)
      else if (ext_obj = "packet_in") andalso (ext_method = "advance")
      then SOME (approx_packet_in_advance fv_index path_tm scope_list ascope)
      else NONE
     end
    else NONE
   end
  (* Branch point: drop decision or multicast copy ordering of the v1model traffic manager *)
  | traffic_manager (spec_bl, mcast_bl) =>
   let
    val mcast_grp = rhs $ concl $ EVAL (bitstringSyntax.mk_v2n mcast_bl)
   in
    if not $ is_numeral mcast_grp
    then raise (ERR "p4_should_branch" "symbolic mcast_grp at the traffic manager is not supported")
    else if not $ term_eq mcast_grp zero_tm
    then v1model_mcast_branch (rhs $ snd $ strip_forall $ concl ctx_def) (#4 $ dest_aenv $ #1 $ dest_astate astate) mcast_bl fv_index
    else if (not $ null $ free_vars spec_bl orelse HOLset.member (all_atoms spec_bl, mk_arb bool))
    then SOME (SPEC “v1model_is_drop_port ^spec_bl” disj_list_EXCLUDED_MIDDLE, [fv_index, fv_index])
    else NONE
   end
  (* Branch point: emission of a packet in the output block, or of a multicast copy in next_copy *)
  | output port_bl =>
   if (not $ null $ free_vars port_bl orelse HOLset.member (all_atoms port_bl, mk_arb bool))
   then
    (* TODO: Fix hack... *)
    SOME (SPEC “v1model_is_drop_port ^port_bl” disj_list_EXCLUDED_MIDDLE, [fv_index, fv_index])
   else NONE
  | no_branch => NONE)

  val _ = dbg_print debug_flag (String.concat ["\nFinished symbolic branch decision computations in ",
				(LargeInt.toString $ Time.toMilliseconds ((Time.now()) - time_start)),
				" ms\n"])
 in
  res
 end
 handle (HOL_ERR exn) => raise (ERR "p4_should_branch" (String.concat ["Exception: ", message_of exn, " in function ", top_function_of exn, " from structure ", top_structure_of exn, p4_should_branch_get_err_msg step_thm])) (* (wrap_exn "p4_symb_exec" "p4_should_branch" (HOL_ERR exn)) *)
;


(*******************)
(* p4_regular_step *)

fun p4_regular_step_get_err_msg step_thm =
 let
  (* Get number of steps *)
  val (assl, exec_thm) = dest_imp $ concl step_thm
  val (exec_tm, res_opt) = dest_eq exec_thm
  val (_, _, nsteps) = dest_arch_multi_exec exec_tm

  val _ = print "\n\nstep_thm prior to failure:\n";
  val _ = print $ term_to_string $ concl step_thm;
  val _ = print "\n\n";
(* DEBUG:
  val next_state_str =
   if is_some res_opt
   then (term_to_string $ dest_some res_opt)
   else "NONE"
*)
 in
  (("error encountered at (regular) step "^(term_to_string nsteps))^".")
(* DEBUG:
  (("error encountered at step "^(term_to_string nsteps))^(". State prior to failure is: ")^((next_state_str)^(" \n\n and path condition is: "^(term_to_debug_string $ concl path_cond))))
*)
 end
;


(* TODO: Expression reduction debug output *)
fun dbg_print_e_red (func_map, b_func_map, ext_fun_map) e =
 (* Note no e_v case *)
 if is_e_var e
 then print (String.concat ["\nReducing variable...\n\n"])
 else if is_e_list e
 (* TODO: No reductions for list *)
 then raise (ERR "dbg_print_e_red" ("Unsupported expression: "^(term_to_string e)))
 else if is_e_acc e
 then
  let
   val (e', x) = dest_e_acc e
  in
   if is_e_v e'
   then print (String.concat ["\nReducing field access...\n\n"])
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e'
  end
 else if is_e_unop e
 then
  let
   val (unop, e') = dest_e_unop e
  in
   if is_e_v e'
   then print (String.concat ["\nReducing unary operation...\n\n"])
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e'
  end
 else if is_e_cast e
 then
  let
   val (cast, e') = dest_e_cast e
  in
   if is_e_v e'
   then print (String.concat ["\nReducing cast...\n\n"])
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e'
  end
 else if is_e_binop e
 then
  let
   val (e', binop, e'') = dest_e_binop e
  in
   if is_e_v e'
   then
    if is_e_v e'' orelse is_short_circuit_binop binop
    then print (String.concat ["\nReducing binary operation...\n\n"])
    else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e''
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e'
  end
 else if is_e_concat e
 then
  let
   val (e', e'') = dest_e_concat e
  in
   if is_e_v e'
   then
    if is_e_v e''
    then print (String.concat ["\nReducing bit-string concatenation...\n\n"])
    else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e''
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e'
  end
 else if is_e_index e
 then
  let
   val (e', e'') = dest_e_index e
  in
   if is_e_v e'
   then
    if is_e_v e''
    then print (String.concat ["\nReducing header stack element access...\n\n"])
    else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e''
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e'
  end
 else if is_e_next e
 then
  if is_e_v (dest_e_next e)
  then print (String.concat ["\nReducing header stack element at nextIndex...\n\n"])
  else dbg_print_e_red (func_map, b_func_map, ext_fun_map) (dest_e_next e)
 else if is_e_slice e
 then
  let
   val (e', e'', e''') = dest_e_slice e
  in
   if is_e_v e'
   then
    if is_e_v e''
    then
     if is_e_v e'''
     then print (String.concat ["\nReducing bit-string slicing operation...\n\n"])
     else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e'''
    else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e''
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e'
  end
 else if is_e_call e
 then
  let
   val (funn, e_list) = dest_e_call e
   val d_list = get_funn_dirs funn (func_map, b_func_map, ext_fun_map)
  in
   if dbg_print_arg_list_red (func_map, b_func_map, ext_fun_map) (zip (fst $ dest_list e_list) d_list)
   then print (String.concat ["\nReducing function call...\n\n"])
   else ()
  end
 else if is_e_select e
 then
  let
   val (e', v_x_list, x) = dest_e_select e
  in
   if is_e_v e'
   then print (String.concat ["\nReducing select expression...\n\n"])
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e'
  end
 else if is_e_struct e
 then
  let
   val x_e_list = dest_e_struct e
  in
   if dbg_print_e_list_red (func_map, b_func_map, ext_fun_map) ((map (snd o dest_pair)) $ fst $ dest_list x_e_list)
   then print (String.concat ["\nReducing struct expression...\n\n"])
   else ()
  end
 else if is_e_header e
 then
  let
   val (boolv, x_e_list) = dest_e_header e
  in
   if dbg_print_e_list_red (func_map, b_func_map, ext_fun_map) ((map (snd o dest_pair)) $ fst $ dest_list x_e_list)
   then print (String.concat ["\nReducing header expression...\n\n"])
   else ()
  end
 else raise (ERR "dbg_print_e_red" ("Unsupported expression: "^(term_to_string e)))
and dbg_print_e_list_red (func_map, b_func_map, ext_fun_map) [] =
   true
  | dbg_print_e_list_red (func_map, b_func_map, ext_fun_map) (h::t) =
   if is_e_v h
   then dbg_print_e_list_red (func_map, b_func_map, ext_fun_map) t
   else
    let
     val _ = dbg_print_e_red (func_map, b_func_map, ext_fun_map) h
    in
     false
    end
and dbg_print_arg_list_red (func_map, b_func_map, ext_fun_map) [] =
   true
  | dbg_print_arg_list_red (func_map, b_func_map, ext_fun_map) ((arg,dir)::t) =
   if is_arg_red (arg, dir)
   then dbg_print_arg_list_red (func_map, b_func_map, ext_fun_map) t
   else if is_d_out dir orelse is_d_inout dir
   then (print (String.concat ["\nSaving function argument...\n\n"]); false)
   else
    let
     val _ = dbg_print_e_red (func_map, b_func_map, ext_fun_map) arg
    in
     false
    end
;

(* TODO: Add # seq nestings to debug output *)
fun dbg_print_stmt_red (func_map, b_func_map, ext_fun_map) stmt status =
 if is_stmt_empty stmt
 then
  if is_status_running status
  then print (String.concat ["\nReducing empty statement...\n\n"])
  else if is_status_trans status
  then print (String.concat ["\nReducing parser state transition...\n\n"])
  else if is_status_returnv status
  then print (String.concat ["\nReducing programmable block exit...\n\n"])
  else raise (ERR "dbg_print_stmt_red" ("Unsupported status for empty statement: "^(term_to_string status)))
 else if is_stmt_ass stmt
 then
  let
   val (lval, e) = dest_stmt_ass stmt
  in
   if is_e_v e
   then print (String.concat ["\nReducing assignment...\n\n"])
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e
  end
 else if is_stmt_cond stmt
 then
  let
   val (e, stmt', stmt'') = dest_stmt_cond stmt
  in
   if is_e_v e
   then print (String.concat ["\nReducing conditional statement...\n\n"])
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e
  end
 else if is_stmt_block stmt
 then print (String.concat ["\nReducing block statement...\n\n"])
 else if is_stmt_ret stmt
 then 
  let
   val e = dest_stmt_ret stmt
  in
   if is_e_v e
   then print (String.concat ["\nReducing return statement...\n\n"])
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e
  end
 else if is_stmt_seq stmt
 then
  let
   val (stmt', stmt'') = dest_stmt_seq stmt
  in
   dbg_print_stmt_red (func_map, b_func_map, ext_fun_map) stmt' status
  end
 else if is_stmt_trans stmt
 then 
  let
   val e = dest_stmt_trans stmt
  in
   if is_e_v e
   then print (String.concat ["\nReducing transition statement...\n\n"])
   else dbg_print_e_red (func_map, b_func_map, ext_fun_map) e
  end
 else if is_stmt_app stmt
 then
  let
   val (x, e_list) = dest_stmt_app stmt
  in
   (* TODO: A little overkill. Make a stmt_get_next_e_syntax_f_list instead *)
   (case dbg_print_e_list_red (func_map, b_func_map, ext_fun_map) (fst $ dest_list e_list) of
      true => print (String.concat ["\nReducing apply statement...\n\n"])
    | false => ())
  end
 else if is_stmt_ext stmt
 then print (String.concat ["\nReducing extern statement...\n\n"])
 else raise (ERR "dbg_print_stmt_red" ("Unsupported statement: "^(term_to_string stmt)))
;

fun p4_funn_name_not_in_func_map funn func_map =
 if is_funn_name funn
 then
  let
   val fname = dest_funn_name funn
  in
   (* TODO: Do this on SML level *)
   optionSyntax.is_none $ rhs $ concl $ HOL4P4_CONV $ mk_alookup (func_map, fname)
  end
 else false
;

datatype e_shortcut_data =
   e_shortcut
 (* term is the expression which could not be shortcut *)
 | e_no_shortcut of term
 | e_fully_reduced;

(* TODO: Actually, both this and the bigstep semantics should be able
 * to look inside expressions that are not shortcuttable *)
fun p4_e_is_shortcuttable' e =
 (* Shortcuttable expressions *)
 if is_e_var e
 then e_shortcut
 else if is_e_acc e
 then
  (case p4_e_is_shortcuttable' $ fst $ dest_e_acc e of
     e_no_shortcut e' => e_no_shortcut e'
   | _ => e_shortcut)
 else if is_e_cast e
 then
  (case p4_e_is_shortcuttable' $ snd $ dest_e_cast e of
     e_no_shortcut e' => e_no_shortcut e'
   | _ => e_shortcut)
 else if is_e_unop e
 then
  (case p4_e_is_shortcuttable' $ snd $ dest_e_unop e of
     e_no_shortcut e' => e_no_shortcut e'
   | _ => e_shortcut)
 else if is_e_binop e
 then
  (case p4_e_is_shortcuttable' $ #1 $ dest_e_binop e of
     e_no_shortcut e' => e_no_shortcut e'
   | e_shortcut => e_shortcut
   | e_fully_reduced =>
    (case p4_e_is_shortcuttable' $ #3 $ dest_e_binop e of
       e_no_shortcut e' => e_no_shortcut e'
     | e_shortcut => e_shortcut
     | e_fully_reduced => e_shortcut))
 (* TODO: Fix concat and slicing *)
 else if is_e_concat e
 then p4_e_is_shortcuttable' $ fst $ dest_e_concat e
 else if is_e_slice e
 then p4_e_is_shortcuttable' $ #1 $ dest_e_slice e
 (* Expressions with shortcuttable subexpressions *)
(* TODO: Requires keeping track of argument direction in big-step semantics
 else if is_e_call e
 then p4_e_l_is_shortcuttable' $ fst $ dest_list $ snd $ dest_e_call e
*)
 else if is_e_struct e
 then
  (case p4_e_l_is_shortcuttable' $ ((map (snd o dest_pair)) o fst o dest_list) $ dest_e_struct e of
     e_no_shortcut e' => e_no_shortcut e'
   | _ => e_shortcut)
 else if is_e_header e
 then
  (case p4_e_l_is_shortcuttable' $ ((map (snd o dest_pair)) o fst o dest_list) $ snd $ dest_e_header e of
     e_no_shortcut e' => e_no_shortcut e'
   | _ => e_shortcut)
 else if is_e_select e
 then p4_e_is_shortcuttable' $ #1 $ dest_e_select e
 else if is_e_v e
 then e_fully_reduced
 else (e_no_shortcut e)
and p4_e_l_is_shortcuttable' (h::t) =
 if is_e_v h
 then p4_e_l_is_shortcuttable' t
 else p4_e_is_shortcuttable' h
  | p4_e_l_is_shortcuttable' [] = e_fully_reduced
;

(* The big-step semantics does not reduce header stack element accesses *)
fun p4_e_is_shortcuttable e =
 if contains_e_index e
 then e_no_shortcut e
 else p4_e_is_shortcuttable' e
;

fun p4_e_l_is_shortcuttable e_l =
 case List.find contains_e_index e_l of
   SOME e => e_no_shortcut e
 | NONE => p4_e_l_is_shortcuttable' e_l
;

datatype stmt_shortcut_data =
   stmt_shortcut
 (* term is the expression which could not be shortcut *)
 | stmt_no_shortcut_e of term
 (* term is the statement which could not be shortcut *)
 | stmt_no_shortcut_stmt of term;

(* Base cases for p4_is_shortcuttable *)
(* Big steps reduce call arguments only for a call at the top of an assignment or condition *)
fun p4_is_shortcuttable' stmt =
 if is_stmt_ass stmt
 then
  let
   val (lval, e) = dest_stmt_ass stmt
  in
   (* Big steps do not reduce the stack indices of an l-value *)
   if isSome (lval_unred_index_syntax_f lval)
   then stmt_no_shortcut_stmt stmt
   else
   (case p4_e_is_shortcuttable e of
      e_no_shortcut e' => if is_e_call e then stmt_no_shortcut_e e' else stmt_no_shortcut_stmt stmt
    | _ => stmt_shortcut)
  end
 else if is_stmt_ret stmt
 then
  (case p4_e_is_shortcuttable $ dest_stmt_ret stmt of
     e_shortcut => stmt_shortcut
   | _ => stmt_no_shortcut_stmt stmt)
 else if is_stmt_trans stmt
 then
  (case p4_e_is_shortcuttable $ dest_stmt_trans stmt of
     e_shortcut => stmt_shortcut
   | _ => stmt_no_shortcut_stmt stmt)
 else if is_stmt_app stmt
 then
  (case p4_e_l_is_shortcuttable $ (fst o dest_list) $ snd $ dest_stmt_app stmt of
     e_shortcut => stmt_shortcut
   | _ => stmt_no_shortcut_stmt stmt)
 else if is_stmt_cond stmt
 then
  let
   val e = #1 $ dest_stmt_cond stmt
  in
   (case p4_e_is_shortcuttable e of
      e_no_shortcut e' => if is_e_call e then stmt_no_shortcut_e e' else stmt_no_shortcut_stmt stmt
    | e_fully_reduced => stmt_no_shortcut_stmt stmt
    | _ => stmt_shortcut)
  end
 else stmt_no_shortcut_stmt stmt
;

datatype shortcut_result =
   res_shortcut
 | res_f_args_shortcut
 | res_nonlocal
 | res_no_shortcut_arch
 | res_no_shortcut_stmt of term
 | res_no_shortcut_e of term;

fun shortcut_result_eq sh1 sh2 =
 case sh1 of
   res_shortcut =>
  (case sh2 of
     res_shortcut => true
   | _ => false)
 | res_f_args_shortcut =>
  (case sh2 of
     res_f_args_shortcut => true
   | _ => false)
 | res_nonlocal =>
  (case sh2 of
     res_nonlocal => true
   | _ => false)
 | res_no_shortcut_arch =>
  (case sh2 of
     res_no_shortcut_arch => true
   | _ => false)
 | res_no_shortcut_stmt tm =>
  (case sh2 of
     res_no_shortcut_stmt tm' => term_eq tm tm'
   | _ => false)
 | res_no_shortcut_e tm =>
  (case sh2 of
     res_no_shortcut_e tm' => term_eq tm tm'
   | _ => false)
;

fun get_shortcut_result stmt_shortcut_data =
 case stmt_shortcut_data of
   stmt_shortcut => res_shortcut
 | stmt_no_shortcut_e e => res_no_shortcut_e e
 | stmt_no_shortcut_stmt stmt => res_no_shortcut_stmt stmt
;

fun get_next_stmt stmt =
 if is_stmt_seq stmt
 then
  let
   val stmt' = fst $ dest_stmt_seq stmt
  in
   get_next_stmt stmt'
  end
 else stmt
;

(* Whether a big step from stmt can reach an unresolved short circuit *)
fun bigstep_meets_unresolved_short_circuit stmt =
 if is_stmt_seq stmt
 then
  let
   val (stmt1, stmt2) = dest_stmt_seq stmt
  in
   bigstep_meets_unresolved_short_circuit stmt1 orelse
   ((is_stmt_empty stmt1 orelse
     (is_stmt_ass stmt1 andalso not (is_e_call $ snd $ dest_stmt_ass stmt1)) orelse
     is_stmt_seq stmt1) andalso
    bigstep_meets_unresolved_short_circuit stmt2)
  end
 else if is_stmt_ass stmt
 then has_unresolved_short_circuit $ snd $ dest_stmt_ass stmt
 else if is_stmt_cond stmt
 then has_unresolved_short_circuit $ #1 $ dest_stmt_cond stmt
 else if is_stmt_ret stmt
 then has_unresolved_short_circuit $ dest_stmt_ret stmt
 else if is_stmt_trans stmt
 then has_unresolved_short_circuit $ dest_stmt_trans stmt
 else if is_stmt_app stmt
 then has_unresolved_short_circuit $ snd $ dest_stmt_app stmt
 else false
;

(* TODO: This leaves open the possibility of nested stmt_seq, but the import tool should
 * not enable that - throw exception if this is found to be the case? *)
fun p4_is_shortcuttable (funn, stmt) func_map =
 if p4_funn_name_not_in_func_map funn func_map
 then
  if bigstep_meets_unresolved_short_circuit stmt
  then res_no_shortcut_stmt stmt
  else if is_stmt_seq stmt
  then
   let
    val stmt' = get_next_stmt stmt
   in
    if is_stmt_empty stmt'
    then res_shortcut
    else get_shortcut_result $ p4_is_shortcuttable' stmt'
   end
(* Do not allow to shortcut just stmt_empty, since this can lead to status changes
*)
  else get_shortcut_result $ p4_is_shortcuttable' stmt
 else res_nonlocal
;

fun contains_e_call e =
 if is_e_var e
 then false
 else if is_e_acc e
 then
  contains_e_call $ fst $ dest_e_acc e
 else if is_e_cast e
 then
  contains_e_call $ snd $ dest_e_cast e
 else if is_e_unop e
 then
  contains_e_call $ snd $ dest_e_unop e
 else if is_e_binop e
 then
  if contains_e_call $ #1 $ dest_e_binop e
  then true
  else contains_e_call $ #3 $ dest_e_binop e
 (* TODO: Fix concat and slicing *)
 else if is_e_concat e
 then contains_e_call $ fst $ dest_e_concat e
 else if is_e_index e
 then
  if contains_e_call $ fst $ dest_e_index e
  then true
  else contains_e_call $ snd $ dest_e_index e
 else if is_e_next e
 then contains_e_call $ dest_e_next e
 else if is_e_slice e
 then contains_e_call $ #1 $ dest_e_slice e
 else if is_e_call e
 then true
 else if is_e_struct e
 then contains_e_call_list $ ((map (snd o dest_pair)) o fst o dest_list) $ dest_e_struct e
 else if is_e_header e
 then contains_e_call_list $ ((map (snd o dest_pair)) o fst o dest_list) $ snd $ dest_e_header e
 else if is_e_select e
 then contains_e_call $ #1 $ dest_e_select e
 else if is_e_v e
 then false
 else false
and contains_e_call_list (h::t) =
 if contains_e_call h
 then true
 else contains_e_call_list t
  | contains_e_call_list [] = false
;

(* Is function argument reduction shortcuttable? *)
fun p4_is_f_arg_shortcuttable (func_map, b_func_map, ext_fun_map) e =
 (* TODO: Currently, nested calls are not handled by the bigstep semantics and must be ruled out here. *)
 if is_e_call e andalso (not $ contains_e_call_list $ fst $ dest_list $ snd $ dest_e_call e)
    andalso (not $ contains_e_index e)
 then
  if next_arg_is_unsaved_out (func_map, b_func_map, ext_fun_map) e
  then res_f_args_shortcut
  else
  (case get_next_subexp (func_map, b_func_map, ext_fun_map) e of
     SOME e' =>
    (case p4_e_is_shortcuttable e' of
       e_no_shortcut e'' => res_no_shortcut_e e''
     | e_fully_reduced => res_no_shortcut_e e'
     | e_shortcut => res_f_args_shortcut)
   | NONE => res_no_shortcut_e e)
 else res_no_shortcut_e e
;

val (symb_exec_abbrevs_tm,  mk_symb_exec_abbrevs, dest_symb_exec_abbrevs, is_symb_exec_abbrevs) =
  syntax_fns1 "p4_symb_exec" "symb_exec_abbrevs";

val (stmt_stack_abbrev_tm,  mk_stmt_stack_abbrev, dest_stmt_stack_abbrev, is_stmt_stack_abbrev) =
  syntax_fns1 "p4_symb_exec" "stmt_stack_abbrev";

val (frame_stack_abbrev_tm,  mk_frame_stack_abbrev, dest_frame_stack_abbrev, is_frame_stack_abbrev) =
  syntax_fns1 "p4_symb_exec" "frame_stack_abbrev";

val (ascope_abbrev_tm,  mk_ascope_abbrev, dest_ascope_abbrev, is_ascope_abbrev) =
  syntax_fns1 "p4_symb_exec" "ascope_abbrev";

(* This function replaces the tail of the frame stack with a
 * free variable, and adds the equality between these to the
 * hypotheses of the theorem. *)
fun abbreviate_frame_stack step_thm =
 let
  val (ante, concl_step) = dest_imp $ concl step_thm
  val (prestate, poststate_opt) = dest_eq concl_step
  val poststate = dest_some poststate_opt
  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate poststate
  val arch_frame_list' = dest_arch_frame_list_regular arch_frame_list
 in
  let
   val (arch_frame_list'', list_ty) = dest_list arch_frame_list'
  in
   if length arch_frame_list'' = 1
   then step_thm
   else
    let
     (* 2. Take the sub-term to abbreviate and pick something to abbreviate it to *)
     val arch_frame_list_tl = mk_list (tl arch_frame_list'', list_ty)
     val abbrev_var = mk_var("frame_stack_tl", mk_list_type frame_ty)
     val abbrev_tm = mk_eq (abbrev_var, arch_frame_list_tl)

     (* 3. Construct a pattern to mark the sub-term to abbreviate in the conclusion of step_thm *)
     val pat_tm = mk_imp (ante, mk_eq (prestate, mk_some $ mk_astate(aenv, g_scope_list, mk_arch_frame_list_regular $ mk_cons (hd arch_frame_list'', abbrev_var), status)))

    in
     (* 4. Perform the actual abbreviation *)
     (* TODO: Use symb_exec_abbrevs *)
     SUBST [abbrev_var |-> GSYM (ASSUME abbrev_tm)] pat_tm step_thm
    end
  end
 end
;

(* This function replaces the tail of the stmt stack with a
 * free variable, and adds the equality between these to the
 * hypotheses of the theorem. *)
fun abbreviate_stmt_stack step_thm =
 let
  val (ante, concl_step) = dest_imp $ concl step_thm
  val (prestate, poststate_opt) = dest_eq concl_step
  val poststate = dest_some poststate_opt
  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate poststate
  val arch_frame_list' = dest_arch_frame_list_regular arch_frame_list
 in
  let
   val (arch_frame_list'', list_ty) = dest_list arch_frame_list'
   val (funn, stmt_stack, scope_stack) = dest_frame $ hd arch_frame_list''
   val (stmt_stack', stmt_ty) = dest_list stmt_stack
  in
   if length stmt_stack' = 1
   then step_thm
   else
    let

     val stmt_stack_tl = mk_list (tl stmt_stack', stmt_ty)
     val abbrev_var = mk_var("stmt_stack_tl", mk_list_type stmt_ty)
     val abbrev_tm = mk_eq (abbrev_var, stmt_stack_tl)

     (* 3. Construct a pattern to mark the sub-term to abbreviate in the conclusion of step_thm *)
     val pat_tm = mk_imp (ante, mk_eq (prestate, mk_some $ mk_astate(aenv, g_scope_list, mk_arch_frame_list_regular (mk_cons (mk_frame (funn, mk_cons (hd stmt_stack', abbrev_var), scope_stack) , mk_list (tl arch_frame_list'', list_ty))), status)))

    in
     (* 4. Perform the actual abbreviation *)
     (* TODO: Use symb_exec_abbrevs *)
     SUBST [abbrev_var |-> GSYM (ASSUME abbrev_tm)] pat_tm step_thm
    end
  end
 end
;

(* This function replaces the arch scope with a
 * free variable, and adds the equality between these to the
 * hypotheses of the theorem. *)
fun abbreviate_ascope step_thm =
 let
  val (ante, concl_step) = dest_imp $ concl step_thm
  val (prestate, poststate_opt) = dest_eq concl_step
  val poststate = dest_some poststate_opt
  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate poststate
  val (block_index, io_list, io_list', ascope) = dest_aenv aenv
 in
  let
   (* 2. Take the sub-term to abbreviate and pick something to abbreviate it to *)
   val abbrev_var = mk_var("ascope", type_of ascope)
   val abbrev_tm = mk_eq (abbrev_var, ascope)

   (* 3. Construct a pattern to mark the sub-term to abbreviate in the conclusion of step_thm *)
   val pat_tm = mk_imp (ante, mk_eq (prestate, mk_some $ mk_astate(mk_aenv (block_index, io_list, io_list', abbrev_var), g_scope_list, arch_frame_list, status)))

  in
   (* 4. Perform the actual abbreviation *)
   (* TODO: Use symb_exec_abbrevs *)
   SUBST [abbrev_var |-> GSYM (ASSUME abbrev_tm)] pat_tm step_thm
  end
 end
;

(* Returns a tuple of three Boolean flags signifying which of the
 * abbreviations in symb_exec_abbrevs that are inactive *)
(* TODO: You could also keep track of this purely in SML, 
 * if the abbreviation function returns which abbreviations were
 * made *)
fun check_abbreviations ante =
 if is_conj ante
 then
  let
   val (first_conj, conj_tl) = dest_conj ante
  in
   if is_symb_exec_abbrevs first_conj
   then
    let
     val abbrevs = strip_conj $ dest_symb_exec_abbrevs first_conj
    in
     (List.exists is_stmt_stack_abbrev abbrevs,
      List.exists is_frame_stack_abbrev abbrevs,
      List.exists is_ascope_abbrev abbrevs)
    end
   (* No symb_exec_abbrevs: no active abbreviations *)
   else (true, true, true)
(*
   if is_symb_exec_abbrevs first_conj
   then
    let
     val (stmt_stack_tl_abbrev_opt, frame_stack_tl_abbrev_opt, ascope_abbrev_opt) = dest_symb_exec_abbrevs first_conj
    in
     (is_none stmt_stack_tl_abbrev_opt, is_none frame_stack_tl_abbrev_opt, is_none ascope_abbrev_opt)
    end
   (* No symb_exec_abbrevs: no active abbreviations *)
   else (true, true, true)
*)
  end
 (* Unmodified path condition: No active abbreviations *)
 else (true, true, true)
;

(* Abbreviates everything that is not currently abbreviated: use
 * this after evaluating steps *)
fun abbreviate step_thm =
 let
  val (ante, concl_step) = dest_imp $ concl step_thm
  val (abbreviate_stmt_stack, abbreviate_frame_list, abbreviate_ascope) = check_abbreviations ante

  (* 1. Disassemble the step_thm to prepare for making any abbreviation *)
  val (prestate, poststate_opt) = dest_eq concl_step
  val poststate = dest_some poststate_opt
  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate poststate
  val arch_frame_list' = dest_arch_frame_list_regular arch_frame_list
  val (block_index, io_list, io_list', ascope) = dest_aenv aenv

  (* Cancel frame stack abbreviation if frame stack is too small *)
  val (arch_frame_list'', list_ty) = dest_list arch_frame_list'
  val abbreviate_frame_list =
   if abbreviate_frame_list
   then not (length arch_frame_list'' = 1)
   else false

  (* Cancel stmt stack abbreviation if stmt stack is too small *)
  val (funn, stmt_stack, scope_stack) = dest_frame $ hd arch_frame_list''
  val (stmt_stack', stmt_ty) = dest_list stmt_stack
  val abbreviate_stmt_stack =
   if abbreviate_stmt_stack
   then not (length stmt_stack' = 1)
   else false
(*
  val (abbreviate_stmt_stack, abbreviate_frame_list, abbreviate_ascope) = (true, true, true)
*)

  val substs = []
  val subst_rewrs = []

  (* Statement stack tail *)
  val stmt_stack_tl = mk_list (tl stmt_stack', stmt_ty)
  val (stmt_stack_abbrev_var, substs', subst_rewrs') =
   if abbreviate_stmt_stack
   then
    let
     val stmt_stack_abbrev_var = mk_var("stmt_stack_tl", mk_list_type stmt_ty)
     val stmt_stack_abbrev_tm = mk_eq (stmt_stack_abbrev_var, stmt_stack_tl)
    in
     (stmt_stack_abbrev_var,
      [stmt_stack_abbrev_var |-> GSYM (ASSUME stmt_stack_abbrev_tm)]@substs,
      [GSYM $ SPEC (stmt_stack_abbrev_tm) stmt_stack_abbrev_def]@subst_rewrs)
    end
   else (stmt_stack_tl, substs, subst_rewrs)

  (* Frame stack tail *)
  val arch_frame_list_tl = mk_list (tl arch_frame_list'', list_ty)
  val (frame_list_abbrev_var, substs'', subst_rewrs'') =
   if abbreviate_frame_list
   then
    let
     val frame_list_abbrev_var = mk_var("frame_stack_tl", mk_list_type frame_ty)
     val frame_list_abbrev_tm = mk_eq (frame_list_abbrev_var, arch_frame_list_tl)
    in
     (frame_list_abbrev_var,
      [frame_list_abbrev_var |-> GSYM (ASSUME frame_list_abbrev_tm)]@substs',
      [GSYM $ SPEC (frame_list_abbrev_tm) frame_stack_abbrev_def]@subst_rewrs')
    end
   else (arch_frame_list_tl, substs', subst_rewrs')

  (* ascope *)
  val (ascope_abbrev_var, substs''', subst_rewrs''') =
   if abbreviate_ascope
   then
    let
     val ascope_abbrev_var = mk_var("ascope", type_of ascope)
     val ascope_abbrev_tm = mk_eq (ascope_abbrev_var, ascope)
    in
     (ascope_abbrev_var,
      [ascope_abbrev_var |-> GSYM (ASSUME ascope_abbrev_tm)]@substs'',
      [GSYM $ SPEC (ascope_abbrev_tm) ascope_abbrev_def]@subst_rewrs'')
    end
   else (ascope, substs'', subst_rewrs'')


  val pat_tm = mk_imp (ante, mk_eq (prestate, mk_some $ mk_astate(mk_aenv (block_index, io_list, io_list', ascope_abbrev_var), g_scope_list, mk_arch_frame_list_regular (mk_cons (mk_frame (funn, mk_cons (hd stmt_stack', stmt_stack_abbrev_var), scope_stack) , frame_list_abbrev_var)), status)))

  val step_thm' = PURE_ONCE_REWRITE_RULE subst_rewrs''' $ hurdUtils.DISCH_CONJUNCTS_ALL $ SUBST substs''' pat_tm step_thm

 in
  (* 4. Perform the actual abbreviation *)
  (* TODO: Convert imp to conj in path cond *)
  PURE_ONCE_REWRITE_RULE [GSYM $ SPEC (fst $ dest_imp $ concl step_thm') symb_exec_abbrevs_def] step_thm'
 end
;

(* TODO: Upstream? *)
local
fun subst_of_list' [] acc = (rev acc):('a, 'b) subst
  | subst_of_list' ((a,b)::t) acc =
 subst_of_list' t (({redex=a, residue=b})::acc)
in
fun subst_of_list list = subst_of_list' list []
end
;

(* TODO: Do this for multiple abbreviations in one go. *)
fun deabbreviate (deabbrev_stmt_stack, deabbrev_frame_stack, deabbrev_ascope) step_thm =
 let
  val abbrevs = List.filter (fn el => is_symb_exec_abbrevs el) $ strip_conj $ fst $ dest_imp $ concl step_thm
  (* TODO: Selectively pick out the abbreviations you want to deabbreviate *)
 in
  if length abbrevs = 1
  then
   let
    val rewr_thm = PURE_REWRITE_CONV [symb_exec_abbrevs_def, stmt_stack_abbrev_def, frame_stack_abbrev_def, ascope_abbrev_def] (hd abbrevs)
    val (abbrev_vars, big_tms) = unzip $ map dest_eq $ strip_conj $ snd $ dest_eq $ concl rewr_thm
    val refl_thm =
     if length big_tms = 1
     then (REFL (hd big_tms))
     else
      List.foldl (fn (a,b) => CONJ b (REFL a)) (REFL $ hd big_tms) (tl big_tms)
   in
    MP (INST (subst_of_list (zip abbrev_vars big_tms)) step_thm) refl_thm
   end
  (* Presumably, this means that length abbrevs = 0 *)
  else step_thm
 end
;

(* Instantiates the composition theorems used for big-step shortcuts with a proof that the
 * oracle index getter and setter of the architecture context are sane. ctx_def defines the
 * constant abbreviating the context, which is what the step theorems use. *)
fun p4_get_bigstep_comp_thms ctx_def =
 let
  val ctx_const = lhs $ snd $ strip_forall $ concl ctx_def
  val oracle_sane_thm =
   EQT_ELIM $ REWRITE_CONV [ctx_def, actx_oracle_index_getter_setter_sane_def,
                            v1model_oracle_index_getter_setter_sane,
                            vss_oracle_index_getter_setter_sane,
                            ebpf_oracle_index_getter_setter_sane]
             (mk_actx_oracle_index_getter_setter_sane ctx_const)
   handle HOL_ERR _ =>
    raise (ERR "p4_get_bigstep_comp_thms" "Could not prove that the oracle index getter and setter of the architecture context are sane")
 in
  (MATCH_MP bigstep_arch_exec_comp'_NONE oracle_sane_thm,
   MATCH_MP bigstep_arch_exec_comp'_SOME oracle_sane_thm)
 end
;

(* SIMP_RULE simple_arith_ss reduces arithmetic on numerals (numSimps.REDUCE_ss): when the step
 * count is the only such term, reducing it alone gives the same theorem *)
local
 val unary_reduce_ops = [numSyntax.even_tm, numSyntax.odd_tm, numSyntax.pre_tm, numSyntax.suc_tm, numSyntax.div2_tm]
 val binary_reduce_ops = [numSyntax.mult_tm, numSyntax.plus_tm, numSyntax.minus_tm, numSyntax.div_tm, numSyntax.mod_tm, numSyntax.exp_tm, numSyntax.less_tm, numSyntax.leq_tm, numSyntax.greater_tm, numSyntax.geq_tm, numSyntax.min_tm, numSyntax.max_tm]
 (* The same test of the arguments as in REDUCE_ss *)
 fun reducible t = numSyntax.is_numeral t orelse (numSyntax.is_suc t andalso reducible (rand t))
 fun is_reduce_redex t =
  let
   val (f, args) = strip_comb t
  in
   is_const f andalso List.all reducible args andalso
   (case args of
      [_] => List.exists (same_const f) unary_reduce_ops
    | [a, _] => List.exists (same_const f) binary_reduce_ops orelse (same_const f equality andalso type_of a = numSyntax.num)
    | _ => false)
  end
 fun has_reduce_redex tm = can (find_term is_reduce_redex) tm
in
fun simple_arith_rule extra_rewr_thms thm =
 if null extra_rewr_thms
 then
  (let
    val (assl, eqn) = dest_imp $ concl thm
    val (exec_tm, res) = dest_eq eqn
    val (actx, s0, _) = dest_arch_multi_exec exec_tm
   in
    if List.exists has_reduce_redex [assl, actx, s0, res]
    then SIMP_RULE simple_arith_ss [] thm
    else CONV_RULE (RAND_CONV (LAND_CONV (RAND_CONV reduceLib.REDUCE_CONV))) thm
   end
   handle HOL_ERR _ => SIMP_RULE simple_arith_ss [] thm
        | UNCHANGED => SIMP_RULE simple_arith_ss [] thm)
 else SIMP_RULE simple_arith_ss extra_rewr_thms thm
end

(* MATCH_MP of arch_multi_exec_comp_n_tl_assl_conj_nomidassl, with the instantiation read off the theorems *)
fun comp_nomidassl_MP thm1 thm2 =
 let
  val (assl, eq1) = dest_imp $ concl thm1
  val (actx, s0, n) = dest_arch_multi_exec $ lhs eq1
  val (exec2, res2) = dest_eq $ concl thm2
  val (_, s1, m) = dest_arch_multi_exec exec2
  fun parts s = let val (aenv, g_scope_list, arch_frame_list, status) = dest_astate s in [aenv, g_scope_list, arch_frame_list, status] end
 in
  MP (ISPECL ([n, m, actx, assl]@(parts s0)@(parts s1)@(parts (dest_some res2))) arch_multi_exec_comp_n_tl_assl_conj_nomidassl) (CONJ thm1 thm2)
 end
 handle HOL_ERR _ => MATCH_MP arch_multi_exec_comp_n_tl_assl_conj_nomidassl (CONJ thm1 thm2)
;

fun p4_regular_step (debug_flag, ctx_def, ctx, norewr_eval_ctxt, eval_ctxt, bigstep_comp_thms, shortcut_conv, in_local_conv) comp_thm use_eval_in_ctxt step_thm =
 let
  (* DEBUG *)
  val time_start = Time.now();

  val (ante, astate, nsteps) = the_final_state_hyp_imp_n step_thm
  (* DEBUG *)
  (* The message is only built when debugging, since printing the path condition is costly *)
  val _ = if debug_flag then dbg_print debug_flag (String.concat ["\nCommencing regular step from state with path condition: ",
				(term_to_string $ ante),
				"\n"]) else ()

  (* We can't let evaluation open match_all, or we won't be able to use our path condition,
   * where branch cases for table application are phrased in terms of match_all *)
(* OLD:
  val table_stop_consts = [match_all_tm]
  val astate = the_final_state_imp step_thm
  val multi_exec_tm = mk_arch_multi_exec (ctx, astate, 1);
  val step_thm2 =
   eval_ctxt_gen (stop_consts_rewr@stop_consts_never)
                 (stop_consts_never) path_cond
                 multi_exec_tm;
*)

  val (func_map, b_func_map, ext_fun_map) = get_f_maps (astate, ctx)

  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate astate
  val stmt_funn_opt = arch_frame_list_get_top_funn_stmt arch_frame_list
  val shortcut =
   case stmt_funn_opt of
     SOME (funn, stmt) =>
    (* Big-step shortcuts are only taken in frames of block-local functions,
     * i.e. names found in b_func_map: the apply body of the block, its parser
     * states (whose frames carry the block name, see the parser_trans rule)
     * and its actions. Together with the func_map check in
     * p4_is_shortcuttable this is the precondition in_local_fun' of the
     * big-step theorems. *)
    if
     (if is_funn_name funn
      then Teq $ rhs $ concl $ HOL4P4_CONV (mk_is_some $ mk_alookup (b_func_map, dest_funn_name funn))
      else false)
    then
     (case p4_is_shortcuttable (funn, stmt) func_map of
	res_shortcut => res_shortcut
      | res_no_shortcut_e e =>
       p4_is_f_arg_shortcuttable (func_map, b_func_map, ext_fun_map) e
      | other => other)
    else res_no_shortcut_arch
   | NONE => res_no_shortcut_arch

  (* DEBUG *)
  val _ =
   if debug_flag
   then
    case stmt_funn_opt of
       NONE => print (String.concat ["\nReducing architectural step...\n\n"])
     | SOME (funn, stmt) => dbg_print_stmt_red (func_map, b_func_map, ext_fun_map) stmt status
   else ()
  (* TODO: Perform abbreviation/deabbreviation here? *)
 in
  (* TODO: If use_eval_in_ctxt, this should never shortcut apply or select statements, which
   * need to use assumptions in the middle of execution. Fix this when you enable shortcutting
   * these *)
  if ((shortcut_result_eq shortcut res_shortcut) orelse (shortcut_result_eq shortcut res_f_args_shortcut))
  then
   (* Take regular shortcut *)
   let

    val block_index = #1 $ dest_aenv aenv

    (* The prebuilt conversion knows ctx_def; rewriting with it is the fallback *)
    fun prove_in_local tm =
     EQT_ELIM (in_local_conv tm)
     handle HOL_ERR _ => EQT_ELIM ((REWRITE_CONV ([ctx_def, in_local_fun'_def, alistTheory.ALOOKUP_def]) THENC shortcut_conv) tm)
          | UNCHANGED => EQT_ELIM ((REWRITE_CONV ([ctx_def, in_local_fun'_def, alistTheory.ALOOKUP_def]) THENC shortcut_conv) tm)

    val (is_local_thm, bigstep_tm) =
     if shortcut_result_eq shortcut res_shortcut
     (* Non-function argument reduction *)
     then (prove_in_local $ mk_in_local_fun' (lhs $ snd $ strip_forall $ concl ctx_def, block_index, arch_frame_list, nsteps),
           mk_bigstep_arch_exec (mk_none $ mk_prod (type_of ctx, type_of b_func_map), g_scope_list, arch_frame_list))
(* OLD
     then (HOL4P4_RULE $ REWRITE_CONV ([ctx_def, in_local_fun'_def, alistTheory.ALOOKUP_def]) $ mk_in_local_fun' (lhs $ snd $ strip_forall $ concl ctx_def, block_index, arch_frame_list, nsteps),
           mk_bigstep_arch_exec (mk_none $ mk_prod (type_of ctx, type_of b_func_map), g_scope_list, arch_frame_list))
*)
     (* Function argument reduction *)
     else (prove_in_local $ mk_in_local_fun' (lhs $ snd $ strip_forall $ concl ctx_def, block_index, arch_frame_list, nsteps),
           mk_bigstep_arch_exec' (mk_some $ mk_pair (aenv, ctx), g_scope_list, arch_frame_list))
    val bigstep_thm = REWRITE_RULE [GSYM ctx_def] $ shortcut_conv bigstep_tm

    (* DEBUG *)
    val _ = dbg_print debug_flag (String.concat ["Shortcutting ",
                                  let
                                   val n_tm = el 3 $ pairSyntax.strip_pair $ dest_some $ rhs $ concl bigstep_thm
                                  in
                                   if int_of_term n_tm = 0
                                   then raise (ERR "p4_regular_step" ("Shortcutting zero steps (looping): "^(term_to_string arch_frame_list)))
                                   else term_to_string n_tm
                                  end,
                                  ": ",
				  (LargeInt.toString $ Time.toMilliseconds ((Time.now()) - time_start)),
				  " ms\n"])

    (* DEBUG *)
    val time_start2 = Time.now();

    (* Simplify the word operations that contain no free variables *)
    val bigstep_thm' = SIMP_RULE (empty_ss++p4_wordops_ss) [] bigstep_thm

    (* DEBUG *)
    val _ = dbg_print debug_flag (String.concat ["Simplifying word ops on constants: ",
				  (LargeInt.toString $ Time.toMilliseconds ((Time.now()) - time_start2)),
				  " ms\n"])

    (* DEBUG *)
    val time_start3 = Time.now();

    val shortcut_comp_thm =
     if shortcut_result_eq shortcut res_shortcut
     then fst bigstep_comp_thms
     else snd bigstep_comp_thms

    val res =
     simple_arith_rule []
      (MATCH_MP (MATCH_MP (MATCH_MP shortcut_comp_thm (PURE_REWRITE_RULE [GSYM ctx_def] step_thm)) is_local_thm) bigstep_thm')

    (* DEBUG *)
    val _ = dbg_print debug_flag (String.concat ["step_thm composition: ",
				  (LargeInt.toString $ Time.toMilliseconds ((Time.now()) - time_start3)),
				  " ms\n"])

   in
    res
   end
  else
   (* OLD regular step *)
   let
    val step_thm2 =
     if use_eval_in_ctxt
     then eval_ctxt (ASSUME ante) astate
     else norewr_eval_ctxt astate

    (* DEBUG *)
    val _ = dbg_print debug_flag (String.concat [(if use_eval_in_ctxt then "evaluation-in-context: " else "evaluation: "),
				  (LargeInt.toString $ Time.toMilliseconds ((Time.now()) - time_start)),
				  " ms\n"])

    (* DEBUG:
    val stop_consts1 = (stop_consts_rewr@stop_consts_never);
    val stop_consts2 = (stop_consts_never);
    val ctxt = path_cond;
    val tm = (mk_arch_multi_exec (ctx, astate, 1));
    *)
      (* No timing printed for the below, it takes less than 0 ms *)
      (* TODO: Do this in a nicer way... *)
    (* DEBUG
      val next_e_opt = astate_get_next_e (func_map, b_func_map, ext_fun_map) astate
    *)
      val extra_rewr_thms =
       (case astate_get_next_e_syntax_f (func_map, b_func_map, ext_fun_map) astate of
    (* DEBUG
    val SOME next_e_syntax_f = astate_get_next_e_syntax_f (func_map, b_func_map, ext_fun_map) astate
    *)
	  NONE => [] (* Reduction did not even consider reducing an e *)
	| SOME next_e_syntax_f =>
	 (case e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) (next_e_syntax_f astate) of
    (* DEBUG
    val SOME next_subexp_syntax_f = e_get_next_subexp_syntax_f (func_map, b_func_map, ext_fun_map) (next_e_syntax_f astate)
    *)
	    SOME next_subexp_syntax_f =>
	   let
	    val next_subexp = next_subexp_syntax_f (next_e_syntax_f astate)
	   in
	    if (null $ free_vars $ next_subexp) andalso (not $ is_e_call next_subexp)
	    then (* Reduction from a subexp without free variables *)
	     let
	      (* Then, get the resulting subexp *)
	      val subexp_red_res =
               if use_eval_in_ctxt
               then
	        next_subexp_syntax_f $ next_e_syntax_f $ the_final_state_imp step_thm2
               else
                next_subexp_syntax_f $ next_e_syntax_f $ (optionSyntax.dest_some $ snd $ dest_eq $ concl step_thm2)
	      (* Evaluate the subexp without restrictions *)
	      val subexp_red_res_EVAL = HOL4P4_CONV subexp_red_res
	     in
	      (* Now, rewrite with this result *)
	      [subexp_red_res_EVAL]
	     end
	    else [] (* Reduction from e_call, or a subexp with free variables *)
	   end
	  | NONE => []))
     in
      let

       (* DEBUG *)
       val time_start2 = Time.now();

       val res =
	simple_arith_rule extra_rewr_thms
(* Non-conj version:
	 (MATCH_MP (MATCH_MP comp_thm (PURE_REWRITE_RULE [GSYM ctx_def] step_thm)) (PURE_REWRITE_RULE [GSYM ctx_def] step_thm2))
*)
         (if use_eval_in_ctxt
          then
	   (MATCH_MP comp_thm (CONJ (PURE_REWRITE_RULE [GSYM ctx_def] step_thm) (PURE_REWRITE_RULE [GSYM ctx_def] step_thm2)))
          else
          (* TODO: Specialise type of composition theorem before? *)
(* small-big:
	  (MATCH_MP small_big_exec_comp_conj (CONJ (PURE_REWRITE_RULE [GSYM ctx_def] step_thm) (PURE_REWRITE_RULE [GSYM ctx_def] step_thm2))))
*)
	  (comp_nomidassl_MP (PURE_REWRITE_RULE [GSYM ctx_def] step_thm) step_thm2))

    (* TEST:
       val res =
	SIMP_RULE simple_arith_ss extra_rewr_thms
	 (PURE_REWRITE_RULE [(PURE_REWRITE_RULE [GSYM ctx_def] step_thm2), REFL_CLAUSE, Once IMP_CLAUSES]
	  (SPECL ((fn (a,b,c,d) => [``1:num``,a,b,c,d]) $ dest_astate $ the_final_state_imp step_thm2) (MATCH_MP comp_thm (PURE_REWRITE_RULE [GSYM ctx_def] step_thm))))
    *)

       (* DEBUG *)
       val _ = dbg_print debug_flag (String.concat ["step_thm composition: ",
				     (LargeInt.toString $ Time.toMilliseconds ((Time.now()) - time_start2)),
				     " ms\n"])

      in
       res
      end
      handle (HOL_ERR exn) =>
       raise (if (is_none $ rhs $ snd $ dest_imp $ concl step_thm2)
	     then (ERR "p4_regular_step" ("Unexpected reduction to NONE from frame list: "^(term_to_string $ #3 $ dest_astate $ the_final_state_imp step_thm)))
	     else (HOL_ERR exn))
  end
 end
 handle (HOL_ERR exn) => raise (ERR "p4_regular_step" (String.concat ["Exception: ", message_of exn, " in function ", top_function_of exn, " from structure ", top_structure_of exn, p4_regular_step_get_err_msg step_thm])) (* (wrap_exn "p4_symb_exec" "p4_regular_step" (HOL_ERR exn)) *)
;

(******************)
(* p4_is_finished *)
(* Function that decides whether a HOL4P4 program is finished or not:
 * here, when block n is reached. 0 signifies that processing of all
 * symbolic input packets are finished.
 * Used as a default when no other function is specified. *)
fun p4_is_finished n step_thm =
 let
  val astate = the_final_state_imp step_thm
  val (aenv, _, _, _) = dest_astate astate
  val (i, io_list, _, _) = dest_aenv aenv
 in
  (* Whenever the result of taking one step is at block index n with no
   * further input in the input queue, we're finished *)
  if int_of_term i = n andalso null $ fst $ dest_list io_list
  then true
  else false
 end
;


(* Decides whether the state of a step theorem satisfies the end point of a contract *)
fun p4_end_point_reached restr_tms end_point =
 if is_const end_point andalso same_const end_point p4_finished_tm
 then p4_is_finished 0
 else
  (fn step_thm =>
   (Teq $ rhs $ concl $ RESTR_EVAL_CONV restr_tms $ mk_comb (end_point, the_final_state_imp step_thm))
    handle HOL_ERR _ => false)
;

(* Raises an error unless the path condition conjuncts about table entries hold when the
 * symbolic entry lists are empty, so that they cannot make the precondition unsatisfiable *)
fun check_tbl_wf_satisfiable path_cond_defs path_cond_tm =
 let
  val conjs = strip_conj path_cond_tm
  val wf_conjs = List.filter is_v1model_tbl_is_well_formed conjs
  val entry_vars = List.filter is_var $ map (snd o dest_pair o #3 o dest_v1model_tbl_is_well_formed) wf_conjs
  val nil_subst = map (fn var => var |-> mk_nil (dest_list_type $ type_of var)) entry_vars
  val checked_conjs = List.filter (fn conj => is_v1model_tbl_is_well_formed conj orelse List.exists (fn var => free_in var conj) entry_vars) conjs
  val conv = QCONV (REWRITE_CONV (path_cond_defs@[v1model_tbl_is_well_formed_def, MAP, EVERY_DEF]) THENC HOL4P4_CONV)
 in
  List.app (fn conj =>
   if Teq $ rhs $ concl $ conv $ subst nil_subst conj
   then ()
   else raise (ERR "p4_symb_exec" ("The path condition conjunct "^((term_to_string conj)^" does not hold for empty tables, so the precondition may be unsatisfiable")))) checked_conjs
 end
;

(***********************)
(* Top-level functions *)
(* The below functions use symb_execLib to prove contracts, or to get intermediate symbolic
 * execution results. *)

fun preprocess_ftymaps (fty_map, b_fty_map) =
 let
  val fty_map_opt = rhs $ concl $ HOL4P4_CONV “deparameterise_ftymap_entries ^fty_map”
  val b_fty_map_opt = rhs $ concl $ HOL4P4_CONV “deparameterise_b_ftymap_entries ^b_fty_map”
 in
  if is_some fty_map_opt
  then
   if is_some b_fty_map_opt
   then (dest_some fty_map_opt, dest_some b_fty_map_opt)
   else raise (ERR "preprocess_ftymaps" "Could not deparameterise block-local function type map.")
  else raise (ERR "preprocess_ftymaps" "Could not deparameterise function type map.")
 end
;

(* small-big:
val (small_big_exec_tm, mk_small_big_exec, dest_small_big_exec, is_small_big_exec) =
 syntax_fns2 "p4_bigstep" "small_big_exec";
*)

(* The main symbolic execution.
 * Here, the static ctxt and the dynamic path condition have been merged. *)
fun p4_symb_exec nthreads_max debug_flag arch_ty (ctx_def, ctx) (fty_map, b_fty_map, pblock_action_names_map) const_actions_tables path_cond_defs init_astate stop_consts_rewr stop_consts_never thms_to_add path_cond p4_is_finished_alt_opt fuel =
 let
  val _ = check_tbl_wf_satisfiable path_cond_defs (concl path_cond)

  (* Evaluation must stop at the inner functions of the packet_in methods *)
  val stop_consts_rewr = filter (fn c => not (exists (same_const c) branch_stop_consts)) $ add_packet_in_stop_consts stop_consts_rewr

  (* Pre-process ftymap and b_fty_map *)
  val (fty_map', b_fty_map') = preprocess_ftymaps (fty_map, b_fty_map)

  (* Pre-process const_actions_tables *)
  val const_actions_tables' = map stringSyntax.fromMLstring const_actions_tables

  val comp_thm = INST_TYPE [Type.alpha |-> arch_ty] arch_multi_exec_comp_n_tl_assl_conj

  (* Composition theorems for big-step shortcuts, with the sanity of the oracle index
   * getter and setter of ctx discharged *)
  val bigstep_comp_thms = p4_get_bigstep_comp_thms ctx_def

  (* TODO: Use eval_ctxt defined below for init_step_thm? *)
  val init_step_thm = eval_ctxt_gen (stop_consts_rewr@stop_consts_never) stop_consts_never path_cond (mk_arch_multi_exec (ctx, init_astate, 0))

  val eval_ctxt = p4_eval_ctxt_gen ((stop_consts_rewr@stop_consts_never@branch_stop_consts), stop_consts_never, (fn astate => mk_arch_multi_exec (ctx, astate, 1)))
(* small-big:
  val norewr_eval_ctxt = p4_get_norewr_eval_ctxt_gen ((stop_consts_rewr@stop_consts_never), thms_to_add, (fn astate => mk_small_big_exec (ctx, astate)))
*)
  (* Evaluating with the context constant spares converting the whole context at every step *)
  val norewr_eval_ctxt = p4_get_norewr_eval_ctxt_gen ((stop_consts_rewr@stop_consts_never), thms_to_add@[ctx_def], (fn astate => mk_arch_multi_exec (lhs $ snd $ strip_forall $ concl ctx_def, astate, 1)))
  val shortcut_conv = RESTR_HOL4P4_CONV (stop_consts_rewr@stop_consts_never@p4_stop_eval_consts)
  val in_local_conv = p4_get_norewr_eval_ctxt_gen ((stop_consts_rewr@stop_consts_never), [ctx_def, in_local_fun'_def], I)
  val regular_step = p4_regular_step (debug_flag, ctx_def, ctx, norewr_eval_ctxt, eval_ctxt, bigstep_comp_thms, shortcut_conv, in_local_conv) comp_thm
  val is_finished =
   if isSome p4_is_finished_alt_opt
   then valOf p4_is_finished_alt_opt
   else (p4_is_finished 0)
 in
(* DEBUG:
val bigstep_comp_thms = p4_get_bigstep_comp_thms ctx_def;
val shortcut_conv = RESTR_HOL4P4_CONV (stop_consts_rewr@stop_consts_never@p4_stop_eval_consts);
val in_local_conv = p4_get_norewr_eval_ctxt_gen ((stop_consts_rewr@stop_consts_never), [ctx_def, in_local_fun'_def], I);
val lang_regular_step = p4_regular_step (debug_flag, ctx_def, ctx, norewr_eval_ctxt, eval_ctxt, bigstep_comp_thms, shortcut_conv, in_local_conv) comp_thm;
val lang_init_step_thm = init_step_thm;
val lang_should_branch = p4_should_branch (fty_map', b_fty_map', pblock_action_names_map) const_actions_tables' path_cond_defs (debug_flag, ctx_def);
val lang_is_finished = is_finished;

val const_actions_tables = const_actions_tables'
val (fty_map, b_fty_map) = (fty_map', b_fty_map')
*)
  if List.exists (fn b => b = true) $ map (String.isPrefix p4_symb_arg_prefix) $ map (fst o dest_var) $ free_vars $ concl init_step_thm
  then raise (ERR "p4_symb_exec" ("Found free variables with the prefix \""^(p4_symb_arg_prefix^"\" in the initial step theorem: this prefix is reserved for use by the symbolic execution.")))
  else
   if nthreads_max > 1
   then
     symb_exec_conc (debug_flag, regular_step, init_step_thm, p4_should_branch (fty_map', b_fty_map', pblock_action_names_map) const_actions_tables' path_cond_defs (debug_flag, ctx_def), is_finished) path_cond fuel nthreads_max
   else symb_exec (debug_flag, regular_step, init_step_thm, p4_should_branch (fty_map', b_fty_map', pblock_action_names_map) const_actions_tables' path_cond_defs (debug_flag, ctx_def), is_finished) path_cond fuel
 end
  handle (HOL_ERR exn) => raise (wrap_exn "p4_symb_exec" "p4_symb_exec" (HOL_ERR exn))
;

fun p4_int_of_symb_argvar var =
 let
  val varname = fst $ dest_var var
  val i = string_to_int $ unprefix p4_symb_arg_prefix varname
 in
  i
 end
;

fun var_compare var1 var2 =
 (p4_int_of_symb_argvar var1) < (p4_int_of_symb_argvar var2)
;

fun insert_existentials path_cond_tm (path_cond_case, thm) =
 let
  val (precond, contract_ctx, init_state, contract_postcond) = dest_p4_contract $ concl thm
  val vars = (((filter (fn el => String.isPrefix p4_symb_arg_prefix $ fst $ dest_var el)) o free_vars_lr)) precond
  val precond' = mk_conj (path_cond_tm, path_cond_case)
  val goal_contract = mk_p4_contract (precond', contract_ctx, init_state, contract_postcond)

(*
  val time_start = Time.now();
*)

(* “^goal_contract” *)
  val res =
   prove(goal_contract,
         (if boolSyntax.is_exists path_cond_case
          then
           (* This is the demanding case: when there are existential quantifiers involved *)
	   assume_tac (REWRITE_RULE [p4_contract_def] (GENL vars thm)) >>
	   rewrite_tac [p4_contract_def] >>
	   goal_term (fn tm =>
	    let
	     val exec_imp_postcond_tm = snd $ boolSyntax.dest_imp tm
	    in
	     ABBREV_TAC “exec_imp_postcond:bool = ^exec_imp_postcond_tm”
	    end) >>
           qpat_x_assum ‘Abbrev (exec_imp_postcond <=> _)’ (fn thm => hide_tac "exec_imp_postcond" thm) >>
           disch_tac >>
           (* The underscore will try anything, but there's only one assumption that will work,
            * it's a hassle to match only that one though *)
           qpat_x_assum ‘_’ (fn thm => irule thm) >>
	   rpt conj_tac >> (
	    qpat_assum ‘_’ (fn thm' =>
	    let
	     val conjs = boolSyntax.strip_conj $ concl thm'
	     val existvars_freeconjs = map boolSyntax.strip_exists conjs
	    in
	     goal_term (fn tm =>
	      let
	       val (goal_vars, goal_tm) = boolSyntax.strip_exists tm
	      in
               (* If the goal_tm exists among the conjs.. *)
	       if List.exists (fn tm' => term_eq tm tm') conjs
               (* ... then just use asm_rewrite_tac *)
	       then ASM_REWRITE_TAC[]

	       else
                (case List.find (fn (a,b) => term_eq goal_tm b) existvars_freeconjs of
                  SOME (exist_vars, match_conj) =>
                  (if null exist_vars
                   then
                    (* The goal can be directly given witnesses *)
                    (((map_every $ exists_tac) goal_vars) >> ASM_REWRITE_TAC[])
                   else
                    (* There is a matching assumption, but it has existentials in the wrong order. *)
                    let
                     val conj_index = Lib.index (fn (a,b) => term_eq goal_tm b) existvars_freeconjs

                     val matching_conjunct = el (conj_index+1) $ BODY_CONJUNCTS thm'

                     val sort_thm = RESORT_EXISTS_CONV (sort var_compare) tm
                    in
		     (qpat_x_assum ‘_’ (fn thm' => ALL_TAC) >>
		      assume_tac matching_conjunct >>
		      ASM_REWRITE_TAC [sort_thm] >>
		      (* TODO: The below needed? Above tactic should solve... *)
		      FULL_SIMP_TAC std_ss [] >>
		      (((map_every $ exists_tac) goal_vars) >> ASM_REWRITE_TAC[]))
                    end
                  )
                 (* TODO: Weird case: the conjunct has been rearranged somehow *)
                | NONE =>
		 let
		  val sort_thm = RESORT_EXISTS_CONV (sort var_compare) tm

		  val assum_exists_vars = flatten $ map fst existvars_freeconjs

		  val goal_vars' = List.filter (fn a => not $ List.exists (fn a' => term_eq a' a) assum_exists_vars) $ (sort var_compare) goal_vars
		 in
		  (ONCE_REWRITE_TAC [sort_thm] >>
		   ((map_every $ exists_tac) goal_vars') >>
		   ASM_REWRITE_TAC[])
		 end)
(* OLD
                 (((map_every $ exists_tac) goal_vars) >> ASM_REWRITE_TAC[]))
*)
	      end)
	    end)
 (* Should match conj_tac *)
           )
(* OLD
	    qpat_assum ‘_’ (fn thm' =>
	    let
	     val conjs = strip_conj $ concl thm'
	    in
	     goal_term (fn tm =>
	      let
	       val (goal_vars, goal_tm) = boolSyntax.strip_exists tm
	      in
               (* If the goal exists among the conjs.. *)
	       if List.exists (fn tm' => term_eq tm tm') conjs
               (* ... then just use asm_rewrite_tac *)
	       then
                ASM_REWRITE_TAC[]
               (* ... otherwise, provide witnesses in order *)
	       else (((map_every $ exists_tac) goal_vars) >> ASM_REWRITE_TAC[])
	      end)
	    end)
	   )
*)
(* OLDER
	   TRY (
	    rpt disch_tac >>
	    rpt (PAT_X_ASSUM “A /\ B” (fn thm => (STRIP_THM_THEN (fn thm' => ASSUME_TAC thm') thm))) >>
	    rpt (PAT_X_ASSUM “?a. _” (fn thm => (STRIP_THM_THEN (fn thm' => ASSUME_TAC thm') thm))) >>
	    res_tac >>
	    qexists_tac ‘n'’ >-
	    ASM_REWRITE_TAC[]
	   ) >>
	   ASM_SIMP_TAC bool_ss [] >>
	   metis_tac[]
*)
         else
         (* Simple case: no quantifiers. *)
         assume_tac thm >>
	 irule p4_contract_pre_str >>
	 exists_tac precond >>
	 fs[]));

(*
  val _ = print (String.concat ["\nInserted existentials in ", (LargeInt.toString $ Time.toSeconds ((Time.now()) - time_start)), "s\n\n"]);
*)
 in
  res
 end
;

(* This takes a list of n-step theorems resulting from executing the P4 program (with IDs)
 * as well as a path tree structure, and uses this to merge all the branches using a
 * depth-first strategy.
 * The result is a single contract phrased in terms of p4_contract_def, with the
 * initial path condition as precondition *)
local
fun p4_unify_path_tree' id_ctthm_list (node (id, path_disj_thm, [])) [] =
   (case List.find (fn (id', ct_thm) => id = id') id_ctthm_list of
     SOME (id'', thm) => thm
   | NONE =>
    (* A path that the assumptions exclude ends with symb_branch_cases R [] *)
    if is_symb_branch_cases (concl path_disj_thm) andalso listSyntax.is_nil (snd $ dest_symb_branch_cases $ concl path_disj_thm)
    then
     let
      val (R, cases) = dest_symb_branch_cases $ concl path_disj_thm
      val (_, ctx, s, Q) =
       case id_ctthm_list of
         ((_, thm)::_) => dest_p4_contract $ concl thm
       | [] => raise (ERR "p4_unify_path_tree" "The assumptions exclude every path")
      val list_thm = prove(mk_p4_contract_list (R, cases, ctx, s, Q), REWRITE_TAC [p4_contract_list_def])
     in
      MATCH_MP (MATCH_MP p4_symb_exec_unify_n_gen path_disj_thm) list_thm
     end
    else raise (ERR "p4_unify_path_tree" ("Could not find contract with id: "^(int_to_string id))))
  | p4_unify_path_tree' id_ctthm_list (node (id, path_disj_thm, [])) path_tree_list_leafs =
   (* Unify *)
   let
    (* The idea is to use p4_symb_exec_unify_n_gen to unify all
     * paths resulting from a single branch (i.e. in the list of a node in path_tree). *)
    val path_tree_list_leafs_thm =
     if length path_tree_list_leafs = 1
     then hd path_tree_list_leafs
     else foldl (fn (thm, thm') => CONJ thm' thm)
	   (hd path_tree_list_leafs)
	   (tl path_tree_list_leafs)
    val (path_cond_tm, path_cond_rest_tm) = dest_symb_branch_cases $ concl path_disj_thm

    val path_cond_rest_tm_list = fst $ dest_list path_cond_rest_tm
(* DEBUG
    val time_start = Time.now();
*)
    val _ = print ("Unifying contracts of path ID "^((Int.toString id)^".\n"))

(* Single application of insert_existentials:

val test1 = (zip path_cond_rest_tm_list (CONJUNCTS path_tree_list_leafs_thm))

length test1

val (path_cond_case, thm) = (el 1 test1);

(insert_existentials path_cond_tm) (path_cond_case, thm)

*)
    val new_p4_contracts = (LIST_CONJ (map (insert_existentials path_cond_tm) (zip path_cond_rest_tm_list (CONJUNCTS path_tree_list_leafs_thm))))
    val p4_contract_list_thm =
     if length path_tree_list_leafs = 1
     then
      PURE_REWRITE_RULE [SPEC path_cond_tm p4_contract_list_trivial_REWR] new_p4_contracts
     else
      PURE_REWRITE_RULE [SPEC path_cond_tm p4_contract_list_REWR2,
			 SPEC path_cond_tm p4_contract_list_GSYM_REWR,
			 SPEC path_cond_tm p4_contract_list_REWR,
			 APPEND] new_p4_contracts
(* DEBUG
    val _ = print (String.concat ["\nDone in ", (LargeInt.toString $ Time.toSeconds ((Time.now()) - time_start)), "s\n\n"]);
*)

   in
     MATCH_MP (MATCH_MP p4_symb_exec_unify_n_gen path_disj_thm) p4_contract_list_thm
   end
  | p4_unify_path_tree' id_ctthm_list (node (id, path_disj_thm, (h::t))) path_tree_list_leafs =
(* DEBUG:
(*
val orig_path_tree = path_tree;
(* To enter next layer of the tree using one of the next nodes: *)
val path_tree = h
(* Then repeatedly, (choosing the leftmost path): *)
val (node (id, path_disj_thm, (h::t))) = h;

(* get new h
val SOME h = get_node 19 path_tree;
val node_19 = h;
val (node (id, path_disj_thm, (h::t))) = h;

length t
*)

val (node (id, path_disj_thm, (h::t))) = path_tree;
val ctthm' = p4_unify_path_tree' id_ctthm_list h []
val path_tree_list_leafs = ([ctthm'])

val (node (id, path_disj_thm, (h::t))) = (node (id, path_disj_thm, t));
val ctthm' = p4_unify_path_tree' id_ctthm_list h []
val path_tree_list_leafs = (path_tree_list_leafs@[ctthm'])

(* Reset path_tree to go back to starting position: *)
val path_tree = orig_path_tree;
*)
*)
   (* Recursive call *)
   let
    val ctthm' = p4_unify_path_tree' id_ctthm_list h []
   in
    p4_unify_path_tree' id_ctthm_list (node (id, path_disj_thm, t)) (path_tree_list_leafs@[ctthm'])
   end
  | p4_unify_path_tree' _ _ _ = raise (ERR "p4_unify_path_tree" "Unknown path tree format")
in 
fun p4_unify_path_tree id_ctthm_list path_tree =
 p4_unify_path_tree' id_ctthm_list path_tree []
  handle (HOL_ERR exn) => raise (wrap_exn "p4_symb_exec" "p4_unify_path_tree" (HOL_ERR exn));
end
;

(* TODO: Does this exist elsewhere? *)
fun varname_free_in_tm varname tm =
 not $ List.exists (fn varname' => varname' = varname) $ map (fst o dest_var) $ free_vars tm
;

fun make_new_precond path_cond init_astate =
 let
  val state_var = mk_var("s", type_of init_astate)
  val path_cond_tm = concl path_cond
 in
  if (varname_free_in_tm "s" path_cond_tm) andalso (varname_free_in_tm "s" init_astate)
  then mk_abs(state_var, mk_conj (concl path_cond, mk_eq (state_var, init_astate)))
  else raise (ERR "make_new_precond" ("Variable name s occupied in path condition or initial state."))
 end
;

(* TODO: Obtain tuple from contact_thm instead? *)
fun prove_contract' contract_thm (path_cond, init_astate, ctx_lhs, postcond) =
(* “^(mk_p4_contract' (make_new_precond path_cond init_astate, ctx_lhs, postcond))” *)
 prove (mk_p4_contract' (make_new_precond path_cond init_astate, ctx_lhs, postcond),
  assume_tac contract_thm >>
  (* TODO: fs really needed? *)
  fs[p4_contract_def, p4_contract'_def] >>
  (* Most proved at this point already, some need extra guidance *)
  exists_tac (mk_var("n", num)) >>
  ASM_REWRITE_TAC[]
 )
;

(*
(* TODO: Should be possible to add to these? Ugly if it has architecture-dependent stuff... *)
val p4_prove_postcond_rewr_thms = [packet_has_port_def, get_packet_def, packet_dropped_def, p4_v1modelTheory.v1model_is_drop_port_def];
*)


(* The quantified variables of an abstract value in order, or the witnesses of a concrete one *)
fun get_bits_of_v v =
 if is_v_bit v
 then fst $ dest_list $ fst $ dest_pair $ dest_v_bit v
 else if is_v_varbit v
 then
  let
   val (bl, n) = dest_pair $ fst $ dest_v_varbit v
  in
   [bl, n]
  end
 else if is_v_bool v
 then [dest_v_bool v]
 else if is_v_ext_ref v
 then []
 else if is_v_str v
 then []
 else if is_v_struct v
 then
  let
   val fields = dest_v_struct v
   val field_vs = map (snd o dest_pair) $ fst $ dest_list fields
   val field_bits = flatten $ map get_bits_of_v field_vs
  in
   field_bits
  end
 else if is_v_header v
 then
  let
   val (validity_bit, fields) = dest_v_header v
   val field_vs = map (snd o dest_pair) $ fst $ dest_list fields
   val field_bits = flatten $ map get_bits_of_v field_vs
  in
   (validity_bit::field_bits)
  end
 else if is_v_bot v
 then []
 else raise (ERR "get_bits_of_v" ("Unsupported v: "^(term_to_string v)))
;

fun dest_first_conj tm =
 let
  val conjs = strip_conj tm
 in
  (hd conjs, tl conjs)
 end
;

(* Proves tm <=> T for the predicate of wf_def *)
fun p4_prove_wellformed_state prove_wf wf_def tm =
 prove(mk_eq (tm, T),
  REWRITE_TAC [wf_def] >>
  goal_term (fn goal =>
  let
   val (vars, body) = strip_exists goal
   val (eqn, wf_conjs) = dest_first_conj body
   val (concrete_state, abstract_state) = dest_eq eqn
   val (aenv, g_scope_list, _, _) = dest_astate concrete_state
   val (block_index, io_list, io_list', ascope) = dest_aenv aenv
   val (ext_obj_index, ext_obj_map, v_map, ctrl, oracle_index) = p4_v1modelLib.dest_v1model_ascope ascope

   (* 1. Symbolic parts of the persistent extern objects and of ctrl *)
   val (_, abstract_ext_obj_map, _, abstract_ctrl, _) = p4_v1modelLib.dest_v1model_ascope $ #4 $ dest_aenv $ #1 $ dest_astate abstract_state
   val abstract_ext_obj_ctrl = mk_pair (abstract_ext_obj_map, abstract_ctrl)
   val ext_obj_ctrl_vars = List.filter (fn v => free_in v abstract_ext_obj_ctrl) vars
   val ext_obj_ctrl_subst = fst $ match_term abstract_ext_obj_ctrl (mk_pair (ext_obj_map, ctrl))
   val ext_obj_ctrl_witnesses = map (subst ext_obj_ctrl_subst) ext_obj_ctrl_vars

   (* 2. Variables from v_map
    *    * Block parameters of V1Model *)
   val v_map_bits = flatten $ map get_bits_of_v $ (map (snd o dest_pair)) $ fst $ dest_list v_map

   (* 3. Variables from g_scope_list
    *    * Desugaring struct for apply results *)
   val g_scope_list_bits = get_bits_of_v $ fst $ dest_pair $ snd $ dest_pair $ hd $ fst $ dest_list $ hd $ fst $ dest_list g_scope_list

   (* 4. The register contents are well-formed arrays and the varbits are well-formed *)
   val witnesses = ext_obj_ctrl_witnesses@v_map_bits@[oracle_index]@g_scope_list_bits
   val _ =
    if length witnesses = length vars
    then ()
    else raise (ERR "p4_prove_wellformed_state" ("Found "^(Int.toString (length witnesses))^" witnesses for "^(Int.toString (length vars))^" quantified variables"))
   val full_subst = map (op |->) (zip vars witnesses)
   val wf_thms = map (prove_wf o subst full_subst) wf_conjs
  in
   (map_every $ exists_tac) witnesses >>
   REWRITE_TAC wf_thms
  end
  )
 )
;

(* Proves wellformed_register_array w arr, with the simplifier's context *)
fun p4_prove_wellformed_register_array solver stack tm =
 let
  val (w, arr) = dest_wellformed_register_array tm
  val arr_vars = List.filter (fn v => type_of v = type_of arr) (free_vars arr)
  val ctxt_thms = List.mapPartial (fn v => SOME (solver stack (mk_wellformed_register_array (w, v))) handle HOL_ERR _ => NONE | UNCHANGED => NONE) arr_vars
 in
  case prove_wellformed_register_array ctxt_thms tm of
    SOME thm => thm
  | NONE => raise (ERR "p4_prove_wellformed_register_array" ("Could not prove "^(term_to_string tm)))
 end
;

(* Proves a register or varbit conjunct of a well-formedness predicate, with the simplifier's context *)
fun p4_prove_wellformed_conj solver stack tm =
 if is_wellformed_register_array tm
 then p4_prove_wellformed_register_array solver stack tm
 else if is_wellformed_varbit tm
 then
  (case (SOME (solver stack tm) handle HOL_ERR _ => NONE | UNCHANGED => NONE) of
     SOME thm => thm
   | NONE =>
    let
     val thm = QCONV EVAL tm
    in
     if Teq $ rhs $ concl thm
     then EQT_ELIM thm
     else raise (ERR "p4_prove_wellformed_conj" ("Could not prove "^(term_to_string tm)))
    end)
 else raise (ERR "p4_prove_wellformed_conj" ("Could not prove "^(term_to_string tm)))
;

(*
val astate = (optionSyntax.dest_some $ rhs $ snd $ dest_imp $ concl step_thm1)
prove(“p4_v1model_parser_wellformed ^astate <=> T”,
SIMP_TAC (bool_ss++(p4_wellformed_ss wf_def)) []
);
*)
local
fun wf_conv wf_def =
 {conv = (fn solver => fn stack => p4_prove_wellformed_state (p4_prove_wellformed_conj solver stack) wf_def),
  key = SOME ([], lhs $ snd $ strip_forall $ concl wf_def),
  (* TODO: Better names *)
  name = "Prove wellformedness (v1model)",
  trace = 2}
;

in
fun p4_wellformed_ss wf_def =
  SSFRAG {ac = [],
          congs = [],
          convs = [wf_conv wf_def],
          dprocs = [],
          filter = NONE,
          name = SOME "p4_wellformed_ss",
          rewrs = []};
end;

datatype defn_data =
   def_term of term
 | def_thm of thm;

(* This function is the main workhorse for proving contracts on HOL4P4 programs.
 * The parameters are:
 *
 * arch_ty: the architecture hol_type, e.g. p4_v1modelLib.v1model_arch_ty
 *
 * ctx: a term containing the HOL4P4 environment (static information held in semantics)
 *
 * init_astate: a term containing the initial HOL4P4 architecture-level state,
 *
 * stop_consts_rewr: definitions for which eval_ctxt_gen stops and allows rewriting, as
 * terms
 *
 * stop_consts_never: definitions which eval_ctxt_gen never should unfold
 *
 * path_cond: the initial path condition, which can be thought of as a precondition, stated
 * as a theorem, e.g. ASSUME (b8 = T).
 *
 * end_point: a predicate on the architectural state, e.g. p4_finished; every path must reach
 * a state satisfying it, where the postcondition is then proved
 *
 * n_max: the maximum number of steps the symbolic execution can take per branch.
 *
 * postcond: the postcondition, a term which is a predicate on the architectural state
 *
 * postcond_rewr_thms: additional theorems used when proving the postcondition
 * 
 * postcond_simpset: additional simpset used when proving the postcondition *)
(* Note: precondition strengthening is probably not needed, since initial path condition is
 * provided freely *)
fun p4_symb_exec_prove_contract_gen p4_symb_exec_fun debug_flag arch_ty ctx_data (fty_map, b_fty_map, pblock_action_names_map) const_actions_tables path_cond_defs init_astate stop_consts_rewr stop_consts_never thms_to_add path_cond end_point n_max postcond postcond_rewr_thms postcond_simpset =
 let
  val stop_consts_rewr' = add_packet_in_stop_consts stop_consts_rewr

  val _ =
   if is_var end_point
   then raise (ERR "p4_symb_exec_prove_contract" ("The end point "^((term_to_string end_point)^" is a variable: is its constant in the grammar of the calling script?")))
   else ()
  val end_point' = inst (match_type (type_of end_point) (type_of postcond)) end_point
  val is_finished = p4_end_point_reached (stop_consts_rewr'@stop_consts_never) end_point'
  (* The postcondition proved on every path: \s. end_point s /\ postcond s *)
  val state_var = variant (free_vars (mk_pair (end_point', postcond))) (mk_var ("s", type_of init_astate))
  val postcond' = mk_abs (state_var, mk_conj (mk_comb (end_point', state_var), mk_comb (postcond, state_var)))

  (* DEBUG *)
  val time_start = Time.now();

  val (ctx, ctx_def) =
   case ctx_data of
     def_term ctx_tm =>
    let
     val ctx_name = "ctx"
    in
     (ctx_tm, hd $ Defn.eqns_of $ Defn.mk_defn ctx_name (mk_eq(mk_var(ctx_name, type_of ctx_tm), ctx_tm)))
    end
   | def_thm ctx_def =>
    (rhs $ snd $ strip_forall $ concl ctx_def, ctx_def)

  (* A free copy ordering of the V1Model traffic manager is assumed to permute the copies *)
  val path_cond = v1model_add_wf_ordering ctx path_cond

  (* Perform symbolic execution until all branches are finished *)
  (* DEBUG *)
  (* val p4_symb_exec_fun = (p4_symb_exec 1); *)
  val (path_tree, path_cond_step_list) =
   p4_symb_exec_fun debug_flag arch_ty (ctx_def, ctx) (fty_map, b_fty_map, pblock_action_names_map) const_actions_tables path_cond_defs init_astate stop_consts_rewr' stop_consts_never thms_to_add path_cond (SOME is_finished) n_max;

  val unfinished_ids = map #1 $ List.filter (not o is_finished o #3) path_cond_step_list
  val _ =
   if null unfinished_ids
   then ()
   else raise (ERR "p4_symb_exec_prove_contract" (String.concat ["Paths ", String.concatWith ", " (map Int.toString unfinished_ids), " did not reach the end point within ", Int.toString n_max, " steps"]))

  (* DEBUG *)
  val time_res = Time.toSeconds ((Time.now()) - time_start)
  val _ = dbg_print debug_flag (String.concat ["\nFinished entire symbolic execution stage in ", (LargeInt.toString time_res), "s, trying to prove postcondition...\n\n"]);
  val time_start = Time.now();

  (* Prove postcondition holds for all resulting states in n-step theorems *)
  val id_step_post_thm_list =
   prove_postconds debug_flag (p4_finished_def::postcond_rewr_thms) (stop_consts_rewr'@stop_consts_never) postcond_simpset postcond' path_cond_step_list
(*
   if debug_flag
   then
    let
     val (l', l'') = unzip $ map (fn (a,b,c) => (a, c)) path_cond_step_list
    in
     zip l' (prove_postconds_debug postcond_rewr_thms postcond l'')
    end
   else map (fn (a,b,c) => (a, prove_postcond postcond_rewr_thms postcond c)) path_cond_step_list
*)

  (* DEBUG *)
  val _ = dbg_print debug_flag (String.concat ["\nFinished proof of postcondition for all step theorems in ", (LargeInt.toString $ Time.toSeconds ((Time.now()) - time_start)), "s, trying to rewrite step theorems to contract format...\n\n"]);
  val time_start = Time.now();

  (* Rewrite n-step theorems to a contract format *)
  val id_ctthm_list = map (fn (a,b) => (a, MATCH_MP p4_symb_exec_to_contract b)) id_step_post_thm_list

  (* DEBUG *)
  val _ = dbg_print debug_flag (String.concat ["\nFinished rewriting step theorems to contract format in ", (LargeInt.toString $ Time.toSeconds ((Time.now()) - time_start)), "s, trying to unify contracts...\n\n"]);
  val time_start = Time.now();

  (* Unify all contracts *)
  val unified_ct_thm = p4_unify_path_tree id_ctthm_list path_tree;
  (* Fix contract format *)
  val ctx_lhs = lhs $ snd $ strip_forall $ concl ctx_def
  val unified_ct_thm' = prove_contract' unified_ct_thm (path_cond, init_astate, ctx_lhs, postcond');
  val precond = #1 $ dest_p4_contract' $ concl unified_ct_thm'

  (* DEBUG *)
  val _ = dbg_print debug_flag (String.concat ["\nFinished unification of all contracts in ", (LargeInt.toString $ Time.toSeconds ((Time.now()) - time_start)), "s.\n\n"]);

  val contract_thm = EQ_MP (SYM $ ISPECL [precond, ctx_lhs, end_point', postcond] p4_contract_at_contract') unified_ct_thm'

  (* The hypotheses added by assume become conjuncts of the precondition *)
  fun precond_conv c = RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV c)))
  fun add_assumption (h, thm) =
   let
    val (P, ctx', E, Q) = dest_p4_contract_at $ concl thm
   in
    CONV_RULE (precond_conv (DEPTH_CONV BETA_CONV)) $ MP (ISPECL [h, P, ctx', E, Q] p4_contract_at_assume) (DISCH h thm)
   end
  val assumptions = List.filter is_p4_assumption $ hyp contract_thm
 in
  if null assumptions
  then contract_thm
  else CONV_RULE (precond_conv (PURE_REWRITE_CONV [p4_assumption_def])) $ foldl add_assumption contract_thm assumptions
 end
;

val p4_symb_exec_prove_contract =
 p4_symb_exec_prove_contract_gen (p4_symb_exec 1)
;

val nproc = Thread.numProcessors();
val p4_symb_exec_prove_contract_conc =
 let
  val nthreads_max = if nproc > 3 then (nproc-2) else 1
 in
  p4_symb_exec_prove_contract_gen (p4_symb_exec nthreads_max)
 end
;

fun dest_step_thm step_thm =
 dest_astate $ dest_some $ snd $ dest_eq $ snd $ dest_imp $ concl step_thm
;

fun p4_debug_symb_exec arch_ty ctx_data (fty_map, b_fty_map, pblock_action_names_map) const_actions_tables path_cond_defs init_astate stop_consts_rewr stop_consts_never thms_to_add path_cond fuel =
 let
  val (ctx, ctx_def) =
   case ctx_data of
     def_term ctx_tm =>
    let
     val ctx_name = "ctx"
    in
     (ctx_tm, hd $ Defn.eqns_of $ Defn.mk_defn ctx_name (mk_eq(mk_var(ctx_name, type_of ctx_tm), ctx_tm)))
    end
   | def_thm ctx_def =>
    (rhs $ snd $ strip_forall $ concl ctx_def, ctx_def)

  val (path_tree, state_list) = p4_symb_exec 1 true arch_ty (ctx_def, ctx) (fty_map, b_fty_map, pblock_action_names_map) const_actions_tables path_cond_defs init_astate stop_consts_rewr stop_consts_never thms_to_add (v1model_add_wf_ordering ctx path_cond) NONE fuel
  val state_list_tms = map (fn (path_id, path_cond, step_thm) => (path_id, path_cond, dest_step_thm step_thm)) state_list
 in
  (path_tree, state_list_tms)
 end
;

fun p4_debug_symb_exec_frame_lists arch_ty ctx_data (fty_map, b_fty_map, pblock_action_names_map) const_actions_tables path_cond_defs init_astate stop_consts_rewr stop_consts_never thms_to_add path_cond fuel =
 let
  val (path_tree, state_list_tms) = p4_debug_symb_exec arch_ty ctx_data (fty_map, b_fty_map, pblock_action_names_map) const_actions_tables path_cond_defs init_astate stop_consts_rewr stop_consts_never thms_to_add path_cond fuel
  val arch_frame_list_tms = map (fn (path_id, path_cond, (tm1, tm2, tm3, tm4)) => tm3) state_list_tms
 in
  (path_tree, arch_frame_list_tms)
 end
;


(* "well-formedness" here means that the content of all the parts of the astate are in agreement
 * with those of a valid execution of a V1Model program, with the following additional assumptions:

 Both input and output lists are empty;
 No program-specific persistent externs exists.

*)

fun mk_v_bit_freevars (prefix, nbits) =
 let
  val bits = fixedwidth_freevars (prefix, nbits);
 in
   (fst $ dest_list bits, mk_v_bit $ mk_pair (bits, term_of_int nbits))
 end
;

fun mk_v_bit_freevars_fromindex (prefix, index, nbits) =
 let
  val bits = fixedwidth_freevars_fromindex (prefix, index, nbits);
 in
   (fst $ dest_list bits, mk_v_bit $ mk_pair (bits, term_of_int nbits))
 end
;

(*
(* The block name *)
val bname = “"p"”

val ab_list = #1 $ dest_actx symb_exec1_actx

val pblock_tymap = symb_exec1_pblock_tymap;
*)

(* TODO: This must ensure no accidental duplicate free variables are formed.
 * Simplest way is to use common prefix + passing current fv index *)
(*
val prefix = "a"
val fv_index = 0
val name_tau = “("row",
		 tau_xtl struct_ty_struct
		   [("e",tau_bit 8); ("t",tau_bit 16); ("l",tau_bit 8);
		    ("r",tau_bit 8); ("v",tau_bit 8)])”
free_vars_v_of_name_tau "a" 0 name_tau
*)

fun free_vars_v_of_name_tau prefix fv_index name_tau =
 let
  val (name, tau) = dest_pair name_tau
 in
  if is_tau_bit tau
  then
   let
    val width = dest_tau_bit tau
   in
    (fv_index+width, mk_pair (name, snd $ mk_v_bit_freevars_fromindex (prefix, fv_index, width)))
   end
  (* A varbit field becomes v_varbit (bl, n) w with fresh variables bl and n *)
  else if is_tau_varbit tau
  then
   let
    val bl_var = mk_var (prefix^(Int.toString fv_index)^"_bl", mk_list_type bool)
    val n_var = mk_var (prefix^(Int.toString fv_index)^"_n", num)
   in
    (fv_index+1, mk_pair (name, mk_v_varbit (mk_pair (bl_var, n_var), term_of_int (dest_tau_varbit tau))))
   end
  else if is_tau_xtl tau
  then
   let
    val (struct_ty, struct_elems) = dest_tau_xtl tau
   in
     if is_struct_ty_struct struct_ty
     then
      let
       val (fv_index', name_vs) = free_vars_v_of_name_tau_list prefix fv_index (fst $ dest_list struct_elems)
      in
       (fv_index', mk_pair (name, mk_v_struct $ mk_list (name_vs, mk_prod (string_ty, v_ty))))
      end
     else if is_struct_ty_header struct_ty
     then
      let
       val (fv_index', name_vs) = free_vars_v_of_name_tau_list prefix (fv_index+1) (fst $ dest_list struct_elems)
      in
       (fv_index', mk_pair (name, mk_v_header (mk_var (prefix^(Int.toString (fv_index)), bool), mk_list (name_vs, mk_prod (string_ty, v_ty)))))
      end
     else raise (ERR "free_vars_v_of_tau" ("Unsupported struct_ty: "^(term_to_string struct_ty)))
   end
  else raise (ERR "free_vars_v_of_tau" ("Unsupported tau: "^(term_to_string tau)))
 end
and free_vars_v_of_name_tau_list prefix fv_index [] = (fv_index, [])
  | free_vars_v_of_name_tau_list prefix fv_index (h::t) =
 let
  val (fv_index', name_v) = free_vars_v_of_name_tau prefix fv_index h
  val (fv_index'', name_vs) = free_vars_v_of_name_tau_list prefix fv_index' t
 in
  (fv_index'', name_v::name_vs)
 end
;

(* TODO: Feedback for all failure cases *)
fun free_vars_vs_of_bargs bname ab_list pblock_tymap =
 let
  (* Get the arg names from the block name and ab_list *)
  (* TODO: Hack *)
  val bargs_opt = rhs $ concl $ EVAL “case FIND (\ab. case ab of arch_block_pbl bname bargs => if bname = ^bname then T else F | _ => F) ^ab_list of
	| SOME (arch_block_pbl bname bargs) => SOME bargs
	| _ => NONE”
  val bargnames = mk_list (map (dest_varn_name o dest_e_var) $ fst $ dest_list $ dest_some bargs_opt, string_ty)

  val pblock_tys_opt = rhs $ concl $ EVAL “ALOOKUP ^pblock_tymap ^bname”

  val pblock_tys = dest_some pblock_tys_opt

  val bargname_tau_list = rhs $ concl $ EVAL “ZIP (^bargnames, ^pblock_tys)”

  val bargname_tau_list' = List.filter (not o is_tau_ext o snd o dest_pair) $ fst $ dest_list bargname_tau_list
  (* TODO: "a" is a temporary solution: what prefixes to use? Remember this gets existentially
   * quantified later... *)
  val bargname_v_list = mk_list (snd $ free_vars_v_of_name_tau_list "b" 0 bargname_tau_list', mk_prod (string_ty, v_ty))
 in
  bargname_v_list
 end
;

val v1model_standard_metadata_name_ty =
 “("standard_metadata",
   tau_xtl struct_ty_struct
     [("ingress_port",tau_bit 9); ("egress_spec",tau_bit 9);
      ("egress_port",tau_bit 9); ("instance_type",tau_bit 32);
      ("packet_length",tau_bit 32); ("enq_timestamp",tau_bit 32);
      ("enq_qdepth",tau_bit 19); ("deq_timedelta",tau_bit 32);
      ("deq_qdepth",tau_bit 19); ("ingress_global_timestamp",tau_bit 48);
      ("egress_global_timestamp",tau_bit 48); ("mcast_grp",tau_bit 16);
      ("egress_rid",tau_bit 16); ("checksum_error",tau_bit 1);
      ("parser_error",tau_bit 32); ("priority",tau_bit 3)])”
;

val (_, _, dest_lupdate, is_lupdate) = syntax_fns3 "list" "LUPDATE";
val (_, _, _, is_arch_block_ffbl) = syntax_fns1 "p4" "arch_block_ffbl";
val (_, mk_v1model_v_ext_register, dest_v1model_v_ext_register, _) = syntax_fns1 "p4_v1model" "v1model_v_ext_register";

(* The contents of a register object INR (v1model_v_ext_register contents) *)
fun dest_v1model_register_obj v_ext =
 dest_v1model_v_ext_register $ fst $ sumSyntax.dest_inr v_ext
;

(* Entry width of register contents *)
fun register_width pc_conjs contents =
 if p4_v1modelLib.is_v1model_register_construct_inner contents
 then SOME (#2 $ p4_v1modelLib.dest_v1model_register_construct_inner contents)
 else if p4_v1modelLib.is_v1model_register_write_inner contents
 then register_width pc_conjs (#3 $ p4_v1modelLib.dest_v1model_register_write_inner contents)
 else if is_lupdate contents
 then register_width pc_conjs (#3 $ dest_lupdate contents)
 else if is_var contents
 then Option.map (fst o dest_wellformed_register_array) (List.find (fn conj => is_wellformed_register_array conj andalso term_eq (snd $ dest_wellformed_register_array conj) contents) pc_conjs)
 else if is_list contents andalso not (is_nil contents)
 then (Option.filter numSyntax.is_numeral (snd $ dest_pair $ hd $ fst $ dest_list contents) handle HOL_ERR _ => NONE)
 else NONE
;

(* Name of the global variable referring to extern object k, for messages *)
fun ext_obj_var_name g_scope k =
 case List.find (fn entry => let val v = fst $ dest_pair $ snd $ dest_pair entry in is_v_ext_ref v andalso term_eq (dest_v_ext_ref v) k end) (fst $ dest_list g_scope) of
   SOME entry => (" "^(fromHOLstring $ dest_varn_name $ fst $ dest_pair entry) handle HOL_ERR _ => "")
 | NONE => ""
;

(* TODO: Make this work for case of remaining input *)
fun get_v1model_wellformed_defs_gen pc_conjs actx init_astate block_index_stop =
 let
  (* Obtain the function maps for generating star variables *)
  val (ab_list, _, _, input_f, _, _, _, _, ext_fun_map, func_map, _, _, _) = dest_actx actx

  (* Control plane configuration and persistent extern objects come from the initial state *)
  val (aenv, init_g_scope_list, _, _) = dest_astate init_astate
  val ascope = #4 $ dest_aenv aenv
  val (_, ext_obj_map, _, ctrl, oracle_index) = p4_v1modelLib.dest_v1model_ascope ascope
  val init_g_scope = hd $ fst $ dest_list init_g_scope_list

  (* TODO: V1Model hack *)
  val (input_f', tparams) = dest_comb input_f
  val n_tm = snd $ dest_comb input_f'
  val n = int_of_term n_tm
  val (tau1_v, tau2_v) = dest_pair tparams

  (* Register contents become variables reg_i with wellformed_register_array w reg_i *)
  val reg_avoid = free_varsl [ext_obj_map, ctrl, actx]
  fun abstract_register obj =
   let
    val (k, v_ext) = dest_pair obj
   in
    case (SOME (dest_v1model_register_obj v_ext) handle HOL_ERR _ => NONE) of
      NONE => (NONE, obj)
    | SOME contents =>
     let
      val width =
       case register_width pc_conjs contents of
         SOME w => w
       | NONE => raise (ERR "get_v1model_wellformed_defs" ("Cannot find the entry width of register"^(ext_obj_var_name init_g_scope k)^" (extern object "^(term_to_string k)^"), whose contents are "^(term_to_string contents)))
      val reg_var = variant reg_avoid (mk_var ("reg_"^(Int.toString (int_of_term k)), type_of contents))
      val left_ty = snd $ sumSyntax.dest_inr v_ext
     in
      (SOME (mk_wellformed_register_array (width, reg_var)), mk_pair (k, sumSyntax.mk_inr (mk_v1model_v_ext_register reg_var, left_ty)))
     end
   end
  val (ext_objs, ext_obj_ty) = dest_list ext_obj_map
  val (wf_conj_opts, ext_objs_abs) = unzip $ map abstract_register ext_objs
  val wf_conjs = List.mapPartial I wf_conj_opts
  val ext_obj_map_abs = mk_list (ext_objs_abs, ext_obj_ty)

  (* V1Model: the rest of the packet moves from b to b_temp at the postparser *)
  val ab_tms = fst $ dest_list ab_list
  val postparser_index =
   case List.find (is_arch_block_ffbl o snd) (zip (List.tabulate (length ab_tms, I)) ab_tms) of
     SOME (i, _) => i
   | NONE => raise (ERR "get_v1model_wellformed_defs" "No postparser block in the architecture")
  (* The deparser, the last programmable block, fills b *)
  val deparser_index =
   case List.find (is_arch_block_pbl o snd) (rev $ zip (List.tabulate (length ab_tms, I)) ab_tms) of
     SOME (i, _) => i
   | NONE => raise (ERR "get_v1model_wellformed_defs" "No deparser block in the architecture")
  val block_index_stop_int = int_of_term block_index_stop
  val packet_tail_var = mk_var ("packet_tail", mk_list_type bool)
  val empty_packet = mk_list ([], bool)
  val (b_packet, b_temp_packet) =
   if block_index_stop_int <= postparser_index
   then (packet_tail_var, empty_packet)
   else if block_index_stop_int <= deparser_index
   then (empty_packet, packet_tail_var)
   else (mk_var ("packet_out", mk_list_type bool), packet_tail_var)
  val ext_obj_map' = rhs $ concl $ EVAL “AUPDATE_LIST (FILTER (\ (k, v_ext). k < ^n_tm) ^ext_obj_map_abs) [(^n_tm, INL (core_v_ext_packet ^b_packet)); (^(term_of_int (n+1)), INL (core_v_ext_packet ^b_temp_packet))]”
  val ext_obj_ctrl_vars = free_varsl [ext_obj_map', ctrl]
  (* Context variables, such as the random oracle, become parameters *)
  val params = List.filter (fn v => free_in v actx) ext_obj_ctrl_vars
  val ext_obj_ctrl_qvars = List.filter (fn v => not (tmem v params)) ext_obj_ctrl_vars
  val counter' = term_of_int (n+2)
  val tau1 = dest_some $ rhs $ concl $ EVAL “v_to_tau ^tau1_v”
  val tau2 = dest_some $ rhs $ concl $ EVAL “v_to_tau ^tau2_v”

  val fv_prefix = "b"

  (* Start filling v_map up with the platform-specific variables *)
  val (pe_free_vars, pe_v) = mk_v_bit_freevars (fv_prefix, 32)
  val (fv_index, sm_name_v) = free_vars_v_of_name_tau fv_prefix 32 v1model_standard_metadata_name_ty
  val (fv_index', ph_name_v) = free_vars_v_of_name_tau fv_prefix fv_index (mk_pair(fromMLstring "parsedHdr" , tau1))
  val (fv_index'', h_name_v) = free_vars_v_of_name_tau fv_prefix fv_index' (mk_pair(fromMLstring "hdr" , tau1))
  val (_, m_name_v) = free_vars_v_of_name_tau fv_prefix fv_index'' (mk_pair(fromMLstring "meta" , tau2))
  val block_param_vs = map (snd o dest_pair) [sm_name_v, ph_name_v, h_name_v, m_name_v]

  val v_map' = mk_list ([mk_pair (fromMLstring "parseError", pe_v),
                         mk_pair (fromMLstring "b", mk_v_ext_ref n_tm),
                         mk_pair (fromMLstring "b_temp", mk_v_ext_ref $ term_of_int (n+1)),
                         sm_name_v, ph_name_v, h_name_v, m_name_v],
                        mk_prod (string_ty, v_ty))

  (* Note: Should agree with updates of initialise_var_stars_def to global scope in exec sem *)
  val var_stars = rhs $ concl $ EVAL “(var_star_updates_of_func_map ^func_map)++(var_star_updates_of_ext_map ^ext_fun_map)”

  (* Note: Apply result desugaring variable is hard-coded into the architecture models *)
  val oracle_index_var = mk_var("oracle_index", num)
  val hit_var = mk_var("hit", bool)
  val miss_var = mk_var("miss", bool)
  val (ar_free_vars, ar_v) = mk_v_bit_freevars ("r", 32)
  val gen_apply_result_var = “(varn_name "gen_apply_result",
             v_struct
               [("hit",v_bool ^hit_var); ("miss",v_bool ^miss_var);
                ("action_run", ^ar_v)],
             NONE:lval option)”

  (* The other global variables, such as extern references, keep their values *)
  val g_scope_others = List.filter (fn entry => not (term_eq (fst $ dest_pair entry) (fst $ dest_pair gen_apply_result_var))) (fst $ dest_list init_g_scope)
  val g_scope' = rhs $ concl $ EVAL “AUPDATE_LIST ^(mk_list (gen_apply_result_var::g_scope_others, type_of gen_apply_result_var)) ^var_stars”
  val g_scope_list' = mk_list ([g_scope'], scope_ty)

  (* TODO: Make this work for ctrl tables that are not constants *)
  (* Note: p4_prove_wellformed_state provides the witnesses in this order *)
  val def_free_vars = ext_obj_ctrl_qvars@(flatten $ map get_bits_of_v (pe_v::block_param_vs))@[oracle_index_var, hit_var, miss_var]@ar_free_vars
  (* Each varbit field holds bits bl of width n with wellformed_varbit w (bl, n) *)
  val varbit_conjs = map (fn v => let val (bl_n, w) = dest_v_varbit v in mk_wellformed_varbit (w, bl_n) end) $ flatten $ map (rev o find_terms is_v_varbit) block_param_vs
  val astate_var = mk_var ("astate", “:v1model_ascope astate”)
  val state_tm = “((^block_index_stop, [], [], (^counter', ^ext_obj_map', ^v_map', ^ctrl, ^oracle_index_var)), ^g_scope_list', arch_frame_list_empty, status_running):v1model_ascope astate”
  val wf_args = params@[astate_var]
  val wf_var = mk_var ("p4_v1model_parser_wellformed", foldr (fn (arg, ty) => mk_fun_ty (type_of arg) ty) bool wf_args)
 in
  (* TODO: Adjust block index for the block in question, adjust extern map? *)
  Defn.mk_defn "p4_v1model_parser_wellformed"
   (mk_eq (list_mk_comb (wf_var, wf_args), list_mk_exists (def_free_vars, list_mk_conj ((mk_eq (astate_var, state_tm))::(wf_conjs@varbit_conjs)))))
 end
;

fun get_v1model_wellformed_defs actx init_astate block_index_stop =
 get_v1model_wellformed_defs_gen [] actx init_astate block_index_stop
;

(* Widths of registers with variable contents come from path_cond *)
fun get_v1model_wellformed_defs_cond actx init_astate path_cond block_index_stop =
 get_v1model_wellformed_defs_gen (strip_conj $ concl path_cond) actx init_astate block_index_stop
;

(* TODO: Move *)
val (p4_v1model_lookup_avar_validity_tm,  mk_p4_v1model_lookup_avar_validity, dest_p4_v1model_lookup_avar_validity, is_p4_v1model_lookup_avar_validity) =
  syntax_fns2 "p4_symb_exec" "p4_v1model_lookup_avar_validity";
val (p4_v1model_lookup_avar_tm,  mk_p4_v1model_lookup_avar, dest_p4_v1model_lookup_avar, is_p4_v1model_lookup_avar) =
  syntax_fns2 "p4_symb_exec" "p4_v1model_lookup_avar";

(* The state equation and the wellformed_register_array and wellformed_varbit conjuncts of wf_def *)
fun dest_wellformed_def_body wf_def =
 dest_first_conj $ snd $ strip_exists $ rhs $ snd $ strip_forall $ concl wf_def
;

(* Substitution from the equations of postcond about looked-up L-values *)
fun get_intermediate_subst postcond init_astate =
 let
  val (state_var, predicate) = dest_abs postcond
  val conjs = strip_conj predicate
  val usable_conjs = List.filter (fn conj => if is_eq conj then ((fn tm => (is_p4_v1model_lookup_avar tm) orelse (is_p4_v1model_lookup_avar_validity tm)) $ lhs conj) else false) conjs
  val gen_usable_conjs = map (fn conj => mk_abs (state_var, conj)) usable_conjs

  val comb_usable_conjs = map (fn conj => mk_comb (conj, init_astate)) gen_usable_conjs
  (* TODO: EVAL - use HOL4P4_CONV? *)
  val comb_usable_conjs' = map EVAL comb_usable_conjs
  val comb_usable_conjs'' = map (strip_conj o rhs o concl) comb_usable_conjs'
 in
  map (fn eqn => if is_eq eqn
                 then let val (a,b) = dest_eq eqn in (a |-> b) end
                 else if is_neg eqn
                      then ((dest_neg eqn) |-> F)
                      else (eqn |-> T)) $ flatten comb_usable_conjs''
 end
;

(* postcond is the postcondition of the contract preceding the intermediate state *)
fun get_intermediate_state postcond wf_def =
 let
  val init_astate = rhs $ fst $ dest_wellformed_def_body wf_def
 in
  subst (get_intermediate_subst postcond init_astate) init_astate
 end
;

(* The path condition for the intermediate state: the register contents and the varbits are well-formed *)
fun get_intermediate_path_cond postcond wf_def =
 let
  val (eqn, wf_conjs) = dest_wellformed_def_body wf_def
 in
  if null wf_conjs
  then ASSUME T
  else ASSUME (subst (get_intermediate_subst postcond (rhs eqn)) (list_mk_conj wf_conjs))
 end
;

(* This takes two contracts in p4_contract_at formulation, and composes them sequentially.
 * wellformed_def is a definition stating the intermediate state is well-formed *)
(* TODO: This can still be made more efficient *)
fun p4_combine_contracts contract1 contract2 wellformed_def =
 let
  val (pre1, ctx1, _, post1) = dest_p4_contract_at $ concl contract1
  val (pre2, ctx2, end2, post2) = dest_p4_contract_at $ concl contract2

  val init_state1 = snd $ dest_eq $ hd $ rev $ strip_conj $ snd $ dest_abs pre1
  val init_state2 = snd $ dest_eq $ hd $ rev $ strip_conj $ snd $ dest_abs pre2

  (* Keeps the varbit conjuncts as the path condition of contract2 states them *)
  val eval_conv = RESTR_EVAL_CONV [wellformed_varbit_tm]

  val split_conj_asms =
   rpt (qpat_x_assum ‘A /\ B’ (fn thm => assume_tac (CONJUNCT1 thm) >> assume_tac (CONJUNCT2 thm)))

  val discharge_antecedents =
   rpt (qpat_x_assum ‘A ==> B’ (fn thm =>
    SUBGOAL_THEN (fst $ dest_imp $ concl thm) (fn a => assume_tac (MP thm a)) >- asm_simp_tac bool_ss []))

  fun execs_of asl =
   List.mapPartial (fn thm =>
     (let
       val (l, r) = dest_eq (concl thm)
       val (_, s, n) = dest_arch_multi_exec l
      in SOME (s, n, dest_some r) end) handle HOL_ERR _ => NONE) asl
  fun exec_from s execs =
   case List.find (fn (s', _, _) => term_eq s' s) execs of
     SOME (_, n, s') => (n, s')
   | NONE => raise (ERR "p4_combine_contracts" "Could not find the execution from a state among the assumptions")

  (* Applies k to the execution from the initial state in the assumptions: n1 steps to the
   * intermediate state mid *)
  fun with_exec1 k =
   ASSUM_LIST (fn asl => k (exec_from init_state1 (execs_of asl)))

  (* Applies k to the two executions in the assumptions: from the initial state in n1
   * steps to the intermediate state mid, and from mid in n2 steps to the final state fin *)
  fun with_execs k =
   ASSUM_LIST (fn asl =>
    let
     val execs = execs_of asl
     val (n1, mid) = exec_from init_state1 execs
     val (n2, fin) = exec_from mid execs
    in
     k (n1, n2, mid, fin)
    end)
 in
 (* “^(mk_p4_contract_at (pre1, ctx1, end2, post2))” *)
  prove(mk_p4_contract_at (pre1, ctx1, end2, post2),
    assume_tac contract1 >>
    (* Somehow massively more efficient than REWRITE_TAC... *)
    EVERY_ASSUM (fn thm => PAT_X_ASSUM (concl thm) (fn thm => ASSUME_TAC $ REWRITE_RULE [p4_contract_at_def] thm)) >>
    EVERY_ASSUM (fn thm => PAT_X_ASSUM (concl thm) (fn thm => ASSUME_TAC $ REWRITE_RULE [wellformed_def] thm)) >>
    SIMP_TAC bool_ss [p4_contract_at_def] >>
    rpt strip_tac >>
    (* Simplify the first contract *)
    qpat_x_assum ‘!s. _’ (fn thm => assume_tac (SPEC init_state1 thm)) >>
    qpat_x_assum ‘A ==> B’ (fn thm => assume_tac (REWRITE_RULE [(eval_conv $ fst $ dest_imp $ concl thm)] thm)) >>
    discharge_antecedents >>
    FULL_SIMP_TAC pure_ss [] >>
    (* Evaluate the postcondition of the first contract applied to the intermediate state *)
    RULE_ASSUM_TAC (fn thm => let val tm = concl thm in if is_comb tm andalso is_abs (rator tm) then REWRITE_RULE [eval_conv tm] thm else thm end) >>
    (**********************************************)
    (* Construction of the intermediate state s'  *)

    (* Split up conjoined assumptions *)
    split_conj_asms >>
    (* Eliminate existentially quantified variables *)
    rpt (qpat_x_assum ‘?vars. _’ (fn thm => CHOOSE_TAC thm)) >>
    (* Split off the wellformed_register_array and wellformed_varbit conjuncts *)
    split_conj_asms >>

    qpat_x_assum ‘s' = _’ (fn thm => FULL_SIMP_TAC bool_ss [thm]) >>
    (* Use all assumptions on looked-up L-values *)
    rpt (qpat_x_assum ‘p4_v1model_lookup_avar _ _ = _’ (fn thm => (FULL_SIMP_TAC bool_ss [EVAL_RULE thm]))) >>
    (* Use all assumptions on validity bits *)
    rpt (qpat_x_assum ‘p4_v1model_lookup_avar_validity _ _ = _’ (fn thm => (FULL_SIMP_TAC bool_ss [EVAL_RULE thm]))) >>

    (* Introduce the second contract, instantiated to the intermediate state reached by
     * the first *)
    with_exec1 (fn (n1, mid) =>
     assume_tac (INST (fst $ match_term init_state2 mid) contract2)) >>
    FULL_SIMP_TAC std_ss [p4_contract_at_def] >>
    discharge_antecedents >>
    FULL_SIMP_TAC std_ss [] >>

    (* Combine the two executions *)
    with_execs (fn (n1, n2, mid, fin) => exists_tac (numSyntax.mk_plus (n1, n2)) >> exists_tac fin) >>
    rfs[] >>
    with_execs (fn (n1, n2, mid, fin) => PairCases_on [QUOTE (fst (dest_var fin))]) >>
    irule arch_multi_exec_comp_n_tl >>
    FULL_SIMP_TAC std_ss []
  )
 end
;

(* TODO: See if you can use abbreviations anywhere...
   markerLib.ABBREV_TAC “init_state1 = ^init_state1” >>
   qpat_x_assum ‘Abbrev (init_state1 = _)’ (fn thm => markerLib.hide_tac "hide_init_state1" thm) >>

     markerLib.unhide_tac "hide_init_state1" >>
     markerLib.UNABBREV_TAC "init_state1" >>
*)
end
