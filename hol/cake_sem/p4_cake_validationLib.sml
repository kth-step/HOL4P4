structure p4_cake_validationLib :> p4_cake_validationLib = struct

open HolKernel boolLib Parse bossLib numSyntax listSyntax;

open p4_auxTheory;
open p4Syntax p4_testLib;

open p4_cake_validationTheory;

val ERR = mk_HOL_ERR "p4_cake_validationLib";

val (arch_multi_exec_cake_tm, _, dest_arch_multi_exec_cake, is_arch_multi_exec_cake) =
  syntax_fns3 "p4_cake_validation" "arch_multi_exec_cake";
val mk_arch_multi_exec_cake =
 (fn (ctx, state, fuel) => (#2 (syntax_fns3 "p4_cake_validation" "arch_multi_exec_cake")) (ctx, state, term_of_int fuel));

fun final_state_is_none step_thm = optionSyntax.is_none $ rhs $ concl step_thm;

(* WARNING: Not guaranteed to terminate! *)
local
fun eval_step_cake' actx comp_thm step_thm =
 let
  val curr_state = the_final_state step_thm
  val step_thm2 =
   EVAL “^(mk_arch_multi_exec_cake (actx, curr_state, 1))”;
 in
  if final_state_is_none step_thm2
  then step_thm
  else
   let
    val comp_step_thm =
     SIMP_RULE simple_arith_ss []
      (MATCH_MP (MATCH_MP comp_thm step_thm) step_thm2);
   in
    eval_step_cake' actx comp_thm comp_step_thm
   end
 end
in
fun eval_step_cake ascope_ty actx astate =
 let
  val step_thm =
   EVAL “^(mk_arch_multi_exec_cake (actx, astate, 1))”;
  val comp_thm = INST_TYPE [Type.alpha |-> ascope_ty] arch_multi_exec_cake_comp_n_tl;
 in
  if final_state_is_none step_thm
  then raise UNCHANGED
  else eval_step_cake' actx comp_thm step_thm
 end
end;

local
fun get_existentials eval_thm =
 let
  val final_state = the_final_state eval_thm
  val steps = last $ snd $ strip_comb $ lhs $ concl eval_thm
  val (aenv', g_scope_list', arch_frame_list', status') = dest_astate final_state
  (* TODO: Below line might not generalise well in future if the aenv type changes *)
  val (ab_index', _, _, ascope') = dest_aenv aenv'
 in
  [steps, ab_index', ascope', g_scope_list', arch_frame_list', status']
 end

 fun is_v2w8l tm = is_comb tm andalso same_const (rator tm) “v2w8l”

 (* Splits an expected bit list into its leading elements and its end: nil for
  * packets matched exactly, a tail variable for packets matched as a prefix *)
 fun split_bits tm =
  let
   val (prefix, rest) = strip_cons tm
  in
   if is_append rest
   then
    let
     val (l1, l2) = dest_append rest
     val (prefix', rest') = split_bits l1
    in
     if is_nil rest'
     then (prefix@prefix', l2)
     else raise ERR "split_bits" "unexpected shape of expected packet"
    end
   else (prefix, rest)
  end

 (* Witnesses for the existentially quantified variables of one conjunct
  * v2w8l expected = computed: the bits that are don't-care in the expected
  * packet, and the tail that remains after the expected prefix *)
 fun bits_witnesses tm =
  if not (is_eq tm) then [] else
  let
   val (test_l, test_r) = dest_eq tm
   val (test_l, test_r) =
    if is_v2w8l test_l then (test_l, test_r)
    else if is_v2w8l test_r then (test_r, test_l)
    else raise ERR "bits_witnesses" "no v2w8l"
   val bits_r = fst $ dest_list $ rhs $ concl $ EVAL “FLAT $ MAP w2v ^test_r”
   val (prefix, rest) = split_bits $ rand test_l
   val n = length prefix
   val _ =
    if length bits_r < n
    then raise ERR "bits_witnesses" "output packet is shorter than the expected packet"
    else ()
   val bit_wits =
    List.mapPartial (fn (a, b) => if is_var a then SOME (a |-> b) else NONE)
     (zip prefix (List.take (bits_r, n)))
   val tail_wits =
    if is_var rest
    then [rest |-> mk_list (List.drop (bits_r, n), bool)]
    else []
  in
   bit_wits@tail_wits
  end
  handle HOL_ERR _ => []

val exists_bits_tac =
  goal_term
   (fn tm =>
    let
     val (existentials, pred) = strip_exists tm
     val witnesses = List.concat $ map bits_witnesses (strip_conj pred)
     fun witness v =
      case subst_assoc (term_eq v) witnesses of
        SOME w => w
      | NONE => raise ERR "exists_bits_tac" ("no witness for "^(term_to_string v))
    in
     MAP_EVERY (EXISTS_TAC o witness) existentials
     >> FULL_SIMP_TAC (bool_ss++bitstringLib.v2w_n2w_ss) [v2w8l_def]
    end)

in
fun p4_eval_test_cake_tac aenv_ty actx astate =
 let
  (* eval_steps repeatedly evaluates until NONE is reached *)
  val step_thm = eval_step_cake aenv_ty actx astate
  val (n, ab_index', ascope', g_scope_list', arch_frame_list', status') =
   case get_existentials step_thm of
      [a, b, c, d, e, f] => (a, b, c, d, e, f)
    | _ => raise Fail "expected six astate components"
 in
  (* Perform consecutive exists_tac on all existentially quantified variables in the
   * theorem *)
  (foldr (fn (a, b) => a >> b) ALL_TAC
   (map exists_tac [n, ab_index', ascope', g_scope_list', arch_frame_list', status']))
  >> fs [step_thm, p4_replace_input_def]
  >> exists_bits_tac
 end
end;

end
