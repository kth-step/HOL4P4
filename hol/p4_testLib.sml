structure p4_testLib :> p4_testLib = struct

open HolKernel boolLib liteLib simpLib Parse bossLib;
(* wordsLib is loaded for its side effect of adding word arithmetic to the EVAL compset *)
local open wordsLib in end;

open pairSyntax optionSyntax wordsSyntax bitstringSyntax listSyntax numSyntax;

open p4Syntax p4_auxTheory p4_exec_semSyntax testLib evalwrapLib;
local open p4_vssTheory p4_ebpfTheory in end;

open p4_exec_semTheory;

(* This file contains functions that are useful when creating P4 tests *)

(* NOTE: Hack for obtaining a bitstring from an integer. There's
 * seemingly no function that already does this *)
fun fixedwidth_of_int (value, width) =
  if value < 0
  then
    rhs $ concl $ EVAL (mk_w2v $ mk_word_2comp $ mk_wordii (abs value, width))
  else
    rhs $ concl $ EVAL (mk_w2v $ mk_wordii (value, width))
;

(* This should compute the IPv4 checksum, based on the values of the
 * other fields *)
fun get_ipv4_checksum (version, ihl, dscp, ecn, tl, id, fl, fo, ttl, pr, src, dst) =
  let
    val h1 = list_mk_append [version, ihl, dscp, ecn]
    val h2 = tl
    val h3 = id
    val h4 = list_mk_append [fl, fo]
    val h5 = list_mk_append [ttl, pr]
    val h6 = rhs $ concl $ EVAL $ mk_take (term_of_int 16, src)
    val h7 = rhs $ concl $ EVAL $ mk_drop (term_of_int 16, src)
    val h8 = rhs $ concl $ EVAL $ mk_take (term_of_int 16, dst)
    val h9 = rhs $ concl $ EVAL $ mk_drop (term_of_int 16, dst)
    val h_words =
      foldl mk_word_add (mk_v2w (h1, ``:32``))
        (map (fn t => mk_v2w (t, ``:32``)) [h2, h3, h4, h5, h6, h7, h8, h9])
    val h_sum = rhs $ concl $ EVAL h_words
    val h_carry = rhs $ concl $ EVAL (mk_word_slice (``31:num``, ``16:num``, h_sum))
    val h_rem = rhs $ concl $ EVAL (mk_word_slice (``15:num``, ``0:num``, h_sum))
    val h_sum2 = rhs $ concl $ EVAL (mk_word_add (h_rem, h_carry))
    val h_carry2 = rhs $ concl $ EVAL (mk_word_slice (``31:num``, ``16:num``, h_sum2))
    val h_rem2 = rhs $ concl $ EVAL (mk_word_slice (``15:num``, ``0:num``, h_sum2))
    val h_sum3 = rhs $ concl $ EVAL (mk_word_add (h_rem2, h_carry2))
    val h_sum3_1comp =
      rhs $ concl $ EVAL (mk_w2v $ mk_word_1comp $ mk_w2w (h_sum3, ``:16``))
(*
    val verif_sum =
      rhs $ concl $ EVAL (mk_word_add (mk_v2w (h_sum3_1comp, ``:32``), h_sum))
   val verif_carry = rhs $ concl $ EVAL (mk_word_slice (``31:num``, ``16:num``, verif_sum))
    val verif_rem = rhs $ concl $ EVAL (mk_word_slice (``15:num``, ``0:num``, verif_sum))
    val verif_sum2_1comp = rhs $ concl $ EVAL (mk_word_1comp (mk_w2w (mk_word_add (verif_rem, verif_carry), ``:16``)))
    (* Check if verif_sum2_1comp is 0w *)
*)
  in
    h_sum3_1comp
  end
;

fun fixedwidth_freevars_fromindex_ty (fname, start_index, width, ty) =
 mk_list (List.tabulate (width, (fn index => mk_var (fname^(Int.toString (start_index + index)), ty))), ty)
;

fun fixedwidth_freevars_fromindex (fname, start_index, width) =
 fixedwidth_freevars_fromindex_ty (fname, start_index, width, bool)
;

fun fixedwidth_freevars (fname, width) =
 fixedwidth_freevars_fromindex (fname, 0, width)
;

(* Creates a bitstring representation of an IPv4 packet, given the
 * bitstring representation of the payload and the
 * time-to-live number *)
(* TODO: Options field is currently always zero *)
fun mk_ipv4_packet_ok data ttl =
  let
    (* IP version - always set to 4 for IPv4 *)
    val version = fixedwidth_of_int (4, 4);
    (* IHL (Internet Header Length) - determines size (in 32-bit words) of IPv4 header.
     * Minimum is 5. *)
    val ihl = fixedwidth_of_int (5, 4);
    (* DSCP - ignored, for now. *)
    val dscp = fixedwidth_of_int (0, 6);
    (* ECN - ignored, for now. *)
    val ecn = fixedwidth_of_int (0, 2);
    (* Total length - the total length of the packet in bytes, both header and data.
     * Minimum (case no data) is 20. *)
    val data_length = int_of_term $ rhs $ concl $ EVAL (mk_length data);
    val tl = fixedwidth_of_int (20 + data_length, 16);
    (* Identification - ignored, for now. *)
    val id = fixedwidth_of_int (0, 16);
    (* Flags - ignored, for now. *)
    val fl = fixedwidth_of_int (0, 3);
    (* Fragment offset - ignored, for now. *)
    val fo = fixedwidth_of_int (0, 13);
    (* Time to live - should be non-zero. *)
    val ttl = fixedwidth_of_int (ttl, 8);
    (* Protocol - TODO. *)
    val pr = fixedwidth_of_int (0, 8);
    (* Source IP address - TODO *)
    val src = fixedwidth_of_int (0, 32);
    (* Destination IP address - TODO *)
    val dst = fixedwidth_of_int (0, 32);
    (* NOTE: No optional fields here *)

    (* Header checksum - calculated from the other header fields.*)
    val ck = get_ipv4_checksum (version, ihl, dscp, ecn, tl, id, fl, fo, ttl, pr, src, dst);
  in
    rhs $ concl $ EVAL $ list_mk_append [version, ihl, dscp, ecn, tl, id, fl, fo, ttl, pr, ck, src, dst, data]
  end
;

(* Same as the above, with symbolic values for the TTL example *)
fun mk_ipv4_packet_ok_ttl data ttl =
  let
    (* IP version - always set to 4 for IPv4 *)
    val version = fixedwidth_of_int (4, 4);
    (* IHL (Internet Header Length) - determines size (in 32-bit words) of IPv4 header.
     * Minimum is 5. *)
    val ihl = fixedwidth_of_int (5, 4);
    (* DSCP - ignored, for now. *)
    val dscp = fixedwidth_freevars ("dscp", 6);
    (* ECN - ignored, for now. *)
    val ecn = fixedwidth_freevars ("ecn", 2);
    (* Total length - the total length of the packet in bytes, both header and data.
     * Minimum (case no data) is 20. *)
    val data_length = int_of_term $ rhs $ concl $ EVAL (mk_length data);
    val tl = fixedwidth_of_int (20 + data_length, 16);
    (* Identification - ignored, for now. *)
    val id = fixedwidth_freevars ("id", 16);
    (* Flags - ignored, for now. *)
    val fl = fixedwidth_freevars ("fl", 3);
    (* Fragment offset - ignored, for now. *)
    val fo = fixedwidth_freevars ("fo", 13);
    (* Time to live - should be non-zero. *)
    val ttl = fixedwidth_of_int (ttl, 8);
    (* Protocol - TODO. *)
    val pr = fixedwidth_freevars ("pr", 8);
    (* Source IP address - TODO *)
    val src = fixedwidth_freevars ("src", 32);
    (* Destination IP address - TODO *)
    val dst = fixedwidth_of_int (0, 32);
    (* NOTE: No optional fields here *)

    (* Header checksum - calculated from the other header fields.*)
    val hc = fixedwidth_freevars ("hc", 16);
  in
    rhs $ concl $ EVAL $ list_mk_append [version, ihl, dscp, ecn, tl, id, fl, fo, ttl, pr, hc, src, dst, data]
  end
;

(* Creates a bitstring representation of an Ethernet frame, given
 * the bitstring representation of the payload (assumed to be IP). *)
fun mk_eth_frame_ok data =
  let
    (* Destination MAC address - TODO *)
    val src = fixedwidth_of_int (0, 48);
    (* Source MAC address - TODO *)
    val dst = fixedwidth_of_int (0, 48);
    (* EtherType - 0x0800 (2048) signifies IP payload *)
    val ty = fixedwidth_of_int (2048, 16);
  in
    (* No CRC trailer: the VSS arbiter removes it *)
    rhs $ concl $ EVAL $ list_mk_append [src, dst, ty, data]
  end
;

fun mk_symb_packet_prefix prefix nbits =
 let
  val bits = fixedwidth_freevars (prefix, nbits);
 in
   bits
 end
;

(* Creates a packet with nbits free variables as bits *)
fun mk_symb_packet nbits =
 (* All bits have same prefix for now. *)
 mk_symb_packet_prefix "i" nbits
;

(* TODO: Do this smarter, with exceptions *)
fun ascope_ty_from_arch arch =
 if arch = "vss"
 then ``:vss_ascope``
 else if arch = "v1model"
 then ``:v1model_ascope``
 else if arch = "ebpf"
 then ``:ebpf_ascope``
 else ``:'a``
;

fun eval_and_print_result arch actx astate nsteps =
 let
  val ascope_ty = ascope_ty_from_arch arch
  val actx' = inst [Type.alpha |-> ascope_ty] actx
 in
  optionSyntax.dest_some $ rhs $ concl $ (fn thm => REWRITE_RULE [(SIMP_CONV (pure_ss++p4_v2w_ss) [] (rhs $ concl thm))] thm) $ EVAL ``arch_multi_exec (^actx') (^astate) ^(term_of_int nsteps)``
end;

(* Used for steps where architecture changes state *)
fun eval_and_print_aenv arch actx astate nsteps =
 el 1 $ snd $ strip_comb $ (eval_and_print_result arch actx astate nsteps);

(* Used for steps inside programmable blocks *)
fun eval_and_print_rest arch actx astate nsteps =
 el 2 $ snd $ strip_comb $ (eval_and_print_result arch actx astate nsteps);

val simple_arith_ss = pure_ss++numSimps.REDUCE_ss

fun the_final_state_imp step_thm = optionSyntax.dest_some $ snd $ dest_eq $ snd $ dest_imp $ concl step_thm

fun the_final_state_hyp_imp step_thm =
 let
  val (hyp, step_tm) = dest_imp $ concl step_thm
 in
  (hyp, optionSyntax.dest_some $ snd $ dest_eq step_tm)
 end
;

fun the_final_state_hyp_imp_n step_thm =
 let
  val (hyp, step_tm) = dest_imp $ concl step_thm
  val (exec, final_state) = dest_eq step_tm
  val steps = #3 $ dest_arch_multi_exec exec
 in
  (hyp, optionSyntax.dest_some final_state, steps)
 end
;

fun get_actx step_thm =
 let
  val step_thm_tm = concl step_thm
 in
  #1 $ dest_arch_multi_exec $ fst $ dest_eq $ 
   (if is_imp step_thm_tm
    then snd $ dest_imp $ step_thm_tm
    else step_thm_tm)
 end

(* TODO: Add debug print output *)
(* TODO: Make version that executes until packet is output *)
local
(* Stepwise evaluation under assumptions *)
fun eval_under_assum' arch_ty ctx stop_consts_rewr stop_consts_never ctxt comp_thm step_thm 0 = step_thm
  | eval_under_assum' arch_ty ctx stop_consts_rewr stop_consts_never ctxt comp_thm step_thm fuel =
 let
  val curr_state = the_final_state_imp step_thm
  val step_thm2 =
   eval_ctxt_gen (stop_consts_rewr@stop_consts_never) stop_consts_never ctxt (mk_arch_multi_exec (ctx, curr_state, 1));
  val comp_step_thm =
   SIMP_RULE simple_arith_ss []
    (MATCH_MP (MATCH_MP comp_thm step_thm) step_thm2);
 in
  eval_under_assum' arch_ty ctx stop_consts_rewr stop_consts_never ctxt comp_thm comp_step_thm (fuel-1)
 end

in
fun eval_under_assum arch_ty ctx init_astate stop_consts_rewr stop_consts_never ctxt fuel =
 let
  val step_thm =
   eval_ctxt_gen (stop_consts_rewr@stop_consts_never) stop_consts_never ctxt (mk_arch_multi_exec (ctx, init_astate, 1));
  val comp_thm = INST_TYPE [Type.alpha |-> arch_ty] arch_multi_exec_comp_n_tl_assl;
 in
  if fuel = 1
  then step_thm
  else eval_under_assum' arch_ty ctx stop_consts_rewr stop_consts_never ctxt comp_thm step_thm (fuel-1)
 end
end;

(* Successively takes the amount of steps provided in a list *)
local
fun eval_under_assum_break' ctx stop_consts ctxt exec_thm [] = exec_thm
  | eval_under_assum_break' ctx stop_consts ctxt exec_thm (h::t) =
 let
  val init_astate = dest_some $ snd $ dest_eq $ snd $ dest_imp $ concl exec_thm
  val tm = mk_arch_multi_exec (ctx, init_astate, h)
  val exec_thm' = eval_ctxt_gen stop_consts stop_consts ctxt tm
  val exec_comp_thm = MATCH_MP (MATCH_MP arch_multi_exec_comp_n_tl_assl exec_thm) exec_thm'
 in
  eval_under_assum_break' ctx stop_consts ctxt exec_comp_thm t
 end

in
fun eval_under_assum_break ctx init_astate stop_consts ctxt [] =
 let
  val tm = mk_arch_multi_exec (ctx, init_astate, 0)
  val exec_thm = eval_ctxt_gen stop_consts stop_consts ctxt tm
 in
  exec_thm
 end
  | eval_under_assum_break ctx init_astate stop_consts ctxt (h::t) =
 let
  val tm = mk_arch_multi_exec (ctx, init_astate, h)
  val exec_thm = eval_ctxt_gen stop_consts stop_consts ctxt tm
 in
  eval_under_assum_break' ctx stop_consts ctxt exec_thm t
 end
end;

fun the_final_state step_thm = optionSyntax.dest_some $ rhs $ concl step_thm

fun final_state_is_none step_thm = optionSyntax.is_none $ rhs $ concl step_thm

(* Stepwise evaluation *)
local
(* One step. Only the input block reads the input list (its head), and the output and next_copy
 * blocks only append to the output list, so their tail and whole are variables during evaluation *)
fun eval_one actx astate =
 let
  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate astate
  val (i, inl, outl, ascope) = dest_aenv aenv
  val (inl', inl_inst) =
   if is_cons inl andalso is_cons (snd $ dest_cons inl)
   then let val (h, t) = dest_cons inl val v = genvar (type_of t) in (mk_cons (h, v), [v |-> t]) end
   else (inl, [])
  val (outl', outl_inst) =
   if is_cons outl
   then let val v = genvar (type_of outl) in (v, [v |-> outl]) end
   else (outl, [])
  val step_thm = INST (inl_inst @ outl_inst) $ EVAL $ mk_arch_multi_exec (actx, mk_astate (mk_aenv (i, inl', outl', ascope), g_scope_list, arch_frame_list, status), 1)
  val res = rhs $ concl step_thm
 in
  (* An output was appended to the restored output list *)
  if is_some res andalso is_append (#3 $ dest_aenv $ #1 $ dest_astate $ dest_some res)
  then CONV_RULE (RAND_CONV (RAND_CONV (LAND_CONV (RAND_CONV (RAND_CONV (LAND_CONV listLib.APPEND_CONV)))))) step_thm
  else step_thm
 end

(* From the theorems for n steps and for one more step, the theorem for n+1 steps *)
fun compose comp_thm step_thm step_thm2 =
 let
  fun split4 s = let val (a, r) = dest_pair s val (g, r') = dest_pair r val (f, st) = dest_pair r' in [a, g, f, st] end
  val (_, [actx, s0, n]) = strip_comb $ lhs $ concl step_thm
  val s1 = dest_some $ rhs $ concl step_thm
  val m = rand $ lhs $ concl step_thm2
  val s2 = dest_some $ rhs $ concl step_thm2
  val assl = el 4 $ fst $ strip_forall $ concl comp_thm
 in
  CONV_RULE (LAND_CONV (RAND_CONV reduceLib.REDUCE_CONV))
   (MP (MP (SPECL ([n, m, actx, assl] @ split4 s0 @ split4 s1 @ split4 s2) comp_thm) step_thm) step_thm2)
 end

fun eval_step' actx comp_thm step_thm 0 = step_thm
  | eval_step' actx comp_thm step_thm fuel =
 let
  val step_thm2 = eval_one actx (the_final_state step_thm)
 in
  if final_state_is_none step_thm2
  then step_thm
  else eval_step' actx comp_thm (compose comp_thm step_thm step_thm2) (fuel-1)
 end
in
fun eval_step_fuel ascope_ty actx astate fuel =
 let
  val step_thm = eval_one actx astate
  val comp_thm = INST_TYPE [Type.alpha |-> ascope_ty] arch_multi_exec_comp_n_tl;
 in
  if fuel = 1
  then step_thm
  else eval_step' actx comp_thm step_thm (fuel-1)
 end

(* WARNING: Not guaranteed to terminate! *)
fun eval_step ascope_ty actx astate =
 let
  val step_thm = eval_one actx astate
  val comp_thm = INST_TYPE [Type.alpha |-> ascope_ty] arch_multi_exec_comp_n_tl;
  fun loop step_thm =
   let
    val step_thm2 = eval_one actx (the_final_state step_thm)
   in
    if final_state_is_none step_thm2
    then step_thm
    else loop (compose comp_thm step_thm step_thm2)
   end
 in
  if final_state_is_none step_thm
  then raise UNCHANGED
  else loop step_thm
 end
end;

(* Proves the test theorem of an STF file, whose arch_multi_exec conjuncts are consecutive runs *)
fun p4_eval_test_tac ascope_ty (asl, goal) =
 let
  val (vars, body) = strip_exists goal
  fun is_exec c =
   is_eq c andalso
   (case strip_comb (lhs c) of
      (f, [_, _, _]) => is_const f andalso fst (dest_const f) = "arch_multi_exec"
    | _ => false)
  fun phase (c, (theta, thms)) =
   let
    val c' = subst theta c
    val (_, [actx, astate, n]) = strip_comb (lhs c')
    val (astate', upd_thms) =
     if is_the astate
     then
      let
       val upd_thm = EVAL astate
      in
       (rhs $ concl upd_thm, [upd_thm])
      end
     else (astate, [])
    val step_thm = eval_step ascope_ty actx astate'
    val steps = rand $ lhs $ concl step_thm
    val (theta', _) = match_term (dest_some $ rhs c') (the_final_state step_thm)
   in
    (theta @ [n |-> steps] @ theta', thms @ upd_thms @ [step_thm])
   end
  val (theta, thms) = foldl phase ([], []) (List.filter is_exec $ strip_conj body)
  val witnesses = List.mapPartial (fn v => subst_assoc (term_eq v) theta) vars
 in
  ((foldr (fn (a, b) => a >> b) ALL_TAC (map exists_tac witnesses))
   >> PURE_REWRITE_TAC thms
   >> fs []) (asl, goal)
 end
;

(* TODO: Still presupposes VSS? *)
fun debug_arch_from_step arch actx astate nsteps =
 let
  val astate' = eval_and_print_result arch actx astate nsteps
  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate astate'
(* Use the below to debug, e.g. using the executable semantics in p4_exec_semScript.sml: *)
(*  val (i, in_out_list, in_out_list', scope) = dest_aenv aenv *)
(*  val (ab_list, pblock_map, ffblock_map, input_f, output_f, copyin_pbl, copyout_pbl, apply_table_f, ext_map, func_map, get_oracle_index, set_oracle_index, random_oracle) = dest_actx actx *)
 in
  (dest_actx actx, (dest_aenv aenv, g_scope_list, arch_frame_list, status))
 end
;

(* Same as the above, but returns a ctx and a state - use when debugging e.g. eval_step *)
fun debug_arch_from_step_alt arch actx astate nsteps =
 let
  val astate' = eval_and_print_result arch actx astate nsteps
  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate astate'
(* Use the below to debug, e.g. using the executable semantics in p4_exec_semScript.sml: *)
(*  val (i, in_out_list, in_out_list', scope) = dest_aenv aenv *)
(*  val (ab_list, pblock_map, ffblock_map, input_f, output_f, copyin_pbl, copyout_pbl, apply_table_f, ext_map, func_map, get_oracle_index, set_oracle_index, random_oracle) = dest_actx actx *)
 in
  (actx, list_mk_pair [aenv, g_scope_list, arch_frame_list, status])
 end
;

(* TODO: Still presupposes VSS? *)
(* Note that this presupposes execution is inside a programmable block *)
fun debug_frames_from_step arch actx astate nsteps =
 let
  val astate' = eval_and_print_result arch actx astate nsteps
  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate astate'
  val (i, in_out_list, in_out_list', scope) = dest_aenv aenv
  val (ab_list, pblock_map, ffblock_map, input_f, output_f, copyin_pbl, copyout_pbl, apply_table_f, ext_map, func_map, get_oracle_index, set_oracle_index, random_oracle) = dest_actx actx
  val (pbl_x, pbl_el) = dest_arch_block_pbl $ rhs $ concl $ EVAL ``EL (^i) (^ab_list)``
  val (pbl_type, params, b_func_map, decl_list, pars_map, tbl_map) = dest_pblock $ optionSyntax.dest_some $ rhs $ concl $ EVAL ``ALOOKUP (^pblock_map) (^pbl_x)``
  val frame_list = dest_arch_frame_list_regular arch_frame_list
 in
  ((apply_table_f, ext_map, func_map, b_func_map, pars_map, tbl_map, get_oracle_index, set_oracle_index, random_oracle), (scope, g_scope_list, frame_list, status))
 end
;

fun replace_ext_impl ctx_tm ext_name method_name method_tm =
 let
  val actx_list = spine_pair ctx_tm;

  val actx_list_8first = List.take (actx_list, 8);

  val ext_map = el 9 actx_list;

  val ext_map' =
   let
    val ext_name_tm = stringLib.fromMLstring ext_name
    val method_name_tm = stringLib.fromMLstring method_name
    val res_opt = rhs $ concl $ EVAL ``ext_map_replace_impl ^ext_map ^ext_name_tm ^method_name_tm ^method_tm``;
   in
    if is_some res_opt
    then dest_some res_opt
    else raise (mk_HOL_ERR "p4_testLib" "replace_ext_impl" ("extern name "^ext_name^" and/or method name "^method_name^" could not be found in ext_map"))
   end;

  val actx_list_10 = List.last actx_list;
  val actx_list' = (actx_list_8first@[ext_map'])@[actx_list_10];
  val actx' = list_mk_pair actx_list';
 in
  actx'
 end
;

fun replace_ext_impl ctx_tm ext_name method_name method_tm =
 let
  val actx_list = spine_pair ctx_tm;

  val actx_list_8first = List.take (actx_list, 8);

  val ext_map = el 9 actx_list;

  val ext_map' =
   let
    val ext_name_tm = stringLib.fromMLstring ext_name
    val method_name_tm = stringLib.fromMLstring method_name
    val res_opt = rhs $ concl $ EVAL ``ext_map_replace_impl ^ext_map ^ext_name_tm ^method_name_tm ^method_tm``;
   in
    if is_some res_opt
    then dest_some res_opt
    else raise (mk_HOL_ERR "p4_testLib" "replace_ext_impl" ("extern name "^ext_name^" and/or method name "^method_name^" could not be found in ext_map"))
   end;

  val actx_list_rest = List.drop (actx_list, 9);
  val actx_list' = (actx_list_8first@[ext_map'])@actx_list_rest;
  val actx' = list_mk_pair actx_list';
 in
  actx'
 end
;

(* Adds new_entry first in the table table_name of the control plane configuration of astate.
 * Assumes that the control plane configuration is a table map (as for VSS and eBPF) *)
fun update_table astate table_name new_entry =
 let
  val (aenv, g_scope_list, arch_frame_list, status) = dest_astate astate
  val (i, in_out_list, in_out_list', scope) = dest_aenv aenv
  val (counter, ext_obj_map, v_map, ctrl, oracle_index) = dest_ascope scope
  (* TODO: Handle error *)
  val table_config = dest_some $ rhs $ concl $ EVAL “ALOOKUP ^ctrl ^table_name”
  (* Simply put the new entry in the front *)
  val table_config' = rhs $ concl $ EVAL “CONS ^new_entry ^table_config”
  (* Update the table *)
  val ctrl' = dest_some $ rhs $ concl $ EVAL “AUPDATE ^ctrl (^table_name, ^table_config')”

  val ascope' = list_mk_pair [counter, ext_obj_map, v_map, ctrl', oracle_index]
  val aenv' = mk_aenv (i, in_out_list, in_out_list', ascope')
  val astate' = mk_astate (aenv', g_scope_list, arch_frame_list, status)
 in
  astate'
 end
;

end
