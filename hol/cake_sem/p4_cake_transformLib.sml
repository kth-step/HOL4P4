structure p4_cake_transformLib = struct

open HolKernel boolLib Parse bossLib;

open p4Syntax;
open bitstringSyntax numSyntax pairSyntax;
open p4Theory p4_auxTheory p4_cake_exec_semTheory;
open p4_coreTheory;
open p4_v1modelTheory;

open p4_cake_auxLib;
open p4_cake_archTheory p4_cake_arch_v1modelTheory p4_cake_transformTheory;

open listSyntax optionSyntax pairSyntax;

(* TODO: Clean up the below, put in a separate library that's compiled before p4_v1modelTheory *)

(* OLD: Generating string-to-word64 dictionary:

(* Gather extern function implementations, which may contain hard-coded variable names *)
val core_implementations =
 [verify_gen_def, header_is_valid_def, header_set_valid_def, header_set_invalid_def,
  packet_in_extract_gen_def, packet_in_lookahead_gen_def, packet_in_advance_gen_def,
  packet_out_emit_gen_def]

(* Filter out identical terms while keeping their order *)
local
 fun filter_equal_terms' []     filtered_list = filtered_list
  | filter_equal_terms' (h::t) [] = filter_equal_terms' t [h]
  | filter_equal_terms' (h::t) filtered_list =
   if isSome (List.find (term_eq h) filtered_list)
   then filter_equal_terms' t filtered_list
   else filter_equal_terms' t (h::filtered_list)
in
fun filter_equal_terms tm_list = rev $ filter_equal_terms' tm_list []
end
;

fun get_varn_name_strings impls =
 let
  val impl_tms = map (rhs o snd o strip_forall o concl) impls
  val varn_names = foldl (fn (tm, l) => l@(find_terms (fn t => is_varn_name t) tm)) [] impl_tms
 in
  map dest_varn_name $ filter_equal_terms varn_names
 end
;

fun get_ext_map_strings ext_map =
 let
  val ext_map_list = fst $ dest_list ext_map
  val (ext_obj_names, ext_objs) = unzip $ map dest_pair ext_map_list
  val ext_obj_func_maps = map (fst o dest_list) $ map (snd o dest_pair) ext_objs
  val ext_func_names = flatten $ map (map (fst o dest_pair)) $ ext_obj_func_maps
 in
  ext_obj_names@ext_func_names
 end
;

(* Note: parseError hard-coded *)
val core_impl_varnames = (“"parseError"”)::(get_varn_name_strings core_implementations)

local
fun add_to_dict' []     dict _     = dict
  | add_to_dict' (h::t) dict i =
 let
  val word = wordsSyntax.mk_wordii (i, 64)
 in
    case Redblackmap.peek (dict, h) of
     SOME v => add_to_dict' t dict i
   | NONE => add_to_dict' t (Redblackmap.insert (dict, h, word)) (i+1)
 end  
in
fun add_to_dict additions dict =
 let
  val size = Redblackmap.numItems dict
 in
  add_to_dict' additions dict size
 end
end

val varnames_of_vmap = map (fst o pairSyntax.dest_pair) o (fst o listSyntax.dest_list)

val core_impl_dict =
 add_to_dict core_impl_varnames (Redblackmap.mkDict (fn (a,b) => String.compare (stringSyntax.fromHOLstring a, stringSyntax.fromHOLstring b))):(term, term) Redblackmap.dict;

val items = Redblackmap.listItems core_impl_dict

local
val n_of_w:term * term -> int = wordsSyntax.uint_of_word o snd
in
fun sort_alist list =
 mlibUseful.sort (fn (a,b) => Int.compare (n_of_w a, n_of_w b)) list
end

(* Translation of core variable names, can this easily be done automatically somehow,
 * without changing the core semantics? *)

val alist_tm = listSyntax.mk_list (map mk_pair $ sort_alist items, mk_prod (“:string”, “:word64”))

[(“"parseError"”, “0w”),
 (“"err"”, “1w”),
 (“"condition"”, “2w”),
 (“"this"”, “3w”),
 (“"headerLvalue"”, “4w”),
 (“"targ1"”, “5w”)
 (“"bits"”, “6w”),
 (“"data"”, “7w”)]

*)


(*

val dict = [(“"parseError"”, “0w:word64”), (“"err"”, “1w:word64”), (“"condition"”, “2w:word64”),
 (“"this"”, “3w:word64”), (“"headerLvalue"”, “4w:word64”), (“"targ1"”, “5w:word64”),
 (“"bits"”, “6w:word64”), (“"data"”, “7w:word64”), (“"b"”, “8w:word64”), (“"b_temp"”, “9w:word64”),
 (“"standard_metadata"”, “10w:word64”), (“"parsedHdr"”, “11w:word64”), (“"hdr"”, “12w:word64”),
 (“"meta"”, “13w:word64”), (“"check"”, “14w:word64”), (“"checksum"”, “15w:word64”),
 (“"algo"”, “16w:word64”), (“"size"”, “17w:word64”), (“"result"”, “18w:word64”),
 (“"index"”, “19w:word64”), (“"value"”, “20w:word64”)];

val dict_tm = listSyntax.mk_list (map mk_pair dict, mk_prod (“:string”, “:word64”))

*)

(*
(* Some specific stuff left out for now *)
val v1model_implementations =
 [v1model_mark_to_drop_def, v1model_assert_def, v1model_assume_def,
  v1model_direct_counter_construct_def, v1model_direct_counter_count_def,
  v1model_verify_checksum_def, v1model_update_checksum_def, register_construct_def,
  register_read_def, register_write_def]

(* Architectural functions mentioning variables by hard-coded names *)
val v1model_archfuns = [v1model_postparser_def, v1model_preingress_def]

(* "type" added manually - it's an argument to direct counter constructor, but not used *)
val v1model_varnames = (get_varn_name_strings (v1model_implementations@v1model_archfuns))@[“"type"”]

val v1model_init_vmapnames = varnames_of_vmap p4_v1modelLib.v1model_init_v_map

(* TODO: just copy-pasted from V1Model Script file, put in V1Model Lib *)
val v_map_varnames =
 [“"b"”, “"b_temp"”, “"standard_metadata"”, “"parsedHdr"”, “"hdr"”, “"meta"”, “"checksum_error"”]
;

(* The field names from standard_metadata *)
val v_map_fieldnames = map (fst o pairSyntax.dest_pair) $ fst $ listSyntax.dest_list p4_v1modelLib.v1model_standard_metadata_zeroed_tm

val v1model_parser_state_names = [“""”, “"accept"”, “"reject"”]

(* TODO: Add all object and method names from ext_map *)
val v1model_ext_map_strings = get_ext_map_strings $ rhs $ concl $ EVAL p4_v1modelLib.v1model_ext_map

val v1model_dict =
 add_to_dict (v1model_init_vmapnames@v_map_varnames@v1model_varnames@v_map_fieldnames@v1model_parser_state_names@v1model_ext_map_strings) core_impl_dict;

val v1model_items = Redblackmap.listItems v1model_dict

val n_of_w:term * term -> int = wordsSyntax.uint_of_word o snd

val v1model_items_sorted = mlibUseful.sort (fn (a,b) => Int.compare (n_of_w a, n_of_w b)) v1model_items

val v1model_dict = listSyntax.mk_list (map mk_pair v1model_items_sorted, mk_prod (“:string”, “:word64”))
*)


(* Uses a dict of static, architecture-coded variable names. add_varnames_actx will pick
 * up the rest. Returns a tuple of a new dict and the actx'. *)
(* TODO: arch as datatype *)
fun transform_actx arch dict actx =
 let
  val dict' = rhs $ concl $ EVAL “add_varnames_actx ^dict ^actx”
  val (_, _, _, input_f, _, _, _, apply_table_f, _, _, _, _, _) = dest_actx actx

  val (input_f', dict''') =
   if arch = "v1model"
   then
    let
     (* input_f is v1model_input_f random_oracle n (param1, param2), where n is the
      * number of persistent extern objects *)
     val (param1, param2) = dest_pair $ snd $ dest_comb input_f
     val n = snd $ dest_comb $ fst $ dest_comb input_f
     (* TODO: Smart error handling *)
     val dict'' = rhs $ concl $ computeLib.RESTR_EVAL_CONV [“word”] “add_varnames_v ^dict' ^param1”
     val dict''' = rhs $ concl $ computeLib.RESTR_EVAL_CONV [“word”] “add_varnames_v ^dict'' ^param2”

     val param1' = dest_some $ rhs $ concl $ computeLib.RESTR_EVAL_CONV [“word”] “transform_v ^dict''' ^param1”
     val param2' = dest_some $ rhs $ concl $ computeLib.RESTR_EVAL_CONV [“word”] “transform_v ^dict''' ^param2”
    in
     (mk_comb (mk_comb (“v1model_input_f_cake”, n), mk_pair (param1', param2')),
      dict''')
    end
   else
    let
     (* The argument of ebpf_input_f is the number of persistent extern objects *)
     val n = snd $ dest_comb input_f
    in
     (mk_comb (“ebpf_input_f_cake”, n), dict')
    end
  val actx'_opt =
   if arch = "v1model"
   then rhs $ concl $ computeLib.RESTR_EVAL_CONV [“word”] “transform_actx ^dict''' ^actx”
   else rhs $ concl $ computeLib.RESTR_EVAL_CONV [“word”] “transform_ebpf_actx ^dict''' ^actx”

 in
  if is_some actx'_opt
  then
   if arch = "v1model"
   then
    let
     val (ab_list', pblock_map', ext_map', func_map') =
      case strip_pair $ dest_some actx'_opt of
         [a, b, c, d] => (a, b, c, d)
       | _ => raise Fail "Expected 4 components of transformed actx'"
     (* The fixed-function blocks of the CakeML-adjusted v1model, by block name.
      * Only the blocks used by the program's ab_list are in the dictionary *)
     val ffblocks =
      List.mapPartial
       (fn (name, ff) =>
         let val w_opt = rhs $ concl $ EVAL “ALOOKUP ^dict''' ^(stringSyntax.fromMLstring name)”
         in if is_some w_opt then SOME (mk_pair (dest_some w_opt, mk_comb (“ffblock_ff_cake:(v1model_ascope_cake -> v1model_ascope_cake option) -> v1model_ascope_cake ffblock_cake”, ff))) else NONE end)
       [("postparser", “v1model_postparser_cake”),
        ("preingress", “v1model_preingress_cake”),
        ("traffic_manager", “v1model_traffic_manager_cake”),
        ("next_copy", “v1model_next_copy_cake”)]
    in
     (dict''',
      list_mk_pair [
       “^ab_list':ab_list_cake”,
       “^pblock_map':pblock_map_cake”,
       mk_list (ffblocks, “:(identifier # v1model_ascope_cake ffblock_cake)”),
       “(^input_f'):v1model_ascope_cake input_f_cake”,
       “v1model_output_f_cake:v1model_ascope_cake output_f_cake”,
       “v1model_copyin_pbl_cake:v1model_ascope_cake copyin_pbl_cake”,
       “v1model_copyout_pbl_cake:v1model_ascope_cake copyout_pbl_cake”,
       if matching_optimization
       then “v1model_apply_table_f_cake_words:v1model_ascope_cake apply_table_f_cake”
       else “v1model_apply_table_f_cake:v1model_ascope_cake apply_table_f_cake”,
       “^ext_map':v1model_ascope_cake ext_map_cake”,
       “^func_map':func_map_cake”])
    end
   else
    let
     val (ab_list', pblock_map', ext_map', func_map') =
      case strip_pair $ dest_some actx'_opt of
         [a, b, c, d] => (a, b, c, d)
       | _ => raise Fail "Expected 4 components of transformed actx'"
    in
     (dict''',
      list_mk_pair [
       “^ab_list':ab_list_cake”,
       “^pblock_map':pblock_map_cake”,
       (* The parser_reject block of p4_ebpf is the identity here, as before *)
       (case rhs $ concl $ EVAL “ALOOKUP ^dict''' "parser_reject"” of
          w_opt => if is_some w_opt
                   then “[(^(dest_some w_opt), ffblock_ff_cake (\ascope. SOME ascope))]:ebpf_ascope_cake ffblock_map_cake”
                   else “[]:ebpf_ascope_cake ffblock_map_cake”),
       “(^input_f'):ebpf_ascope_cake input_f_cake”,
       “ebpf_output_f_cake:ebpf_ascope_cake output_f_cake”,
       “ebpf_copyin_pbl_cake:ebpf_ascope_cake copyin_pbl_cake”,
       “ebpf_copyout_pbl_cake:ebpf_ascope_cake copyout_pbl_cake”,
       if matching_optimization
       then “ebpf_apply_table_f_cake_words:ebpf_ascope_cake apply_table_f_cake”
       else “ebpf_apply_table_f_cake:ebpf_ascope_cake apply_table_f_cake”,
       “^ext_map':ebpf_ascope_cake ext_map_cake”,
       “^func_map':func_map_cake”])
    end
  else raise Fail "transform_actx failed to translate actx"
 end
;

(*
val match_fun = “(match_all_e_alt_cake
             (* 00001010.00000000.00000000.00000010 *)
            [s_sing_cake $ v_bit_cake ([F; F; F; F; T; F; T; F; F; F; F; F; F; F; F; F; F; F; F; F; F; F; F; F;
                              F; F; F; F; F; F; T; F],32)],4:num)”

is_match_all_e_alt_cake match_fun
*)

(* TODO: Make syntax file *)
(*
val (match_all_e_alt_cake_tm, mk_match_all_e_alt_cake, dest_match_all_e_alt_cake, is_match_all_e_alt_cake) =
  syntax_fns2 "p4_exec_sem_cake" "match_all_e_alt_cake";
*)
(*
val (match_all_e_alt_cake_words_tm, mk_match_all_e_alt_cake_words, dest_match_all_e_alt_cake_words, is_match_all_e_alt_cake_words) =
  syntax_fns2 "p4_cake_exec_sem" "match_all_e_alt_cake_words";

fun transform_match_fun dict match_fun =
 let
  val (f, prio) = dest_pair match_fun
 in
  if is_abs f
  then
   (* Transforms tables that use the old matching convention *)
   let
    val (t1, t2) = dest_abs f
    val t_name = fst $ dest_var t1
    val t1' = mk_var (t_name, “:e_cake list”)
    val (match_all, t3) = dest_comb t2
    val (zip, t4) = dest_comb t3
    val (map_tm, s_list) = dest_pair t4
    val map_tm' = “MAP v_cake_of_e_cake ^t1'”;
    val s'_list_opt = rhs $ concl $ EVAL “oFOLDR (transform_s ^dict) ^s_list”
   in
    if is_some s'_list_opt
    then mk_pair (mk_abs (t1', mk_comb (“match_all_cake”, mk_zip (map_tm', rhs $ concl $ EVAL “MAP FST ^(dest_some s'_list_opt)”))), prio)
    else raise Fail "transform_match_fun failed to translate set expression list"
   end
  else
   (* Transforms tables that use the match_all_e_alt definition as matching function *)
   let
    val s_list = snd $ dest_comb f
    val s'_list_opt = rhs $ concl $ EVAL “oFOLDR (transform_s ^dict) ^s_list”
   in
    if is_some s'_list_opt
    then mk_pair (mk_comb (match_all_e_alt_cake_words_tm, rhs $ concl $ EVAL “MAP FST ^(dest_some s'_list_opt)”), prio)
    else raise Fail "transform_match_fun failed to translate set expression list"
   end
 end
;

fun transform_match_fun' dict match_fun =
 let
  val (f, prio) = dest_pair match_fun
  val s_list = snd $ dest_comb f
  val s'_list_opt = rhs $ concl $ EVAL “oFOLDR (transform_s ^dict) ^s_list”
 in
  if is_some s'_list_opt
  then mk_pair (rhs $ concl $ EVAL “MAP FST ^(dest_some s'_list_opt)”, prio)
  else raise Fail "transform_match_fun' failed to translate set expression list"
 end
;

fun transform_entries dict [] = []
  | transform_entries dict (h::t) =
 let
  val (match_fun, action) = dest_pair h
  val (name, args) = dest_pair action
  val name'_opt = rhs $ concl $ EVAL “ALOOKUP ^dict ^name”
 in
  if is_some name'_opt
  then
   let
    val name' = dest_some name'_opt
    val argsl'_opt = rhs $ concl $ EVAL “transform_e ^dict (e_list ^args)”
   in
    if is_some argsl'_opt
    then
     let
      (* TODO: hack, make syntax function *)
      val args' = snd $ dest_comb $ dest_some argsl'_opt
      val res = transform_entries dict t
     in
      ((mk_pair (transform_match_fun' dict match_fun, mk_pair (name', args')) )::res)
     end
    else raise Fail "transform_entries failed to translate action arguments"
   end
  else raise Fail "transform_entries failed to translate action name (one or more action names could not be found in the dictionary)"
 end
;
*)
val (tbl_regular_cake_tm, mk_tbl_regular_cake, dest_tbl_regular_cake, is_tbl_regular_cake) =
  syntax_fns1 "p4_cake_arch" "tbl_regular_cake";

(*
val tbl = el 1 (fst $ dest_list ctrl);
val dict = dict'
*)
fun transform_tbl dict tbl =
 let
  val (name, entries) = dest_pair tbl
  val name'_opt = rhs $ concl $ EVAL “ALOOKUP ^dict ^name”
 in
  if is_some name'_opt
  then
   if p4_coreLib.is_tbl_regular entries
   then
    let
     val entries'_opt = rhs $ concl $ EVAL “transform_tbl_regular ^dict ^(p4_coreLib.dest_tbl_regular entries)”
    in
     if is_some entries'_opt
     then
      mk_pair (dest_some name'_opt, mk_tbl_regular_cake $ dest_some entries'_opt)
     else
      raise Fail "transform_tbl_regular failed"
    end
   else
    raise Fail "transform_tbl not yet supporting transformation of tbl_impl"
(* TODO:
    let
     val f = dest_tbl_impl entries
(* Implement:

 f:((v list -> (string # e_list)))

to

 f':(((word64 # word64) list -> (identifier # e_list_cake)))

Make new term:

(\ (str, e_l). (THE $ ALOOKUP ^dict str, THE $ transform_e_list ^dict e_l)) $ f $ (\v_l. THE $ v_list_to_word64s_list v_l)

However, this is a really dirty hack. Instead of using THE, it
would be ideal if you could change the function in tbl_impl to
return an option type: this would solve the issue.

 *)
    in
     mk_pair (dest_some name'_opt, mk_tbl_impl_cake f')
    end
*)
  else raise Fail "transform_tbl failed to translate table name (one or more table names could not be found in the dictionary)"
 end
;
fun transform_ctrl dict ctrl =
 mk_list (map (transform_tbl dict) (fst $ dest_list ctrl), “:(^identifier # tbl_cake)”)
;

(* TODO: Updated ctrl as argument, for now... *)
(*
val dict = v1model_dict;
val ctrl' = “[]:v1model_ctrl_cake”;
*)
fun transform_program dict arch actx astate =
 let
  (* HOL4P4.EXE initialises with zeroes (see README.md): whatever the initial state
   * takes from the random oracle, such as the initial contents of registers, it
   * takes from the all-false oracle *)
  val astate = Term.subst [mk_var ("random_oracle", “:num -> bool”) |-> “K F:num -> bool”] astate
  (* The values of the architectural variables, e.g. the headers of the eBPF model,
   * may contain names that the program does not mention *)
  val v_map = #3 $ p4Syntax.dest_ascope $ #4 $ dest_aenv $ #1 $ dest_astate astate
  val dict = rhs $ concl $ computeLib.RESTR_EVAL_CONV [“word”]
              “FOLDL (\d (x, v). add_varnames_v (add_string x d) v) ^dict ^v_map”
  val (dict', actx') = transform_actx arch dict actx
  val ctrl = #4 $ p4Syntax.dest_ascope $ #4 $ dest_aenv $ #1 $ dest_astate astate;
  (* The v1model control plane state also holds the multicast groups *)
  val ctrl = if pairSyntax.is_pair ctrl then fst $ pairSyntax.dest_pair ctrl else ctrl;
  val ctrl' = transform_ctrl dict' ctrl
  val astate'_opt =
   if arch = "v1model"
   then rhs $ concl $ EVAL “transform_astate ^dict' ^astate ^ctrl'”
   else rhs $ concl $ EVAL “transform_ebpf_astate ^dict' ^astate ^ctrl'”
 in
  if is_some astate'_opt
  then
   (dict', actx', dest_some $ astate'_opt)
  else raise Fail "transform_program failed to translate initial astate"
 end
;

end
