Theory p4_stmt_subject_reduction
Ancestors
  arithmetic list p4 p4_aux p4_e_subject_reduction p4_e_progress option ott pair rich_list alist
Libs
  simpLib

     

        
     
           
(*tactics*)

fun OPEN_V_TYP_TAC v_term =
(Q.PAT_X_ASSUM `v_typ v_term t bll` (fn thm => ASSUME_TAC (SIMP_RULE (srw_ss()) [Once v_typ_cases] thm)))

               
fun OPEN_EXP_RED_TAC exp_term =
(Q.PAT_X_ASSUM `e_red j scope scopest ^exp_term exp2 fr` (fn thm => ASSUME_TAC (SIMP_RULE (srw_ss()) [Once e_sem_cases] thm)))

fun OPEN_ANY_EXP_RED_TAC exp_term =
(Q.PAT_X_ASSUM `e_red c scope scopest exp_term exp2 fr` (fn thm => ASSUME_TAC (SIMP_RULE (srw_ss()) [Once e_sem_cases] thm)))

               
fun OPEN_EXP_TYP_TAC exp_term =
(Q.PAT_X_ASSUM ` e_typ (t1,t2) t ^exp_term ta bll` (fn thm => ASSUME_TAC (SIMP_RULE (srw_ss()) [Once e_typ_cases] thm)))


fun OPEN_ANY_EXP_TYP_TAC exp_term =
(Q.PAT_X_ASSUM ` e_typ (t1,t2) t exp_term ta bll` (fn thm => ASSUME_TAC (SIMP_RULE (srw_ss()) [Once e_typ_cases] thm)))

               
fun OPEN_STMT_TYP_TAC stmt_term =
(Q.PAT_X_ASSUM ` stmt_typ (t1,t2) q g ^stmt_term` (fn thm => ASSUME_TAC (SIMP_RULE (srw_ss()) [Once stmt_typ_cases] thm)))


fun OPEN_STMT_RED_TAC stm_term =
(Q.PAT_X_ASSUM `stmt_red ct (ab, gsl,[(fun,[^stm_term],gam)],st) stat`
 (fn thm => ASSUME_TAC (SIMP_RULE (srw_ss()) [Once stmt_sem_cases] thm)))

val OPEN_ANY_STMT_RED_TAC =
(Q.PAT_X_ASSUM `stmt_red ct (ab, gsl,[(fun,[stm_term],gam)],st) stat`
 (fn thm => ASSUME_TAC (SIMP_RULE (srw_ss()) [Once stmt_sem_cases] thm)))
 
fun OPEN_FRAME_TYP_TAC frame_term =
(Q.PAT_X_ASSUM ` frame_typ (t1,t2) a b h d ^frame_term` (fn thm => ASSUME_TAC (SIMP_RULE (srw_ss()) [Once frame_typ_cases] thm)))
   
fun OPEN_LVAL_TYP_TAC lval_term =
(Q.PAT_X_ASSUM `lval_typ (g1,q1) t (^lval_term) (tp)` (fn thm => ASSUME_TAC (SIMP_RULE (srw_ss()) [Once lval_typ_cases] thm)))



         


    
(* represent the definition of:
     ψlist_G  ψlist_local ⊢ Φ 
  is the programmable blocks names so it is the main  *)


(* here in t_scopes_consistent we need the same T_e as the caller, in the state's typing it should be the passed version *)
  
Definition res_frame_typ_def:
 res_frame_typ (order, f, (delta_g, delta_b, delta_x, delta_t)) Prs_n t_scope_list_g t_scope_list gscope framel func_map b_func_map t_scope_list_pre =
  ∀i. 0 <= i ∧ i < LENGTH framel ⇒
    ∃stmt_stack f_name local_scope_list passed_gscope passed_delta_b passed_delta_t passed_tslg.   
      EL i framel = (f_name,stmt_stack,local_scope_list) ∧
             order (order_elem_f f_name) (order_elem_f f) ∧ 
             t_passed_elem f_name delta_g delta_b delta_t t_scope_list_g = (SOME passed_delta_b,  SOME passed_delta_t , SOME passed_tslg) ∧
             scopes_to_pass f_name func_map b_func_map gscope = SOME passed_gscope ∧
             t_scopes_consistent (order, f, (delta_g, delta_b, delta_x, delta_t)) (t_scope_list_pre) (t_scope_list_g) (t_scope_list)  ∧               
             frame_typ (passed_tslg,t_scope_list) (order, f_name, (delta_g, passed_delta_b, delta_x, passed_delta_t))
                                                   Prs_n  passed_gscope local_scope_list stmt_stack
End





        
Definition sr_stmt_def:
 sr_stmt (stmt) (ty:'a itself) =
 ∀ stmtl ascope ascope' gscope gscope' (scopest:scope list) scopest' framel status status'
  t_scope_list t_scope_list_g T_e (c:'a ctx) order delta_g delta_b delta_t delta_x f Prs_n
  apply_table_f ext_map func_map b_func_map pars_map tbl_map.
      
       (c = ( apply_table_f , ext_map , func_map , b_func_map , pars_map , tbl_map ) ) ∧
                        
       (WT_c c order t_scope_list_g delta_g delta_b delta_x delta_t Prs_n) ∧
       (T_e = (order, f, (delta_g, delta_b, delta_x, delta_t))) ∧   
       (frame_typ  ( t_scope_list_g  ,  t_scope_list ) T_e Prs_n  gscope scopest [stmt] ) ∧
             
       (stmt_red c ( ascope ,  gscope  ,           [ (f, [stmt], scopest )] , status)
                   ( ascope',  gscope' , framel ++ [ (f, stmtl , scopest')] , status')) ⇒
        
       (∃ t_scope_list'.
          res_frame_typ T_e Prs_n t_scope_list_g t_scope_list' gscope framel func_map b_func_map t_scope_list) ∧
          
       (∃ t_scope_list''  .
          LENGTH t_scope_list'' = (LENGTH stmtl - LENGTH [stmt]) ∧
        frame_typ  ( t_scope_list_g  ,  t_scope_list''++t_scope_list ) T_e Prs_n  gscope' scopest' stmtl)
End



        

Definition fr_len_exp_def:
 fr_len_exp e (ty:'a itself) =
  ∀e' gscope (scopest:scope list) framel i_opt (c:'a ectx).
   e_red c gscope scopest e e' (framel, i_opt) ⇒
    ((LENGTH framel = 1 ∧ ∃f_called stmt_called copied_in_scope. framel = [(f_called,[stmt_called],copied_in_scope)]) ∨
    (LENGTH framel = 0))
End



Definition fr_len_exp_list_def:
 fr_len_exp_list (l : e list) (ty:'a itself) = 
  ∀(e : e). MEM e l ==> fr_len_exp (e) (ty:'a itself)
End


Definition fr_len_strexp_list_def:
 fr_len_strexp_list (l : (string#e) list) (ty:'a itself) =
  ∀ (e:e) . MEM e (SND (UNZIP l)) ==> fr_len_exp(e) (ty:'a itself)
End


Definition fr_len_strexp_tup_def:
 fr_len_strexp_tup (tup : (string#e)) (ty:'a itself) =
  fr_len_exp ((SND tup)) (ty:'a itself)
End



fun FR_LEN_IND_CASE exp =
 OPEN_EXP_RED_TAC (exp) >>
 gvs[] >>
 metis_tac[]
;
        
(* The expression reduction can create a frame of length 1 or nothing [] *)      
Theorem fr_len_from_e_theorem:
! (ty:'a itself) .
(!e. fr_len_exp e ty) /\
(! (l1: e list). fr_len_exp_list l1 ty) /\
(! (l2: (string#e) list) .  fr_len_strexp_list l2 ty) /\
(! tup. fr_len_strexp_tup tup ty)
Proof
STRIP_TAC >>   
Mutual.MUTUAL_INDUCT_TAC e_unred_index_mutual_induction >>
fs[fr_len_exp_def] >>
REPEAT STRIP_TAC >| [
 fs[Once e_sem_cases]
 ,
 fs[Once e_sem_cases]
 ,
 fs[Once e_sem_cases]
 ,
 FR_LEN_IND_CASE “e_acc e s”
 ,
 FR_LEN_IND_CASE “e_unop u e”
 ,
 FR_LEN_IND_CASE “e_cast c e”       
 ,       
 FR_LEN_IND_CASE “e_binop e b e'”
 ,
 FR_LEN_IND_CASE “e_concat e e'” 
 ,
 FR_LEN_IND_CASE “e_slice e e' e''” 
 ,
 FR_LEN_IND_CASE “e_index e e'”
 ,
 FR_LEN_IND_CASE “e_next e”
 ,
 OPEN_EXP_RED_TAC “e_call f l” >>
 gvs[fr_len_exp_list_def] >>

 IMP_RES_TAC unred_arg_index_in_range >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [`EL i (MAP (λ(e_,e'_,x_,d_). e_) (e_e'_x_d_list : (e # e # string # d) list)) `])) >>

 gvs[EL_MEM] >>
 fs[fr_len_exp_def] >>      
 RES_TAC >>
 gvs[] >>
 (* Header stack element *)
 ‘MEM (EL i (MAP (λ(e_,e'_,x_,d_). e_) e_e'_x_d_list)) (MAP (λ(e_,e'_,x_,d_). e_) e_e'_x_d_list)’ by simp[EL_MEM] >>
 RES_TAC >>
 gvs[]
 ,
 FR_LEN_IND_CASE “(e_select e l s)” 
 ,
 OPEN_EXP_RED_TAC “(e_struct l2)” >>
 gvs[] >>
 gvs[fr_len_strexp_list_def] >>

 IMP_RES_TAC unred_mem_index_in_range >>

 subgoal `fr_len_exp (EL i (MAP (λ(f_,e_,e'_). e_) f_e_e'_list)) ty ` >-
   (FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
    [`EL i (MAP (λ(f_,e_,e'_). e_) (f_e_e'_list : (string # e # e) list)) `])) >>

    IMP_RES_TAC EL_MEM >>
    IMP_RES_TAC mem_el_map2 >>
    gvs[] ) >>
            
 fs[fr_len_exp_def] >>      
 RES_TAC >>
 gvs[]       
 ,

 OPEN_EXP_RED_TAC “(e_header b l2)” >>
 gvs[fr_len_strexp_list_def] >>

 IMP_RES_TAC unred_mem_index_in_range >>


 subgoal `fr_len_exp (EL i (MAP (λ(f_,e_,e'_). e_) f_e_e'_list)) ty ` >-
  (FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
   [`EL i (MAP (λ(f_,e_,e'_). e_) (f_e_e'_list : (string # e # e) list)) `])) >>

   IMP_RES_TAC EL_MEM >>
   IMP_RES_TAC mem_el_map2 >>
   gvs[] ) >>
            
 fs[fr_len_exp_def] >>      
 RES_TAC >>
 gvs[]
 ,
 fs[Once e_sem_cases]
 ,
 fs[fr_len_exp_list_def]
 ,

 fs[fr_len_exp_list_def] >>
 REPEAT STRIP_TAC >>
 gvs[] >>
 gvs[fr_len_exp_def] >>
 rfs[]
 ,
 fs[fr_len_strexp_list_def]
 ,
 fs[fr_len_strexp_list_def, fr_len_strexp_tup_def] >>
 REPEAT STRIP_TAC >>
 PairCases_on ‘tup’ >> gvs[] >> gvs[]
 ,
 fs[fr_len_strexp_tup_def, fr_len_exp_def] >>
 gvs[]
]   
QED


fun FR_LEN_STMT_IND_CASE stm =
 OPEN_STMT_RED_TAC stm >>
 gvs[] >>
 ASSUME_TAC fr_len_from_e_theorem >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`])) >>
 LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`e`])) >>
 fs[fr_len_exp_def] >> gvs[] >>
 RES_TAC >> gvs[]
;

(* the statement reduction can create a framel of length 1 or 0 *)
Theorem fr_len_from_a_frame_theorem:
  ∀ stmt stmtl ascope ascope' gscope gscope' scopest scopest' f c status status' framel.
(stmt_red c ( ascope ,  gscope  , [ (f, [stmt], scopest )]            , status)
            ( ascope',  gscope' , framel ++ [ (f, stmtl , scopest')] , status')) ⇒
      ((LENGTH framel = 1 ∧ ∃f_called stmt_called copied_in_scope. framel = [(f_called,[stmt_called],copied_in_scope)]) ∨ (LENGTH framel = 0))  
Proof
Induct >>
REPEAT GEN_TAC >>
STRIP_TAC >| [
 fs[Once stmt_sem_cases]
 ,
 FR_LEN_STMT_IND_CASE “stmt_ass l e” >>
 (* Header stack element *)
 ASSUME_TAC fr_len_from_e_theorem >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`])) >>
 fs[fr_len_exp_def] >>
 RES_TAC >>
 gvs[]
 ,
 FR_LEN_STMT_IND_CASE “stmt_cond e stmt stmt'” 
 ,
 FR_LEN_STMT_IND_CASE “stmt_block l stmt”
 ,
 FR_LEN_STMT_IND_CASE “stmt_ret e” 
 ,
 OPEN_STMT_RED_TAC “stmt_seq stmt stmt'” >>
 gvs[] >>
 RES_TAC >>
 gvs[]
 ,
 FR_LEN_STMT_IND_CASE “stmt_trans e” 
 ,
 OPEN_STMT_RED_TAC “stmt_app s l” >>
 gvs[] >>
 ASSUME_TAC fr_len_from_e_theorem >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`])) >>
 fs[fr_len_exp_def] >> gvs[] >>
 RES_TAC >> gvs[]
 ,
 fs[Once stmt_sem_cases]
 ]        
QED

      
(* NOTE that in the res_frame, we take the previous T_e to calculate the new T_e *)
Theorem frame_typ_imp_res_frame_single[local]:
∀  Prs_n gscope t_scope_list_g t_scope_list_fr f_called copied_in_scope
       stmt_called func_map b_func_map passed_gscope passed_delta_b
       passed_delta_t passed_tslg order delta_g delta_b delta_x delta_t f t_scope_list.
      order (order_elem_f f_called) (order_elem_f f) ∧        
scopes_to_pass f_called func_map b_func_map gscope =
        SOME passed_gscope ∧        
t_passed_elem f_called delta_g delta_b delta_t t_scope_list_g =
        (SOME passed_delta_b,SOME passed_delta_t,SOME passed_tslg) ∧
frame_typ (passed_tslg,t_scope_list_fr)
          (order,f_called,delta_g,passed_delta_b,delta_x,passed_delta_t)
          Prs_n passed_gscope copied_in_scope [stmt_called] ∧
t_scopes_consistent (order,f,delta_g,delta_b,delta_x,delta_t)
          t_scope_list t_scope_list_g t_scope_list_fr

      ⇒
                
res_frame_typ (order,f,delta_g,delta_b,delta_x,delta_t) Prs_n t_scope_list_g t_scope_list_fr gscope
          [(f_called,[stmt_called],copied_in_scope)] func_map b_func_map t_scope_list
Proof
fs[res_frame_typ_def] >>
REPEAT STRIP_TAC >>
‘i=0’ by fs[] >>       
fs[Once EL] >>
Q.EXISTS_TAC ‘Prs_n’ >>              
gvs[]
QED

      




Theorem fr_len_from_a_stmtl_theorem:
  ∀ stmtl stmtl' ascope ascope' gscope gscope' scopest scopest' f c status status' framel.
(stmt_red c ( ascope ,  gscope  , [ (f, stmtl, scopest )]            , status)
            ( ascope',  gscope' , framel ++ [ (f, stmtl' , scopest')] , status')) ⇒
      ((LENGTH framel = 1 ∧ ∃f_called stmt_called copied_in_scope. framel = [(f_called,[stmt_called],copied_in_scope)]) ∨ (LENGTH framel = 0))  
Proof
Cases >>
REPEAT GEN_TAC >-
gvs[Once stmt_sem_cases] >>
REPEAT STRIP_TAC >>
gvs[Once stmt_sem_cases] >>
IMP_RES_TAC fr_len_from_a_frame_theorem >> gvs[]>>

ASSUME_TAC fr_len_from_e_theorem >>
FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`])) >>
LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`e`])) >>                  
fs[fr_len_exp_def] >> gvs[] >>
RES_TAC >> gvs[] >>

(*case stmt apply e*)

ASSUME_TAC fr_len_from_e_theorem >>
FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`])) >>
LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`(EL i (MAP (λ(e_,e'_). e_) (e_e'_list: (e # e) list)))`])) >>                  
fs[fr_len_exp_def] >> gvs[] >>
RES_TAC >> gvs[]   
QED





        
 fun OPEN_FRAME_TYP_TAC frame_term =
(Q.PAT_X_ASSUM ` frame_typ (t1,t2) a b h d ^frame_term` (fn thm => ASSUME_TAC (SIMP_RULE (srw_ss()) [Once frame_typ_cases] thm)))       


fun EXP_IS_WT_IN_FRAME_TAC frm = OPEN_FRAME_TYP_TAC frm >>
                               fs[stmtl_typ_cases, type_ith_stmt_def] >>
                               gvs[] >>
                               rfs[Once stmt_typ_cases]      


fun ASSUME_SR_EXP_FOR e =  ASSUME_TAC SR_e >>
                           FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`])) >>
                           PAT_ASSUM ``∀e. sr_exp e ty`` ( STRIP_ASSUME_TAC o (Q.SPECL [e])) >>
                           fs[sr_exp_def]

(*
(‘e''’,‘(t_tau tau')’,‘b’)
*)        
fun INST_SR_EXP_FOR (e', tau, b) = FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [e', ‘gscope’, ‘scopest’,
                          ‘[(f_called,[stmt_called],copied_in_scope)]’, ‘i_opt’, ‘t_scope_list’, ‘t_scope_list_g’,
                          tau,b, ‘order’,‘delta_g’,‘delta_b’, ‘delta_t’,‘delta_x’,‘f’,‘f_called’,
                          ‘stmt_called’,‘copied_in_scope’, ‘Prs_n’ ,‘apply_table_f’, ‘ext_map’, ‘func_map’, ‘b_func_map’,
                          ‘pars_map’, ‘tbl_map'’, ‘get_oracle_index ascope’, ‘random_oracle’])) >>
                          gvs[]
                                                               



                                                               
(* Replacing the unreduced stack index of an l-value preserves the type *)
Theorem lval_update_index_typed:
!lval e'' t_scopes_tup T_e t.
lval_unred_index lval = SOME e'' /\
lval_typ t_scopes_tup T_e lval t ==>
?w b''. e_typ t_scopes_tup T_e e'' (t_tau (tau_bit w)) b'' /\
 !e''' b'''. e_typ t_scopes_tup T_e e''' (t_tau (tau_bit w)) b''' ==>
  lval_typ t_scopes_tup T_e (lval_update_index lval e''') t
Proof
Induct >> (
 rpt strip_tac >>
 gvs[lval_unred_index_def]
) >> (
 qpat_x_assum ‘lval_typ _ _ _ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [Once lval_typ_cases]) >>
 gvs[AllCaseEqs(), lval_update_index_def]
) >~ [‘~is_const e’] >- (
 first_assum $ irule_at Any >>
 rpt strip_tac >>
 simp[Once lval_typ_cases] >>
 metis_tac[]
) >~ [‘lval_to_e’] >- (
 (* The index of hs.next is a call of next_index on hs *)
 drule lval_to_e_typed >>
 strip_tac >>
 drule_all stack_index_ext_typed_call >>
 strip_tac >>
 qexistsl_tac [‘w'’, ‘F’] >>
 rpt strip_tac >>
 simp[Once lval_typ_cases, clause_name_def] >>
 metis_tac[]
) >> (
 first_x_assum drule >>
 strip_tac >>
 first_assum $ irule_at Any >>
 rpt strip_tac >>
 simp[Once lval_typ_cases] >>
 metis_tac[]
)
QED

(* here we know that also the frame we create and trying to type is empty*)
Theorem SR_stmt_newframe[local]:
∀ stmt stmtl ascope ascope' gscope gscope' (scopest:scope list) scopest' framel status status' t_scope_list t_scope_list_g T_e
   (c:'a ctx) order delta_g delta_b delta_t delta_x f Prs_n apply_table_f ext_map func_map b_func_map pars_map tbl_map.
      
       (c = ( apply_table_f , ext_map , func_map , b_func_map , pars_map , tbl_map ) ) ∧
       (WT_c c order t_scope_list_g delta_g delta_b delta_x delta_t Prs_n) ∧
       (T_e = (order, f, (delta_g, delta_b, delta_x, delta_t))) ∧   
       (frame_typ  ( t_scope_list_g  ,  t_scope_list ) T_e Prs_n  gscope scopest [stmt] ) ∧
       (stmt_red c ( ascope ,  gscope  ,           [ (f, [stmt], scopest )] , status)
                   ( ascope',  gscope' , framel ++ [ (f, stmtl , scopest')] , status')) ⇒
       (∃ t_scope_list'. res_frame_typ (order,f,(delta_g, delta_b, delta_x, delta_t)) Prs_n t_scope_list_g t_scope_list' gscope framel func_map b_func_map t_scope_list)
Proof
Induct >>
REPEAT STRIP_TAC >| [
 fs[Once stmt_sem_cases]
 ,
 (** assignment case **)   
 (* we know that the length of the frame framel is either 0 or one from :*)
 IMP_RES_TAC fr_len_from_a_frame_theorem >| [
   (* if 1, then we also know that e made a reduction*)
   OPEN_ANY_STMT_RED_TAC >>
   gvs[get_ectx_def] >- (
    (* Header stack element *)
    EXP_IS_WT_IN_FRAME_TAC “[stmt_ass l e]” >>
    gvs[lval_unred_index_def] >>
    drule_all lval_update_index_typed >>
    strip_tac >>
    ASSUME_SR_EXP_FOR ‘e''’ >>
    imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
    qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
    INST_SR_EXP_FOR (‘e'''’,‘t_tau (tau_bit w)’,‘b''’) >>
    gvs[type_frame_tsl_def] >>
    qexistsl_tac [‘t_scope_list_fr’] >>
    drule frame_typ_imp_res_frame_single >>
    gvs[]
   ) >>
        
   (* we also know that e is well typed from frame typ *)  
   EXP_IS_WT_IN_FRAME_TAC “[stmt_ass l e]” >>
            
   (* from sr we know that this frame is well typed, we need to know the
      typing scope for the body *)    
   ASSUME_SR_EXP_FOR ‘e’ >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   INST_SR_EXP_FOR (‘e''’,‘(t_tau tau')’,‘b’) >>
   gvs[type_frame_tsl_def] >>
                   
   qexistsl_tac [‘t_scope_list_fr’] >>
   drule  frame_typ_imp_res_frame_single >> gvs[]
   ,
   fs[res_frame_typ_def]
   ]
 ,
 (* condition case *)
 schneiderUtils.POP_NO_TAC 5 >>
 schneiderUtils.POP_NO_TAC 5 >>                             
 IMP_RES_TAC fr_len_from_a_frame_theorem >|[      
   OPEN_ANY_STMT_RED_TAC >>
   gvs[] >>
   EXP_IS_WT_IN_FRAME_TAC “[stmt_cond e stmt stmt']” >>     
            
   ASSUME_SR_EXP_FOR ‘e’ >>
   INST_SR_EXP_FOR (‘e''’,‘(t_tau tau_bool)’,‘b’) >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   gvs[type_frame_tsl_def, get_ectx_def] >>
                     
   qexistsl_tac [‘t_scope_list_fr’] >>
   drule frame_typ_imp_res_frame_single >> gvs[]                 
   ,
   fs[res_frame_typ_def]
   ]
 ,
 (* stmt_block can never create a frame *)
 OPEN_ANY_STMT_RED_TAC >>
 gvs[] >>
 fs[res_frame_typ_def]      
 ,
 (* return *)
 IMP_RES_TAC fr_len_from_a_frame_theorem >|[      
   OPEN_ANY_STMT_RED_TAC >>
   gvs[] >>  
   EXP_IS_WT_IN_FRAME_TAC “[stmt_ret e]” >>     
   
   ASSUME_SR_EXP_FOR ‘e’ >>
   INST_SR_EXP_FOR (‘e''’,‘(t_tau tau')’,‘b’) >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>   
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   gvs[type_frame_tsl_def, get_ectx_def] >>
                           
   qexistsl_tac [‘t_scope_list_fr’] >>
   drule frame_typ_imp_res_frame_single >> gvs[]                 
   ,
   fs[res_frame_typ_def]
   ]
 ,
 (* only seq 1 create a frame *)
 schneiderUtils.POP_NO_TAC 5 >>   
 IMP_RES_TAC fr_len_from_a_frame_theorem >| [
   OPEN_ANY_STMT_RED_TAC >>
   gvs[] >>
                 
   (* we know that [stmt] is well typed from frame_typ*)
   subgoal ‘frame_typ (t_scope_list_g,t_scope_list)
            (order,f,delta_g,delta_b,delta_x,delta_t) Prs_n  gscope scopest [stmt]’ >-
     ( OPEN_FRAME_TYP_TAC “[stmt_seq stmt stmt']” >>
       SIMP_TAC list_ss [Once frame_typ_cases] >>

       fs[stmtl_typ_cases, type_ith_stmt_def] >>
       gvs[] >>

       OPEN_STMT_TYP_TAC “stmt_seq stmt stmt'” >>
       gvs[] >>
                        
       qexistsl_tac [‘tau_x_d_list’,‘tau’] >> gvs[] >>
       REPEAT STRIP_TAC >> gvs[] >>            
       REPEAT STRIP_TAC >>             
       ‘i=0’ by fs[] >>       
       fs[Once EL]  ) >>

   qpat_x_assum ‘!stmtl'. _’ (fn thm => irule thm) >>
   gvs[] >>
   metis_tac[]        
   ,
   fs[res_frame_typ_def]                
   ]

 ,
 (** statement trans **)
 IMP_RES_TAC fr_len_from_a_frame_theorem >| [
   OPEN_ANY_STMT_RED_TAC >> gvs[] >>
   EXP_IS_WT_IN_FRAME_TAC “[stmt_trans e]” >>
   ASSUME_SR_EXP_FOR ‘e’ >>
   INST_SR_EXP_FOR (‘e''’,‘t_string_names_a x_list’,‘b’) >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   gvs[type_frame_tsl_def, get_ectx_def] >>
   qexistsl_tac [‘t_scope_list_fr’] >>
   drule frame_typ_imp_res_frame_single >> gvs[]
   ,
   fs[res_frame_typ_def]
  ]
 ,
 (* statement apply s l *)
 IMP_RES_TAC fr_len_from_a_frame_theorem >| [
   OPEN_ANY_STMT_RED_TAC >>
   gvs[] >>
   EXP_IS_WT_IN_FRAME_TAC “[stmt_app s l]” >>

   (* we know that i is indeed less than the list *)
   subgoal ‘i < LENGTH e_tau_b_list’ >- (
        IMP_RES_TAC index_not_const_in_range >> 
         gvs[LIST_EQ_REWRITE] )>>

   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`i`])) >>
   gvs[] >>
        
   ASSUME_SR_EXP_FOR ‘(EL i (MAP (λ(e_,e'_). e_) (e_e'_list : (e # e) list)))’ >>
   INST_SR_EXP_FOR (‘e'’,‘(t_tau (EL i (MAP (λ(e_,tau_,b_). tau_) (e_tau_b_list: (e # tau # bool) list))))’,
                   ‘(EL i (MAP (λ(e_,tau_,b_). b_) (e_tau_b_list : (e # tau # bool) list)))’) >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   gvs[type_frame_tsl_def, get_ectx_def] >> 
   qexistsl_tac [‘t_scope_list_fr’] >>
   drule frame_typ_imp_res_frame_single >> gvs[]
   ,
   fs[res_frame_typ_def]
   ]
 ,
 (* statement extern would never create a frame *)
 OPEN_ANY_STMT_RED_TAC >>
 gvs[] >>
 fs[res_frame_typ_def]   
  ]
QED





Theorem tsl_singletone_exists[local]:
∀ scopest ts .        
 type_scopes_list scopest [ts] ⇒
 (LENGTH scopest = 1 ∧ ∃ sc . scopest  = [sc] ∧
 type_scopes_list [sc] [ts] )
Proof
REPEAT GEN_TAC >>
 STRIP_TAC >>
           
 IMP_RES_TAC type_scopes_list_LENGTH >>
 ‘LENGTH [ts] = 1’ by fs[] >>
 gvs[] >>

 fs[type_scopes_list_def] >>
 gvs[similarl_def]
QED
        



Theorem similar_normalize2[local]:
∀ R l l' h h'.
       similar R (h::l) (h'::l') ⇔
       similar R [h] [h'] ∧
       similar R l l'
Proof
REPEAT STRIP_TAC >>
fs[similar_def]
QED



Theorem similar_ext_out_scope_lemma[local]:
∀ sc sc' varnl varnl' tl.
similar (λsi so. SND si = SND so) sc sc' ∧
similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) sc' (ZIP (varnl,tl)) ∧
similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) sc (ZIP (varnl',tl)) ⇒
similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) sc' (ZIP (varnl',tl))
Proof
reverse (               
Induct_on ‘sc’ >>
Induct_on ‘sc'’ >>
Induct_on ‘tl’ >>
Induct_on ‘varnl’ >>
Induct_on ‘varnl'’ >>
REPEAT STRIP_TAC) >-
 (
 SIMP_TAC list_ss [Once similar_normalize2] >> gvs[] >> CONJ_TAC >| [
     (*head case*)
     gvs[Once similar_normalize2] >>
     PairCases_on ‘h'’ >>
     PairCases_on ‘h''''’ >>
     gvs[similar_def]                                 
     ,
     (*IH case*)
     rfs[Once similar_normalize2] >> 
     RES_TAC
   ]
 ) >>

srw_tac [][ZIP, ZIP_def] >>       
gvs[similar_def] >>
 TRY (PairCases_on ‘h’) >>
 TRY (PairCases_on ‘h'’) >>
 TRY(PairCases_on ‘y’) >>
 fsrw_tac [][LENGTH_ZIP_MIN] >>
 rfs[ZIP_def]
QED

                                        

Theorem similar_ext_out_scope_lemma2[local]:
∀ sc sc' varnl varnl' tl.
similar (λsi so. SND si = SND so ∧ SND si = NONE) sc sc' ∧
similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) sc' (ZIP (varnl,tl)) ∧
similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) sc (ZIP (varnl',tl)) ⇒
similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) sc' (ZIP (varnl',tl))
Proof
reverse (               
Induct_on ‘sc’ >>
Induct_on ‘sc'’ >>
Induct_on ‘tl’ >>
Induct_on ‘varnl’ >>
Induct_on ‘varnl'’ >>
REPEAT STRIP_TAC) >-
 (
 SIMP_TAC list_ss [Once similar_normalize2] >> gvs[] >> CONJ_TAC >| [
     (*head case*)
     gvs[Once similar_normalize2] >>
     PairCases_on ‘h'’ >>
     PairCases_on ‘h''''’ >>
     gvs[similar_def]                                 
     ,
     (*IH case*)
     rfs[Once similar_normalize2] >> 
     RES_TAC
   ]
 ) >>

srw_tac [][ZIP, ZIP_def] >>       
gvs[similar_def] >>
 TRY (PairCases_on ‘h’) >>
 TRY (PairCases_on ‘h'’) >>
 TRY(PairCases_on ‘y’) >>
 fsrw_tac [][LENGTH_ZIP_MIN] >>
 rfs[ZIP_def]
QED
        


           

Theorem typ_ext_out_scope_lemma[local]:
∀ sc sc' tl varnl varnl'.
ext_sc_same_as_input [sc] [sc'] ∧
type_scopes_list [sc'] [ZIP (varnl, tl)] ∧
type_scopes_list [sc]  [ZIP(varnl', tl)] ⇒
type_scopes_list [sc'] [ZIP(varnl', tl)]
Proof
REPEAT STRIP_TAC >>
gvs[ext_sc_same_as_input_def] >>
gvs[type_scopes_list_def] >>
gvs[similarl_def] >>
IMP_RES_TAC similar_ext_out_scope_lemma
QED


Theorem ext_sc_same_as_input_LENGTH[local]:
∀ scopest tsl .
ext_sc_same_as_input scopest tsl ⇒
LENGTH scopest =  LENGTH tsl
Proof
gvs[ext_sc_same_as_input_def] >>
fs[type_scopes_list_def, similarl_def, similar_def] >>
REPEAT STRIP_TAC >>
IMP_RES_TAC LIST_REL_LENGTH
QED


Theorem LOL_ext_sc_same_as_input[local]:
∀ sc outsc tsc'  tsc lol.        
  ext_sc_same_as_input [outsc] [sc] ∧
  MAP (λx. SND (SND x)) tsc' = lol ∧
type_scopes_list [sc] [tsc'] ∧
type_scopes_list [outsc] [tsc] ⇒
MAP (λx. SND (SND x)) tsc = lol
Proof
gvs[type_scopes_list_def]>>
gvs[ext_sc_same_as_input_def] >>
gvs[similarl_def] >>

reverse (                  
Induct_on ‘sc’ >>
Induct_on ‘outsc’ >>
Induct_on ‘tsc'’ >>
Induct_on ‘tsc’) >- (
  REPEAT STRIP_TAC >>
  PairCases_on ‘h’ >>
  PairCases_on ‘h'’ >> 
  PairCases_on ‘h''’ >> 
  PairCases_on ‘h'''’ >> 
  gvs[] >>
  gvs[similar_def] >>
METIS_TAC []) >>
gvs[similar_def]
QED





Theorem map_lemma_local_tmp[local]:
∀ txdl lol .
MAP (λx. SND (SND x))
          (ZIP
             (mk_varn (MAP (λx. FST (SND x)) txdl),
              ZIP (MAP FST txdl,MAP (λtxd. lol) txdl))) =
        MAP (λtxd. lol) txdl
Proof
Induct >>
REPEAT STRIP_TAC >>
gvs[mk_varn_def]
QED











        

        
Theorem typ_scope_list_ext_out_scope_lemma[local]:
∀ f apply_table_f ext_map func_map b_func_map pars_map tbl_map set_oracle_index get_oracle_index random_oracle
    order tslg delta_g delta_b delta_x ascope ascope'
          gscope scopest  scopest' v ext_fun tsl tau txdl delta_t Prs_n.
          
WT_c (apply_table_f,ext_map,func_map,b_func_map,pars_map,tbl_map,get_oracle_index,set_oracle_index,random_oracle)
     order tslg delta_g delta_b delta_x delta_t Prs_n ∧
SOME (txdl,tau) = t_lookup_funn f delta_g delta_b delta_x ∧
args_t_same (MAP FST txdl) tsl ∧    
type_scopes_list scopest tsl ∧
type_scopes_list gscope tslg ∧
star_not_in_sl scopest ∧
SOME ext_fun = lookup_ext_fun f ext_map ∧
SOME (ascope',scopest',v) = ext_fun (ascope,gscope,scopest) ⇒
   (type_scopes_list scopest' tsl ∧ star_not_in_sl scopest')
Proof
Cases_on ‘f’ >>
fs[lookup_ext_fun_def] >>
REPEAT GEN_TAC >>
STRIP_TAC  >| [
    (* we know that the length of scopest is one,*)
    (* and if the length is one, we know that there exists only one element there via *)
    (*inst*)

 Cases_on ‘ALOOKUP ext_map s’ >> gvs[] >>
 PairCases_on ‘x’ >> gvs[] >>
 Cases_on ‘x0’ >> gvs[] >>
 PairCases_on ‘x’ >> gvs[] >>
        
 fs[WT_c_cases] >>
 fs[WTX_cases] >>
 fs[extern_map_IoE_typed_def] >>
                                
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`x0`, `s`, ‘ext_fun’,‘x1’])) >>
 gvs[] >>
      
                                    
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ascope`, `gscope`, ‘scopest’])) >>
 gvs[] >>

 Cases_on ‘ext_fun (ascope,gscope,scopest)’ >> gvs[] >>

 (* the output scope sc is only of length 1*)
 IMP_RES_TAC tsl_singletone_exists >>
 gvs[]
 ,
        
 (*ext methods *)
 Cases_on ‘ALOOKUP ext_map s’ >> gvs[] >>
 PairCases_on ‘x’ >> gvs[] >>
 Cases_on ‘ALOOKUP x1 s0’ >> gvs[] >>
 PairCases_on ‘x’ >> gvs[] >>
        
 fs[WT_c_cases] >>
 fs[WTX_cases] >>
 fs[extern_MoE_typed_def] >>
                                
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`x0'`, `s`, ‘s0’,‘x0’,‘x1’,‘ext_fun’])) >>
 gvs[] >>
      
                                    
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ascope`, `gscope`, ‘scopest’])) >>
 gvs[] >>
 Cases_on ‘ext_fun (ascope,gscope,scopest)’ >> gvs[]
  ]
QED
                



        



            

Theorem directionless_lval_f[local]:
∀ dl.
is_directionless (dl) ⇒ out_is_lval (dl) (MAP (λd. F) dl)
Proof
Induct >>
gvs[is_d_out_def, out_is_lval_def] >>                                     
REPEAT STRIP_TAC >>
fs[Once EL_compute] >> Cases_on ‘i=0’ >> gvs[EL_CONS] >| [
  Cases_on ‘h’ >> gvs[is_d_out_def, is_directionless_def]
  ,
  ‘is_directionless dl’ by fs[is_directionless_def] >>
  gvs[] >>
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘i - 1’])) >>          
  gvs[numeralTheory.numeral_pre, PRE_SUB1, PRE_SUC_EQ] >>
   Cases_on `i = 1` >>
   fs[] >>

   `~ (i ≤ 1)` by fs[] >>
  gvs[] >>
  fs[GSYM EL] >> fs[ADD1] (* TODO add this everywherre i needed to show something about the tail*) ]
QED



Theorem ALOOKUP_not_empty:
 ∀ l s t . ALOOKUP l s = SOME t ⇒
         l ≠ []
Proof
Induct >>
fs[]
QED

              


Theorem assign_to_null_same_lemma:
∀ scl scl' v .              
SOME scl' = assign (scl) v lval_null ⇔
scl' = scl
Proof        
gvs[assign_def]
QED



(*EVAL “oDROP 3 [a;b;c]”*)
(*EVAL “oTAKE 3 [a;b;c;d]”*)


Theorem oDROP_empty:        
∀l . oDROP (LENGTH l) l = SOME []
Proof                                 
Induct >>
gvs[oDROP_def]
QED



        
Theorem oDROP_is_not_empty:        
∀l l' h . ~ (oDROP (LENGTH l) (l++(h::l')) = SOME [])
Proof                                 
Induct >>
gvs[oDROP_def]
QED                               



Theorem oDROP_LENGTH_lemma1:                
∀ l1 l2 l3 .
SOME l3 = oDROP (LENGTH l1) (l1 ⧺ l2) ⇔
 l3 = l2
Proof
Induct_on ‘l1’ >>
fs[oDROP_def] >>
REPEAT STRIP_TAC >>
gvs[oDROP_empty, oDROP_is_not_empty]
QED        


Theorem oTAKE_is_not_empty:        
∀l l' h . ~ (oTAKE (LENGTH l) (l++l') = NONE)
Proof                                 
Induct >>
REPEAT STRIP_TAC >>
Cases_on ‘oTAKE (LENGTH l) (l ⧺ l')’ >>
gvs[oTAKE_def]
QED  

Theorem oTAKE_full:        
∀l . oTAKE (LENGTH l) l = SOME l
Proof                                 
Induct >>
gvs[oTAKE_def]
QED

           
Theorem oTAKE_LENGTH_lemma1:                
∀ l1 l2 l3 .
SOME l3 = oTAKE (LENGTH l1) (l1 ⧺ l2) ⇔
 l3 = l1
Proof
Induct_on ‘l1’ >>
fs[oTAKE_def] >>
REPEAT STRIP_TAC >>
Cases_on ‘oTAKE (LENGTH l1) (l1 ⧺ l2)’ >> gvs[] >>
gvs[oTAKE_full, oTAKE_is_not_empty] >>
METIS_TAC[]
QED            

        
Theorem assign_to_null_same_scl:
  ∀ scope_list scopest scopest' gscope gscope' v .
  LENGTH gscope = 2 ∧  
  SOME scope_list = assign (scopest ⧺ gscope) v lval_null ∧
  (SOME gscope',SOME scopest') = separate scope_list     
   ⇒
   gscope' = gscope ∧   scopest = scopest'   
Proof        
gvs[assign_def] >>
gvs[separate_def] >>
REPEAT GEN_TAC >>
REPEAT STRIP_TAC >>       
gvs[oDROP_LENGTH_lemma1] >>
gvs[oTAKE_LENGTH_lemma1]               
QED




(* A write through an out-of-bounds stack index leaves the scopes unchanged *)
Theorem assign_oob_same_scl[local]:
∀l scope_list scopest scopest' gscope gscope' v.
LENGTH gscope = 2 ∧
lval_oob (scopest ⧺ gscope) l ∧
SOME scope_list = assign (scopest ⧺ gscope) v l ∧
(SOME gscope',SOME scopest') = separate scope_list ⇒
gscope' = gscope ∧ scopest = scopest'
Proof
REPEAT GEN_TAC >>
STRIP_TAC >>
imp_res_tac lval_oob_assign >>
gvs[separate_def] >>
gvs[oDROP_LENGTH_lemma1] >>
gvs[oTAKE_LENGTH_lemma1]
QED

Theorem v_typ_always_lval:
∀ v tau b.
v_typ v tau  b ⇒ (b = F)
Proof
Mutual.MUTUAL_INDUCT_TAC v_mutual_induction >>
gvs[Once v_typ_cases, clause_name_def]
QED



Theorem find_topmost_map_not_none:
∀ sl varn i scope.
find_topmost_map sl varn = SOME (i,scope) ⇒
~(ALOOKUP scope varn = NONE)
Proof
Induct >>         
fs[find_topmost_map_def] >>
gvs[INDEX_FIND_def] >>
REPEAT STRIP_TAC >>
       
Cases_on ‘ALOOKUP h varn’ >> gvs[] >>
Cases_on ‘INDEX_FIND 1 (λsc. IS_SOME (ALOOKUP sc varn)) sl’ >> gvs[] >>
         
ASSUME_TAC (INST_TYPE [``:'a`` |-> ``:(varn#'a) list``] P_hold_on_next)  >>
LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`0`, `sl`, `(λsc. IS_SOME (ALOOKUP sc (varn)))`, `(i,scope)`])) >>
gvs[]            
QED      







val LUPDATE_abstract_def = Define ‘
 LUPDATE_abstract elem n l = ( TAKE n l ) ++ [elem] ++ ( DROP (SUC n) l) ’;

(*
EVAL “(AUPDATE [(1,a);(0,b)] ((0:num), c)) ”
*)

 
Theorem LUPDATE_eq: 
∀ l n elem . n < LENGTH l ⇒
             LUPDATE_abstract elem n l = LUPDATE elem n l
Proof                                                      
Induct >>
Induct_on ‘n’ >>
gvs[LUPDATE_def, LUPDATE_abstract_def]
QED



Theorem find_topmost_map_LENGTH:
∀ sl s scope i .
find_topmost_map sl s = SOME (i,scope) ⇒
i < LENGTH sl
Proof
rw[find_topmost_map_def] >>
Cases_on ‘INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc s)) sl’ >>
gvs[] >>
IMP_RES_TAC INDEX_FIND_EQ_SOME_0
QED




Theorem find_topmost_map_HD:
∀ sl scope s.  
     find_topmost_map (sl) s = SOME (0,scope) ⇒
     HD(sl)=scope
Proof
  rw[find_topmost_map_def] >>
  Cases_on ‘INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc s)) (sl)’ >>
  gvs[INDEX_FIND_EQ_SOME_0]
QED



Theorem DROP_1:
  ∀ l . DROP 1 l = TL l
Proof
Induct >> gvs[DROP_def]
QED        



           


Theorem map_tmp_lemma[local]:
∀ (l: (x#v#tau) list ) l' .       
MAP (λ(x_,v_,tau_). (x_,tau_)) l' = MAP (λ(x_,v_,tau_). (x_,tau_)) l
⇔
(MAP (λ(x_,v_,tau_). (x_)) l' = MAP (λ(x_,v_,tau_). (x_)) l
 ∧
MAP (λ(x_,v_,tau_). (tau_)) l' = MAP (λ(x_,v_,tau_). (tau_)) l
)
Proof
Induct_on `l` >>
Induct_on `l'` >>
FULL_SIMP_TAC list_ss [] >>
REPEAT STRIP_TAC>>
PairCases_on `h` >>
PairCases_on `h'` >>
REV_FULL_SIMP_TAC list_ss [] >>
METIS_TAC []
QED


        
(* this property is applied only on the base type. It does not include the parer names*)
Definition deter_v_typed_def:
deter_v_typed (v:v) (ty:'a itself) =
 ∀ tau tau'.           
v_typ v (t_tau tau) F  ∧
v_typ v (t_tau tau') F  ⇒
tau = tau'
End


Definition deter_svl_typed_def:
deter_svl_typed (svl: (string # v) list ) (ty:'a itself) =
   !  (v:v) . MEM v (SND (UNZIP svl)) ==> deter_v_typed (v) (ty:'a itself)
End

Definition deter_sv_tup_typed_def:
deter_sv_tup_typed (tup : (string#v) ) (ty:'a itself) =
     deter_v_typed ((SND tup)) (ty:'a itself)
End



Theorem EL_MEM_2[local]:
∀l x.
x < LENGTH l ⇒  
MEM (EL x (MAP (λ(a,b,c). a) l)) (MAP (λ(a,b,c). a) l) ∧
MEM (EL x (MAP (λ(a,b,c). b) l)) (MAP (λ(a,b,c). b) l) ∧
MEM (EL x (MAP (λ(a,b,c). c) l)) (MAP (λ(a,b,c). c) l)
Proof
REPEAT STRIP_TAC >>        
rfs[EL_MEM]
QED




        
Theorem v_typ_deter:
(! (ty:'a itself) .
(! v    . deter_v_typed v (ty:'a itself) ) /\
(! (svl). deter_svl_typed svl ty) /\
(! (sv) . deter_sv_tup_typed sv ty))  
Proof
  
STRIP_TAC >>
‘(∀v. deter_v_typed v ty) ∧ (∀svl. deter_svl_typed svl ty) ∧
 (∀sv. deter_sv_tup_typed sv ty) ∧ (∀vl. EVERY (λv. deter_v_typed v ty) vl)’ suffices_by simp[] >>
Mutual.MUTUAL_INDUCT_TAC v_mutual_induction >>
fs[deter_v_typed_def] >> 
REPEAT STRIP_TAC >| [
 (* all goals but not the struct and headers*)       
 fs[Once v_typ_cases]
 ,
 fs[Once v_typ_cases]
 ,
 fs[Once v_typ_cases]
 ,
 fs[Once v_typ_cases]
 ,
 (* headers and structs *)
 fs[Once v_typ_cases] >>
 TRY(OPEN_V_TYP_TAC “any v”) >>
 gvs[] >> 

 ‘LENGTH (MAP (λ(x_,v_,tau_). (x_,v_)) x_v_tau_list) =
  LENGTH (MAP (λ(x_,v_,tau_). (x_,v_)) x_v_tau_list') ’ by fs[LENGTH_MAP, MAP_EQ_EVERY2] >>
 gvs[] >>
 
 IMP_RES_TAC lemma_MAP5 >> gvs[] >>                   

 SIMP_TAC list_ss [map_tmp_lemma] >> gvs[] >>

 SIMP_TAC list_ss [LIST_EQ_REWRITE] >> gvs[] >>
 REPEAT STRIP_TAC >>     

 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`x`])) >> gvs[] >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`x`])) >> gvs[] >>

 fs[deter_svl_typed_def] >>
 gvs[UNZIP_rw] >>

 subgoal `deter_v_typed (EL x (MAP (λ(x_,v_,tau_). v_) x_v_tau_list')) ty ` >-
    (FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`(EL x (MAP (λ(x_,v_,tau_). v_) (x_v_tau_list' : (string # v # tau) list)))`])) >>
     rfs[EL_MEM] ) >>
 fs[deter_v_typed_def]
 ,
 (* headers and structs *)
 fs[Once v_typ_cases] >>
 TRY(OPEN_V_TYP_TAC “any v”) >>
 gvs[] >> 

 ‘LENGTH (MAP (λ(x_,v_,tau_). (x_,v_)) x_v_tau_list) =
  LENGTH (MAP (λ(x_,v_,tau_). (x_,v_)) x_v_tau_list') ’ by fs[LENGTH_MAP, MAP_EQ_EVERY2] >>
 gvs[] >>

 IMP_RES_TAC lemma_MAP5 >> gvs[] >>                   

 SIMP_TAC list_ss [map_tmp_lemma] >> gvs[] >>

 SIMP_TAC list_ss [LIST_EQ_REWRITE] >> gvs[] >>
 REPEAT STRIP_TAC >>     

  
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`x`])) >> gvs[] >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`x`])) >> gvs[] >>

 fs[deter_svl_typed_def] >>
 gvs[UNZIP_rw] >>


 subgoal `deter_v_typed (EL x (MAP (λ(x_,v_,tau_). v_) x_v_tau_list')) ty ` >-
   (FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL[`(EL x (MAP (λ(x_,v_,tau_). v_) (x_v_tau_list' : (string # v # tau) list)))`])) >>
    rfs[EL_MEM] ) >>
 fs[deter_v_typed_def]
 ,
 (* Header stack *)
 ntac 2 (OPEN_V_TYP_TAC “any v”) >>
 Cases_on ‘vl’ >> (
  gvs[]
 ) >>
 ntac 2 (first_x_assum (qspec_then ‘0’ assume_tac)) >>
 gvs[]
 ,
 fs[Once v_typ_cases]
 ,
 fs[Once v_typ_cases]
 ,

      (* properties implications *)  
 fs[Once deter_svl_typed_def, deter_sv_tup_typed_def, deter_v_typed_def] >>
 REPEAT STRIP_TAC >>
 gvs[] >> METIS_TAC []
 ,
 fs[Once deter_svl_typed_def, deter_sv_tup_typed_def, deter_v_typed_def] >>
 REPEAT STRIP_TAC >>
 gvs[] >> METIS_TAC []
 ,
 fs[Once deter_svl_typed_def, deter_sv_tup_typed_def, deter_v_typed_def] >>
 REPEAT STRIP_TAC >>
 gvs[] >> METIS_TAC []                         
]        
QED  
        



        

Theorem AFUPDKEY_in_scope_typed_verbose:        
∀ scl tl  v v' s x tau .
similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) scl tl  ∧
v_typ v (t_tau tau) F ∧
v_typ v' (t_tau tau) F ∧
ALOOKUP scl s = SOME (v',x) ⇒
similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2)
        (AFUPDKEY s (λold_v. (v,x)) scl) tl
Proof
Induct_on ‘tl’ >>
Induct_on ‘scl’ >>
gvs[] >>
REPEAT STRIP_TAC >| [
 fs[similar_def]
 ,  
 subgoal ‘∃ v'' t''. SOME (t'',v'') = ALOOKUP (h'::tl) (s) ∧ v_typ v' (t_tau t'') F’ >-
  (IMP_RES_TAC R_implies_ALOOKUP_scopes >>
   gvs[] >>           
   LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`s`, `(v',x)`])) >> gvs[] >> 
   PairCases_on ‘v''’ >> gvs[] >>
    srw_tac [SatisfySimps.SATISFY_ss][] ) >>

 gvs[] >>

(* we know that the types of v' are the same from *)
 subgoal ‘t'' = tau’ >- (
   ASSUME_TAC  v_typ_deter >>
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`])) >> gvs[] >>
   gvs[deter_v_typed_def] >>
   RES_TAC >> gvs[] ) >>

 rw[] >>

       
 PairCases_on ‘h'’ >> gvs[] >>
 PairCases_on ‘h’ >> gvs[] >>

 subgoal ‘h0=h'0’ >- ( fs[similar_def] >> gvs[] ) >>
 rw[] >>
             
 Cases_on ‘h'0 = s’ >> gvs[] >| [
 
   fs[AFUPDKEY_def] >>
   SIMP_TAC list_ss [Once similar_normalize2] >>
   CONJ_TAC >>

   IMP_RES_TAC similar_normalize2 >>
   gvs[] >>
   fs[similar_def] >> gvs[]
   ,
   IMP_RES_TAC similar_normalize2 >>
   ‘similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) (AFUPDKEY s (λold_v. (v,x)) scl) tl’ by RES_TAC >>
               
   fs[AFUPDKEY_def] >>
   SIMP_TAC list_ss [Once similar_normalize2] >>
   gvs[]       
  ]
] 
QED
  




Theorem type_scopes_list_single_detr:
∀ h h' h''.
 type_scopes_list [h''] [h] ∧
 type_scopes_list [h''] [h'] ⇒
 h = h'
Proof        

gvs[type_scopes_list_def, similarl_def] >>
Induct_on ‘h’ >>
Induct_on ‘h'’ >>
Induct_on ‘h''’ >>
REPEAT STRIP_TAC >>
gvs[similar_def] >>

PairCases_on ‘h'⁴'’ >>
PairCases_on ‘h'⁵'’ >>
PairCases_on ‘h'³'’ >>
gvs[] >>

ASSUME_TAC  v_typ_deter >>
FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`])) >> gvs[] >>
gvs[deter_v_typed_def] >>
METIS_TAC []
QED




Theorem type_scopes_list_detr:
∀ sl tscl tscl' .
 type_scopes_list sl tscl ∧
 type_scopes_list sl tscl' ==>
 tscl = tscl'
Proof                
     
Induct_on ‘sl’ >>
Induct_on ‘tscl’ >>
Induct_on ‘tscl'’ >>

REPEAT STRIP_TAC >>
IMP_RES_TAC type_scopes_list_LENGTH >>
gvs[] >>

‘type_scopes_list [h''] [h] ∧
 type_scopes_list [h''] [h'] ∧
 type_scopes_list sl tscl' ∧
 type_scopes_list sl tscl ’ by (IMP_RES_TAC type_scopes_list_normalize >> gvs[]) >>

METIS_TAC [type_scopes_list_single_detr]
QED





                                  
Theorem AFUPDKEY_in_scope_typed:   
∀ h' h v v' varn x tau . 
type_scopes_list [h'] [h] ∧
v_typ v (t_tau tau) F ∧
v_typ v' (t_tau tau) F ∧
ALOOKUP h' (varn) = SOME (v',x) ⇒
type_scopes_list [AFUPDKEY (varn) (λold_v. (v,x)) h'] [h]           
Proof
fs[type_scopes_list_def, similarl_def] >>
REPEAT STRIP_TAC >>
IMP_RES_TAC AFUPDKEY_in_scope_typed_verbose
QED



Theorem find_topmost_map_SUC:
∀ sl h varn n scope.
find_topmost_map (h::sl) (varn) = SOME (SUC n,scope) ==>
find_topmost_map sl (varn) = SOME (n,scope)
Proof
REPEAT STRIP_TAC >>                                       
fs[find_topmost_map_def] >>
fs[INDEX_FIND_def] >>
Cases_on ‘(ALOOKUP h varn)’ >> gvs[] >>

Cases_on ‘INDEX_FIND 1 (λsc. IS_SOME (ALOOKUP sc varn)) sl’ >>
Cases_on ‘INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc varn)) sl’ >>
gvs[] >>

IMP_RES_TAC P_NONE_hold >> gvs[] >>
PairCases_on ‘x'’ >> gvs[] >>
  
ASSUME_TAC (INST_TYPE [``:'a`` |-> ``:(varn#'a)list``] P_hold_on_next)  >>
LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`0`])) >> RES_TAC >>
gvs[GSYM ADD1] 
QED



Theorem lookup_same_in_topmost_lemma[local]:
∀ sl varn n scope v' x.      
find_topmost_map sl (varn) = SOME (n,scope) ∧
ALOOKUP scope (varn) = SOME (v',x) ⇒     
lookup_map sl (varn) = SOME (v',x)
Proof
REPEAT STRIP_TAC >>                                                                          
gvs[lookup_map_def] >>
gvs[topmost_map_def]
QED


                     
Theorem LOP_ALOOKUP_scopes:
! R v x t sc tc.
( similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) tc sc /\
(SOME v = ALOOKUP sc x)   /\
(SOME t = ALOOKUP tc x ) ) ==>
(SND v = SND t)
Proof

Induct_on `sc` >>
Induct_on `tc` >>

RW_TAC list_ss [similar_def] >>
rw[ALOOKUP_MEM] >>
gvs [ALOOKUP_def, ALOOKUP_MEM] >>

PairCases_on `h` >>
PairCases_on `h'` >>
gvs[similar_def] >>    
REPEAT (BasicProvers.FULL_CASE_TAC >> gvs[]) >>

LAST_X_ASSUM
( STRIP_ASSUME_TAC o (Q.SPECL [`v`,`x`,`t`, `tc`])) >>
fs[similar_def,LIST_REL_def]
QED



Theorem LOP_lookup_map_scopesl:
! R v x t scl tcl.
( similarl (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2)  tcl scl /\
(SOME v = lookup_map scl x)   /\
(SOME t = lookup_map tcl x ) ) ==>
(SND v = SND t)
Proof

fs[lookup_map_def] >>
REPEAT STRIP_TAC >>
REPEAT (BasicProvers.FULL_CASE_TAC >> gvs[]) >>

ASSUME_TAC (INST_TYPE [``:'a`` |-> ``:(v# 'b)``,
                       ``:'b`` |-> ``:(tau#'b)``] R_topmost_map_scopesl)  >>       
LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘(λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2)’, ‘x’,
                                          ‘x'’,‘x''’,‘scl’,‘tcl’ ])) >>
gvs[] >>
IMP_RES_TAC LOP_ALOOKUP_scopes >>
METIS_TAC []
QED



        


Theorem AFUPDKEY_in_scopelist_typed_verbose:
∀tsl v v' tau x varn  sl i scope lop.
  LENGTH tsl > 0 ∧
  type_scopes_list sl tsl ∧ v_typ v (t_tau tau) F ∧
  lookup_map sl varn = SOME (v',x) ∧
  lookup_map tsl varn = SOME (tau, lop) ∧
  find_topmost_map sl varn = SOME (i,scope) ∧
  v_typ v' (t_tau tau) F ∧ ALOOKUP scope varn = SOME (v',x) ∧
  i < LENGTH sl ⇒
  type_scopes_list (TAKE i sl ⧺ [AFUPDKEY varn (λold_v. (v,x)) scope] ⧺ DROP (SUC i) sl) tsl
Proof
Induct_on ‘sl’ >>
Induct_on ‘tsl’ >>

gvs[] >>
REPEAT STRIP_TAC >>
Cases_on ‘i’ >| [
 gvs[] >>
 IMP_RES_TAC find_topmost_map_HD >>   
 gvs[] >>

 SIMP_TAC list_ss [Once type_scopes_list_normalize] >>
 CONJ_TAC >| [
   ASSUME_TAC AFUPDKEY_in_scope_typed >>
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`h'`, `h`, `v`, `v'`, `varn`, ‘x’, ‘tau’])) >> gvs[] >>
   IMP_RES_TAC type_scopes_list_normalize >> rfs[]     
   ,
   IMP_RES_TAC type_scopes_list_normalize2 >>
   IMP_RES_TAC type_scopes_list_LENGTH   >>
   gvs[]            
  ]                 
 ,

 gvs[] >>
 SIMP_TAC list_ss [Once  type_scopes_list_normalize] >> CONJ_TAC >| [
   IMP_RES_TAC type_scopes_list_normalize2 >>
   gvs[]       
   ,
   LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`tsl`,‘v’,‘v'’,‘tau’,‘x’,‘varn’, ‘n’, ‘scope’, ‘lop’])) >> gvs[] >>     
      
   (* make many normalization functions to solve this one*)
   IMP_RES_TAC type_scopes_list_normalize2 >>
   gvs[] >>

   IMP_RES_TAC type_scopes_list_LENGTH   >>
   gvs[] >>
       
   IMP_RES_TAC find_topmost_map_SUC  >>  
   gvs[] >>
   IMP_RES_TAC lookup_same_in_topmost_lemma >>
   gvs[] >>

  
   ‘similarl (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) sl tsl’ by   gvs[type_scopes_list_def] >>

   drule (INST_TYPE [``:'a`` |-> ``:(v#lval option)``, ``:'b`` |-> ``:(tau#lval option)``] R_implies_lookup_map_scopesl)  >>
   gvs[] >> REPEAT STRIP_TAC >>
        
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘(tau,lop)’,‘varn’, ‘(v',x)’])) >> gvs[] >>     
   PairCases_on ‘v''’ >> gvs[] >>
   Cases_on ‘lookup_map tsl varn’ >> gvs[] >>

                 
   (* we know that the types of v' are the same from *)
   subgoal ‘v''0 = tau ∧ v''1 = lop’ >- (
     ASSUME_TAC  v_typ_deter >>
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`])) >> gvs[] >>
     gvs[deter_v_typed_def] >>
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘v'’, ‘v''0’, ‘tau’])) >> gvs[] >>
     gvs[type_scopes_list_def] >>              
     IMP_RES_TAC LOP_lookup_map_scopesl >>
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘varn’,‘ (v',v''1)’])) >> gvs[] ) >>

  rw[] >> gvs[]         
]]
QED


        









          

Theorem AFUPDKEY_in_scopelist_typed:            
∀tsl v v' tau x varn sl i scope x' lop.
  type_scopes_list sl tsl ∧ v_typ v (t_tau tau) F ∧
  lookup_map sl (varn) = SOME (v',x) ∧
  lookup_map tsl (varn) = SOME (tau,lop) ∧
  find_topmost_map sl (varn) = SOME (i,scope) ∧
  v_typ v' (t_tau tau) F ∧ ALOOKUP scope (varn) = SOME (v',x) ⇒
  type_scopes_list (LUPDATE (AFUPDKEY (varn) (λold_v. (v,x)) scope) i sl) tsl
Proof
REPEAT STRIP_TAC >>
IMP_RES_TAC find_topmost_map_LENGTH >>
gvs[GSYM LUPDATE_eq] >>
fs[LUPDATE_abstract_def] >>

‘LENGTH tsl > 0 ’ by (IMP_RES_TAC type_scopes_list_LENGTH >> fs[]) >>       
drule AFUPDKEY_in_scopelist_typed_verbose  >>
gvs[]
QED







Theorem find_general_lemma:
∀ sl scope i x x' varn .
find_topmost_map sl varn = SOME (i,scope) ∧
lookup_map sl varn = SOME x ∧               
ALOOKUP scope varn = SOME x' ⇒
x = x'
Proof
REPEAT STRIP_TAC >>
fs[lookup_map_def, topmost_map_def, find_topmost_map_def] >>
Cases_on ‘INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc (varn_name s))) sl’ >> gvs[]
QED



        

Theorem  assign_LUPDATE_typed:                                                        
∀ sl tsl v v' tau x varn sl sl' i scope lop.        
  type_scopes_list sl tsl ∧
  v_typ v (t_tau tau) F ∧
  sl' = (LUPDATE (AUPDATE scope (varn,v,x)) i sl) ∧
  lookup_map (sl) (varn) = SOME (v',x) ∧
  lookup_map (tsl) (varn) = SOME (tau,lop) ∧
  find_topmost_map (sl) (varn) = SOME (i,scope) /\
  v_typ v' (t_tau tau) F ⇒
   type_scopes_list sl' tsl
Proof
REPEAT STRIP_TAC >>
fs[AUPDATE_def] >>
CASE_TAC >> gvs[]  >| [
 IMP_RES_TAC find_topmost_map_not_none
 ,    
 (* now show that ALOOKUP in scope result x' is the same as lookup map in sl *)
 ‘(v',x) = x'’ by IMP_RES_TAC find_general_lemma >>
 PairCases_on ‘x'’ >> gvs[] >>
 IMP_RES_TAC AFUPDKEY_in_scopelist_typed               
]
QED
                     





(*
EVAL “oDROP 2 [a;b;c]”
EVAL “oDROP 0 [b;c]”
*)



Theorem oDROP_l_2[local]:
∀ l i gl.
  LENGTH l > 1 ∧ i = (LENGTH l − 2) ∧
  SOME gl = oDROP i l ⇒
  LENGTH gl = 2
Proof
Induct >>            
Induct_on ‘i’ >>

gvs[oDROP_def] >> 
REPEAT STRIP_TAC >> gvs[] >>
gvs[ADD1] >>
FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`gl`])) >> gvs[] >>

‘i = LENGTH l − 2’ by gvs[] >>
fs[]
QED


Theorem oTAKE_l_2[local]:
∀ l i scl.
  LENGTH l > 0 ∧ i = (LENGTH l − 2)  ∧
  SOME scl = oTAKE i l ⇒
  LENGTH scl = LENGTH l − 2
Proof
Induct >>            
Induct_on ‘i’ >>

gvs[oTAKE_def] >> 
REPEAT STRIP_TAC >> gvs[] >>
gvs[ADD1] >>


Cases_on ‘oTAKE i l’ >> gvs[] >>        
FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`x`])) >> gvs[] >>
            
‘i = LENGTH l − 2’ by gvs[] >>
fs[]
QED



     
Theorem separate_LENGTH[local]:
∀ l gl scl.
  LENGTH l > 1 ∧ (SOME gl,SOME scl) = separate l ⇒
  LENGTH gl = 2 ∧ LENGTH scl = LENGTH l - 2
Proof
REPEAT GEN_TAC >>
STRIP_TAC >>
fs[separate_def] >>
IMP_RES_TAC oTAKE_l_2 >>
IMP_RES_TAC oDROP_l_2 >>
gvs[]
QED


Theorem oDROP_lemma:
∀ l i h.        
LENGTH l > 1 ∧
i = LENGTH l − 1 ⇒
oDROP i (h::l) = oDROP (i - 1) l
Proof
            
Induct_on ‘i’ >>
gvs[oDROP_def] >> 
REPEAT STRIP_TAC >> gvs[] >>
gvs[ADD1]
QED



Theorem oTAKE_lemma:
∀ l i h h' scope.        
LENGTH l > 0 ∧
i = LENGTH l − 1 ∧
SOME (h'::scope) = oTAKE i (h::l) ⇒              
SOME (scope) = oTAKE (i - 1) l
Proof
                          
Induct_on ‘i’ >>

gvs[oTAKE_def] >> 
REPEAT STRIP_TAC >> gvs[] >>

Cases_on ‘oTAKE i l’ >>       
gvs[ADD1] 
QED


        
Theorem separate_normalize[local]:
∀ gscope scopest h h'' l.
 LENGTH l ≥ 2 ∧ 
 (SOME gscope,SOME (h::scopest)) = separate (h''::l) ⇒
 (SOME gscope,SOME scopest) = separate l
Proof
gvs[separate_def] >>
REPEAT STRIP_TAC >>
gvs[ADD1] >>
gvs[oDROP_lemma] >>

IMP_RES_TAC oTAKE_lemma >>
gvs[]
QED
                                        



Theorem oTAKE_head[local]:
∀ l i h h' scopest.
 LENGTH l > 0 ∧ i = LENGTH l − 1 ∧  
 SOME (h::scopest) = oTAKE i (h'::l) ⇒
 h=h'
Proof
Induct_on ‘i’ >>

gvs[oTAKE_def] >> 
REPEAT STRIP_TAC >> gvs[] >>

Cases_on ‘oTAKE i l’ >>       
gvs[ADD1]
QED


        


Theorem separate_head[local]:
∀ gscope scopest h h' l.
LENGTH l > 0 ∧ 
(SOME gscope,SOME (h::scopest)) = separate (h'::l) ⇒
h = h'
Proof
gvs[separate_def] >>
REPEAT STRIP_TAC >>
gvs[ADD1] >>
IMP_RES_TAC oTAKE_head >>
gvs[]
QED




        

Theorem  separate_global_local: 
∀ l scopest ts tslg gscope  .                    
LENGTH tslg = 2 ∧
type_scopes_list (l) (ts++tslg) ∧                     
(SOME gscope,SOME scopest) = separate (l) ⇒
type_scopes_list gscope (tslg) ∧
type_scopes_list scopest ts
Proof
  
Induct_on ‘l’ >> gvs[] >-
 (REPEAT STRIP_TAC >> IMP_RES_TAC type_scopes_list_LENGTH >> gvs[]) >>


Induct_on ‘ts’ >-
 (
 schneiderUtils.POP_NO_TAC 0 >>        
 REPEAT STRIP_TAC >>
 IMP_RES_TAC type_scopes_list_LENGTH >> gvs[] >>
 gvs[separate_def] >>
 gvs[oDROP_def] >>
 gvs[oTAKE_def] >>
 gvs[type_scopes_list_def, similarl_def] ) >>


Induct_on ‘scopest’  >-
 (
 schneiderUtils.POP_NO_TAC 0 >>
 schneiderUtils.POP_NO_TAC 0 >>
        
 REPEAT STRIP_TAC >>
 IMP_RES_TAC type_scopes_list_LENGTH >> gvs[] >>
 gvs[ADD1] >>
 subgoal ‘LENGTH l >= 2’ >- gvs[] >>
 IMP_RES_TAC separate_LENGTH >> 
 rfs[] ) >>


 schneiderUtils.POP_NO_TAC 1 >>
 schneiderUtils.POP_NO_TAC 0 >>  
 REPEAT STRIP_TAC >>
        


(subgoal ‘type_scopes_list [h''] [h'] ∧ type_scopes_list l (ts++tslg)’ >-
  (ASSUME_TAC type_scopes_list_normalize >>
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘l’, ‘ts ++ tslg’ , ‘h''’, ‘h'’ ])) >> 
   lfs[] ) >>

LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘scopest’, ‘ts’, ‘tslg’, ‘gscope’ ])) >> 
gvs[] >>

rfs[] >>
       
IMP_RES_TAC type_scopes_list_LENGTH >> gvs[] >>
gvs[ADD1] >>
subgoal ‘LENGTH l >= 2’ >- gvs[] >>

IMP_RES_TAC separate_normalize  >> gvs[] >>
SIMP_TAC list_ss [Once type_scopes_list_normalize] >> gvs[] >>
IMP_RES_TAC  separate_head >>
gvs[]  )              
QED       







Theorem star_not_in_sl_normalization[local]:
∀ h scl.
star_not_in_sl (h::scl) ⇔
star_not_in_sl [h] ∧
star_not_in_sl scl
Proof
REPEAT STRIP_TAC >>
gvs[star_not_in_sl_def]
QED






           

Theorem star_not_in_ts_similar[local]:
∀ sc ts f.
similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) sc ts ∧
star_not_in_sl [sc] ⇒
ALOOKUP ts (varn_star f) = NONE
Proof
REPEAT STRIP_TAC >>
fs[star_not_in_sl_def, star_not_in_s_def] >>

FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`f`])) >>               

IMP_RES_TAC  R_ALOOKUP_NONE_scopes >>
gvs[]
QED



                  
Theorem star_not_in_ts_typed[local]:
∀ scopest ts f.              
type_scopes_list scopest [ts] ∧
star_not_in_sl scopest ⇒
ALOOKUP ts (varn_star f) = NONE
Proof
REPEAT STRIP_TAC >>
IMP_RES_TAC type_scopes_list_LENGTH >>
fs[type_scopes_list_def] >>

fs[quantHeuristicsTheory.LIST_LENGTH_1] >>
gvs[similarl_def] >> IMP_RES_TAC star_not_in_ts_similar >> gvs[]
QED




Theorem star_not_in_tsl_head_typed[local]:
∀ scopest tsl ts f.              
type_scopes_list scopest (ts::tsl) ∧
star_not_in_sl scopest ⇒
ALOOKUP ts (varn_star f) = NONE
Proof
REPEAT STRIP_TAC >>
IMP_RES_TAC type_scopes_list_LENGTH >>
fs[type_scopes_list_def] >>
gvs[similarl_def] >>
IMP_RES_TAC star_not_in_sl_normalization >>       
IMP_RES_TAC star_not_in_ts_similar >> gvs[]
QED



Theorem star_not_in_tsl_INDEX_FIND[local]:
∀ tsl scopest f. 
type_scopes_list scopest (tsl) ∧
star_not_in_sl scopest ⇒
INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc (varn_star f))) (tsl) = NONE
Proof
Induct >>
gvs[] >-
fs[INDEX_FIND_def] >>
 
Induct_on ‘scopest’ >-
gvs[type_scopes_list_def, similarl_def] >>

REPEAT STRIP_TAC >>
IMP_RES_TAC star_not_in_sl_normalization >>       
SIMP_TAC list_ss [INDEX_FIND_def] >>
conj_tac >| [
 IMP_RES_TAC type_scopes_list_normalize >>
 gvs[type_scopes_list_def, similarl_def] >>
 IMP_RES_TAC star_not_in_ts_similar >> gvs[]
 ,   
 RES_TAC >>
 IMP_RES_TAC type_scopes_list_normalize >>
 gvs[] >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`f`])) >>               
 IMP_RES_TAC P_NONE_hold >>
 gvs[]
]
QED
                          










Theorem star_not_in_sl_INDEX_FIND_cases[local]:
∀ tsl tslg scopest scope i f. 
 type_scopes_list scopest tsl ∧
 star_not_in_sl scopest ∧
 INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc (varn_star f))) (tsl ⧺ tslg) = SOME (i,scope) ⇒
 (∃ i'. INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc (varn_star f))) (tslg) = SOME (i',scope)) ∧
 INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc (varn_star f))) (tsl) = NONE
Proof
REPEAT GEN_TAC >> STRIP_TAC >> gvs[] >>
IMP_RES_TAC star_not_in_tsl_INDEX_FIND >> gvs[] >>

FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`f`])) >>
                                                
Cases_on ‘INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc (varn_star f))) tslg’ >> gvs[] >-
  (IMP_RES_TAC INDEX_FIND_concat3 >> gvs[]) >>
PairCases_on ‘x’ >> gvs[] >>
        
ASSUME_TAC (INST_TYPE [``:'a`` |-> ``:(varn#tau#lval option)list``] index_find_concat2)  >>
FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [‘tslg’,`tsl`, ‘(i,scope)’, ‘(x0,x1)’, ‘(λsc. IS_SOME (ALOOKUP sc (varn_star f)))’])) >>
gvs[]
QED

        
        


Theorem lookup_map_in_gsl_lemma2:
∀ scopest tsl tslg f tau.
 type_scopes_list scopest tsl ∧
 star_not_in_sl scopest ∧
 lookup_map tslg (varn_star f) = SOME tau  ⇒
 lookup_map (tsl++tslg) (varn_star f) = SOME tau
Proof
gvs[lookup_map_def] >>
gvs[topmost_map_def] >>
gvs[find_topmost_map_def] >>
REPEAT STRIP_TAC >>
Cases_on ‘INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc (varn_star f))) (tsl++tslg)’ >> gvs[] >| [

 Cases_on ‘INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc (varn_star f))) tslg’ >>gvs[] >>
 PairCases_on ‘x’ >> gvs[] >>
 Cases_on ‘ALOOKUP x1 (varn_star f)’ >> gvs[] >>

 IMP_RES_TAC index_find_not_mem >>
 gvs[INDEX_FIND_concat3 ]
 ,

 PairCases_on ‘x’ >> gvs[] >>
 Cases_on ‘INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc (varn_star f))) tslg’ >> gvs[] >>
 PairCases_on ‘x’ >> gvs[] >>
 Cases_on ‘ALOOKUP x1' (varn_star f)’ >> gvs[] >>
 Cases_on ‘ALOOKUP x1 (varn_star f)’ >> gvs[] >-
 gvs[INDEX_FIND_EQ_SOME_0] >>
 IMP_RES_TAC star_not_in_sl_INDEX_FIND_cases >> gvs[]                     
]
QED




                
Theorem star_not_in_ts_scope_lemma[local]:
∀ sc sc' ts.
type_scopes_list [sc] [ts] ∧
type_scopes_list [sc'] [ts] ∧
star_not_in_sl [sc] ⇒
star_not_in_sl [sc']
Proof
REPEAT STRIP_TAC >>

subgoal ‘∀f. ALOOKUP ts (varn_star f) = NONE’ >-
  (IMP_RES_TAC star_not_in_ts_similar >>
   gvs[type_scopes_list_def,similarl_def] >>
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ts`]))) >>               
               
gvs[star_not_in_sl_def, star_not_in_s_def] >>
gvs[type_scopes_list_def, similarl_def] >>
IMP_RES_TAC R_ALOOKUP_NONE_scopes >> gvs[]
QED
        
   



                
Theorem star_not_in_sl_lemma: 
∀ scopest scopest' ts ts' .
type_scopes_list scopest ts ∧
type_scopes_list scopest' ts ∧
star_not_in_sl scopest ⇒
star_not_in_sl scopest'
Proof

Induct_on ‘scopest’ >>
Induct_on ‘scopest'’ >>
Induct_on ‘ts’ >>

REPEAT STRIP_TAC >>
IMP_RES_TAC type_scopes_list_LENGTH >>
gvs[] >>
                               
rfs[Once type_scopes_list_normalize] >>
rfs[Once star_not_in_sl_normalization ] >>
SIMP_TAC list_ss [Once star_not_in_sl_normalization] >>
RES_TAC >> gvs[] >>
IMP_RES_TAC star_not_in_ts_scope_lemma  >> gvs[]
QED
         


        
Theorem assign_variables_typed:
∀ scopest ts gscope tslg T_e v tau v' assigned_sl gscope' scopest'.
 LENGTH tslg = 2 ∧
 type_scopes_list scopest ts ∧
 type_scopes_list gscope tslg ∧
 star_not_in_sl scopest ∧
 lval_typ (tslg,ts) T_e (lval_varname v) (t_tau tau) ∧
 v_typ v' (t_tau tau) F ∧
 SOME assigned_sl = assign (scopest ⧺ gscope) v' (lval_varname v) ∧
   (SOME gscope',SOME scopest') = separate assigned_sl ⇒
   type_scopes_list gscope' tslg ∧ type_scopes_list scopest' ts ∧
   star_not_in_sl scopest'
Proof
REPEAT GEN_TAC >> STRIP_TAC>>
Cases_on ‘v’ >> gvs[] >> 
gvs[Once lval_typ_cases] >>
OPEN_EXP_TYP_TAC “(e_var v)” >>
gvs[] >| [

 fs[assign_def] >>
 fs[lookup_tau_def] >>

 Cases_on ‘find_topmost_map (scopest ⧺ gscope) (varn_name s)’ >> gvs[] >>
 PairCases_on `x` >>
 gvs[] >>

 Cases_on ‘lookup_out (scopest ⧺ gscope) (varn_name s)’ >> gvs[] >>
 fs[lookup_out_def] >>
 Cases_on ‘lookup_map (scopest ⧺ gscope) (varn_name s)’ >> gvs[] >>

 PairCases_on `x'` >>
 gvs[] >>

 Cases_on ‘lookup_map (ts++tslg) (varn_name s)’ >> gvs[] >>

 ‘type_scopes_list (scopest ++ gscope) (ts++tslg)’ by fs[type_scopes_list_APPEND] >>
 PairCases_on ‘x'’ >>
 subgoal ‘v_typ x'0 (t_tau $var$(x'0')) F’ >- (
   fs[type_scopes_list_def] >>
   drule (INST_TYPE [``:'a`` |-> ``:(v#lval option)``, ``:'b`` |-> ``:(tau# lval option)``] R_lookup_map_scopesl)>>
   STRIP_TAC>>           
   LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`($var$(x'0'),x'1)`, `(varn_name s)`, `(x'0,x)`])) >> gvs[]) >>
    
 drule assign_LUPDATE_typed >>
 STRIP_TAC >>
 gvs[] >>
      
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [‘v'’,‘x'0’,‘$var$(x'0')’,‘x’,‘(varn_name s)’, ‘x0’,‘x1’])) >> gvs[] >>
                                     
 ASSUME_TAC separate_global_local >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [‘(LUPDATE (AUPDATE x1 (varn_name s,v',x)) x0 (scopest ⧺ gscope))’,‘scopest'’,‘ts’,‘tslg’,‘gscope'’])) >> gvs[] >>

 IMP_RES_TAC star_not_in_sl_lemma >> gvs[]
 ,
 fs[assign_def] >>
 fs[find_star_in_globals_def] >>

 Cases_on ‘find_topmost_map (scopest ⧺ gscope) (varn_star f)’ >> gvs[] >>

 PairCases_on `x` >>
 gvs[] >>
 Cases_on ‘lookup_out (scopest ⧺ gscope) (varn_star f)’ >> gvs[] >>

 fs[lookup_out_def] >>
 Cases_on ‘lookup_map (scopest ⧺ gscope) (varn_star f)’ >> gvs[] >>

 PairCases_on `x'` >>
 gvs[] >>

 Cases_on ‘lookup_map tslg (varn_star f)’ >> gvs[] >>
 ‘type_scopes_list (scopest ++ gscope) (ts++tslg)’ by fs[type_scopes_list_APPEND] >>
  PairCases_on ‘x'’ >>                 
 ‘lookup_map (ts++tslg) (varn_star f) = SOME ($var$(x'0'),x'1)’ by IMP_RES_TAC lookup_map_in_gsl_lemma2 >>
                   
  subgoal ‘v_typ x'0 (t_tau $var$(x'0')) F’ >- (
    fs[type_scopes_list_def] >>
    drule (INST_TYPE [``:'a`` |-> ``:(v#lval option)``,``:'b`` |-> ``:(tau#lval option)``] R_lookup_map_scopesl)  >>
    STRIP_TAC>>           
    LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL[`($var$(x'0'),x'1)`, `(varn_star f)`, `(x'0,x)`])) >> gvs[]  ) >>
    

    
 drule assign_LUPDATE_typed >>
 STRIP_TAC >>
 gvs[] >>
      
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [‘v'’,‘x'0’,‘$var$(x'0')’,‘x’,‘(varn_star f)’, ‘x0’,‘x1’])) >> gvs[] >>
                                     
 ASSUME_TAC separate_global_local >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [‘(LUPDATE (AUPDATE x1 (varn_star f,v',x)) x0 (scopest ⧺ gscope))’,‘scopest'’,‘ts’,‘tslg’,‘gscope'’])) >> gvs[] >>
 IMP_RES_TAC star_not_in_sl_lemma >> gvs[]
]
QED





Theorem lval_typ_strct_lemma1[local]:
∀ tslg ts l T_e x_tau_list struct_ty.
lval_typ (tslg,ts) T_e l (t_tau (tau_xtl struct_ty x_tau_list)) ⇒
∃ varn lval x e. l = lval_varname varn ∨ l = lval_field lval x ∨ l = lval_index lval e ∨ l = lval_next lval
Proof
fs[Once lval_typ_cases] >>
REPEAT STRIP_TAC >>
gvs[]
QED





Theorem map_simp_4:
! l1 l2.
  l1 = MAP FST (MAP (λ(a,b,c). (a,b)) l2) <=>
  l1 = MAP (λ(a,b,c). a) l2 
Proof
Induct_on `l1` >>
Induct_on `l2` >>
FULL_SIMP_TAC list_ss [] >>
REPEAT STRIP_TAC>>

PairCases_on `h` >>
fs[]
QED


Theorem map_simp_5:
! l1 l2.
  l1 = MAP FST (MAP (λ(a,b,c). (a,c)) l2) <=>
  l1 = MAP (λ(a,b,c). a) l2 
Proof
Induct_on `l1` >>
Induct_on `l2` >>
FULL_SIMP_TAC list_ss [] >>
REPEAT STRIP_TAC>>

PairCases_on `h` >>
fs[]
QED






Theorem lookup_lval_varn_is_wt:
∀ gsl sl gtsl tsl T_e s tau v .
 type_scopes_list gsl gtsl ∧
 type_scopes_list sl  tsl ∧
 star_not_in_sl sl ∧
 lval_typ (gtsl,tsl) T_e (lval_varname s) (t_tau tau) ∧
 lookup_lval (sl ⧺ gsl) (lval_varname s) = SOME v ⇒
  v_typ v (t_tau tau) F
Proof

REPEAT STRIP_TAC >>
fs[Once lval_typ_cases] >>
fs[Once e_typ_cases] >| [

 Cases_on ‘s’ >> gvs[] >>  
 fs[lookup_lval_def] >> gvs[] >>
                  
 fs[lookup_v_def] >>
 fs[lookup_tau_def] >>
                 
 Cases_on ‘lookup_map (tsl ⧺ gtsl) (varn_name s')’ >> gvs[] >>
 Cases_on ‘lookup_map (sl ⧺ gsl) (varn_name s')’ >> gvs[] >>

 PairCases_on ‘x’ >>
 PairCases_on ‘x'’ >>
 fs[] >> rw[] >>

 subgoal `type_scopes_list (sl ⧺ gsl) (tsl ⧺ gtsl)` >-
 IMP_RES_TAC type_scopes_list_APPEND >>


 fs[type_scopes_list_def] >>
 IMP_RES_TAC R_lookup_map_scopesl >>

 LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`varn_name s'`,`(x0,x1)`])) >>
 gvs[]
 ,

 gvs[clause_name_def] >>
 fs[lookup_lval_def] >> gvs[] >>

 fs[lookup_v_def] >>                    
 fs[find_star_in_globals_def] >>

 Cases_on ‘lookup_map gtsl (varn_star funn')’ >> gvs[] >>
 Cases_on ‘lookup_map (sl ⧺ gsl) (varn_star funn')’ >> gvs[] >>

 PairCases_on ‘x’ >>
 PairCases_on ‘x'’ >>            
 fs[] >> rw[] >>
      
 IMP_RES_TAC lookup_map_in_gsl_lemma >> rfs[] >>
 LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`v`,`x'1`,‘gsl’,‘funn'’])) >>
 gvs[] >>

 fs[type_scopes_list_def] >>

 ASSUME_TAC (INST_TYPE [``:'a`` |-> ``:(v#lval option)``, ``:'b`` |-> ``:(tau#lval option)``] R_lookup_map_scopesl)  >>      
     
 LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [`(λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2)`, `(x0,x1)`, `(varn_star funn')`,
  `(v,x'1)`, `(gtsl)`, `(gsl)`])) >>
   gvs[]                              
]        
QED






        
    
(* The value of a well-typed l-value is well-typed *)
Theorem lookup_lval_is_wt[local]:
∀l v tau tslg tsl T_e gscope scopest.
 type_scopes_list gscope tslg ∧
 type_scopes_list scopest tsl ∧
 star_not_in_sl scopest ∧
 lval_typ (tslg,tsl) T_e l (t_tau tau) ∧
 lookup_lval (scopest ⧺ gscope) l = SOME v ⇒
  v_typ v (t_tau tau) F
Proof
Induct >>
REPEAT STRIP_TAC >| [
 IMP_RES_TAC lookup_lval_varn_is_wt
 ,
 fs[lookup_lval_def]
 ,
 OPEN_LVAL_TYP_TAC “lval_field l s” >>
 gvs[lookup_lval_def, AllCaseEqs()] >>
 first_x_assum drule_all >>
 strip_tac >>
 IMP_RES_TAC acc_struct_val_typed
 ,
 OPEN_LVAL_TYP_TAC “lval_slice l e0 e” >>
 gvs[lookup_lval_def, AllCaseEqs()] >>
 first_x_assum drule_all >>
 strip_tac >>
 fs[Once v_typ_cases] >>
 PairCases_on ‘bitv’ >>
 PairCases_on ‘bitv'’ >>
 gvs[slice_lval_def] >>
 gvs[bits_length_check_def] >>
 gvs[slice_def] >>
 gvs[bitv_bitslice_def] >>
 gvs[vec_to_const_def, bs_width_def, clause_name_def]
 ,
 OPEN_LVAL_TYP_TAC “lval_index l e” >>
 gvs[lookup_lval_def, AllCaseEqs()] >>
 first_x_assum drule_all >>
 strip_tac >>
 OPEN_V_TYP_TAC “any” >>
 gvs[oEL_EQ_EL]
 ,
 (* An unresolved hs.next has no value *)
 fs[lookup_lval_def]
 ,
 OPEN_LVAL_TYP_TAC “lval_paren l” >>
 gvs[]
]
QED



Theorem lookup_struct_is_wt[local]:
∀l v tslg ts x_tau_list T_e struct_ty tsl gscope scopest.
 type_scopes_list gscope tslg ∧                                   
 type_scopes_list scopest tsl ∧
 star_not_in_sl scopest ∧
 lval_typ (tslg,tsl) T_e l (t_tau (tau_xtl struct_ty x_tau_list)) ∧                  
 lookup_lval (scopest ⧺ gscope) l  = SOME v ⇒
    ( v_typ v (t_tau (tau_xtl struct_ty x_tau_list)) F)
Proof
Induct >>
REPEAT STRIP_TAC >>
IMP_RES_TAC lval_typ_strct_lemma1 >> gvs[] >| [
 IMP_RES_TAC lookup_lval_varn_is_wt              
 ,

 fs[lookup_lval_def] >> gvs[] >>
 Cases_on ‘lookup_lval (scopest ⧺ gscope) l’ >>  gvs[] >>
 OPEN_LVAL_TYP_TAC “(lval_field l s)” >> rfs[] >>

 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [`x`, ‘tslg’, ‘x_tau_list'’, ‘T_e’, ‘struct_ty'’, ‘tsl’, ‘gscope’, ‘scopest’])) >> gvs[] >>

 IMP_RES_TAC acc_struct_val_typed 
 ,
 (* Header stack element *)
 IMP_RES_TAC lookup_lval_is_wt
 ,
 (* An unresolved hs.next has no value *)
 fs[lookup_lval_def]
]
QED



Theorem INDEX_FIND_exists_pair_lemma[local]:
∀ x_v_tau_list i x s .
INDEX_FIND 0 (λxm. xm = s) (MAP (λ(x_,v_,tau_). x_) x_v_tau_list) =  SOME (i,x) ⇒
∃v. INDEX_FIND 0 (λ(xm,tm). xm = s) (MAP (λ(x_,v_,tau_). (x_,v_)) x_v_tau_list) =  SOME (i,x,v)
Proof
Induct >>
gvs[INDEX_FIND_def] >>
REPEAT STRIP_TAC >>
PairCases_on ‘h’ >> gvs[] >>
Cases_on ‘h0 = s’ >> gvs[] >>

ASSUME_TAC P_hold_on_next  >>

LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`0`,`(MAP (λ(x_,v_,tau_). x_) x_v_tau_list)`, `(λxm. xm = s)`, `(i,x)`])) >>
gvs[GSYM ADD1] >> 
FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`i-1`,`x`,‘s’])) >>
gvs[] >>

IMP_RES_TAC P_implies_next >>
gvs[GSYM ADD1]
QED

                                                                                                



   
Theorem LUPDATE_pair_lemma[local]:
∀ l i s v .
i < LENGTH l ⇒
LUPDATE (s,v) i (MAP (λ(x_,v_,tau_). (x_,v_)) l) =
        ZIP (LUPDATE s i (MAP (λ(x_,v_,tau_). x_) l),
             LUPDATE v i (MAP (λ(x_,v_,tau_). v_) l))
Proof
Induct >>
Induct_on ‘i’ >>
 gvs[LUPDATE_def] >|[
 subgoal ‘∀l . MAP (λ(x_,v_,tau_). (x_,v_)) l =
          ZIP (MAP (λ(x_,v_,tau_). x_) l,MAP (λ(x_,v_,tau_). v_) l)’ >-
   (Induct >> REPEAT STRIP_TAC >> gvs[] >> PairCases_on ‘h’ >> gvs[]) >>
 gvs[]
 ,
       
 REPEAT STRIP_TAC >>
 PairCases_on ‘h’ >> gvs[]
]
QED




Theorem LUPDATE_EL_lemma[local]:
∀ l i s .
i < LENGTH l ∧  EL i l = s ⇒            
LUPDATE s i l = l
Proof
Induct >>
Induct_on ‘i’ >>
gvs[] >| [
 STRIP_TAC >> gvs[LUPDATE_def]
 ,
 REPEAT STRIP_TAC >>
 gvs[] >>
 RES_TAC >> 
 gvs[LUPDATE_def]
]
QED





Theorem LUPDATE_header_struct_v_typed:
∀ xtl xvl s v tau struct_ty n b.
 (correct_field_type xtl s tau /\
  INDEX_OF s (MAP FST xvl) = SOME n ∧
  v_typ v (t_tau tau) F) ⇒
     (v_typ (v_struct xvl) (t_tau (tau_xtl struct_ty xtl)) F ==>
      v_typ (v_struct (LUPDATE (s,v) n xvl)) (t_tau (tau_xtl struct_ty xtl)) F) 
     ∧
     (v_typ (v_header b xvl) (t_tau (tau_xtl struct_ty xtl)) F ==>
      v_typ (v_header b (LUPDATE (s,v) n xvl)) (t_tau (tau_xtl struct_ty xtl)) F)         
Proof

REPEAT STRIP_TAC >>
 (SIMP_TAC list_ss [Once v_typ_cases] >> gvs[] >>
  OPEN_V_TYP_TAC “any” >> gvs[] >>
       
  fs[correct_field_type_def, tau_in_rec_def] >>                   
  Cases_on ‘FIND (λ(xm,tm). xm = s) (MAP (λ(x_,v_,tau_). (x_,tau_)) x_v_tau_list)’ >> gvs[] >>
  fs[FIND_def] >> PairCases_on ‘z’ >> gvs[] >>
              
  Cases_on ‘z2 = tau’ >> gvs[] >>
  fs[INDEX_OF_def] >>

  (* show that the indexes are the exact same *)
 
  ‘$= s = ((λ(xm). xm = s)) ’ by METIS_TAC[] >>
  gvs[] >>

  ‘INDEX_FIND 0 (λxm. xm = s) (MAP (λ(x_,v_,tau_). (x_)) x_v_tau_list) = SOME z ’  by  METIS_TAC [map_simp_4] >>
          
  PairCases_on ‘z’ >>
  IMP_RES_TAC INDEX_FIND_exists_pair_lemma >>
  rfs[] >>
 
  IMP_RES_TAC INDEX_FIND_same_list_2 >> rfs[] >> rw[] >>

  (* now show that the s is *)
  subgoal ‘z1' = s’ >- (IMP_RES_TAC INDEX_FIND_EQ_SOME_0 >> gvs[]) >>
  gvs[] >>

  Q.EXISTS_TAC ‘ZIP ( LUPDATE (s) z0 (MAP (λ(x_,v_,tau_). (x_)) x_v_tau_list) ,
                ZIP ( LUPDATE (v) z0 (MAP (λ(x_,v_,tau_). (v_)) x_v_tau_list) ,
                        MAP (λ(x_,v_,tau_). (tau_)) x_v_tau_list  ))’ >> 
  rfs[map_distrub] >> rw[] >| [ 
    IMP_RES_TAC LUPDATE_pair_lemma >> gvs[]
    ,
    ‘EL z0 (MAP FST (MAP (λ(x_,v_,tau_). (x_,v_)) x_v_tau_list)) = s’ by IMP_RES_TAC INDEX_FIND_EQ_SOME_0>>
    ‘EL z0 (MAP (λ(x_,v_,tau_). (x_)) x_v_tau_list) = s’ by METIS_TAC [map_simp_4] >>
    IMP_RES_TAC LUPDATE_EL_lemma >> gvs[] >>

    subgoal ‘∀x_v_tau_list . MAP (λ(x_,v_,tau_). (x_,tau_)) x_v_tau_list =
          ZIP (MAP (λ(x_,v_,tau_). x_) x_v_tau_list,MAP (λ(x_,v_,tau_). tau_) x_v_tau_list)’ >-
      (Induct >> REPEAT STRIP_TAC >> gvs[] >> PairCases_on ‘h’ >> gvs[]) >>
    gvs[] >>
    METIS_TAC [map_rw1]
    ,
  
    FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`i`])) >> gvs[] >>
    Cases_on ‘i=z0’ >> gvs[EL_LUPDATE]
   ]
)
QED



Theorem lookup_SLICE_is_wt[local]:
∀l tslg T_e tsl gscope scopest w p.
  type_scopes_list gscope tslg ∧
  type_scopes_list scopest tsl ∧
  star_not_in_sl scopest ∧
  lval_typ (tslg,tsl) T_e l (t_tau (tau_bit w)) ∧
  lookup_lval (scopest ⧺ gscope) l = SOME (v_bit p) ⇒
       v_typ (v_bit p) (t_tau (tau_bit w))  F
Proof
Induct >>
REPEAT STRIP_TAC >>
gvs[Once lval_typ_cases] >| [

 ASSUME_TAC lookup_lval_varn_is_wt  >>
 fs[Once lval_typ_cases] >>
 gvs[] >>
 RES_TAC
        
 ,
 fs[lookup_lval_def] >> gvs[] >>
 Cases_on ‘lookup_lval (scopest ⧺ gscope) l’ >> gvs[] >>
 OPEN_LVAL_TYP_TAC “lval_field l s” >> gvs[] >>
          
 subgoal ‘v_typ x (t_tau (tau_xtl struct_ty x_tau_list)) F’ >- ( IMP_RES_TAC lookup_struct_is_wt) >>

 IMP_RES_TAC acc_struct_val_typed
 ,
 fs[lookup_lval_def] >> gvs[] >>
 Cases_on ‘lookup_lval (scopest ⧺ gscope) l’ >> gvs[] >>
 Cases_on ‘x’ >> gvs[] >> 
 PairCases_on ‘p'’ >> gvs[] >>

 OPEN_LVAL_TYP_TAC “lval_slice l e0 e” >> gvs[] >>    

 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [`tslg`, ‘T_e’, ‘tsl’, ‘gscope’, ‘scopest’,‘w'’,‘(p'0,p'1)’])) >> gvs[] >>

 fs[Once v_typ_cases] >>
 PairCases_on ‘bitv’ >>
 PairCases_on ‘bitv'’ >>

 gvs[slice_lval_def] >>                     
 gvs[bits_length_check_def] >>
 gvs[slice_def] >>
 gvs[bitv_bitslice_def] >>
 gvs[vec_to_const_def, bs_width_def, clause_name_def]
 ,
 (* Header stack element *)
 IMP_RES_TAC lookup_lval_is_wt
 ,
 (* An unresolved hs.next has no value *)
 fs[lookup_lval_def]
 ,

  OPEN_LVAL_TYP_TAC “lval_paren l” >> gvs[]

]
QED







Theorem bit_slice_typed:
∀ p p' w bitv bitv' x.                                   
 v_typ (v_bit p) (t_tau (tau_bit (vec_to_const bitv − vec_to_const bitv' + 1))) F ∧
 bits_length_check w (vec_to_const bitv) (vec_to_const bitv') ∧
 assign_to_slice p p' (e_v (v_bit bitv)) (e_v (v_bit bitv')) = SOME x ∧
 v_typ (v_bit p') (t_tau (tau_bit w)) F ⇒
   v_typ x (t_tau (tau_bit w)) F
Proof
REPEAT STRIP_TAC >>
fs[Once v_typ_cases] >>
fs[assign_to_slice_def] >>
PairCases_on ‘bitv’ >>
PairCases_on ‘bitv'’ >>
gvs[] >>
gvs[vec_to_const_def] >>
gvs[bits_length_check_def] >>
PairCases_on ‘p’ >>
PairCases_on ‘p'’ >>
gvs[] >>
gvs[relpace_bits_def] >>
gvs[bs_width_def]
QED       








Theorem assign_typed_verbose[local]:
∀l scopest tsl gscope tslg T_e scopest' gscope' tau b assigned_sl v.
   LENGTH tslg = 2 ∧ type_scopes_list scopest tsl ∧
   star_not_in_sl scopest ∧
   type_scopes_list gscope tslg ∧
   lval_typ (tslg,tsl) T_e l (t_tau tau) ∧
   v_typ v (t_tau tau) F ∧
   SOME assigned_sl = assign (scopest ⧺ gscope) v l ∧
   (SOME gscope',SOME scopest') = separate assigned_sl ⇒
     type_scopes_list gscope' tslg ∧ type_scopes_list scopest' tsl ∧
     star_not_in_sl scopest'
Proof
Induct >> (
 REPEAT GEN_TAC >>
 STRIP_TAC >>
 (* A write through an out-of-bounds stack index leaves the scopes unchanged *)
 qpat_assum ‘SOME assigned_sl = assign _ _ _’ (fn thm => Cases_on ‘lval_oob (scopest ⧺ gscope) ^(rand (rhs (concl thm)))’) >- (
  ‘LENGTH gscope = 2’ by (IMP_RES_TAC type_scopes_list_LENGTH >> gvs[]) >>
  drule_all assign_oob_same_scl >>
  strip_tac >>
  gvs[]
 ) >>
 fs[lval_oob_def]
) >| [
          
    (* lval_varname *)
 ASSUME_TAC assign_variables_typed >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [‘scopest’,‘tsl’,‘gscope’,‘tslg’,‘T_e’,‘v’,‘tau’,‘v'’,‘assigned_sl’,‘gscope'’,‘scopest'’])) >> gvs[]
 ,
        
   (* lval null *)
 ‘LENGTH tslg = 2’ by fs[WT_c_cases] >>
 ‘LENGTH gscope = 2’ by (IMP_RES_TAC type_scopes_list_LENGTH >> gvs[]) >>
 IMP_RES_TAC assign_to_null_same_scl >>
 gvs[]       
 ,
 
 (*lval feild access *)
 Q.PAT_X_ASSUM `lval_typ (tslg,tsl) T_e (lval_field l s) (t_tau tau)`
               (STRIP_ASSUME_TAC o  SIMP_RULE (srw_ss()) [Once lval_typ_cases] ) >>

        
 (* from assign, we know that the l val that we can access a feild of it, it a v_struct or a v_header*)
 (* two cases, the proof for should be identical *)

 Q.PAT_X_ASSUM `SOME assigned_sl = assign (scopest ⧺ gscope) v (lval_field l s)`
               (STRIP_ASSUME_TAC o  SIMP_RULE (srw_ss()) [assign_def] ) >>

 Cases_on ‘lookup_lval (scopest ⧺ gscope) l’ >> rfs[] >>
 Cases_on ‘x’ >> gvs[] >| [

   (* v_struct *)         
   Cases_on ‘INDEX_OF s (MAP FST l')’ >> gvs[] >>

   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
   [`scopest`, ‘tsl’,‘gscope’, ‘tslg’, ‘T_e’, ‘scopest'’, ‘gscope'’, ‘(tau_xtl struct_ty x_tau_list)’,
   ‘assigned_sl’, ‘(v_struct (LUPDATE (s,v) x l'))’])) >>
   gvs[] >>


   (* we know that l' is well typed, then replacing something in it, that has the same type keeps it well typed *)       
   ASSUME_TAC lookup_struct_is_wt >>

   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
   [‘l’, ‘(v_struct l')’, ‘tslg’, ‘blah’, ‘x_tau_list’, ‘T_e’, ‘struct_ty’, ‘tsl’, ‘gscope’, ‘scopest’])) >> gvs[] >>


   IMP_RES_TAC LUPDATE_header_struct_v_typed >> gvs[]
   ,
   (* v_header same case as above*)
   Cases_on ‘INDEX_OF s (MAP FST l')’ >> gvs[] >>

   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
   [`scopest`, ‘tsl’,‘gscope’, ‘tslg’, ‘T_e’, ‘scopest'’, ‘gscope'’, ‘(tau_xtl struct_ty x_tau_list)’,
   ‘assigned_sl’, ‘(v_header b (LUPDATE (s,v) x l'))’])) >>
   gvs[] >>


   (* we know that l' is well typed, then replacing something in it, that has the same type keeps it well typed *)       
   ASSUME_TAC lookup_struct_is_wt >>

   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
   [‘l’, ‘v_header b l'’, ‘tslg’, ‘blah’, ‘x_tau_list’, ‘T_e’, ‘struct_ty’, ‘tsl’, ‘gscope’, ‘scopest’])) >> gvs[] >>
   IMP_RES_TAC LUPDATE_header_struct_v_typed >> gvs[]
 ]
 ,

  (* lval slice *)

 Q.PAT_X_ASSUM `lval_typ (tslg,tsl) T_e (lval_slice l e0 e) (t_tau tau)`
               (STRIP_ASSUME_TAC o  SIMP_RULE (srw_ss()) [Once lval_typ_cases] ) >>
 gvs[] >>
      
 gs[assign_def] >>
 Cases_on ‘v’ >> gs[] >>               
 Cases_on ‘lookup_lval (scopest ⧺ gscope) l’ >> gs[] >>
 Cases_on ‘x’ >> gs[] >>               
 Cases_on ‘assign_to_slice p p' (e_v (v_bit bitv)) (e_v (v_bit bitv'))’ >> gs[] >>
         
 ASSUME_TAC lookup_SLICE_is_wt >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘l’, ‘tslg’,‘T_e’, ‘tsl’,‘gscope’, ‘scopest’, ‘(w)’, ‘p'’])) >>
 gvs[] >>

    
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [‘scopest’, ‘tsl’,‘gscope’, ‘tslg’, ‘T_e’, ‘scopest'’, ‘gscope'’, ‘ (tau_bit w)’, ‘assigned_sl’, ‘x’])) >>
 gvs[] >>

 IMP_RES_TAC bit_slice_typed  >> gvs[]
 ,

 (* Header stack element *)
 Q.PAT_X_ASSUM `lval_typ (tslg,tsl) T_e (lval_index l e) (t_tau tau)`
               (STRIP_ASSUME_TAC o  SIMP_RULE (srw_ss()) [Once lval_typ_cases] ) >>
 gvs[assign_def, AllCaseEqs()] >- (
  gvs[lval_oob_def]
 ) >>
 subgoal ‘v_typ (v_stack (LUPDATE v (v2n bl) v_l) i) (t_tau (tau_stack tau w')) F’ >- (
  drule_all lookup_lval_is_wt >>
  strip_tac >>
  qpat_x_assum ‘v_typ (v_stack _ _) _ _’ (strip_assume_tac o SIMP_RULE (srw_ss()) [Once v_typ_cases]) >>
  simp[Once v_typ_cases, clause_name_def] >>
  rw[EL_LUPDATE]
 ) >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
 [‘scopest’, ‘tsl’,‘gscope’, ‘tslg’, ‘T_e’, ‘scopest'’, ‘gscope'’, ‘tau_stack tau w'’, ‘assigned_sl’, ‘v_stack (LUPDATE v (v2n bl) v_l) i’])) >>
 gvs[]
 ,

 (* An unresolved hs.next is not assigned *)
 gvs[assign_def]
 ,

 OPEN_LVAL_TYP_TAC “(lval_paren l)” >> rfs[]
]
QED






Theorem F_list_lemma[local]:
∀ l i .
 i < LENGTH l ⇒ (EL i (MAP (λtd. F) l) = F)
Proof
Induct_on ‘l’ >>
Induct_on ‘i’ >>
gvs[]
QED



Theorem vl_of_el_normalise[local]:
∀ vl h .
vl_of_el (h::vl) = (THE (v_of_e h) :: (vl_of_el (vl)))
Proof
gvs[vl_of_el_def]
QED


Theorem v_types_ev:
∀ v t tslg ts T_e .
v_typ v (t_tau t) F ⇒ e_typ (tslg,ts) T_e (e_v v) (t_tau t) F
Proof
fs[Once e_typ_cases, clause_name_def]
QED




Theorem vl_types_evl_F[local]:
∀ i vl tl T_e tslg ts.        
 i < LENGTH vl ∧ LENGTH vl = LENGTH tl ∧
 is_consts vl ∧
 v_typ (EL i (vl_of_el vl)) (t_tau (EL i tl)) F ⇒
  e_typ (tslg,ts) T_e (EL i vl) (t_tau (EL i tl)) F
Proof
Induct_on ‘vl’ >>
Induct_on ‘tl’ >>
Induct_on ‘i’ >>
gvs[] >>

REPEAT STRIP_TAC >| [
 gvs[vl_of_el_normalise] >>
 Cases_on ‘h’ >> gvs[v_of_e_def] >>
 fs[is_consts_def, is_const_def] >>
 IMP_RES_TAC v_types_ev >> gvs[]        
 ,
 gvs[vl_of_el_normalise] >>
 LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`i`,‘tl’,‘T_e’,‘tslg’,‘ts’])) >> gvs[is_consts_def]
]
QED






        
Theorem assign_e_is_wt:
∀ l scopest ts gscope tslg T_e scopest' gscope' tau b assigned_sl v.
 LENGTH tslg = 2 ∧
 type_scopes_list scopest ts ∧
 type_scopes_list gscope tslg ∧
 star_not_in_sl scopest ∧

 lval_typ (tslg,ts) T_e l (t_tau tau) ∧
 e_typ (tslg,ts) T_e (e_v v) (t_tau tau) b ∧

 SOME assigned_sl = assign (scopest ⧺ gscope) v l ∧
 (SOME gscope',SOME scopest') = separate assigned_sl ⇒
   type_scopes_list gscope' tslg ∧
   type_scopes_list scopest' ts ∧
   star_not_in_sl scopest'
Proof               
fs[Once e_typ_cases] >>
REPEAT STRIP_TAC >>  
IMP_RES_TAC v_typ_always_lval >>
gvs[] >>
IMP_RES_TAC assign_typed_verbose 
QED

              

Theorem lookup_map_gsl_only[local]:
∀ tsl tslg varn x t .
 lookup_map tslg varn = SOME t ∧
 lookup_map tsl  varn  = NONE ∧
 lookup_map (tsl ⧺ tslg) varn = SOME x ⇒
  x = t
Proof
REPEAT GEN_TAC >>
gvs[lookup_map_def] >>
REPEAT (CASE_TAC >> gvs[]) >>
REPEAT STRIP_TAC >>
gvs[] >>

gvs[topmost_map_def] >>
REPEAT (BasicProvers.FULL_CASE_TAC >> gvs[]) >> 

gvs[find_topmost_map_def] >>
REPEAT (BasicProvers.FULL_CASE_TAC >> gvs[]) >> 

IMP_RES_TAC index_find_concat2 >>
gvs[] >>
gvs[INDEX_FIND_EQ_SOME_0]
QED




    

Theorem lookup_map_imp_gsl[local]:
∀ tsl tslg varn x .
lookup_map tsl  varn  = NONE ∧
lookup_map (tsl ⧺ tslg) varn = SOME x ⇒
lookup_map tslg varn = SOME x
Proof
REPEAT GEN_TAC >>
gvs[lookup_map_def] >>
REPEAT (CASE_TAC >> gvs[]) >>
REPEAT STRIP_TAC >>
gvs[] >>

gvs[topmost_map_def] >>
REPEAT (BasicProvers.FULL_CASE_TAC >> gvs[]) >> 

gvs[find_topmost_map_def] >>
REPEAT (BasicProvers.FULL_CASE_TAC >> gvs[]) >>

IMP_RES_TAC index_find_concat1 >>      
IMP_RES_TAC index_find_concat2 >>
gvs[] >>
gvs[INDEX_FIND_EQ_SOME_0]
QED



Theorem ALOOKUP_imp_lookup_map_lemma:
∀ tslg varn t t'.
 LENGTH tslg = 2 /\
 ALOOKUP (EL 0 tslg) (varn) = NONE ∧
 ALOOKUP (EL 1 tslg) (varn) = SOME t ∧
 lookup_map tslg (varn) = SOME t' ⇒
  t = t'
Proof
gvs[lookup_map_def] >>
REPEAT STRIP_TAC >>
Cases_on ‘topmost_map tslg varn’ >> gvs[] >>
Cases_on ‘ALOOKUP x varn’ >> gvs[] >>

gvs[topmost_map_def] >>
Cases_on ‘find_topmost_map tslg varn’ >> gvs[] >>
PairCases_on ‘x'’ >> gvs[] >>
gvs[find_topmost_map_def] >>
 
Cases_on ‘INDEX_FIND 0 (λsc. IS_SOME (ALOOKUP sc varn)) tslg’>> gvs[] >>
gvs[INDEX_FIND_EQ_SOME_0] >>
‘x'0 = 0 ∨ x'0 = 1’ by simp[] >> gvs[] 
QED



Theorem ordered_apply_call[local]:
∀ order s f f'.
 WF_o order ∧  
 order (order_elem_t s) (order_elem_f f) ∧
 order (order_elem_f (funn_name f')) (order_elem_t s) ⇒
 order (order_elem_f (funn_name f')) (order_elem_f f)
Proof
REPEAT STRIP_TAC >>                    
gvs[WF_o_def] >>
RES_TAC
QED








                


fun INST_SR2_EXP_FOR (e', tau, b, frl) =
(*
PairCases_on ‘c’ >> rename1 ‘WT_c (apply_table_f,ext_map,func_map,b_func_map,pars_map,tbl_map)’ >>
*)
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [e', ‘gscope’, ‘scopest’, frl, ‘i_opt’, ‘tsl’, ‘tslg’, tau, b,
                                      ‘order’,‘delta_g’,‘delta_b’, ‘delta_t’,‘delta_x’,‘f’,‘f_called’,‘stmt_called’,‘copied_in_scope’])) >>
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘Prs_n’, ‘apply_table_f’, ‘ext_map’, ‘func_map’, ‘b_func_map’, ‘pars_map’, ‘tbl_map’, ‘get_oracle_index ascope’, ‘random_oracle’])) >> gvs[]


Theorem stmt_to_stmt_single[local]:
∀ stmt stmt'  c order delta_g delta_b delta_x  delta_t tslg tsl
       scopest scopest' gscope gscope' ascope ascope' status status'  framel f Prs_n 
       txdl tau.                                      
                                        
 WT_c c order tslg delta_g delta_b delta_x delta_t  Prs_n ∧                                
 type_scopes_list scopest tsl ∧
 type_scopes_list gscope tslg ∧
 star_not_in_sl scopest ∧

 SOME (txdl,tau) = t_lookup_funn f delta_g delta_b delta_x ∧
 args_t_same (MAP FST txdl) tsl ∧
 stmt_red c (ascope ,gscope,           [(f,[stmt] , scopest )], status )
            (ascope',gscope',framel ⧺ [(f,[stmt'], scopest')], status') ∧
 stmt_typ (tslg,tsl) (order,f,delta_g,delta_b,delta_x,delta_t) Prs_n stmt ⇒

 stmt_typ (tslg,tsl) (order,f,delta_g,delta_b,delta_x,delta_t) Prs_n stmt' ∧   
 type_frame_tsl scopest' tsl ∧
 type_scopes_list gscope' tslg
Proof
Induct >>
REPEAT GEN_TAC >>
STRIP_TAC >|  [
                                      
 (*****************************)
 (*   stmt_empty              *)
 (*****************************)
 fs[Once stmt_sem_cases]
 ,                                      

 (*****************************)
 (*   stmt_assign             *)
 (*****************************)
 OPEN_STMT_RED_TAC “stmt_ass l e” >>
 gvs[] >| [
   
   SIMP_TAC list_ss [Once stmt_typ_cases] >>
   gvs[clause_name_def] >>
   fs[type_frame_tsl_def] >>
    
   OPEN_STMT_TYP_TAC “stmt_ass l e” >>
   fs[clause_name_def] >>
   gvs[] >| [
     (* any lval *)
     (* we know that v is well typed with tau' which is the same type that types the lval l
        what we need to show is that the result scope list after the assignment preserves the original type *)
     ‘LENGTH tslg = 2’ by fs[WT_c_cases] >>
     ‘LENGTH gscope = 2’ by (IMP_RES_TAC type_scopes_list_LENGTH >> gvs[]) >>
 
     drule assign_e_is_wt >> STRIP_TAC >> 
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
     [`l `, ‘scopest’, ‘tsl’,‘gscope’,‘ (order,f,delta_g,delta_b,delta_x,delta_t)’,‘scopest'’,‘gscope'’,
      ‘tau'’,‘b’, ‘scope_list'’,‘v’])) >>
     gvs[]  
     ,  
     ‘LENGTH tslg = 2’ by fs[WT_c_cases] >>
     ‘LENGTH gscope = 2’ by (IMP_RES_TAC type_scopes_list_LENGTH >> gvs[]) >>
     IMP_RES_TAC assign_to_null_same_scl >>
     gvs[]            
    ]                 
   ,
   (* Header stack element *)
   OPEN_STMT_TYP_TAC “stmt_ass l e” >>
   gvs[lval_unred_index_def, get_ectx_def] >>
   drule_all lval_update_index_typed >>
   strip_tac >>
   ASSUME_SR_EXP_FOR ‘e''’ >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   INST_SR2_EXP_FOR (‘e'''’, ‘t_tau (tau_bit w)’, ‘b''’, ‘framel’) >>
   SIMP_TAC list_ss [Once stmt_typ_cases] >>
   gvs[clause_name_def, type_frame_tsl_def] >>
   disj1_tac >>
   qexistsl_tac [‘tau'’, ‘b’] >>
   simp[] >>
   first_x_assum irule >>
   first_assum $ irule_at Any
   ,
   (* SR_e case*)

   SIMP_TAC list_ss [Once stmt_typ_cases] >>
   gvs[Once stmt_typ_cases, clause_name_def, get_ectx_def] >>
   rfs[type_frame_tsl_def] >>
   ASSUME_SR_EXP_FOR ‘e’  >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   INST_SR2_EXP_FOR (‘e''’, ‘t_tau tau'’, ‘b’, ‘framel’)  >>
   srw_tac [SatisfySimps.SATISFY_ss][]
 ]    
            
,

(*****************************)
(*   stmt_cond               *)
(*****************************)

(* remove the induction hypotheses *)
 schneiderUtils.POP_NO_TAC 9 >>
 schneiderUtils.POP_NO_TAC 8 >>

        
 (* we need to prove it directly from the IH *)
 (* first show that stmt makes a reduction and also it is well typed*)

 OPEN_STMT_RED_TAC “(stmt_cond e stmt stmt')” >>
 FIRST_X_ASSUM MP_TAC >>
 STRIP_TAC >| [ 
   OPEN_STMT_TYP_TAC “(stmt_cond e stmt stmt')” >>    
   srw_tac [boolSimps.DNF_ss][] >>
   fs[type_frame_tsl_def]
   ,
   OPEN_STMT_TYP_TAC “(stmt_cond e stmt stmt')” >>    
   srw_tac [boolSimps.DNF_ss][] >>
   fs[type_frame_tsl_def]
   ,
   SIMP_TAC list_ss [Once stmt_typ_cases] >>
   gvs[Once stmt_typ_cases, clause_name_def] >>
   rfs[type_frame_tsl_def, get_ectx_def] >>
   ASSUME_SR_EXP_FOR ‘e’  >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   INST_SR2_EXP_FOR (‘e''’, ‘t_tau tau_bool’, ‘b’, ‘framel’)  >>
   srw_tac [SatisfySimps.SATISFY_ss][]
   ] 
 ,
        
 (*****************************)
 (*   stmt_block              *)
 (*****************************)

 (* the block will never make a step to the same block, it should add 1 to the blocks *)
 OPEN_STMT_RED_TAC “stmt_block l stmt” >>
 gvs[]
 ,
        
 (*****************************)
 (*   stmt_ret                *)
 (*****************************)

 IMP_RES_TAC fr_len_from_a_frame_theorem >| [

   (* when the frame is being return *)            
            
   OPEN_STMT_TYP_TAC “stmt_ret e” >>
   fs[clause_name_def] >> 

   OPEN_STMT_RED_TAC “stmt_ret e” >>
   gvs[get_ectx_def] >>

   (* when a single block return e , then use the SR_e *)

   SIMP_TAC list_ss [Once stmt_typ_cases] >>
   gvs[clause_name_def] >>
   ASSUME_SR_EXP_FOR ‘e’  >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   INST_SR2_EXP_FOR (‘e''’, ‘t_tau tau'’, ‘b’, ‘[(f_called,[stmt_called],copied_in_scope)]’) >>
   gvs[type_frame_tsl_def] >>              
   srw_tac [SatisfySimps.SATISFY_ss][]
   ,

   (* when a single block has a return v it reduces to stmt empty which is always well typed *)

      
   OPEN_STMT_TYP_TAC “stmt_ret e” >>
   fs[clause_name_def] >>

   OPEN_STMT_RED_TAC “stmt_ret e” >>
   gvs[get_ectx_def] >>
     
   SIMP_TAC list_ss [Once stmt_typ_cases] >>
   gvs[clause_name_def] >>
   fs[type_frame_tsl_def] >>

   (* for just a reduction from e to e'' *)
   ASSUME_SR_EXP_FOR ‘e’  >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   INST_SR2_EXP_FOR (‘e''’, ‘t_tau tau'’, ‘b’, ‘[]’)  >>

   gvs[type_frame_tsl_def] >>              
   srw_tac [SatisfySimps.SATISFY_ss][]
 ]                                               
 ,
        
(*****************************)
(*   stmt_seq                *)
(*****************************)
 schneiderUtils.POP_NO_TAC 8 >>

 OPEN_STMT_RED_TAC “stmt_seq stmt stmt'” >>
 FIRST_X_ASSUM MP_TAC >>
 STRIP_TAC >| [  
    FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`stmt1'`, ‘c’, ‘order’, ‘delta_g’, ‘delta_b’, ‘delta_x’, ‘delta_t’, ‘tslg’,‘tsl’,
                            ‘scopest’,‘scopest'’,‘gscope’, ‘gscope'’,‘ascope’,‘ascope'’,‘status_running’,‘status_running’,‘framel’,
                            ‘f’, ‘Prs_n’ ,‘txdl’,‘tau’])) >>
    gvs[] >>
    OPEN_STMT_TYP_TAC “stmt_seq stmt stmt'” >>
    rfs[] >> gvs[] >>
    SIMP_TAC list_ss [Once stmt_typ_cases] >> gvs[] 
    ,  
    OPEN_STMT_TYP_TAC “stmt_seq stmt stmt'” >>
    FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`stmt''`, ‘c’, ‘order’, ‘delta_g’, ‘delta_b’, ‘delta_x’, ‘delta_t’, ‘tslg’,‘tsl’,
                             ‘scopest’,‘scopest'’,‘gscope’, ‘gscope'’,‘ascope’,‘ascope'’,‘status_running’,‘status'’,‘[]’,‘f’,
                             ‘Prs_n’ ,‘txdl’,‘tau’])) >> 
    rfs[] >> gvs[type_frame_tsl_def]          
    ,
    FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`stmt''`, ‘c’, ‘order’, ‘delta_g’, ‘delta_b’, ‘delta_x’, ‘delta_t’, ‘tslg’,‘tsl’,
                             ‘scopest’,‘scopest'’,‘gscope’, ‘gscope'’,‘ascope’,‘ascope'’,‘status_running’,‘status'’,‘[]’,‘f’,
                             ‘Prs_n’ ,‘txdl’,‘tau’])) >>  

   gvs[] >>       
   OPEN_STMT_TYP_TAC “stmt_seq stmt stmt'” >>
   gvs[] 
 ]
 ,
 
 (*****************************)
 (*   stmt_trans              *)
 (*****************************)

 IMP_RES_TAC fr_len_from_a_frame_theorem >| [
 (* whenever there is a frame, it means that there were a reduction in e or e' *)
   OPEN_STMT_TYP_TAC “stmt_trans e” >>
   fs[clause_name_def] >>

   OPEN_STMT_RED_TAC “stmt_trans e” >>
   gvs[get_ectx_def] >>
   
   SIMP_TAC list_ss [Once stmt_typ_cases] >>
   gvs[clause_name_def] >>
   fs[type_frame_tsl_def] >> 

   ASSUME_SR_EXP_FOR ‘e’ >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   INST_SR2_EXP_FOR (‘e''’, ‘t_string_names_a x_list’, ‘b’, ‘[(f_called,[stmt_called],copied_in_scope)]’)  >>                
   gvs[] >>             
   srw_tac [SatisfySimps.SATISFY_ss][]                    
   ,

   OPEN_STMT_TYP_TAC “stmt_trans e” >>
   fs[clause_name_def] >>

   OPEN_STMT_RED_TAC “stmt_trans e” >>
   gvs[get_ectx_def] >>

      
   SIMP_TAC list_ss [Once stmt_typ_cases] >>
   gvs[clause_name_def] >>
   fs[type_frame_tsl_def] >>

   ASSUME_SR_EXP_FOR ‘e’ >>
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
   INST_SR2_EXP_FOR (‘e''’, ‘t_string_names_a x_list’, ‘b’, ‘[]’)  >>  
   gvs[] >>             
   srw_tac [SatisfySimps.SATISFY_ss][]
 ]
 ,

 (*****************************)
 (*   stmt_app                *)
 (*****************************)  

 IMP_RES_TAC fr_len_from_a_frame_theorem >| [
   OPEN_STMT_TYP_TAC “stmt_app s l” >>
   fs[clause_name_def] >>

   OPEN_STMT_RED_TAC “stmt_app s l” >>
   gvs[get_ectx_def] >>

   (*when all the args are not fully reduced, there might be a chance to create a framel *)

   SIMP_TAC list_ss [Once stmt_typ_cases] >>
   gvs[clause_name_def] >>
   fs[type_frame_tsl_def] >>
   IMP_RES_TAC index_not_const_in_range >>
    
   (* now we need to know what e has been updated, in order to ensure that it is well typed. *)
   imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
   qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>  
   ASSUME_SR_EXP_FOR ‘(EL i (MAP (λ(e_,e'_). e_) (e_e'_list : (e # e) list)))’ >> 
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`e'`, ‘gscope’, ‘scopest’, ‘[(f_called,[stmt_called],copied_in_scope)]’, ‘i_opt’, ‘tsl’,
    ‘tslg’, ‘ (t_tau (EL i (MAP (λ(e_,tau_,b_). tau_) (e_tau_b_list: (e # tau # bool) list))))’,
    ‘(EL i (MAP (λ(e_,tau_,b_). b_) (e_tau_b_list : (e # tau # bool) list)))’,‘order’,‘delta_g’,‘delta_b’, ‘delta_t’,
    ‘delta_x’,‘f’,‘f_called’,‘stmt_called’,‘copied_in_scope’])) >>
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘Prs_n’ ,‘apply_table_f’, ‘ext_map’, ‘func_map’, ‘b_func_map’, ‘pars_map’, ‘tbl_map’, ‘get_oracle_index ascope’, ‘random_oracle’])) >> gvs[] >>
   gvs[] >>


   
   subgoal ‘e_typ (tslg,tsl) (order,f,delta_g,delta_b,delta_x,delta_t)
            (EL i (MAP (λ(e_,e'_). e_) e_e'_list))
            (t_tau (EL i (MAP (λ(e_,tau_,b_). tau_) e_tau_b_list)))
            (EL i (MAP (λ(e_,tau_,b_). b_) e_tau_b_list))’ >-
    (FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`i`])) >>
     gvs[] >>
     ‘LENGTH (MAP (λ(e_,tau_,b_). e_) e_tau_b_list) =
      LENGTH (MAP (λ(e_,e'_). e_) e_e'_list)’ by fs[MAP_EQ_EVERY2] >> 
     gvs[]) >>

     
   gvs[] >>
              
   Q.EXISTS_TAC ‘ZIP (MAP (λ(e_,e'_). e'_) e_e'_list,
                ZIP( (MAP (λ(e_,tau_,b_). tau_) e_tau_b_list),
                      LUPDATE b' i  (MAP (λ(e_,tau_,b_). b_) e_tau_b_list)  ))’ >>
   rw[] >>


   ‘LENGTH (MAP (λ(e_,tau_,b_). e_) e_tau_b_list) =
    LENGTH (MAP (λ(e_,e'_). e_) e_e'_list)’ by fs[MAP_EQ_EVERY2] >>
   gvs[] >>
   gvs[map_distrub, map_rw1, LENGTH_MAP] >> 
   Cases_on ‘i=i'’ >> gvs[] >>  SRW_TAC [] [EL_LUPDATE] 
   
   , 

   (* when all keys are const then transition to a state null=  call a func *)
   OPEN_STMT_TYP_TAC “stmt_app s l” >>
   fs[clause_name_def] >>

   OPEN_STMT_RED_TAC “stmt_app s l” >>
   gvs[get_ectx_def] >| [

     SIMP_TAC list_ss [Once stmt_typ_cases] >>
     gvs[clause_name_def] >>
     fs[type_frame_tsl_def] >>

     DISJ2_TAC >>                       
                                
     SIMP_TAC list_ss [Once e_typ_cases] >>
     gvs[] >>
    
     fs[WT_c_cases] >>
     fs[table_map_typed_def] >>
                       
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
      [`s`, `MAP (λ(e_,mk_). mk_) (e_mk_list : (e # mk) list)`, ‘f''’,‘f'’,‘e'_list’,
       ‘MAP (λ(e_,mk_). e_) (e_mk_list : (e # mk) list)’,‘MAP (λv_. e_v v_) v_list’,‘ascope’])) >>    
     gvs[] >>
  
     Q.EXISTS_TAC ‘tau_bot’ >>
     Q.EXISTS_TAC ‘ZIP (MAP (λv_. e_v v_) v_list ,
                   ZIP (MAP (λ(t,x,d). t) txdl' , ZIP ( MAP (λ(t,x,d). x) txdl' , ZIP ( MAP (λ(t,x,d). d) txdl' , MAP (\(td) . F ) txdl'))))’ >>                             
     gvs[] >>
     gvs[map_quad_zip112, LENGTH_MAP] >>    
     fs[LENGTH_MAP, clause_name_def] >> rw[] >>
     gvs[map_distrub_penta] >>
     gvs[map_quad_zip112, LENGTH_MAP] >>
     gvs[GSYM ZIP_tri_id2]  >| [ 
         gvs[t_lookup_funn_def]
         ,
         subgoal ‘EL i (MAP (λtd. F) txdl') = F’ >-
          (  ‘i < LENGTH txdl'’ by gvs[] >>
             IMP_RES_TAC F_list_lemma >> gvs[]) >>
         rfs[] >>

         FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`i`])) >>       
         gvs[] >>
         
         IMP_RES_TAC vl_types_evl_F >> gvs[]
                             
         ,
         
         IMP_RES_TAC directionless_lval_f >>
         subgoal ‘∀ (l:(tau#string#d)list) . (MAP (λd. F) (MAP (λ(t,x,d). d) l)) = (MAP (λtd. F) l)’ >-
          (Induct >> gvs[]) >>

         
         FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘txdl'’])) >>
         gvs[]  
         ,
         (* tbl_map for s is defined, then delta_t is not empty*)
         (** and this because if tbl_map returns something, then indeed we
             can find something in the domain of delta_t, and if we find something
             in the dmain of delta_t, then indeed it is not empty*)            
         
         IMP_RES_TAC ordered_apply_call
       ]

     ,
     (*via SR*) (* i am repeating the proof of SR_stmt_newframe*)
     SIMP_TAC list_ss [Once stmt_typ_cases] >>
     gvs[clause_name_def] >>
     fs[type_frame_tsl_def] >>

     subgoal ‘ e_typ (tslg,tsl) (order,f,delta_g,delta_b,delta_x,delta_t)
               (EL i (MAP (λ(e_,e'_). e_) e_e'_list))
               (t_tau (EL i (MAP (λ(e_,tau_,b_). tau_) e_tau_b_list)))
               (EL i (MAP (λ(e_,tau_,b_). b_) e_tau_b_list)) ’ >-
      ((* we know that i is less than the length, then the pos of e is well typed*)
      IMP_RES_TAC index_not_const_in_range   >>
      FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`i`])) >>
      gvs[] >>
      
      (* we know that i is indeed less than the list *)
      subgoal ‘i < LENGTH e_tau_b_list’ >- (
        IMP_RES_TAC index_not_const_in_range >>
        gvs[LIST_EQ_REWRITE] )>> gvs[]) >>
     

     (* we know that we are ceating one single frame or nothing *)

     
     ASSUME_TAC SR_e >>
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`])) >>
     LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`(EL i (MAP (λ(e_,tau_,b_). e_) (e_tau_b_list:(e # tau # bool) list)))`])) >>
     fs[sr_exp_def] >>           
     
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`e'`, ‘gscope’, ‘scopest’, ‘[]’, ‘i_opt’, ‘tsl’, ‘tslg’,
                  ‘ (t_tau (EL i (MAP (λ(e_,tau_,b_). tau_) (e_tau_b_list: (e # tau # bool) list))))’,
                  ‘(EL i (MAP (λ(e_,tau_,b_). b_) (e_tau_b_list : (e # tau # bool) list)))’,
                  ‘order’,‘delta_g’,‘delta_b’, ‘delta_t’,‘delta_x’,‘f’,‘f_called’,‘stmt_called’,‘copied_in_scope’])) >>
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘Prs_n’, ‘apply_table_f’, ‘ext_map’, ‘func_map’, ‘b_func_map’, ‘pars_map’, ‘tbl_map’, ‘get_oracle_index ascope’, ‘random_oracle’])) >> gvs[] >>
     imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
     qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>

     gvs[] >>
     gvs[] >>             
     srw_tac [SatisfySimps.SATISFY_ss][] >>

     (*1*)        
     Q.EXISTS_TAC ‘ZIP(LUPDATE e' i (MAP (λ(e_,e'_). e_) e_e'_list),
                       ZIP( MAP (λ(e_,tau_,b_). tau_) e_tau_b_list,
                            LUPDATE b' i (MAP (λ(e_,tau_,b_). b_) e_tau_b_list)))’ >> rw[] >>
     rfs[map_distrub] >>

     ‘LENGTH (LUPDATE e' i (MAP (λ(e_,e'_). e_) e_e'_list)) =
      LENGTH (MAP (λ(e_,tau_,b_). tau_) e_tau_b_list)’ by (IMP_RES_TAC MAP_EQ_EVERY2 >> gvs[]) >>
     rfs[map_distrub] >>
                     
     Cases_on `i' = i` >> gvs[] >> SRW_TAC [] [EL_LUPDATE] 
   ]
 ]        
 ,

 (*****************************)
 (*   stmt_ext                *)
 (*****************************)
 PairCases_on ‘c’ >>
 rename1 ‘WT_c
          (apply_table_f,ext_map,func_map,b_func_map,pars_map,tbl_map,
           get_oracle_index,set_oracle_index,random_oracle) order tslg
          delta_g delta_b delta_x delta_t Prs_n’ >>
 fs[Once stmt_sem_cases] >>
 SIMP_TAC list_ss [Once stmt_typ_cases] >>
 gvs[clause_name_def, type_frame_tsl_def] >>
 fs[Once stmt_typ_cases] >>
 ASSUME_TAC typ_scope_list_ext_out_scope_lemma >>
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL
         [`f`, `apply_table_f`, ‘ext_map’,‘func_map’,‘b_func_map’,‘pars_map’,‘tbl_map’,‘set_oracle_index’,‘get_oracle_index’, ‘random_oracle’, ‘order’,‘tslg’,‘delta_g’,‘delta_b’,‘delta_x’,
               ‘ascope’,‘ascope'’,‘gscope’,‘scopest’,‘scopest'’,‘status'’,‘ext_fun’,‘tsl’,‘tau’,‘txdl’, ‘delta_t’, ‘Prs_n’])) >>
 imp_res_tac $ GEN_ALL $ fst $ EQ_IMP_RULE $ SPEC_ALL WT_c_ec >>
 qpat_x_assum ‘!oracle_index. _’ (fn thm => assume_tac $ Q.SPEC ‘get_oracle_index ascope’ thm) >>
 gvs[]
]
QED






       
Theorem stmtl_len_from_in_frame_theorem:
∀ stmt stmtl ascope ascope' gscope gscope' scopest scopest' f c status status' framel.
  (stmt_red c ( ascope ,  gscope  , [ (f, [stmt], scopest )]           , status)
              ( ascope',  gscope' , framel ++ [ (f, stmtl , scopest')] , status')) ⇒
                ((LENGTH stmtl = LENGTH [stmt] + 1 ∨ (LENGTH stmtl = LENGTH [stmt])))
Proof
Induct >>
REPEAT GEN_TAC >>
STRIP_TAC >~ [‘LENGTH stmtl = LENGTH [stmt_seq stmt stmt'] + 1 ∨
               LENGTH stmtl = LENGTH [stmt_seq stmt stmt']’] >-
( OPEN_STMT_RED_TAC “stmt_seq stmt stmt'” >>
  gvs[] >>
  RES_TAC >>
  gvs[] ) >> fs[Once stmt_sem_cases]
QED

    








Theorem stmtl_stmt_seq_typed_lemma[local]:
∀ stmt_res stmt Prs_n T_e t_scope_list_g  t_scope_res t_scope_list.
stmtl_typ (t_scope_list_g,t_scope_res::t_scope_list) T_e Prs_n [stmt_res; stmt] ⇒
stmt_typ  (t_scope_list_g,t_scope_res::t_scope_list) T_e Prs_n  stmt_res ∧
stmt_typ  (t_scope_list_g,t_scope_list) T_e Prs_n  stmt
Proof
gvs[stmtl_typ_cases] >>
gvs[type_ith_stmt_def] >>
REPEAT STRIP_TAC >| [
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘0’])) >>
 gvs[] >>
 gvs[NOT_NIL_EQ_LENGTH_NOT_0]   
 ,
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘1’])) >>
 gvs[]     
]
QED





Definition init_from_tau_typed_def:
 init_from_tau_typed t (ty:'a itself) =
  !random_oracle i.
  tau_wf t ==>
  v_typ (FST $ init_from_tau random_oracle i t) (t_tau t) F
End

Definition init_stl_from_tau_typed_def:
 init_stl_from_tau_typed l (ty:'a itself) =
  !st:(string#tau). MEM st l ==> init_from_tau_typed (SND st) (ty:'a itself)
End
   
Definition init_st_tup_from_tau_typed_def:
 init_st_tup_from_tau_typed st_tup (ty:'a itself) =
  init_from_tau_typed (SND st_tup) (ty:'a itself)
End

     


Theorem init_EL_lemma[local]:
!i l random_oracle i'.
i < LENGTH l ==>
 ( FST $ init_from_tau random_oracle i' (SND (EL i l)) = EL i (MAP (λ(x,tau). FST $ init_from_tau random_oracle i' tau) l)) /\
        (t_tau (SND (EL i l)) = t_tau (EL i (MAP SND l)))
Proof
Induct_on ‘l’ >>
Induct_on ‘i’ >>
gvs[] >| [
 rpt strip_tac >> PairCases_on ‘h’ >> gvs[]
 ,
 strip_tac >> gvs[EL_MAP]
]
QED


Theorem FOLDL_init_from_tau_SNOC[local]:
!t t' random_oracle h' r.
FST
 (FOLDL
    (λ(l,i') (x,tau).
         (λ(v,i''). (v::l,i''))
           (init_from_tau random_oracle i' tau)) (SNOC h' t',r) t) =
SNOC h' (FST
 (FOLDL
    (λ(l,i') (x,tau).
         (λ(v,i''). (v::l,i''))
           (init_from_tau random_oracle i' tau)) (t',r) t))
Proof
Induct >> (
 rpt strip_tac >>
 gs[FOLDL]
) >>
PairCases_on ‘h’ >>
gvs[] >>
Cases_on ‘init_from_tau random_oracle r h1’ >> gs[] >>
qpat_assum ‘!random_oracle h'. _’ (fn thm => REWRITE_TAC[GSYM thm]) >>
gs[]
QED

Theorem FOLDL_init_from_tau_SNOC_tup[local]:
!t t' random_oracle h' r.
FST
 (FOLDL
    (λ(l,i') (x,tau).
         (λ(v,i''). ((x,v)::l,i''))
           (init_from_tau random_oracle i' tau)) (SNOC h' t',r) t) =
SNOC h' (FST
 (FOLDL
    (λ(l,i') (x,tau).
         (λ(v,i''). ((x,v)::l,i''))
           (init_from_tau random_oracle i' tau)) (t',r) t))
Proof
Induct >> (
 rpt strip_tac >>
 gs[FOLDL]
) >>
PairCases_on ‘h’ >>
gvs[] >>
Cases_on ‘init_from_tau random_oracle r h1’ >> gs[] >>
qpat_assum ‘!random_oracle h'. _’ (fn thm => REWRITE_TAC[GSYM thm]) >>
gs[]
QED

(* TODO: Generalise *)
Theorem FOLDL_init_from_tau_APPEND[local]:
!t random_oracle q r.
FST
 (FOLDL
    (λ(l,i') (x,tau).
         (λ(v,i''). (v::l,i''))
           (init_from_tau random_oracle i' tau)) ([q],r) t) =
FST
 (FOLDL
    (λ(l,i') (x,tau).
         (λ(v,i''). (v::l,i''))
           (init_from_tau random_oracle i' tau)) ([],r) t) ++ [q]
Proof
Induct >> (
 rpt strip_tac >>
 gs[FOLDL]
) >>
PairCases_on ‘h’ >>
gvs[] >>
Cases_on ‘init_from_tau random_oracle r h1’ >> gs[] >>
‘!l. l ++ [q'; q] = (SNOC q' l) ++ [q]’ by gs[] >>
ASM_REWRITE_TAC[] >>
REWRITE_TAC[GSYM FOLDL_init_from_tau_SNOC] >>
REWRITE_TAC[SNOC] >>
‘!l. l ++ [q] = (SNOC q l)’ by gs[] >>
qpat_assum ‘!l. l ++ [q] = (SNOC q l)’ (fn thm => REWRITE_TAC[thm]) >>
REWRITE_TAC[GSYM FOLDL_init_from_tau_SNOC] >>
REWRITE_TAC[SNOC]
QED

(* L-folding using init_from_tau preserves LENGTH *)
(* TODO: Generalise *)
Theorem FOLDL_init_from_tau_LENGTH[local]:
!t random_oracle q r xl vl r'.
 LENGTH $ FST $ FOLDL
  (λ(x_v_l,i') (x,tau).
       (λ(v,i''). (v::x_v_l,i''))
         (init_from_tau random_oracle i' tau)) ([q],r) t = SUC $ LENGTH t
Proof
Induct >> (
 gs[]
) >>
rpt strip_tac >>
PairCases_on ‘h’ >>
gs[] >>
Cases_on ‘init_from_tau random_oracle r h1’ >>
gs[] >>
REWRITE_TAC[GSYM SNOC] >>
REWRITE_TAC[Once FOLDL_init_from_tau_SNOC] >>
gs[LENGTH_SNOC]
QED

(* Every entry of the list of initial values is a value
 * initialised by init_from_tau, for some oracle index *)
Theorem FOLDL_init_from_tau_oracle_index[local]:
!t random_oracle i r.
 i < LENGTH t ==>
 ?j.
   EL i
     (REVERSE
        (FST
           (FOLDL
              (λ(l,i') (x,tau).
                   (λ(v,i''). (v::l,i''))
                     (init_from_tau random_oracle i' tau)) ([],r) t))) =
   FST (init_from_tau random_oracle j (EL i (MAP SND t)))                     
Proof
Induct >> (
 gs[]
) >>
rpt strip_tac >>
PairCases_on ‘h’ >>
gs[] >>
Cases_on ‘init_from_tau random_oracle r h1’ >>
gs[] >>
REWRITE_TAC[GSYM SNOC] >>
REWRITE_TAC[Once FOLDL_init_from_tau_SNOC] >>
gs[REVERSE_SNOC] >>
Cases_on ‘i’ >- (
 gs[] >>
 qexists_tac ‘r’ >>
 gs[]
) >>
gs[]
QED

Theorem FOLDL_init_from_tau_MAP_SND[local]:
!t random_oracle q h0 r xl vl r'.
FST
 (FOLDL
    (λ(l,i') (x,tau).
         (λ(v,i''). (v::l,i'')) (init_from_tau random_oracle i' tau))
    ([q],r) t) =
 MAP SND
  (FST
    (FOLDL
       (λ(x_v_l,i') (x,tau).
            (λ(v,i''). ((x,v)::x_v_l,i''))
              (init_from_tau random_oracle i' tau)) ([(h0,q)],r) t))
Proof
Induct >> (
 gs[]
) >>
rpt strip_tac >>
PairCases_on ‘h’ >>
gs[] >>
Cases_on ‘init_from_tau random_oracle r h1’ >>
gs[] >>
REWRITE_TAC[GSYM SNOC] >>
REWRITE_TAC[Once FOLDL_init_from_tau_SNOC_tup] >>
gs[SNOC] >>
qpat_assum ‘!random_oracle q. _’ (fn thm => REWRITE_TAC[GSYM thm]) >>
REWRITE_TAC[GSYM SNOC_APPEND] >>
REWRITE_TAC[GSYM FOLDL_init_from_tau_SNOC] >>
gs[]
QED



(* L-folding using init_from_tau preserves the IDs as the first
 * list elements *)
(* TODO: Generalise *)
Theorem FOLDL_init_from_tau_identifiers[local]:
!t random_oracle h0 q r xl vl r'.
 LENGTH xl = LENGTH vl ==>
 FOLDL
  (λ(x_v_l,i') (x,tau).
       (λ(v,i''). ((x,v)::x_v_l,i''))
         (init_from_tau random_oracle i' tau)) ([(h0,q)],r) t =
   (ZIP (xl,vl),r') ==>
xl = REVERSE (h0::MAP FST t)
Proof
Induct >> (
 gs[] >>
 rpt strip_tac
) >- (
 Cases_on ‘xl’ >> Cases_on ‘vl’ >>  gs[ZIP_EQ_NIL]
) >>
PairCases_on ‘h’ >>
gs[] >>
Cases_on ‘init_from_tau random_oracle r h1’ >>
gs[] >>
‘xl = [] ⇔ vl = []’ by (Cases_on ‘xl’ >> Cases_on ‘vl’ >> gs[]) >>
FULL_SIMP_TAC bool_ss [GSYM SNOC] >>
‘FST $ FOLDL
          (λ(x_v_l,i') (x,tau).
               (λ(v,i''). ((x,v)::x_v_l,i''))
                 (init_from_tau random_oracle i' tau))
          (SNOC (h0,q) (SNOC (h0',q') []),r'') t = ZIP (xl,vl)’ by gs[] >>
FULL_SIMP_TAC bool_ss [Once FOLDL_init_from_tau_SNOC_tup] >>
‘LAST xl = h0 /\ FRONT xl = REVERSE (MAP FST t) ⧺ [h0']’ suffices_by (
 rpt strip_tac >>
 ‘xl = (FRONT xl) ++ [LAST xl]’ by (
  Cases_on ‘xl’ >> Cases_on ‘vl’ >> gs[] >>
  ‘h::t' = SNOC (LAST (h::t')) (FRONT (h::t'))’ by gs[GSYM SNOC_LAST_FRONT] >>
  gs[]
 ) >>
 gs[]
) >>
strip_tac >- (     
 imp_res_tac ZIP_LAST >>
 LAST_ASSUM irule >>
 qexistsl_tac [‘q’, ‘FST
          (FOLDL
             (λ(x_v_l,i') (x,tau).
                  (λ(v,i''). ((x,v)::x_v_l,i''))
                    (init_from_tau random_oracle i' tau)) ([(h0',q')],r'') t)’] >>
 gs[]
) >>
gs[] >>
qpat_x_assum ‘!random_oracle. _’ irule >>
Cases_on ‘FOLDL
            (λ(x_v_l,i') (x,tau).
                 (λ(v,i''). ((x,v)::x_v_l,i''))
                   (init_from_tau random_oracle i' tau)) ([(h0',q')],r'') t’ >>
qexistsl_tac [‘q'’, ‘r''’, ‘r'''’, ‘random_oracle’, ‘FRONT vl’] >>
gs[] >>
Cases_on ‘xl’ >> Cases_on ‘vl’ >> gs[] >>
‘FRONT (q'' ⧺ [(h0,q)]) = FRONT ((h,h')::ZIP (t',t''))’ by gs[] >>
FULL_SIMP_TAC bool_ss [GSYM SNOC_APPEND, FRONT_SNOC] >>
gs[FRONT_CONS] >>
REWRITE_TAC[GSYM ZIP_def] >>
gs[ZIP_FRONT]
QED


Theorem FOLDL_init_from_tau_stack_typed[local]:
!n acc i random_oracle tau.
 (!random_oracle i. v_typ (FST $ init_from_tau random_oracle i tau) (t_tau tau) F) ==>
 EVERY (\v. v_typ v (t_tau tau) F) acc ==>
 ?acc' i'.
  FOLDL (\(v_l, i') tau'. let (v, i'') = init_from_tau random_oracle i' tau' in (v::v_l, i'')) (acc, i) (REPLICATE n tau) = (acc', i') /\
  LENGTH acc' = LENGTH acc + n /\
  EVERY (\v. v_typ v (t_tau tau) F) acc'
Proof
Induct >> (
 gs[]
) >>
rpt strip_tac >>
Cases_on ‘init_from_tau random_oracle i tau’ >>
gs[] >>
‘v_typ q (t_tau tau) F’ by metis_tac[FST] >>
first_x_assum (qspecl_then [‘q::acc’, ‘r’, ‘random_oracle’, ‘tau’] mp_tac) >>
gs[] >>
strip_tac >>
gs[ADD1]
QED

Theorem init_from_tau_is_typed:
!(ty:'a itself).
 (∀t. init_from_tau_typed t ty ) ∧
 (∀l. init_stl_from_tau_typed l ty) ∧
 (∀(st:(string#tau)). init_st_tup_from_tau_typed st ty)  
Proof
strip_tac >>
Mutual.MUTUAL_INDUCT_TAC tau_mutual_induction >~ [‘∀s. init_from_tau_typed (tau_xtl s l) ty’] >- (
 strip_tac >>
 gvs[init_from_tau_typed_def] >>
 rpt strip_tac >>
 Cases_on ‘s’ >>
 Cases_on ‘l’ >>
 gvs[init_from_tau_def, Once v_typ_cases, clause_name_def, tau_wf_def] >| [
  (* struct case *)

  (* Step 1: The witness is the original list of IDs, zipped with the values from init_from_tau,
   * and the original taus.

     First subgoal is exact agreement of init function applied to struct, with FOLDR'd init function on struct content. This needs to take into account the i's.

     Second subgoal should just be lambda and tuple technicalities.

     Third subgoal states well-typedness of all the individual elements. This needs to make use of the IH.
   * *)

   qexists_tac ‘ZIP(MAP(λ(x,tau). x) (h::t),
                ZIP (REVERSE $ FST (FOLDL (λ(l,i') (x:string,tau). (λ(v,i''). (v::l,i''))
                         (init_from_tau random_oracle i' tau)) ([],i) (h::t)) ,
                       MAP (λ(x,tau). tau) (h::t)))’ >>
         
   gvs[] >>
   PairCases_on ‘h’ >> gvs[] >>
   rw[] >| [

     Cases_on ‘init_from_tau random_oracle i h1’ >> gs[] >>
    
     Cases_on ‘(FOLDL
                (λ(x_v_l,i') (x,tau).
                     (λ(v,i''). ((x,v)::x_v_l,i''))
                       (init_from_tau random_oracle i' tau)) ([(h0,q)],r) t)’ >>

     rw[] >>
     (* Preconditions of map_distrub *)
     ‘LENGTH (h0::MAP (λ(x,tau). x) t) = LENGTH (REVERSE
                   (FST
                      (FOLDL
                         (λ(l,i') (x,tau).
                              (λ(v,i''). (v::l,i''))
                                (init_from_tau random_oracle i' tau)) ([q],r)
                         t)))’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
     ‘LENGTH (REVERSE
              (FST
                 (FOLDL
                    (λ(l,i') (x,tau).
                         (λ(v,i''). (v::l,i''))
                           (init_from_tau random_oracle i' tau)) ([q],r)
                    t))) = LENGTH (h1::MAP (λ(x,tau). tau) t)’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
     gs[map_distrub] >>

     ‘(FST
       (FOLDL
          (λ(l,i') (x,tau).
               (λ(v,i''). (v::l,i''))
                 (init_from_tau random_oracle i' tau)) ([q],r) t)) =
      MAP SND $ FST $
       FOLDL
          (λ(x_v_l,i') (x,tau).
               (λ(v,i''). ((x,v)::x_v_l,i''))
                 (init_from_tau random_oracle i' tau)) ([(h0,q)],r) t’ by gs[FOLDL_init_from_tau_MAP_SND] >>
     gs[lambda_FST] >>
     ‘?xl vl. q' = ZIP(xl,vl) /\ LENGTH xl = LENGTH vl’ by (
      qexistsl_tac [‘MAP FST q'’, ‘MAP SND q'’] >>
      gs[ZIP_MAP_FST_SND]
     ) >>
     (* A bit clumsy, make better? *)
     imp_res_tac FOLDL_init_from_tau_identifiers >>     
     gs[MAP_ZIP, REVERSE_ZIP] >>
     ‘REVERSE xl = h0::MAP FST t’ suffices_by gs[] >>
     res_tac >>
     gvs[]
     ,
     
     gs[lambda_FST, lambda_SND] >>
     Cases_on ‘init_from_tau random_oracle i h1’ >> gs[] >>
     (* Preconditions of map_distrub *)
     ‘LENGTH (h0::MAP FST t) = LENGTH (REVERSE
                   (FST
                      (FOLDL
                         (λ(l,i') (x,tau).
                              (λ(v,i''). (v::l,i''))
                                (init_from_tau random_oracle i' tau))
                         ((λ(v,i''). ([v],i''))
                            (init_from_tau random_oracle i h1)) t)))’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
     ‘LENGTH (REVERSE
                   (FST
                      (FOLDL
                         (λ(l,i') (x,tau).
                              (λ(v,i''). (v::l,i''))
                                (init_from_tau random_oracle i' tau))
                         ((λ(v,i''). ([v],i''))
                            (init_from_tau random_oracle i h1)) t))) = LENGTH (h1::MAP SND t)’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
     gs[map_distrub] >>
     fs[ZIP_MAP_FST_SND]
     ,

     gvs[init_stl_from_tau_typed_def] >>
     Cases_on ‘init_from_tau random_oracle i h1’ >> gvs[] >>
     (* The special case of i'=0 is a bit easier *)
     fs[Once EL_compute] >> Cases_on ‘i'=0’ >> gvs[EL_CONS] >| [
       FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`(h0,h1)`])) >>
       gvs[init_from_tau_typed_def] >>
       gs[lambda_FST, lambda_SND] >>
       (* use map_distrub, then grab the heads *)
       ‘LENGTH (h0::MAP FST t) = LENGTH (REVERSE
                     (FST
                        (FOLDL
                           (λ(l,i') (x,tau).
                                (λ(v,i''). (v::l,i''))
                                  (init_from_tau random_oracle i' tau))
                           ((λ(v,i''). ([v],i''))
                              (init_from_tau random_oracle i h1)) t)))’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
    ‘LENGTH (REVERSE
                   (FST
                      (FOLDL
                         (λ(l,i') (x,tau).
                              (λ(v,i''). (v::l,i''))
                                (init_from_tau random_oracle i' tau))
                         ((λ(v,i''). ([v],i''))
                            (init_from_tau random_oracle i h1)) t))) = LENGTH (h1::MAP SND t)’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
       gs[map_distrub] >>
       gs[FOLDL_init_from_tau_APPEND, REVERSE_APPEND] >>
       qpat_x_assum ‘!random_oracle. _’ (fn thm => assume_tac $ Q.SPECL [‘random_oracle’, ‘i’] thm) >>
       gs[]
       ,
       
       FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`EL (PRE i') t`])) >>
       subgoal ‘PRE i' < LENGTH t’ >- rfs[] >>
       subgoal ‘MEM (EL (PRE i') t) t’ >- gvs[EL_MEM] >>
       subgoal ‘tau_wf (SND (EL (PRE i') t))’ >- gvs[EVERY_EL, EL_MAP] >>
       gvs[init_from_tau_typed_def] >>
       Cases_on ‘init_from_tau random_oracle i h1’ >> gs[] >>
       (* First, obtain that q is the first element, then grab the tail of the resulting
        * list. Then, obtain that the i'-1th value must be init_from_tau random_oracle i (SND (EL (PRE i') t)) for some i. Specialise the assumption with this i, and you're done. *)
     ‘LENGTH (h0::MAP FST t) = LENGTH (REVERSE
                   (FST
                      (FOLDL
                         (λ(l,i') (x,tau).
                              (λ(v,i''). (v::l,i''))
                                (init_from_tau random_oracle i' tau))
                         ((λ(v,i''). ([v],i''))
                            (init_from_tau random_oracle i h1)) t)))’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
       gs[map_distrub] >>
       gs[FOLDL_init_from_tau_APPEND, REVERSE_APPEND] >>
       gvs[lambda_SND, EL_CONS] >>
       ‘(SND (EL (PRE i') t)) = (EL (PRE i') (MAP SND t))’ by gs[MAP_SND_EL] >>
       gs[] >>
       ‘?i''. FST (init_from_tau random_oracle i'' (EL (PRE i') (MAP SND t))) = EL (PRE i')
             (REVERSE
                (FST
                   (FOLDL
                      (λ(l,i') (x,tau).
                           (λ(v,i''). (v::l,i''))
                             (init_from_tau random_oracle i' tau)) ([],r) t)))’ suffices_by (
        rpt strip_tac >>
        qpat_x_assum ‘!random_oracle. _’ (fn thm => assume_tac $ Q.SPECL [‘random_oracle’, ‘i''’] thm) >>
        gs[]
       ) >>
       metis_tac[FOLDL_init_from_tau_oracle_index]
     ]                              
   ]
   ,

   (* validity bit *)
   gvs[Once v_typ_cases, clause_name_def]
   ,
   
   (* headers case *)
   qexists_tac ‘ZIP(MAP(λ(x,tau). x) (h::t),
                ZIP (REVERSE $ FST (FOLDL (λ(l,i') (x:string,tau). (λ(v,i''). (v::l,i''))
                         (init_from_tau random_oracle i' tau)) ([],i) (h::t)) ,
                       MAP (λ(x,tau). tau) (h::t)))’ >>
   qexists_tac ‘F’ >>               
   gvs[] >>
   PairCases_on ‘h’ >> gvs[] >>
   rw[] >| [
     Cases_on ‘init_from_tau random_oracle i h1’ >> gs[] >>
     Cases_on ‘(FOLDL
                (λ(x_v_l,i') (x,tau).
                     (λ(v,i''). ((x,v)::x_v_l,i''))
                       (init_from_tau random_oracle i' tau)) ([(h0,q)],r) t)’ >>
     rw[] >>
     (* Preconditions of map_distrub *)
     ‘LENGTH (h0::MAP (λ(x,tau). x) t) = LENGTH (REVERSE
                   (FST
                      (FOLDL
                         (λ(l,i') (x,tau).
                              (λ(v,i''). (v::l,i''))
                                (init_from_tau random_oracle i' tau)) ([q],r)
                         t)))’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
     ‘LENGTH (REVERSE
              (FST
                 (FOLDL
                    (λ(l,i') (x,tau).
                         (λ(v,i''). (v::l,i''))
                           (init_from_tau random_oracle i' tau)) ([q],r)
                    t))) = LENGTH (h1::MAP (λ(x,tau). tau) t)’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
     gs[map_distrub] >>
     ‘(FST
       (FOLDL
          (λ(l,i') (x,tau).
               (λ(v,i''). (v::l,i''))
                 (init_from_tau random_oracle i' tau)) ([q],r) t)) =
      MAP SND $ FST $
       FOLDL
          (λ(x_v_l,i') (x,tau).
               (λ(v,i''). ((x,v)::x_v_l,i''))
                 (init_from_tau random_oracle i' tau)) ([(h0,q)],r) t’ by gs[FOLDL_init_from_tau_MAP_SND] >>
     gs[lambda_FST] >>
     ‘?xl vl. q' = ZIP(xl,vl) /\ LENGTH xl = LENGTH vl’ by (
      qexistsl_tac [‘MAP FST q'’, ‘MAP SND q'’] >>
      gs[ZIP_MAP_FST_SND]
     ) >>
     (* A bit clumsy, make better? *)
     imp_res_tac FOLDL_init_from_tau_identifiers >>
     gs[MAP_ZIP, REVERSE_ZIP] >>
     ‘REVERSE xl = h0::MAP FST t’ suffices_by gs[] >>
     res_tac >>
     gvs[]
     ,
     
     gs[lambda_FST, lambda_SND] >>
     Cases_on ‘init_from_tau random_oracle i h1’ >> gs[] >>
     (* Preconditions of map_distrub *)
     ‘LENGTH (h0::MAP FST t) = LENGTH (REVERSE
                   (FST
                      (FOLDL
                         (λ(l,i') (x,tau).
                              (λ(v,i''). (v::l,i''))
                                (init_from_tau random_oracle i' tau))
                         ((λ(v,i''). ([v],i''))
                            (init_from_tau random_oracle i h1)) t)))’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
     ‘LENGTH (REVERSE
                   (FST
                      (FOLDL
                         (λ(l,i') (x,tau).
                              (λ(v,i''). (v::l,i''))
                                (init_from_tau random_oracle i' tau))
                         ((λ(v,i''). ([v],i''))
                            (init_from_tau random_oracle i h1)) t))) = LENGTH (h1::MAP SND t)’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
     gs[map_distrub] >>
     fs[ZIP_MAP_FST_SND]
     ,
     
     gvs[Once v_typ_cases, clause_name_def]
     ,
     
     gvs[init_stl_from_tau_typed_def] >>
     Cases_on ‘init_from_tau random_oracle i h1’ >> gvs[] >>     
     fs[Once EL_compute] >> Cases_on ‘i'=0’ >> gvs[EL_CONS] >| [
       FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`(h0,h1)`])) >>
       gvs[init_from_tau_typed_def, lambda_FST, lambda_SND] >>
       (* use map_distrub, then grab the heads *)
       ‘LENGTH (h0::MAP FST t) = LENGTH (REVERSE
                     (FST
                        (FOLDL
                           (λ(l,i') (x,tau).
                                (λ(v,i''). (v::l,i''))
                                  (init_from_tau random_oracle i' tau))
                           ((λ(v,i''). ([v],i''))
                              (init_from_tau random_oracle i h1)) t)))’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
    ‘LENGTH (REVERSE
                   (FST
                      (FOLDL
                         (λ(l,i') (x,tau).
                              (λ(v,i''). (v::l,i''))
                                (init_from_tau random_oracle i' tau))
                         ((λ(v,i''). ([v],i''))
                            (init_from_tau random_oracle i h1)) t))) = LENGTH (h1::MAP SND t)’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
       gs[map_distrub, FOLDL_init_from_tau_APPEND, REVERSE_APPEND] >>
       qpat_x_assum ‘!random_oracle. _’ (fn thm => assume_tac $ Q.SPECL [‘random_oracle’, ‘i’] thm) >>
       gs[]
       ,
                
       FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`EL (PRE i') t`])) >>
       subgoal ‘PRE i' < LENGTH t’ >- rfs[] >>
       subgoal ‘MEM (EL (PRE i') t) t’ >- gvs[EL_MEM] >>
       subgoal ‘tau_wf (SND (EL (PRE i') t))’ >- gvs[EVERY_EL, EL_MAP] >>
       gvs[init_from_tau_typed_def] >>
       Cases_on ‘init_from_tau random_oracle i h1’ >> gs[] >>
       (* First, obtain that q is the first element, then grab the tail of the resulting
        * list. Then, obtain that the i'-1th value must be init_from_tau random_oracle i (SND (EL (PRE i') t)) for some i. Specialise the assumption with this i, and you're done. *)
     ‘LENGTH (h0::MAP FST t) = LENGTH (REVERSE
                   (FST
                      (FOLDL
                         (λ(l,i') (x,tau).
                              (λ(v,i''). (v::l,i''))
                                (init_from_tau random_oracle i' tau))
                         ((λ(v,i''). ([v],i''))
                            (init_from_tau random_oracle i h1)) t)))’ by gs[LENGTH_REVERSE, FOLDL_init_from_tau_LENGTH] >>
       gs[map_distrub] >>
       gs[FOLDL_init_from_tau_APPEND, REVERSE_APPEND] >>
       gvs[lambda_SND, EL_CONS] >>
       ‘(SND (EL (PRE i') t)) = (EL (PRE i') (MAP SND t))’ by gs[MAP_SND_EL] >>
       gs[] >>
       ‘?i''. FST (init_from_tau random_oracle i'' (EL (PRE i') (MAP SND t))) = EL (PRE i')
             (REVERSE
                (FST
                   (FOLDL
                      (λ(l,i') (x,tau).
                           (λ(v,i''). (v::l,i''))
                             (init_from_tau random_oracle i' tau)) ([],r) t)))’ suffices_by (
        rpt strip_tac >>
        qpat_x_assum ‘!random_oracle. _’ (fn thm => assume_tac $ Q.SPECL [‘random_oracle’, ‘i''’] thm) >>
        gs[]
       ) >>
       metis_tac[FOLDL_init_from_tau_oracle_index]
       ]                              
   ]
 ] ) >~ [‘∀n. init_from_tau_typed (tau_stack t n) ty’] >- (
 (* Header stack *)
 gvs[init_from_tau_typed_def, tau_wf_def] >>
 rpt strip_tac >>
 gvs[] >>
 drule FOLDL_init_from_tau_stack_typed >>
 disch_then (qspecl_then [‘n’, ‘[]’, ‘i’, ‘random_oracle’] mp_tac) >>
 simp[] >>
 strip_tac >>
 simp[init_from_tau_def, Once v_typ_cases, clause_name_def] >>
 rpt strip_tac >>
 gs[EVERY_EL, EL_REVERSE]
) >> (
 TRY (
   gvs[init_stl_from_tau_typed_def, init_st_tup_from_tau_typed_def] >>
   REPEAT STRIP_TAC >> gvs[] ) >>

 gvs[init_from_tau_typed_def] >>
 gvs[init_from_tau_def, Once v_typ_cases, clause_name_def] >>
 gvs[bs_width_def] >>
 gvs[Once v_typ_cases, clause_name_def]
)
QED


                                                 

Theorem declare_similar:
  ∀l i random_oracle.   lvalop_not_none l ∧ t_scope_wf l ⇒
        similar (λ(v,lop1) (t,lop2). v_typ v (t_tau t) F ∧ lop1 = lop2) (FST $ declare_list_in_fresh_scope (l, i, random_oracle)) l
Proof              
Induct >> (
 REPEAT STRIP_TAC >>
 gvs[declare_list_in_fresh_scope_def, declare_list_in_scope_def, similar_def]
) >>
qpat_x_assum ‘!i. _’ (assume_tac o Q.SPECL [‘i’, ‘random_oracle’]) >>
gvs[lvalop_not_none_def, t_scope_wf_def] >>
PairCases_on ‘h’ >> gvs[] >>
assume_tac init_from_tau_is_typed >>
FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty` ])) >>
LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`h1` ])) >>
fs[init_from_tau_typed_def] >>
Cases_on ‘(FOLDR
                   (λ(x,t,lvalop) (f,i').
                        (λ(v',i''). ((x,v',NONE:lval option)::f,i''))
                          (init_from_tau random_oracle i' t)) ([],i) l)’ >>
gs[] >>
qexists_tac ‘(h0,(FST (init_from_tau random_oracle r h1), NONE))’ >>
gvs[FOLDR] >>
qexists_tac ‘q’ >>
gs[] >>
Cases_on ‘init_from_tau random_oracle r h1’ >>
gs[]
QED



        
        
Theorem declare_typed:
  ∀ l i random_oracle. lvalop_not_none l ∧ t_scope_wf l ⇒
        type_scopes_list [FST $ declare_list_in_fresh_scope (l, i, random_oracle)] [l]
Proof
gvs[type_scopes_list_def] >>
gvs[similarl_def] >>
gvs[declare_similar]
QED

Theorem ALOOKUP_keys_identical:
 !k l1 l2.
 MAP FST l1 = MAP FST l2 ==>
 ALOOKUP l1 k = NONE ==>
 ALOOKUP l2 k = NONE
Proof
rpt strip_tac >>
gs[ALOOKUP_NONE]
QED

Theorem ALOOKUP_AUPDATE:
!l k1 k2 v2.
ALOOKUP l k1 = NONE ==>
k1 <> k2 ==>
ALOOKUP (AUPDATE l (k2,v2)) k1 = NONE
Proof
Induct >> (
 gs[AUPDATE_def]
) >>
rpt strip_tac >>
PairCases_on ‘h’ >>
gs[ALOOKUP_def] >>
res_tac >>
Cases_on ‘h0 = k2’ >> gs[ALOOKUP_def, AFUPDKEY_def] >>
res_tac >>
Cases_on ‘ALOOKUP l k2’ >> gs[]
QED

Theorem v_decl_lookup_lemma[local]:
!l i random_oracle varn:varn.
ALOOKUP l varn = NONE ==>
ALOOKUP
  (FST
   (FOLDR
      (λ(x,t,lvalop:lval option) (f,i').
           (λ(v',i''). (x,v',NONE:lval option)::f,i'')
             (init_from_tau random_oracle i' t)) ([],i) l)) varn = NONE
Proof
Induct >> gvs[] >>
REPEAT STRIP_TAC >>
PairCases_on ‘h’ >> gvs[] >>
res_tac >>
qpat_x_assum ‘!random_oracle i. _’ (assume_tac o Q.SPECL [‘random_oracle’, ‘i’]) >>
Cases_on ‘(FOLDR
                (λ(x,t,lvalop) (f,i').
                     (λ(v',i''). (x,v',NONE:lval option)::f,i'')
                       (init_from_tau random_oracle i' t)) ([],i) l)’ >>
gs[] >>
‘ALOOKUP
          (FST
             ((AUPDATE q (h0,FST $ init_from_tau random_oracle r h1,NONE),i''))
) varn =
        NONE’ suffices_by (
 strip_tac >>
 Cases_on ‘init_from_tau random_oracle r h1’ >>
 gs[]
) >>
gs[ALOOKUP_AUPDATE]
QED

Theorem star_not_in_decl_ts:                       
∀ l i random_oracle. 
star_not_in_ts l ⇒
star_not_in_sl [FST $ declare_list_in_fresh_scope (l, i, random_oracle)]
Proof
gvs[star_not_in_ts_def, star_not_in_sl_def, star_not_in_s_def, declare_list_in_fresh_scope_def, declare_list_in_scope_def] >>
REPEAT STRIP_TAC >>
qpat_x_assum ‘!f ._’ (assume_tac o Q.SPECL [‘f’]) >>
imp_res_tac v_decl_lookup_lemma >>
qpat_x_assum ‘!random_oracle ._’ (assume_tac o Q.SPECL [‘random_oracle’, ‘i’]) >>
Cases_on ‘(FOLDR
                   ( \ (x,t,lvalop) (f,i').
                        ( \ (v',i''). ((x,v',NONE:lval option)::f,i''))
                          (init_from_tau random_oracle i' t)) ([],i) l)’ >>
gvs[v_decl_lookup_lemma]
QED





Theorem extract_tri_LAST[local]:
∀ t_scope_list l.
LENGTH t_scope_list ≥ 1 ⇒
(extract_elem_tri (LAST (l::t_scope_list)) = extract_elem_tri (LAST (t_scope_list)))
Proof
REPEAT STRIP_TAC >>
gvs[extract_elem_tri_def] >>
Cases_on ‘t_scope_list’ >> gvs[]
QED



        
Theorem sig_tsc_consist_LAST1[local]:
∀ f delta_g delta_b delta_x t_scope_list l.
LENGTH t_scope_list ≥ 1 ∧  
sig_tscope_consistent f delta_g delta_b delta_x t_scope_list ⇒
sig_tscope_consistent f delta_g delta_b delta_x (l::t_scope_list)
Proof
gvs[sig_tscope_consistent_def] >>
REPEAT GEN_TAC >> STRIP_TAC >>
REPEAT GEN_TAC >> STRIP_TAC >>
STRIP_TAC >>
IMP_RES_TAC extract_tri_LAST >>
FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [ ‘l’ ])) >>
METIS_TAC []
QED



Theorem sig_tsc_consist_LAST2[local]:
∀ f delta_g delta_b delta_x t_scope_list l.
LENGTH t_scope_list ≥ 1 ⇒
sig_tscope_consistent f delta_g delta_b delta_x (l::t_scope_list) ⇒
sig_tscope_consistent f delta_g delta_b delta_x (t_scope_list)
Proof
gvs[sig_tscope_consistent_def] >>
REPEAT GEN_TAC >> STRIP_TAC >>
REPEAT GEN_TAC >> STRIP_TAC >>
STRIP_TAC >>
IMP_RES_TAC extract_tri_LAST >>
FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [ ‘l’ ])) >>
METIS_TAC []
QED
                   

        

fun STMT_STMT_SR_TAC stmt_term = 
      gvs[] >>
        
      (subgoal ‘stmtl ≠ []’ >-         
      (‘∀ (l:stmt list) . LENGTH l = 1 ⇒ l ≠ [] ’ by (Induct>> gvs[]) >> RES_TAC)) >> gvs[] >>
  
     (subgoal ‘∃ stmt_res. stmtl = [stmt_res]’ >-
     (Cases_on ‘stmtl’ >> gvs[]))  >>

      srw_tac [boolSimps.DNF_ss][] >>
      gvs[] >>
      Q.EXISTS_TAC  ‘tau_x_d_list’ >> gvs[] >>
      Q.EXISTS_TAC  ‘tau’ >> gvs[] >>
      gvs[type_frame_tsl_def] >>
                        
      drule (INST_TYPE [``:'a`` |-> ``:'b``] stmt_to_stmt_single)  >>
      STRIP_TAC >>

     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [ stmt_term  , ‘stmt_res’, ‘t_scope_list’, ‘scopest’, ‘scopest'’,‘gscope’,‘gscope'’ , ‘ascope’, ‘ascope'’, ‘status’,‘status'’, ‘framel’,‘f’,‘tau_x_d_list’,‘tau’])) >>
    gvs[] >>   


    
      subgoal ‘args_t_same (MAP FST tau_x_d_list) t_scope_list’ >-
      (gvs[ELIM_UNCURRY] >> METIS_TAC []) >>
      gvs[] >>
      gvs[type_frame_tsl_def] >>

      REPEAT STRIP_TAC >>
      ‘i=0’ by fs[] >>
      rw[]


(************************************)
(************************************)
(******      stmt -> stmtl     ******)
(************************************)        
(************************************)  

Theorem SR_single_block[local]:
∀ ty stmt . sr_stmt stmt ty
Proof
STRIP_TAC >>
Induct >>
rw[sr_stmt_def] >>

srw_tac [SatisfySimps.SATISFY_ss][SR_stmt_newframe] >>

REPEAT STRIP_TAC >>
fs[Once frame_typ_cases] >>
fs[Once stmtl_typ_cases] >>
fs[Once type_ith_stmt_def] >>

gvs[] >| [
 (*****************************)
 (*   stmt_empty              *)
 (*****************************)
                                        
 fs[Once stmt_sem_cases]
 ,                                      

 (*****************************)
 (*   stmt_assign             *)
 (*****************************)
        
 IMP_RES_TAC stmtl_len_from_in_frame_theorem >>
 gvs[] >| [
   fs[Once stmt_sem_cases] >>
   gvs[] 
   ,
   STMT_STMT_SR_TAC ‘stmt_ass l e’
   ]
 ,

 (*****************************)
 (*   stmt_cond               *)
 (*****************************)

 IMP_RES_TAC stmtl_len_from_in_frame_theorem >>
 gvs[] >| [
  fs[Once stmt_sem_cases] >>
  gvs[] 
  ,  
  STMT_STMT_SR_TAC ‘stmt_cond e stmt stmt'’
 ]               
 ,
        
 (*****************************)
 (*   stmt_block              *)
 (*****************************)

 IMP_RES_TAC stmtl_len_from_in_frame_theorem >>
 gvs[] >| [
       
   subgoal ‘stmtl ≠ []’ >-         
   (‘∀ (l:stmt list) . LENGTH l = 2 ⇒ l ≠ [] ’ by (Induct>> gvs[]) >> RES_TAC) >> rw[] >>

   (* requires induction *)
   (* here we should solve for only two cases, seq3 and block enter *)
   fs[Once stmt_sem_cases] >>
   gvs[] >>
   
   OPEN_STMT_TYP_TAC “(stmt_block t_scope stmt')” >>
   srw_tac [boolSimps.DNF_ss][] >>
   qexistsl_tac [‘[l]’,‘tau_x_d_list’, ‘tau’] >>
   gvs[] >>

   fs[args_t_same_def] >>
   fs[type_frame_tsl_def] >>
   rw[] >| [
     IMP_RES_TAC sig_tsc_consist_LAST1 >>
     METIS_TAC []
     ,   
     Cases_on ‘t_scope_list’ >> gvs[]
     ,
     SIMP_TAC list_ss [Once star_not_in_sl_normalization] >>     
     gvs[star_Err_not_in_ts_def] >>
     metis_tac[FST, star_not_in_decl_ts]
     ,
     SIMP_TAC list_ss [Once type_scopes_list_normalize] >>
     metis_tac[FST, declare_typed]
     ,
     SIMP_TAC list_ss [Once star_not_in_sl_normalization] >>
     metis_tac[FST, star_Err_not_in_ts_def, star_not_in_decl_ts]
     ,
     ‘i=0 ∨ i=1’ by fs[] >>
     gvs[] >> SIMP_TAC list_ss [Once stmt_typ_cases] >> gvs[clause_name_def]
                                                           
     ]            
   ,  
   STMT_STMT_SR_TAC ‘stmt_block l stmt’
 ]                
 ,
        
 (*****************************)
 (*   stmt_ret                *)
 (*****************************)

 IMP_RES_TAC stmtl_len_from_in_frame_theorem >>
 gvs[] >| [
   fs[Once stmt_sem_cases] >>
   gvs[] 
   ,  
   STMT_STMT_SR_TAC ‘stmt_ret e’
 ]                                                  
,

(*****************************)
(*   stmt_seq                *)
(*****************************)

 IMP_RES_TAC stmtl_len_from_in_frame_theorem >>
 gvs[] >| [
       
   subgoal ‘stmtl ≠ []’ >-         
    (‘∀ (l:stmt list) . LENGTH l = 2 ⇒ l ≠ [] ’ by (Induct>> gvs[]) >> RES_TAC) >> rw[] >>

   (* requires induction *)
   (* here we should solve for only two cases, seq3 and block enter *)
   fs[Once stmt_sem_cases] >>
   gvs[] >>

   OPEN_STMT_TYP_TAC “(stmt_seq stmt1 stmt2)” >>
   gvs[] >>
          
   srw_tac [boolSimps.DNF_ss][] >>
   ‘LENGTH stmt_stack' = 1 ’ by fs[] >>
  
   
   (subgoal ‘∃ stmt_res. stmt_stack' = [stmt_res]’ >-
     (Cases_on ‘stmt_stack'’ >> gvs[]))  >>
     
   srw_tac [][] >>
   Q.PAT_X_ASSUM `sr_stmt stmt ty` (STRIP_ASSUME_TAC o  SIMP_RULE (srw_ss()) [sr_stmt_def] ) >>
             
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [
         `[stmt_res] ⧺ [stmt1']`,
	 `ascope`, `ascope'`,`gscope`,`gscope'`,`scopest`,`scopest'`,
         `framel`, `status_running`,`status_running`, ‘t_scope_list’ ,‘t_scope_list_g’, ‘order’,
         ‘delta_g’,‘delta_b’,‘delta_t’, ‘delta_x’,‘f’,‘Prs_n’])) >> gvs[] >>
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘apply_table_f’, ‘ext_map’, ‘func_map’, ‘b_func_map’, ‘pars_map’, ‘tbl_map’])) >> gvs[] >>

   subgoal ‘frame_typ (t_scope_list_g,t_scope_list)
            (order,f,delta_g,delta_b,delta_x,delta_t) Prs_n  gscope scopest
            [stmt]’ >-
    (SIMP_TAC list_ss [frame_typ_cases] >> gvs[] >> REPEAT STRIP_TAC >>
     
     Q.EXISTS_TAC ‘tau_x_d_list’ >>
     Q.EXISTS_TAC ‘tau’ >>
     gvs[] >>  
     SIMP_TAC list_ss [stmtl_typ_cases] >>
     srw_tac [boolSimps.DNF_ss][] >>
     srw_tac [][type_ith_stmt_def] >>
     ‘i=0’ by fs[] >> srw_tac [][]
    ) >>

   gvs[] >>  
   fs[frame_typ_cases] >> gvs[] >>
   gvs[] >>
     
   qexistsl_tac [‘t_scope_list''’,‘tau_x_d_list’, ‘tau’] >>
   gvs[] >>
          
   (subgoal ‘∃ t_scope_res. t_scope_list'' = [t_scope_res]’ >-
     (Cases_on ‘t_scope_list''’ >> gvs[]))  >>
     
   gvs[] >>
   Cases_on ‘t_lookup_funn f delta_g delta_b delta_x’ >> gvs[] >>
   REPEAT STRIP_TAC >>
   
   ‘i=0 ∨ i=1’ by fs[] >> fs[] >>
   gvs[] >>
   IMP_RES_TAC stmtl_stmt_seq_typed_lemma  >> gvs[] >>
   SIMP_TAC list_ss [Once stmt_typ_cases] >> gvs[]                                      
   ,  
   STMT_STMT_SR_TAC ‘stmt_seq stmt stmt'’
  ]         
 ,

 (*****************************)
 (*   stmt_trans              *)
 (*****************************)

 IMP_RES_TAC stmtl_len_from_in_frame_theorem >>
 gvs[] >| [
 fs[Once stmt_sem_cases] >>
    gvs[] 
    ,  
    STMT_STMT_SR_TAC ‘stmt_trans e’
  ]               
 ,

 (*****************************)
 (*   stmt_app                *)
 (*****************************)  

 IMP_RES_TAC stmtl_len_from_in_frame_theorem >>
 gvs[] >| [
   fs[Once stmt_sem_cases] >>
   gvs[] 
   ,  
   STMT_STMT_SR_TAC ‘stmt_app s l’
 ]
,

(*****************************)
(*   stmt_ext                *)
(*****************************)

 IMP_RES_TAC stmtl_len_from_in_frame_theorem >>
 gvs[] >| [
   fs[Once stmt_sem_cases] >>
   gvs[] 
   ,  
   STMT_STMT_SR_TAC ‘stmt_ext’
 ]
]
QED



        


Definition sr_stmtl_def:
sr_stmtl (stmtl) (ty:'a itself) =
∀ stmtl' ascope ascope' gscope gscope' (scopest:scope list) scopest' framel status status' t_scope_list t_scope_list_g T_e (c:'a ctx) order delta_g delta_b delta_t delta_x f Prs_n  n apply_table_f ext_map func_map b_func_map pars_map tbl_map get_oracle_index set_oracle_index random_oracle.
      
       (c = ( apply_table_f , ext_map , func_map , b_func_map , pars_map , tbl_map , get_oracle_index , set_oracle_index , random_oracle ) ) ∧                               
       (WT_c c order t_scope_list_g delta_g delta_b delta_x delta_t Prs_n ) ∧
       (T_e = (order, f, (delta_g, delta_b, delta_x, delta_t))) ∧
            
       (frame_typ  ( t_scope_list_g  ,  t_scope_list ) T_e Prs_n  gscope scopest stmtl ) ∧
             
       (stmt_red c ( ascope ,  gscope  ,           [ (f, stmtl, scopest )] , status)
                   ( ascope',  gscope' , framel ++ [ (f, stmtl' , scopest')] , status')) ⇒
        
       (∃ t_scope_list' .
       res_frame_typ (order,f,(delta_g, delta_b, delta_x, delta_t)) Prs_n t_scope_list_g t_scope_list' gscope framel func_map b_func_map t_scope_list) ∧
       (
       LENGTH stmtl ≤ LENGTH stmtl' ⇒
       ∃ t_scope_list''  .  LENGTH t_scope_list'' = (LENGTH stmtl' - LENGTH stmtl) ∧    
                            frame_typ  ( t_scope_list_g  ,  t_scope_list''++t_scope_list ) T_e Prs_n  gscope' scopest' stmtl') ∧
       (
       LENGTH stmtl > LENGTH stmtl' ⇒
       n = (LENGTH stmtl - LENGTH stmtl') ⇒
        frame_typ  ( t_scope_list_g  ,  (DROP n t_scope_list) ) T_e Prs_n  gscope' scopest' stmtl'
       )
End




Theorem empty_frame_not_typed:
∀ t_scope_list_g t_scope_list T_e Prs_n  scope scopest gscope.
  ~ frame_typ (t_scope_list_g,t_scope_list) T_e Prs_n  gscope scopest []
Proof  
   fs[frame_typ_cases, stmtl_typ_cases, type_ith_stmt_def]
QED



Theorem clause_name_stmtl_red_exec_enter[local]:
∀ ascope ascope' gscope gscope' status status' framel scopest scopest' f h h' t t'  c.

LENGTH t ≤ LENGTH t' ∧
stmt_red c (ascope,gscope,[(f,h::t,scopest)],status)
          (ascope',gscope',framel ⧺ [(f,h'::t',scopest')],status') ⇒
(∀ x . (clause_name x = clause_name "stmt_block_exec") ∧ t=t' ∨
       clause_name x = clause_name "stmt_block_enter" ∧ ~(t=t') )
Proof
REPEAT STRIP_TAC >>
gvs[Once stmt_sem_cases] >>
gvs[clause_name_def]
QED





Theorem frame_typ_head_of_stmtl:
∀ t_scope_list_g t_scope_list T_e  Prs_n  gscope scopest stmt stmtl.
   frame_typ (t_scope_list_g,t_scope_list) T_e  Prs_n  gscope scopest (stmt::stmtl) ⇒
   frame_typ (t_scope_list_g,t_scope_list) T_e  Prs_n  gscope scopest [stmt]
Proof          

 REPEAT STRIP_TAC >>                                       
fs[Once frame_typ_cases] >>

  Q.EXISTS_TAC ‘tau_x_d_list’ >>
  Q.EXISTS_TAC ‘tau’ >>
  gvs[] >>   

        
   fs[Once stmtl_typ_cases] >>
   fs[Once type_ith_stmt_def] >>
   srw_tac [boolSimps.DNF_ss][] >>

   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`0`])) >>
gvs[] >>

   ‘i=0’ by gvs[] >> fs[]
QED







Theorem EL_2_lemma[local]:
∀ l i h h' .
i>1 ⇒
EL (i) (h::h'::l) = (EL (i − 2) l)
Proof
REPEAT STRIP_TAC >>
‘i>=2’ by gvs[] >>
fs[Once EL_compute] >> gvs[PRE_SUB1] >>
fs[Once EL_compute] >> gvs[PRE_SUB1]
QED


Theorem EL_3_lemma[local]:
∀ l i h h' .
i>2 ⇒
EL (i − 1) (h::h'::l) = (EL (i − 3) l)
Proof
REPEAT STRIP_TAC >>
‘i>=3’ by gvs[] >>
fs[Once EL_compute] >> gvs[PRE_SUB1] >>
fs[Once EL_compute] >> gvs[PRE_SUB1]
QED

        
                                

Theorem frame_type_seq_in_sr1[local]:
∀ t_scope_list_g  t_scope_list ts T_e Prs_n   gscope' scopest' gscope scopest s1 h h' t'  .                        
frame_typ (t_scope_list_g,t_scope_list) T_e  Prs_n  gscope' scopest' [s1] ∧
frame_typ (t_scope_list_g,t_scope_list) T_e  Prs_n  gscope  scopest (h::h'::t') ⇒
frame_typ (t_scope_list_g,t_scope_list) T_e  Prs_n  gscope' scopest' (s1::h'::t')
Proof
REPEAT STRIP_TAC >>                                       
fs[Once frame_typ_cases] >>
qexistsl_tac [‘tau_x_d_list’,‘tau’] >>

fs[Once stmtl_typ_cases] >>
fs[Once type_ith_stmt_def] >>
srw_tac [boolSimps.DNF_ss][] >>

gvs[ADD1] >>

SIMP_TAC list_ss [Once EL_compute] >>       
Cases_on ‘i=0’ >> gvs[] >>
SIMP_TAC list_ss [Once EL_compute] >>
Cases_on ‘PRE i = 0’ >> gvs[] >| [
                                       
  (* handles s2 *)
  gvs[PRE_SUB1] >>
  ‘i=1’ by gvs[] >> fs[] >>           
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`1`])) >> gvs[]
  ,
  gvs[] >>       
  gvs[PRE_SUB1] >>  
  FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`i`])) >>
  gvs[] >>
  ‘i>1’ by gvs[] >> gvs[EL_2_lemma]
]
QED



        

        
Theorem frame_type_seq_in_sr2[local]:
∀ t_scope_list_g  t_scope_list ts T_e Prs_n   gscope' scopest' gscope scopest s1 s2 h h' t'  .                        
frame_typ (t_scope_list_g,ts::t_scope_list) T_e  Prs_n  gscope' scopest' [s1; s2] ∧
frame_typ (t_scope_list_g,t_scope_list)     T_e  Prs_n  gscope  scopest (h::h'::t') ⇒
frame_typ (t_scope_list_g,ts::t_scope_list) T_e  Prs_n  gscope' scopest' (s1::s2::h'::t')
Proof
REPEAT STRIP_TAC >>                                       
fs[Once frame_typ_cases] >>
qexistsl_tac [‘tau_x_d_list’,‘tau’] >>

fs[Once stmtl_typ_cases] >>
fs[Once type_ith_stmt_def] >>
srw_tac [boolSimps.DNF_ss][] >>
gvs[ADD1] >>

SIMP_TAC list_ss [Once EL_compute] >>       
Cases_on ‘i=0’ >> gvs[]   >|  [
 (* handles the s1 case *)
 LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`0`])) >>
 gvs[]
 ,
 
 SIMP_TAC list_ss [Once EL_compute] >>
 Cases_on ‘PRE i = 0’ >> gvs[] >| [
   (* handles s2 *)
   gvs[PRE_SUB1] >>
   ‘i=1’ by gvs[] >> fs[] >>           
   
   LAST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`1`])) >>
   gvs[]
   ,
   
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`((PRE i))`])) >>
   gvs[] >>       
   gvs[PRE_SUB1] >>
   
     
   SIMP_TAC list_ss [Once EL_compute] >>
   Cases_on ‘PRE (PRE i) = 0’ >> gvs[] >| [
     gvs[PRE_SUB1] >>
     ‘i=2’ by gvs[] >> fs[] >>
     
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`1`])) >>
     gvs[]
     ,
     
     gvs[PRE_SUB1] >>                                      
     ‘i>2’ by gvs[] >> fs[] >>
     
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`PRE i`])) >>
     gvs[] >>
     
     gvs[PRE_SUB1] >> gvs[EL_3_lemma]
    ]
  ]                                   
]
QED





                      
        

Theorem frame_type_block_exit_in_sr[local]:
∀ t_scope_list_g  t_scope_list ts T_e Prs_n   gscope scopest stmt stmtl  .
  stmtl ≠ [] ∧
frame_typ (t_scope_list_g,t_scope_list) T_e Prs_n  gscope scopest (stmt::stmtl) ⇒
frame_typ (t_scope_list_g,DROP 1 t_scope_list) T_e  Prs_n  gscope (TL scopest) stmtl
Proof
REPEAT STRIP_TAC >>

REPEAT STRIP_TAC >>                                       
fs[Once frame_typ_cases] >>
qexistsl_tac [‘tau_x_d_list’,‘tau’] >>

gvs[args_t_same_def] >>
Cases_on ‘t_scope_list’ >> gvs[] >>
gvs[Once stmtl_typ_cases] >>
gvs[] >>

subgoal ‘LENGTH t > 0’ >-
  ( gvs[ADD1] >>
    Cases_on ‘stmtl’ >> gvs[] ) >>

‘t ≠ [] ’ by fs[NOT_NIL_EQ_LENGTH_NOT_0] >>
gvs[LAST_DEF, LAST_CONS_cond] >>
                                         
fs[Once stmtl_typ_cases] >>
fs[Once type_ith_stmt_def] >>
srw_tac [boolSimps.DNF_ss][] >| [
 ‘LENGTH t >= 1’ by simp[] >>
 IMP_RES_TAC sig_tsc_consist_LAST2
 ,                                               
 Cases_on ‘scopest’ >>
 gvs[] >>         
 gvs[type_frame_tsl_def] >>
 gvs[type_scopes_list_def, similarl_def, star_not_in_sl_def]              
 ,
 gvs[type_frame_tsl_def] >>
 Cases_on ‘scopest’ >> gvs[] >-
  ( IMP_RES_TAC type_scopes_list_LENGTH >> gvs[] ) >>
 
 IMP_RES_TAC star_not_in_sl_normalization >> gvs[] >>
 IMP_RES_TAC type_scopes_list_normalize >> gvs[]         
 ,       
 FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`i+1`])) >>
 gvs[ADD1] >>
 gvs[Once EL_compute] >> gvs[PRE_SUB1]                         
]
QED








(* here we know that also the frame we create and trying to type, the is empty*)
Theorem SR_stmtl_newframe[local]:
∀ stmtl stmtl' ascope ascope' gscope gscope' (scopest:scope list) scopest' framel status status' t_scope_list t_scope_list_g T_e (c:'a ctx) order delta_g delta_b delta_t delta_x f Prs_n apply_table_f ext_map func_map b_func_map pars_map tbl_map get_oracle_index set_oracle_index random_oracle.
       
       (c = ( apply_table_f , ext_map , func_map , b_func_map , pars_map , tbl_map , get_oracle_index , set_oracle_index , random_oracle ) ) ∧        
       (WT_c c order t_scope_list_g delta_g delta_b delta_x delta_t Prs_n) ∧
       (T_e = (order, f, (delta_g, delta_b, delta_x, delta_t))) ∧   
       (frame_typ  ( t_scope_list_g  ,  t_scope_list ) T_e Prs_n  gscope scopest (stmtl) ) ∧
       (stmt_red c ( ascope ,  gscope  ,           [ (f, stmtl, scopest )] , status)
                   ( ascope',  gscope' , framel ++ [ (f, stmtl' , scopest')] , status')) ⇒
       (∃ t_scope_list'.
         res_frame_typ (order, f,(delta_g, delta_b, delta_x, delta_t)) Prs_n t_scope_list_g t_scope_list' gscope framel func_map b_func_map t_scope_list)
Proof
STRIP_TAC >>
Cases_on ‘stmtl’ >| [

 fs[sr_stmtl_def] >>
 REPEAT STRIP_TAC >>
 gvs[empty_frame_not_typed]
 ,
 fs[sr_stmtl_def] >>
 REPEAT GEN_TAC >>
 STRIP_TAC >>
 Cases_on ‘t’ >> gvs[] >| [
 
   ASSUME_TAC SR_stmt_newframe >> 
   metis_tac[]
   ,
   gvs[Once stmt_sem_cases] >| [

     ASSUME_TAC SR_stmt_newframe >>
     IMP_RES_TAC frame_typ_head_of_stmtl >> gvs[] >>
     metis_tac[]
     ,
     gvs[Once res_frame_typ_def]
     ]
   ]                               
]
QED
        






                      
      
Theorem SR_stmtl_stmtl:
∀ ty stmtl . sr_stmtl stmtl ty
Proof
  
STRIP_TAC >>
Cases_on ‘stmtl’ >| [

 fs[sr_stmtl_def] >>
 REPEAT STRIP_TAC >>
 gvs[empty_frame_not_typed]
 ,

 gvs[sr_stmtl_def] >>
 REPEAT GEN_TAC >>
 STRIP_TAC >>
 CONJ_TAC >| [
   (* first show that the resulted frames are WT*)
   srw_tac [SatisfySimps.SATISFY_ss][SR_stmtl_newframe]
   ,

   CONJ_TAC >| [
     (* show that the resulted block size is less or equal to initla blocks size then we can type the frame,
        show be directly shown from the stmt -> stmtl proof above *)
     STRIP_TAC >>
     Cases_on ‘t’ >> gvs[] >| [
              
     (* reduce [stmt] -> stmtl*)
     ASSUME_TAC SR_single_block >> 
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`,‘h’])) >>
     fs[sr_stmt_def] >> gvs[] >>
     metis_tac[]
     ,
     
     gvs[Once stmt_sem_cases] >>
     gvs[ADD1] >>
     ‘1 ≤ LENGTH stmt_stack' ’ by gvs[] >>
     
     ASSUME_TAC SR_single_block >> 
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`,‘h’])) >>
     (* TODO: Clean up below, fix tbl_map in sr_stmt_def *)
     fs[sr_stmt_def] >> gvs[] >>
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [
                   `stmt_stack'`,‘ascope’,‘ascope'’, ‘gscope’,‘gscope'’, ‘scopest’,‘scopest'’,‘framel’,‘status’,‘status'’,
                   ‘t_scope_list’,‘t_scope_list_g’,‘order’,
                   ‘delta_g’, ‘delta_b’, ‘delta_t’, ‘delta_x’, ‘f’, ‘Prs_n’])) >>
     FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [‘apply_table_f’, ‘ext_map’, ‘func_map’, ‘b_func_map’, ‘pars_map’, ‘(tbl_map,get_oracle_index,set_oracle_index,random_oracle)’])) >> gvs[] >>

     gvs[] >>
     
     IMP_RES_TAC frame_typ_head_of_stmtl >> gvs[] >>
     Q.EXISTS_TAC ‘t_scope_list''’  >>               
     gvs[] >>
     
     IMP_RES_TAC stmtl_len_from_in_frame_theorem >> gvs[] >| [
         (* Length of the resulted stack is 2 *)
       ‘∃ ts . t_scope_list'' = [ts] ’ by (Cases_on ‘t_scope_list''’ >> gvs[] ) >>
       ‘∃ s1 s2 . stmt_stack'  = [s1;s2] ’ by (Cases_on ‘stmt_stack'’ >> gvs[] >>
                                               Cases_on ‘t’ >> gvs[] ) >>
       fs[] >> IMP_RES_TAC frame_type_seq_in_sr2
       ,
       
       (* length of resulted stack is 1 *)
       ‘∃ s1 . stmt_stack'  = [s1] ’ by (Cases_on ‘stmt_stack'’ >> gvs[] ) >>        
       fs[] >> IMP_RES_TAC frame_type_seq_in_sr1
     ]
    ]
    ,

   (* case of exiting a block *)

   STRIP_TAC >> 
   fs[ADD1] >>
   gvs[Once stmt_sem_cases] >| [
     (* case block exec removing a  frame *)

   ASSUME_TAC SR_single_block >> 
   FIRST_X_ASSUM (STRIP_ASSUME_TAC o (Q.SPECL [`ty`,‘h’])) >>
   fs[sr_stmt_def] >> gvs[] >>
   IMP_RES_TAC frame_typ_head_of_stmtl >> gvs[] >>
   IMP_RES_TAC stmtl_len_from_in_frame_theorem >> gvs[] >>   
   fs[]
   ,
   IMP_RES_TAC frame_type_block_exit_in_sr >> gvs[] >>
   srw_tac [][]   
  ]                               
 ]
]]
QED
