From Candidate Require Import ProofBatch0086 ProofBatch0084 ProofBatch0094 ProofBatch0124 ProofBatch0023 ProofBatch0096 ProofBatch0099 ProofBatch0054 ProofBatch0009 ProofBatch0000 ProofBatch0121 ProofBatch0077 ProofBatch0118 ProofBatch0076 ProofBatch0075 ProofBatch0035 ProofBatch0001 ProofBatch0053 ProofBatch0014 ProofBatch0026 ProofBatch0042 ProofBatch0091 ProofBatch0072 ProofBatch0126 ProofBatch0123 ProofBatch0060 ProofBatch0015 ProofBatch0062 ProofBatch0047 ProofBatch0136 ProofBatch0157 ProofBatch0156 ProofBatch0155 ProofBatch0059 ProofBatch0046 ProofBatch0145 ProofBatch0119 ProofBatch0153 ProofBatch0044 ProofBatch0147 ProofBatch0087 ProofBatch0037 ProofBatch0024 ProofBatch0149 ProofBatch0135 ProofBatch0005 ProofBatch0018 ProofBatch0065 ProofBatch0056 ProofBatch0064 ProofBatch0152 ProofBatch0102 ProofBatch0043 ProofBatch0052 ProofBatch0159 ProofBatch0021 ProofBatch0040 ProofBatch0041 ProofBatch0019 ProofBatch0020 ProofBatch0150 ProofBatch0068 ProofBatch0154 ProofBatch0151 ProofBatch0128 ProofBatch0138 ProofBatch0069 ProofBatch0067 ProofBatch0008 ProofBatch0137 ProofBatch0061 ProofBatch0090 ProofBatch0016 ProofBatch0022 ProofBatch0027 ProofBatch0055 ProofBatch0164 ProofBatch0063 ProofBatch0029 ProofBatch0160 ProofBatch0004 ProofBatch0030 ProofBatch0013 ProofBatch0034 ProofBatch0012 ProofBatch0006 ProofBatch0070 ProofBatch0039 ProofBatch0007 ProofBatch0003 ProofBatch0011 ProofBatch0036 ProofBatch0083 ProofBatch0017 ProofBatch0163 ProofBatch0010 ProofBatch0031 ProofBatch0032 ProofBatch0038 ProofBatch0139 ProofBatch0080 ProofBatch0058 ProofBatch0078 ProofBatch0045 ProofBatch0073 ProofBatch0051 ProofBatch0125 ProofBatch0114 ProofBatch0133 ProofBatch0129 ProofBatch0079 ProofBatch0106 ProofBatch0146 ProofBatch0025 ProofBatch0049 ProofBatch0111 ProofBatch0081 ProofBatch0095 ProofBatch0066 ProofBatch0057 ProofBatch0089 ProofBatch0093 ProofBatch0097 ProofBatch0120 ProofBatch0131 ProofBatch0132 ProofBatch0103 ProofBatch0088 ProofBatch0033 ProofBatch0074 ProofBatch0071 ProofBatch0104 ProofBatch0112 ProofBatch0140 ProofBatch0141 ProofBatch0142 ProofBatch0144 ProofBatch0148 ProofBatch0117 ProofBatch0050 ProofBatch0161 ProofBatch0028 ProofBatch0158 ProofBatch0092 ProofBatch0105 ProofBatch0100 ProofBatch0082 ProofBatch0122 ProofBatch0116 ProofBatch0134 ProofBatch0162 ProofBatch0101 ProofBatch0107 ProofBatch0098.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory Basic GasLimit.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list rich_list.
From Stdlib Require FunctionalExtensionality Lia Relations ZArith List.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.HOL.src.coretypes Require option.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.semantics Require ast.

Module QdLT.
 
Import QcA Qh6.
Import lemmas.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import extra.
Import ListNotations.
Import Base Classical.
Import words.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8H QbP QjH QaCi Qas QY QT QU Qaeh Qd8 QIM Qayz QajZ Qhv Qap Qak QaE QaL QQ Qcv QcU Qbh Qab Qai Qacc QlQ QJ QaRb QaYn Qwa QLc QaE8 Qarc Qsq QYd QyD QgL Qaa QN Qhr QG Qaz Qdq.
Import QNl.
Open Scope N_scope.
Local Opaque evaluate guestAst guest_table.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(discard_call(strlit "increment_nonce")[Var Local(strlit "target")])create_route).

Import QH5.
Import Qbgp QpY.
Import QbJe Qajq QaQu QPr Qa5g Qa9.
Import QbTu QaRo QbEF QbNW Qaop QrX Qsa Qvt QFv QOK Qfb QBV Qdk Qai QdE Qav QaZ QbI Qbb Qan.
Import QbTv Qb6E Qcq9 QbtS QaT7 Qabk Qbw3 QzG QKn Qck Qac Qah Qde QjM QcJ QcH QhY Qit ProtectedGlobal QY Qaq QdO QaK Qiq Qaqr.
Import QcfT Qa7Q QaME QaV QLs Qbr Qzu QaDy Qahq Qam QkS Qc4d Qcrb Qa6z QaSt QbeO.
Local Abbreviation move:=(function_body guestFn_move_ether).
Import Qavp Qbbn.
Theorem prepared_priced:
covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call (set_clock k s0) move en ->
forall msg src dst,prepared_transfer en msg ->
gas_cell en msg 16=panSem.Word src ->gas_cell en msg 32=panSem.Word dst ->
has_word en(strlit "sender")src ->has_word en(strlit "recipient")dst ->cheap_destroys move en).
Proof.
refine(covered_map _ _ _ (covered_both _ _ covered_setup covered_facts)).
intros input ctxt s0 k (D & M & Sites & _) en Pro msg src dst
(bs & pl & rows & n & bo & arr & tx & log & buf & fence & first & sender & recipient &
(ws & kb & X & Old) & BL & LT & Live & J & From & To & SR & RR) A B Snd Rcp.
unfold start_setup in D.
rewrite A in From;injection From as <-.
rewrite B in To;injection To as <-.
destruct(checked_pair_order (set_clock k s0) M (declaration_base _ _ _ D)(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct ProofBatch0086.Qzu.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(reached_cut _ _ _ Closed _ _ _ _ (proj1 M) Good move_initialized Pro)as(q & d & Q & Init & Route).
pose proof(reached_selected tail_marker _ _ _ _ (proj1 M) Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof Old as(_ & ? & ? & L0 & (_ & (hp & _ & _ & _ & _ & (Ws & _)) & _) & _).
pose proof(proj1(path_mapped _ _ _ _ M Init))as C.
rewrite(proj2(reached_keeps_key _ _ (proj1 ws_pointer_after_init) _ d _ en C (proj2 ws_pointer_after_init) Route))in Ws.
destruct(initialized_attempt_witness_cache input ctxt s0 k d D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
destruct Old as(_ & item & address & inner & Placed & _ & JGap & _ & Rows & Sep).
assert(Gap:journal_cache_gap log inner item).
{ intros b0 len c0 size [(-> & ->)|(q0 & In0 & Seg)] Cell.
- exact(JGap c0 size Cell).
- pose proof(Sep q0 In0 c0 size b0 len (or_intror(or_intror Cell))Seg)as Away.
unfold segment_apart in *;tauto. }
destruct(attempt_table_bounds input ctxt s0 k d move en bs pl rows n bo arr tx log _ msg fence first D Init Route (proj1 Live) J)as(High & Order & Buf & _ & _ & Cap).
pose proof(proj1 Live)as(? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & BG & _).
destruct(initialized_storage_key_table input ctxt s0 k d D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite(proj2(reached_keeps_key _ _ (proj1 block_pointer_after_init) _ d _ en C (proj2 block_pointer_after_init) Route)),B' in BG;injection BG as ->.
exact(MarkBuilderWalkTransfer.transfer_destroys_any input ctxt s0 k ws item inner en 0 buf address (w2n tx) kb bs pl rows n bo arr tx log msg fence first src dst
D Pro Work Gap High (conj Rows Placed) Live U P (fun _ _ _=>N.le_0_l _) Sponge Snd Rcp SR RR Order Buf BL LT J Cap).
Qed.
End QdLT.

Module QdLU.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QhQ Ql9 Qai QdE QbY Qbz.
Import QaFl.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPx QaPy QaMl QaPz QavO Qaph QaF5 QaV Qay Qck QbX Qbr QHh QagY QatN Qaf QbY Qbz.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRl QaRm Qw4 Qaq8 Qac QGt QbJ Qf4 QQ.
Import QaTt QaSr QaRn QaSs QaOB QaMi Qaqr QRh QbZ Qgo Qab Qa9 Qqn QaBd Qbb Qan.
Import QPr Qay QdO Qvt QFv.
Import Qbf QbM Qalh QadR QaSt QaZ6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Local Abbreviation driver:=(function_body guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qhb Qa1l.
Import Qblp Qblq QaRo QbeO Qa6z Qco.
Local Abbreviation prologue:=(function_body guestFn_frame_prologue).
Import QcfT Qc4b Qc4c Qcrb Qa03 QAR QtZ QbA QbHZ QWb Qbg Qac Qav QbJd QFv Qvt Qcq7 QY QdE Qfb Qdk QU.
Import finite_map.
Local Abbreviation move:=(function_body guestFn_move_ether).
Definition prepared_move (en:S):=exists msg src dst,prepared_transfer en msg /\
gas_cell en msg 16=panSem.Word src /\gas_cell en msg 32=panSem.Word dst /\
has_word en(strlit "sender")src /\has_word en(strlit "recipient")dst.
Import QdLS Qavp Qb7h QdLT QcI3.
Theorem move_of_prepared:
covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call (set_clock k s0) move en ->prepared_move en ->cheap_destroys move en) ->
covered_starts(fun _ _ s0 k=>root_move(set_clock k s0)).
Proof.
intro Cheap.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ (covered_both _ _ covered_setup covered_facts)covered_histories) Cheap)).
intros input ctxt s0 k (((D & Facts) & Meter & _) & Pay) x en Rx Ren Eq Time q u args b ls rt L H E e R.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _).

destruct(Inside (N.le_0_l _))as((_ & (Sys & Tx & Res & _) & _) & Setters & Auth & _).
destruct(prepared_message_root_exited input ctxt s0 k x 0 D U P Setters (proj1 Auth) (N.le_0_l _) Rx)as(ev & rec & Root & Gap & _ & Fr & Floor).
pose proof(path_clock_bound _ _ _ _ (lreach_reached _ _ _ _ L))as T.
pose proof E as(? & _ & _ & Ne).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
destruct(launch_transfer_direct input ctxt s0 k 1 x en ev rec D U2 P2 Sys Tx Res (setter_tables_next _ _ (setter_tables_next _ _ Setters))
(completed_authorizations_up _ 0 2 ltac:(lia) Auth) ltac:(lia) Rx Ren Eq Root Fr Floor Gap)as(msg & Link & Msg).
pose proof(path_mapped _ _ _ _ M Ren)as Men.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal (@globals 64 _) Eq:globals en=globals x);exact(proj1 Root)).
pose proof(scalar_frame_access en ev 112 Men Fr ltac:(lia) eq_refl)as Dom.
destruct Msg as[Zero|Prep];[exfalso;exact(move_flag en u ev msg q args Active Dom Link Zero L H)|].
pose proof Prep as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & src & dst & _ & _ & _ & _ & _ & From & To & _).
pose proof(lreach_reached _ _ _ _ L)as Visit.
destruct(returning_transfer_fields en u q args b ls rt ev msg src dst Men Visit H Active Dom Link From To E)as(-> & Sender & Recipient).
pose proof(QdO.entry_reached _ _ _ _ _ _ _ _ _ Visit H E)as At.
pose proof(prologue_move_memory en u q args (proj1 Men) Visit H)as Data.
set(st:=set_locals ls(dec_clock u)).
assert(Mem:memory st=memory en)by exact(f_equal fst Data).
refine(Pay st (reached_trans _ _ _ _ _ _ Ren At) _ e R).
exists msg,src,dst;refine(conj (transfer_copy en st msg (f_equal snd Data) (eq_trans(proj2(path_mapped _ _ _ _ Men At))(eq_sym(proj2 Men)))
(reached_byte_order _ _ _ _ At) (fun a _=>f_equal(fun m=>m a)Mem) Prep) _).
unfold gas_cell in From,To|-*;rewrite Mem;auto.
Qed.


Theorem marked_move:marked_writer (function_body guestFn_frame_prologue)(strlit "move_ether").
Proof.
assert(V:covered_starts(fun _ _ s0 k=>root_move(set_clock k s0))).
{ refine(move_of_prepared _). refine(covered_map _ _ _ prepared_priced).
intros input ctxt s0 k Paid en Visit (msg & src & dst & Prep & From & To & A & B).
exact(Paid en Visit msg src dst Prep From To A B). }
refine(covered_map _ _ _ (covered_both _ _ covered_facts (covered_both _ _ marked_driver V))).
intros input ctxt s0 k ((M & _) & Driver & R);exact(move_of_root _ M Driver R).
Qed.
End QdLU.

Module Qcsm.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QhQ Ql9 Qai QdE QbY Qbz.
Import QaFl.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Opaque both_merge_price prep_storage_scan merge_body.
Import QaPx QaPy QaMl QaPz QavO Qaph QaF5 QaV Qay Qck QbX Qbr QHh QagY QatN Qaf QbY Qbz.
Local Abbreviation wb:=(function_body guestFn_process_withdrawals).
Import QaRl QaRm Qw4 Qaq8 Qac QGt QbJ Qf4 QQ.
Import QaTt QaSr QaRn QaSs QaOB QaMi Qaqr QRh QbZ Qgo Qab Qa9 Qqn QaBd Qbb Qan.
Import QPr Qay QdO Qvt QFv.
Import Qbf QbM Qalh QadR QaSt QaZ6.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(function_body guestFn_destroy_storage).
Import finite_map.
Import Q7F Qdb Qa1l.
Import QMR QU QaRo QbNV QaS Qd3 Qn4 QbtM QaSb.
Import QbJd Qc36 Qc37.
Import Qb7h QdLL QdLN QdLO QdLR QdLU QcIV QbN6 QcI3.
Local Abbreviation tx:=(function_body guestFn_process_transaction).
Theorem marked_transactions:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)tx).
Proof.
assert(Depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(function_body guestFn_depth0_prepare))).
{ refine(covered_map _ _ _ (covered_both _ _ covered_facts sign_marked)).
intros input ctxt s0 k ((M & _) & A).
apply route_depth0_prepare;[exact M|].
intros s Root e Way r t n Ev NT W.
exact(A s Root e r t n Way (path_mapped _ _ _ _ (path_mapped _ _ _ _ M Root) Way) Ev NT W). }
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(function_body guestFn_process_message_call))).
{ refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ covered_facts marked_driver)
(covered_both _ _ marked_move(covered_both _ _ covered_creation_finish(covered_both _ _ Depth
(covered_both _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k (((M & _) & Driver) & V & F & D & N & C).
pose proof(route_process_message _ M Driver (route_frame_start _ M(route_frame_prologue _ M V)) D)as P.
exact(route_process_message_call _ M (route_process_create_message _ M F P N C) P). }
refine(covered_map _ _ _ (covered_both _ _ covered_facts(covered_both _ _ Call
(covered_both _ _ live_writer(covered_both _ _ (marked_sender_edit false)(covered_both _ _ marked_credit (marked_sender_edit true))))))).
intros input ctxt s0 k ((M & _) & P & C & N & E & B);exact(route_process_transaction _ M C P N E B).
Qed.
End Qcsm.

Module QcgC.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Import Qa8 QGE Qat QZ Qau Qaq QaB Qdj Qaj QaC QaI.
Import QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG Qgy Qpy.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import QmT.
Import QiO Qaa QbQ Qba.
Import QAS.
Import Qss.
Import QaO QN2 QgT Qq1 QbO QE9 QmR QrG Qfs QaU QhS QbB QfG Qt4.
Import QcG QaF QN QT QU QQ.
Import Qbf QJ Q2d QIO QbV.
Import QuS QM4 Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ QarA QT2.
Import Qac8 QE5 QrX Qsa Qwv.
Import QaU7 Qawx Q2c QaXk QaTs.
Import Q0Y QgF QdG Q4p Qa9y QatG QbNO Qbbi QaMZ QbiE QaIl QbZe QrO QyE Qhm QaqK Q37 Qanc QvP QKD.
Import Qcgv Qcgw QaJJ QapR.
Open Scope N_scope. Open Scope hol_string_scope.
Import QbTS Qawb Qavp.
Definition marked_seed:= (strlit "destroy_storage",marked_price)::signed_list.
Definition marked_plan:=List.map strlit ["destroy_account";"modify_state_commit";"clear_account_preserving_balance";"create_ether";"increment_nonce";"move_ether";"set_account_balance";"set_code";"create_finish";"frame_prologue";"frame_start"].
Definition marked_list:=Eval vm_compute in List.fold_left signing_step marked_plan marked_seed.
Lemma marked_checked:List.fold_left signing_step marked_plan marked_seed=marked_list.
Proof. vm_cast_no_check(eq_refl marked_list). Qed.
Theorem marked_list_ok {F:Type} (root:prog 64)(start:state 64 F):
cheap_destroys root start -> List.Forall (given_on root start) message_list ->
List.Forall (given_on root start) marked_list.
Proof.
intros A G;rewrite <-marked_checked.
apply (fold_property signing_step (List.Forall (given_on root start)) (signing_step_ok root start) marked_plan marked_seed).
constructor;[|exact(signed_list_ok root start G)].
intros ps p sh D;vm_compute in D;injection D as _ <- _.
intros u o v h R _;exact(A u R o v h).
Qed.
Eval vm_compute in List.map snd (List.firstn 12 marked_list).
End QcgC.

Module Qb7i.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Import Qa8 QGE Qat QZ Qau Qaq QaB Qdj Qaj QaC QaI.
Import QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG Qgy Qpy.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import QmT.
Import QiO Qaa QbQ Qba.
Import QAS.
Import Qss.
Import QaO QN2 QgT Qq1 QbO QE9 QmR QrG Qfs QaU QhS QbB QfG Qt4.
Import QcG QaF QN QT QU QQ.
Import Qbf QJ Q2d QIO QbV.
Import QuS QM4 Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ QarA QT2.
Import Qac8 QE5 QrX Qsa Qwv.
Import QaU7 Qawx Q2c QaXk QaTs.
Import Q0Y QgF QdG Q4p Qa9y QatG QbNO Qbbi QaMZ QbiE QaIl QbZe QrO QyE Qhm QaqK Q37 Qanc QvP QKD.
Import Qcgv Qcgw QaJJ QapR.
Open Scope N_scope. Open Scope hol_string_scope.
Import QbTS Qawb Qavp.
Import QcgC QOz.
Definition rescue_plan:=List.map strlit ["refill_frame_state_gas";"frame_halt";"frame_exception";"frame_start"].
Definition revised_list:=Eval vm_compute in List.fold_left signing_step rescue_plan marked_list.
Lemma rescue_checked:List.fold_left signing_step rescue_plan marked_list=revised_list.
Proof. vm_cast_no_check(eq_refl revised_list). Qed.
Definition start_body:=function_body guestFn_frame_start.
Eval vm_compute in List.map (fun x=>full_over revised_list (strlit x)) ["frame_prologue";"frame_start";"frame_exception";"frame_halt";"refill_frame_state_gas"].
Theorem revised_list_ok {F:Type} (root:prog 64)(start:state 64 F):
cheap_destroys root start -> List.Forall (given_on root start) message_list ->
List.Forall (given_on root start) revised_list.
Proof.
intros A G;pose proof(marked_list_ok root start A G)as L.
rewrite <-rescue_checked.
exact(fold_property signing_step (List.Forall (given_on root start)) (signing_step_ok root start) rescue_plan marked_list L).
Qed.
End Qb7i.

Module Qc6F.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaYP Qje QjO QaL QaM QaB QJ Qiv QOA QdQ QU QjG QgJ QN.
Import Ast.
Import QT QaT Qau QaM Qcy QZQ Qcp Qda Qat QsE.
Import list.
Import Q5I Qaj Qab3.
Import Q3R QaeB Qa0 QeR QZ.
Import QaA5 QaI QhA QbB.
Import Qba QaI9 Qmf.
Import Qbuo.
Import QQ QbBg Qbup Qaf Qi5 Qhg QaF QaO.
Import finite_map.
Import QN QT Qje QgJ QjO QaI9 QaB3 QdQ QU Qf4 Qaih QOy QQ QJ QaF.
Import Qiv QaC QaI Qa0 QaeB Qab3 Qau QaM QeR.
Import QaA5 QaiG.
Import QaF9 QaSC Ql0 Qag QOA QaB QjG.
Import QbbD Qa0i Qvp QUk.
Import Qa9Y Qa5s.
Import QblM Qbi6 QblN Qbi7 QblO Qbi8 Qa6C QblP Qac Qhh Qhg Qi5 QaO QbB.
Import FunctionalExtensionality.
Import QbFu QbFv QbFw.
Import Qgu QkQ Qa5t.
Import Qbut QaOJ.
Import QbFt QbFx Qa9Z Qbuq QaRw QG.
Import QcG.
Import QL4 Q4G QhH QdG QcqX QbQ QgT QaO.
Import extra.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Import QcR QU QaYz Qayl QtU QYt QaoN QcfE QatQ QbE.
Local Abbreviation prefix_scan_guard:=(Cmp asm.Less (Var Local(strlit "i")) (Var Local(strlit "n"))).
Definition prefix_round:=Eval vm_compute in match normal_quote (fun _=>None) budget_body with Some n=>n|None=>0 end.
Lemma prefix_round_checked:normal_quote (fun _=>None) budget_body=Some prefix_round.
Proof. vm_compute;reflexivity. Qed.
Lemma prefix_round_work {F}:@fine_budget F statement_steps budget_body prefix_round.
Proof. apply(normal_quote_sound (fun _=>None));[intros f ps p sh n _ Q;discriminate Q|exact prefix_round_checked]. Qed.
Lemma prefix_no_continue {F}(s t:state 64 F):evaluate(budget_body,s)<>(Some panSem.Continue,t).
Proof. intro E;pose proof(byte_flow_sound budget_body eq_refl s t _ E)as B;contradiction. Qed.
Lemma prefix_step {F} (s u:state 64 F) i:has_word s(strlit "i")i ->evaluate(budget_body,s)=(None,u) ->has_word u(strlit "i")(i+n2w 1)%w.
Proof. intros H E;pose proof(framed_stride_sound (strlit "i") budget_body 1 eq_refl s i H)as A;rewrite E in A;exact A. Qed.
Import Qhv.
Definition short_left {F} bound (s:state 64 F) (m:N):=mapped s /\exists i n,has_word s(strlit "i")i /\has_word s(strlit "n")n /\w2n n<=bound /\w2n i<=w2n n /\m=w2n n-w2n i.
Lemma prefix_scan_work {F} bound (s:state 64 F) n:mapped s ->has_word s(strlit "i")(n2w 0) ->has_word s(strlit "n")n ->w2n n<=bound ->bound<=4294967296 ->
Qf4.work_at s (While prefix_scan_guard budget_body) (4+(4+prefix_round)*bound).
Proof.
intros M I0 N0 B Sm r t k E NT W.
assert(S0:short_left bound s (w2n n-w2n(n2w 0:word 64))) by(split;[exact M|exists(n2w 0),n;change(w2n(n2w 0:word 64)) with 0;repeat split;auto;lia]).
refine(N.le_trans _ _ _ (ranked_fine_work statement_steps prefix_scan_guard budget_body (short_left bound) prefix_round _ _ _ _ _ S0 E NT k W) _).
- intros a m v res u (Ma & i & x & Ai & An & Bx & Ix & ->) G Nz Pos Run Ok.
pose proof(eval_cmp_less a (Var Local(strlit "i")) (Var Local(strlit "n")) i x Ai An)as D.
pose proof(small_lt_warm (w2n i)(w2n x) ltac:(lia) ltac:(lia))as L.
rewrite !n2w_w2n in L;rewrite L in D;rewrite D in G.
destruct(N.ltb_spec(w2n i)(w2n x))as[Less|Bad];[|injection G as <-;contradiction Nz;reflexivity].
split;[intros j J;exact(prefix_round_work (dec_clock a) res u j (Ma:mapped(dec_clock a)) Run Ok J)|].
destruct res as[o|];[destruct o;try lia;exfalso;exact(prefix_no_continue _ _ Run)|].
assert(Succ:w2n(i+n2w 1)%w=w2n i+1).
{ pose proof(w2n_lt x);unfold word_add;change(w2n(n2w 1:word 64)) with 1;rewrite w2n_n2w;apply N.mod_small;lia. }
exists(w2n x-w2n(i+n2w 1)%w);split;[rewrite Succ;lia|split;[exact(mapped_preserved _ _ _ _ Run (Ma:mapped(dec_clock a)))|]].
exists(i+n2w 1)%w,x;split;[exact(prefix_step (dec_clock a) u i Ai Run)|split;[|repeat split;lia]].
unfold has_word;rewrite(framed_sound (strlit "n") budget_body eq_refl (dec_clock a) u _ Run I);exact An.
- change(statement_steps(While prefix_scan_guard budget_body)) with 4;change(w2n(n2w 0:word 64)) with 0;nia.
Qed.

Lemma dec_at {F} k sh e q (s:state 64 F) n:(forall v,eval s e=Some v ->Qf4.work_at (set_var k v s) q n) ->Qf4.work_at s (Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(fine_decl_at k sh e q s t r j n (fun v V u o h=>H v V o u h) E Nt W). Qed.
Definition bound_charge:N:=200000000000.
Theorem cost_bound {F}(s:state 64 F) logs:mapped s ->has_word s(strlit "logs")logs ->log_count_at s logs<=4294967296 ->
Qf4.work_at s (function_body guestFn_logs_encoded_bound) bound_charge.
Proof.
intros M L Small r t k E NT W.
eapply N.le_trans;[refine(dec_at _ _ _ _ s _ _ r t k E NT W)|].
- intros n Nread.
pose proof(QatQ.loaded_word _ _ _ _ _ (increment_eval s _ _ (n2w 8) L)(QbE.loaded_word _ _) Nread)as NE.
change(n=ValWord(load_table(memory s)logs 8))in NE;subst n.
eapply dec_at;intros p P.
eapply dec_at;intros total T.
eapply dec_at;intros i I0;injection I0 as <-.
refine(seq_work_after _ _ _ _ 5 _ _).
+ refine(prefix_scan_work 4294967296 _ (load_table(memory s)logs 8) _ _ _ Small (N.le_refl _)).
* exact M.
* unfold has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
* unfold has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
+ intros w _ a b j _ _ J;rewrite source_work_unfold in J;cbn [work_layer] in J;injection J as <-;vm_compute;discriminate.
- vm_compute;discriminate.
Qed.
Lemma live_bound_call {F} key sh f args tail a b (s:state 64 F) vs:
extra.OPT_MMAP(eval s)args=Some vs ->
(forall p ls rt,clock s<>0 ->lookup_code(code s)f vs=Some(p,(ls,rt)) ->
Qf4.work_at (set_locals ls(dec_clock s)) p a /\
forall v u,evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->Qf4.work_at (set_locals(locals s|+(key,v))u) tail b) ->
Qf4.work_at s (DecCall key sh f args tail) (statement_steps(DecCall key sh f args tail)+(a+b)).
Proof.
intros A Call r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite A in E,W;destruct(lookup_code(code s)f vs) as[[p[ls rt]]|];[|injection W as <-;lia].
destruct(clock s=?0)eqn:C;[injection W as <-;lia|]. apply N.eqb_neq in C;destruct(Call p ls rt C eq_refl)as[Paid Cont].
rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s))) as [res u] eqn:R.
assert(ok:res<>Some TimeOut) by(intros ->;injection E as <- _;contradiction).
destruct(source_work_total statement_steps p (set_locals ls(dec_clock s))) as [j J];rewrite J in W.
pose proof(Paid res u j R ok J) as body_bound.
destruct res as [res|];[destruct res|];cbn beta iota in W;try solve [injection W as <-;lia].
destruct(andb _ _);[|injection W as <-;lia].
match type of W with context [source_work _ tail ?entry] =>
destruct (source_work_total statement_steps tail entry) as [z H];rewrite H in W;
destruct (evaluate(tail,entry)) as [o final] eqn:T;injection E as <- _;
pose proof (Cont _ _ eq_refl o final z T good H) end.
injection W as <-;lia.
Qed.
End Qc6F.

Module Qc6G.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QEP QaO QaF Qf9 Qax Qdy Qce Qah9 QTW QV7 QbB QGq QSd QaZ Qbm Qah0 Q8T Qcj QcV Qb3 Qqn QtK QEK QmD QdW QkO QHZ QQj QG3 QMd QbJ QdH Qbx QZR Qcy QFU QSp QSP Qe8 Qcr QcF Qib Qcz Qv5 QqL Qkk QaS Qcv QuB QeT Qaq QT5 QmE QzO QoP Qh1 Qc7 QeC Qyr QTY Qsm QbZ Qso QlX Qp4 QcC QtA Qdh Qi6 Qrh QK1 Qkt Qa2 QaD QaX QWQ Qpc Qez Qjn Qtg QhZ QS6 QKx Qzi QaA Qub Q7i Que Qeu Qo1 Qkm Q7U Ql9 QsY Qby Q2T QGP QOx Qmm QoZ Qj5 Qln QnI Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qgo Qik Qsf Qrx QlV Qn1 Q7r QQT QO1 QbF QuE Qkv QCO QbI Q8S Qb1 Qfl QBu QAg Qxq QvG QpM QQz Q7K QJ8 Qnw QRj QNn QN0 QaAd Qa0w Q1p QaUx QaZb Qqs Qmx Qa0v QaHi Qat Qcc QaG QbP QaC QfZ QeZ Qdg QcD Qba QaI Qbs Qch Qjc Qf1 QbN Qgd QfE QbY Qeo QG2 QagG QaM QjK QiQ Qih QeW Qb7 Qbu Qbp Quk QeY QbC Qbo QbH Qao QhT QalA Qtr QFl Qpe QaGp QaW1 QLX QkF Qaqe QoC Qwx Qa0E QJW QaLY Qfu Qaj QI2 QawF QaPX QaNh Qajy Qarc QdK QpH QbS ProtectedGlobal QazC QwB Qbt QxM Qa1H QaGb Qo2 QVC Qyt QTk QjE Qh2 QjC QS4 QajX QaWu QaRh QkL QbK QbW Qdi Q2A QcA QkH QhR Q4k Qu2 Q33 Qb6 QY Qah QZN Qap QaU QcZ Qtp Qp6 QNi Qab QjV Qde QFE QFu Qam Qad QsX QcJ Qcb QYe QTO QeD Qcd Qbb Qbr Qke QkS QZU Qhe QhY QjM QdU Qau Q6c Q5W Qdn QmJ QhW QaJ QtX Qaz QaE Qa7 Qbv Qas Qdd QFJ Qar Qaw QaR QyN QgW Qae Qpr Q4o Qag Qiq QEZ Qac QVH Qbj Qbq Qbc QIs Q0f Q7s Qtb QHD QHd Q08 QG0 QHE Q6Y Qbk QZ QxY ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT0 Q5G Qym Qcg QaN Q7a Q4D QU Q79 Q5Y Qaaq Q8K QaaM Qaar Qabm Qaad Qab2 QacD Qaa7 Qadk Q3F Qaem Q9o Q3P QaaN Qae7 Q8r Q5f Q2U QbU QaY QalN QlR Qaen Qiz Qhu QVQ QaQ Qh5 Qpp QqW Qh6 Qjd QaqF QkB Qhr Qgz Qkz QZI QafC QasA Qaa8 QasB QaqJ.
Import QfS.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai QaL Qan QbX QaV Qay QaB QvT Qa5 Qbz Qi3 QcI QcU Qbh QcK Qcl QzQ Qba7 QaH QaP QdE QBV QL2 Q36.
Import Qaf Qc8 Qd9 Qab1 QcL QMQ.
Import Basic HostMemory.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR QOK QVY Qvt QFv QaCz.
Import Qa9A Qbbj.
Import Qc6f QcIG QcfK QaJJ QKD QT2 Q4p QdG QyE Q0Y Qao.
Import QbX Qay Qbr QaV Qan Qaa Qi3 Qa5 QvT Qbu Qa2w.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(function_body guestFn_encode_receipt).
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",56000000000000000000);(strlit "encode_logs",enc_price)].
Import Qb67 Qc6F QaF Qayl Qauu QwB Qba7.
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match counted_quote (full_over receipt_table) 2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=statement_steps enc+(bound_charge+rest_price).
Lemma receipt_computed:counted_quote (full_over receipt_table) 2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en (function_body guestFn_logs_bloom)t ->Qf4.work_at t (function_body guestFn_logs_bloom) 56000000000000000000) ->
reached_budget enc en rest rest_price.
Proof.
intro Bloom;refine(reached_counted_quote enc en _ 2 (full_over_ok enc en receipt_table _) rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn [fst snd] in *.
- assert(E:p=function_body guestFn_logs_bloom)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=function_body guestFn_encode_logs)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
apply everywhere_reached,enc_work.
Qed.

Lemma price_encoder {F}(en:state 64 F) logs safe:mapped en ->has_word en(strlit "logs")logs ->log_layout en logs safe ->
reached_budget enc en rest rest_price -> Qf4.work_at en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn [extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(live_bound_call (strlit "bound") One (strlit "logs_encoded_bound") _ rest bound_charge rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP guest_table(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(function_body guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in * end.
assert(Le:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(log_layout_frame en entry logs _ Rows ltac:(intros;reflexivity))as(Re & _).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(cost_bound entry logs M Le (proj1 Limits))|].
intros val u Run;destruct(logs_bound_return entry u logs val Le Limits Run)as(-> & _).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(mapped_preserved _ _ _ _ Run (M:mapped entry)).
Qed.
Theorem covered_receipt:covered_budget enc receipt_price.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts (receipt_callers_all covered_facts covered_histories)));intros input ctxt s0 k (Facts & Callers).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en (proj1 M) At)as(caller & Rc & Way).
destruct(Callers caller Rc)as(out & _ & Floor & Sponge & Inputs).
destruct(encoder_entry_heap caller out (path_mapped _ _ _ _ M Rc) Floor en Way)as(hp & H & Low & Hi).
destruct(Inputs I en Way hp H Hi)as(logs & L & Rows).
refine(price_encoder en logs _ Me L Rows (receipt_work en _) r t j E Ok W).
exact(receipt_bloom_bound caller en out (path_mapped _ _ _ _ M Rc) Floor Sponge Way (Inputs I en Way)).
Qed.


Print receipt_price.
End Qc6G.

Module Qc6H.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters SourceSemantics.
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import Qay QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qab Qao Qi3 Qqs Qch Qdx QcK Qgg Qjr Qcl QaN Qgd.
Import QbX Qck QalA.
Import QJK Qi4.
Import QOk Qaj Qci Qa0 QbQ Qg7 QhA QkT.
Import QLi QcG QaF QgF QdG.
Import Qhh QaV QG QYt QR9 Qc3B.
Definition ns_addr:exp 64:=Op Add [(Var Local (strlit "recs")); (Panop Mul [(Var Local (strlit "i")); (panLang.Const (n2w 24))]); (panLang.Const (n2w 16))].
Definition ns_row:prog 64:=(Dec (strlit "ns") One (panLang.Load One (Op Add [(Var Local (strlit "recs")); (Panop Mul [(Var Local (strlit "i")); (panLang.Const (n2w 24))]); (panLang.Const (n2w 16))]))
(Seq
(Assign Local (strlit "access_list_cost") (Op Add [(Var Local (strlit "access_list_cost")); (Op Sub [(panLang.Const (n2w 3000)); (panLang.Const (n2w 100))]); (Panop Mul [(Var Local (strlit "ns")); (Op Sub [(panLang.Const (n2w 2100)); (panLang.Const (n2w 100))])])]))
(Seq
(Assign Local (strlit "tokens_in_access_list") (Op Add [(Var Local (strlit "tokens_in_access_list")); (panLang.Const (n2w 80)); (Panop Mul [(Var Local (strlit "ns")); (panLang.Const (n2w 128))])]))
(Assign Local (strlit "i") (Op Add [(Var Local (strlit "i")); (panLang.Const (n2w 1))]))))).
Definition ns_loop:=While (Cmp Lower (Var Local (strlit "i")) (Var Local (strlit "n"))) ns_row.
Lemma load_arg {F}(s:state 64 F) a v:eval s(panLang.Load One a)=Some v ->exists q,eval s a=Some(ValWord q).
Proof. cbn [eval is_wf_shape];destruct(eval s a)as[[[w]| |]|];try discriminate;intro;exists w;reflexivity. Qed.
Lemma row_values {F} (s t:state 64 F):
mapped s ->evaluate(ns_row,s)=(None,t) ->
exists data i,has_word s(strlit "recs")data /\ has_word s(strlit "i")(n2w i) /\ ordinaryDomain (data+n2w(i*24+16))%w.
Proof.
intros M;unfold ns_row;rewrite evaluate_eqn;cbn[evaluate_body].
fold ns_addr;destruct(eval s(panLang.Load One ns_addr))as[v|]eqn:L;[|discriminate].
intro E;clear E.
assert(A:exists q,eval s ns_addr=Some(ValWord q)).
{ exact(load_arg _ _ _ L). }
destruct A as(q & Q);pose proof(loaded_domain s _ _ _ (proj2 M) Q L) as D.
unfold ns_addr in Q;cbn[eval extra.OPT_MMAP]in Q.
destruct(FLOOKUP(locals s)(strlit "recs"))as[[[d]| |]|]eqn:R;
destruct(FLOOKUP(locals s)(strlit "i"))as[[[w]| |]|]eqn:I;try discriminate.
exists d,(w2n w);split;[exact R|split;[rewrite n2w_w2n;exact I|]].
rewrite <-word_add_n2w,<-word_mul_n2w,n2w_w2n.
change(Some(ValWord(d+((w*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord q))in Q.
rewrite(proj1 WORD_ADD_0)in Q;injection Q as <-;exact D.
Qed.
Lemma addr_val {F} (s:state 64 F) data i:
has_word s(strlit "recs")data ->has_word s(strlit "i")(n2w i) ->
eval s ns_addr=Some(ValWord(data+n2w(i*24+16))%w).
Proof.
intros D I;unfold ns_addr;cbn [eval extra.OPT_MMAP];rewrite D,I.
change(Some(ValWord(data+((n2w i*n2w 24)+(n2w 16+n2w 0)))%w)=Some(ValWord(data+n2w(i*24+16))%w)).
rewrite (proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity.
Qed.
Definition remaining {F}(s:state 64 F):N:=
match eval s ns_addr with Some (Val (panSem.Word a))=>1+(33806089704-w2n a)|_=>1 end.
Lemma advances {F}(s t:state 64 F):
mapped s ->evaluate(ns_row,s)=(None,t) ->remaining t<remaining s.
Proof.
intros M Run.
destruct(row_values _ _ M Run)as(data & i & D & I & Dom).
apply ordinary_cell in Dom as(_ & Limit);change heapEnd with 33806089704 in Limit.
pose proof(framed_stride_sound (strlit "i") ns_row 1 eq_refl s _ I)as Nxt.
rewrite Run in Nxt;cbn[effect_post]in Nxt;rewrite word_add_n2w in Nxt.
assert(K:has_word t(strlit "recs")data).
{ unfold has_word;rewrite(framed_sound (strlit "recs") ns_row eq_refl s t None Run ltac:(vm_compute;auto));exact D. }
unfold remaining;rewrite(addr_val s _ _ D I),(addr_val t _ _ K Nxt).
replace ((i+1)*24+16) with (i*24+16+24) by lia.
rewrite <-word_add_n2w,WORD_ADD_ASSOC;cbn[ValWord].
rewrite frame_slot_offset by (change(dimword 64)with 18446744073709551616;lia). lia.
Qed.
Definition row_fee:=Eval vm_compute in match normal_quote (fun _=>None) ns_row with Some n=>n|None=>0 end.
Lemma ns_row_fee {F}:@fine_budget F statement_steps ns_row row_fee.
Proof. apply(normal_quote_sound (fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition ns_limit:N:= statement_steps ns_loop+(statement_steps ns_loop+row_fee)*33806089705.
Lemma ns_budget {F}:@fine_budget F statement_steps ns_loop ns_limit.
Proof.
intros s r t k M Run NT W.
assert(B:remaining s<=33806089705)by(unfold remaining;destruct(eval s ns_addr)as[[[a]| |]|];lia).
unfold ns_loop in Run,W.
refine(N.le_trans _ _ _ (ranked_fine_work statement_steps _ ns_row
(fun x n=>mapped x /\ n=remaining x) row_fee _ _ s r t (conj M eq_refl) Run NT k W) _).
- intros x n v o y (Mx & ->) G NZ Tick E Good.
split;[intros j J;exact(ns_row_fee (dec_clock x) o y j Mx E Good J)|].
assert(P:0<remaining x)by(unfold remaining;destruct(eval x ns_addr)as[[[a]| |]|];lia).
destruct o as[res|];[destruct res;try exact P;exfalso;exact(no_continue_checked ns_row eq_refl _ _ E)|].
exists(remaining y);split;[exact(advances (dec_clock x) y Mx E)|].
exact(conj(mapped_preserved _ _ _ _ E Mx)eq_refl).
- apply N.add_le_mono_l; apply N.mul_le_mono_l; exact B.
Qed.
Definition ns_mark (p:prog 64):bool:=match p with While (Cmp asm.Lower _ (Var Local n)) (Dec x _ _ _)=>bool_decide(n=strlit "n" /\ x=strlit "ns")|_=>false end.
Lemma ns_origin:guest_sites ns_mark QG.entry_call=[ns_loop].
Proof. vm_compute;reflexivity. Qed.
Print ns_limit.
End Qc6H.

Module Qc6I.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN QQ.
Import QkT QFo QuS QFB.
Import QL3 Q5g QacH Qyj QdG QcG QyE Qux.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work bal_fixed.
Import Q8a QaHI.
Import Qaqa QaTq QbiE.
Definition token_price:N:=1000+100*domain_size.
Theorem token_work F:@fine_budget F statement_steps (function_body guestFn_count_tokens_in_data) token_price.
Proof.
refine(abstract_budget [] 40 _ [strlit "p";strlit "n"] _ (specs_nil) _).
intros vs w kx Sh Hx;destruct vs as [|a [|b [|? ?]]];try discriminate Sh;clear Sh.
destruct a as [[p]|?|? ?],b as [[n]|?|? ?].
all:unfold guestFn_count_tokens_in_data;walk;unfold token_price,domain_size in *;try solve[apply Hx;nums].
1:apply(open_loop (fun l _ a=>exists c z:word 64,l=[(strlit "i",ValWord c);(strlit "zeros",ValWord z);(strlit "p",ValWord p);(strlit "n",ValWord n)] /\w2n c<=domain_span(w2n p)0(w2n c) /\a<=100+100*w2n c));
[eexists _,_;split;[reflexivity|change (w2n (n2w 0:word 64)) with 0;nums]|].
1:{ intros l w2 a (c & z & -> & Le & Co);pose proof(span_all (w2n p)(w2n c)(below_wrap p)(N.lt_le_incl _ _(below_wrap c)));unfold domain_size in *;reduce;split;[apply Hx;nums|split;intro G].
all:try(apply lower_test in G;assert(E:=add_one c ltac:(pose proof (below_wrap n);lia))).
all:walk;try solve[apply Hx;nums].
all:assert(New:w2n c+1<=domain_span(w2n p)0(w2n c+1))by(apply byte_count;assumption).
all:eexists _,_;split;[reflexivity|rewrite E;nums]. }
all:stuck Hx.
Qed.
End Qc6I.

Module QcgD.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Import Qa8 QGE Qat QZ Qau Qaq QaB Qdj Qaj QaC QaI.
Import QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG Qgy Qpy.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import QmT.
Import QiO Qaa QbQ Qba.
Import QAS.
Import Qss.
Import QaO QN2 QgT Qq1 QbO QE9 QmR QrG Qfs QaU QhS QbB QfG Qt4.
Import QcG QaF QN QT QU QQ.
Import Qbf QJ Q2d QIO QbV.
Import QuS QM4 Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ QarA QT2.
Import Qac8 QE5 QrX Qsa Qwv.
Import QaU7 Qawx Q2c QaXk QaTs.
Import Q0Y QgF QdG Q4p Qa9y QatG QbNO Qbbi QaMZ QbiE QaIl QbZe QrO QyE Qhm QaqK Q37 Qanc QvP QKD.
Import Qcgv Qcgw QaJJ QapR.
Open Scope N_scope. Open Scope hol_string_scope.
Import QbTS Qawb Qavp.
Import QG Qaa Qb7i Qc6H Qc6I QaU9 QaPv.
Definition token_list:=(strlit "count_tokens_in_data",token_price)::revised_list.
Definition ns_prices:=[(ns_mark,ns_limit)].
Definition intrinsic_quote:=marked_quote ns_prices(full_over token_list)(function_body guestFn_calculate_intrinsic_cost).
Definition intrinsic_price:N:=Eval vm_compute in match intrinsic_quote with Some v=>v|None=>0 end.
Lemma intrinsic_checked:intrinsic_quote=Some intrinsic_price.
Proof. vm_cast_no_check(eq_refl(Some intrinsic_price)). Qed.
Definition intrinsic_list:=Eval vm_compute in signing_step ((strlit "calculate_intrinsic_cost",intrinsic_price)::token_list)(strlit "validate_transaction").
Lemma validated:signing_step ((strlit "calculate_intrinsic_cost",intrinsic_price)::token_list)(strlit "validate_transaction")=intrinsic_list.
Proof. vm_cast_no_check(eq_refl intrinsic_list). Qed.
Theorem intrinsic_ok {F:Type}(start:state 64 F) q x:
mapped start ->reached QG.entry_call start q x ->
List.Forall (given_on q x) revised_list ->List.Forall (given_on q x) intrinsic_list.
Proof.
intros M R G.
assert(T:List.Forall (given_on q x) token_list).
{ constructor;[|exact G]. intros ps p sh D;vm_compute in D;injection D as _ <- _.
exact(everywhere_reached _ _ _ _ (token_work F)). }
rewrite <-validated;apply signing_step_ok;constructor;[|exact T].
intros ps p sh D;vm_compute in D;injection D as _ <- _.
refine(marked_quote_ok _ _ _ _ (full_over_ok _ _ token_list T) _ _ _ intrinsic_checked).
unfold ns_prices;constructor;[|constructor].
intros p H;refine(budget_inner _ _ _ _ R _ _ _).
exact(mark_priced start _ _ _ (proj1 M) ns_origin (everywhere_reached _ _ _ _ ns_budget) p H).
Qed.
Eval vm_compute in List.map snd(List.firstn 3 intrinsic_list).
End QcgD.

Module QdLV.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QacE QEW QWZ QaaO.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qae8 QahP Qadl Qahv QanO Q3j Qaas Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Qm6 Q80 QaFh QaCu QaFj Qaoy Qad2 QaaP QPh.
Import QaG8 Qatl QFX QAR Qc8.
Import QaGA QaIZ QSE QUM Qaa8 QafC QaqJ QaGz QvG Qagw QavN QhT QaI0.
Import QaGC QaI2 Qatm QaHH QaxJ Q1t QBV QL2 Qauf QhK QtZ.
Import Qaww QRP.
Import QMD.
Import QIe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q3i QOJ Q4y QK5 Qafy.
Import QY6 Qm6 Qaiz.
Import QvO QOZ Qalf QalZ QeD.
Import QSv.
Import Qzi.
Import Q0W Q7b QSE Q7K.
Import Qbk QIx QPE QOX Qbl QoJ Qd8 QxQ QIM QyD Qaw Qi3 QaP8 QaBL QzQ QEi QaG Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT QJY Qag Qn6 QVg Qma QXo QWo QaL Qkm Qme Qax Qat Qao Qxf QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck QYN QYO QFU QhZ QnZ Qdr QmD QZX QQQ QX2 QUz QZG Qbu QXp QNZ Qeu Q0m QGw QbP Qjn QaY Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF Q4x Q57 Qcy Q17 Qpx Q4M Qf9 QST QbZ Qa5 Q7L QahK Q2r QLg Qah QfL Qbb QcC Qagq QaJu Qk9 Qcd QaJ7 Qtg Qbh Qez QBu QCO Qet QcV Qb1 Qkt QM2 Qhv Qazk QaDQ QaBG QaGe Qat5 QaIQ Qafv QalW Qn1 Q7M Qamd QGq QkO Qb3 Qalq QFw QaNt QaL9 QaMM QJr Qrl QJI QNu QoC QAj QaQ6 QaR3 QFV QrW Qs7 Qakx QK1 QgL QNc QbS QbY Qaye QaML QaLv QaR4 QaS9 Qbz QLr Q0p QHG QhD QaDv QaMa QtL QaMC Qazi Qc8 QMW QHB QMb QL7 QeH QaPf QaOi Qao2 QaKI Q6m Qaf3 QfB Qoo QaPY Qan QaK QaE QaPZ QaFS Qm8 Qamr Q9A QMd Qi6 Q71 Q9Y QJM QQj Qc4 Q0l Qso QEK QlX Qdz Qcz Qau Qbx QdW QaFB Qpw Qcm Qdp QjZ QayY Qhw Qnj Qdl Qrd QeL Qfk Qhj QaX Qws QaH Qef Qe8 Qcr Qe0 Qb2 Qko Qaj Qfp QeA QfV QfN Qdx Qce Qd9 Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW Qgq Qgj QfP QfI QfJ Qgs Qga Qfz QgG Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeO Qgr QdM Qd2 QdC QzE Qei Qgx QaDl QaP7 Qaeg Qago QdJ Qkd Q7n Qcj Qqn QtK QHZ QG3 QZR QH3 QbQ Qafj Qad1 Qame QaR5 QakW QamC QafO Qanp QamD QamE Qv8 QaBC QaEw Qgu QVS QYj QYi QSG QaPe QaO7 QaN9 QaN8 QIE QBm QaLl Qdy QaOh QiC QgY Qba QaLt QaJ8 QlP Qbo QaR6 QaLu QEP QaO QaF Qah9 QV7 QbB QJ8 Qah0.
Import Qaid QaMK Qay QJZ Qky QaZ QbI Qnw QuE Qkv QSd Qbr QcI Q8T QvT Qy4 QaHo QTD Qag6 QTU QTW QB0 QaAM Ql9.
Import QrX Qsa Qvt QFv QOK QLP QHw QTC QaUL QaVM QBV QL2 Qauf Qatl Qfb Qdk QdE Qaww QUM QgU Qai QaP.
Import QaU6.
Import QYt QaM Qbc QaYG QbnX QaYH QXZ QaV QbX QO8.
Import QaSo.
Open Scope N_scope.
 
Import QZH QcIW.
Import QcIX QcIY.
Definition decoded_at_allocations (start:state 64 HostMemory.HostMemory):=forall u array,
reached QG.entry_call start address_array_allocation u ->0+1+1<=clock u ->heap_ptr_at u array ->decoded_count u.
Theorem covered_decoded:covered_starts(fun _ _ s0 k=>decoded_at_allocations (set_clock (k+2) s0)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 2 _ covered_facts)(covered_more 2 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
set(start:=set_clock (k+2) s0) in *.
destruct(checked_pair_order start M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U0 & P0).
destruct(raised_transaction_cut _ _ _ U0 P0)as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U P)as((_ & Facts) & _).
destruct(Facts (N.le_0_l _))as((Seeds & (_ & _ & Rest & _) & _) & _).
destruct(Runs 0 (N.le_0_l _) U P)as(Txs & _).
pose proof(system_returns_hold input ctxt s0 (k+2) (0+1) D U P Seeds)as Systems.
intros u array Ru Late Hp.
exact(decoded_count_at input ctxt s0 (k+2) (0+1) u array D U1 P1 Systems Txs Rest Ru Late Hp).
Qed.

Definition slot_room:N:=4839567.
Definition address_limit:N:=7864300.
Definition row_counts (start:state 64 HostMemory.HostMemory):=
(forall m goal x,seq_anchored m goal array_mark address_array_allocation ->spine_slot m (strlit "nal") address_output_builder=true ->
m address_array_allocation=false ->
reached QG.entry_call start goal x ->exists n,has_word x(strlit "nal")(n2w n) /\n<=address_limit) /\
(forall m goal x,seq_anchored m goal (binding_name "al_keys") after_listed_rows ->spine_slot m (strlit "nkeys") after_listed_rows=true ->goal<>after_listed_rows ->
reached QG.entry_call start goal x ->exists n,has_word x(strlit "nkeys")(n2w n) /\n<=slot_room).
Theorem covered_row_counts:covered_starts(fun _ _ s0 k=>row_counts (set_clock k s0)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts (covered_both _ _ covered_rows covered_decoded)))).
intros input ctxt s0 k (D & Facts & Rows0 & Decoded).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(declaration_base _ _ _ D)as B.
set(start:=set_clock k s0) in *.
assert(Rows:forall u array,reached QG.entry_call start address_array_allocation u ->heap_ptr_at u array ->allocation_inputs u array).
{ intros u array Ru Hp;apply(more_states 2 start u array);refine(Rows0 (more_clock 2 u) array (more_reached 2 _ _ _ _ Ru) _ Hp).
change(0+1+1<=clock u+2);lia. }
split.
- intros m goal x Route Slot Off R;destruct(seq_anchor_path start x m goal _ _ Route M R)as(u & Ru & Path).
destruct(transaction_permanent_floor start u address_array_allocation M B eq_refl Ru)as(array & H & Bottom & Fit).
assert(Ct:decoded_count u)by exact(Decoded (more_clock 2 u) array (more_reached 2 _ _ _ _ Ru) ltac:(change(0+1+1<=clock u+2);lia) H).
destruct Ct as(n & Nal & Small & Data).
pose proof(path_code _ _ (proj1 M) _ _ Ru)as Cu.
pose proof Ru as Ru0;pose proof Path as P0;unfold address_array_allocation in P0.
inversion P0;subst;[exfalso;unfold address_array_allocation in Off;congruence|].
lazymatch goal with Enter:entry_call u _ _ _ _ _,Run:evaluate _=(Some(panSem.Return ?v),?mid),Tail:caller_path _ _ _ address_output_builder _|-_=>
assert(Edge:child_run address_array_allocation u address_output_builder (set_var (strlit "al_addrs") v (set_locals (locals u) mid)))
by(unfold address_array_allocation;eapply continuation_run;eauto);rename Tail into Tl end.
destruct(address_array_reserved u _ array n Cu H Fit Nal Small Edge)as(_ & Room & Lim & _ & _ & Lu).
exists n;split.
+ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Tl Slot),Lu,FLOOKUP_UPDATE;exact Nal.
+ change(w2n heap_limit)with 2952790016 in Lim;unfold address_limit.
destruct(N.eq_dec n 0)as[->|Nz];[lia|].
destruct(Data ltac:(lia))as(tx & Floor & Wide & Field).
exact(decoded_rows_fit u tx array n Floor Wide Field H ltac:(lia)).
- intros m goal x Route Slot Off R;destruct(seq_anchor_path start x m goal _ _ Route M R)as(t & At & Path).
destruct(recover_route _ _ _ _ _ _ address_array_route (proj1 M) At)as(u & Ru & Way).
destruct(transaction_permanent_floor start u address_array_allocation M B eq_refl Ru)as(array & H & _ & Fit).
pose proof(path_code _ _ (proj1 M) _ _ Ru)as Cu.
destruct(Rows u array Ru H)as(n & be & key & Nal & Small & Be & Key & Hi & _ & Data).
assert(Count:exists c,has_word t(strlit "nkeys")(n2w c) /\c<=slot_limit).
{ destruct(N.eq_dec n 0)as[->|Pos].
- exists 0;split;[exact(empty_reservation_count u t array Cu H Fit Nal Way)|unfold slot_limit;lia].
- destruct(Data ltac:(lia))as(tx & records & Tx & In & Slot216 & Wide).
exact(reservation_key_count u t tx records array n be key Cu H Fit Small Tx Nal Be Key Hi In (or_intror(conj Wide Slot216)) Way). }
destruct Count as(c & Kc & Lc);exists c;split.
+ unfold has_word;rewrite(spine_slot_sound _ _ _ _ _ _ Path Slot);exact Kc.
+ destruct(transaction_permanent_floor start t after_listed_rows M B eq_refl At)as(keys & Pk & Low & High).
assert(W:w2n(n2w c:word 64)=c)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold slot_limit in Lc;change(dimword 64)with 18446744073709551616;lia]).
assert(Sm:52*w2n(n2w c:word 64)+8<dimword 64)by(rewrite W;unfold slot_limit in Lc;change(dimword 64)with 18446744073709551616;lia).
unfold slot_room;rewrite <- W.
inversion Path;subst;try contradiction.
lazymatch goal with Run:evaluate _=(Some(panSem.Return ?v),?mid) |- _ =>
refine(allocated_slot_limit t (set_var (strlit "al_keys") v (set_locals(locals t)mid)) keys _ Kc Sm (path_mapped _ _ _ _ M At) Pk Low High _)
end.
eapply continuation_run;eauto.
Qed.
 
Section Loops.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Lemma warm_entry q u s:reached QG.entry_call start q u ->child_run q u warm_loop s ->q<>warm_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of warm_mark warm_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q warm_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma copy_entry q u s:reached QG.entry_call start q u ->child_run q u copy_loop s ->q<>copy_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of copy_mark copy_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q copy_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma slots_entry q u s:reached QG.entry_call start q u ->child_run q u slots_loop s ->q<>slots_loop ->
has_word s (strlit "i") (n2w 0) /\exists x,reached QG.entry_call start (entry_of slots_mark slots_loop) x /\s=set_var (strlit "i") (ValWord (n2w 0)) x.
Proof. intros R E No;refine(loop_entry _ _ _ _ _ start u s q slots_origin (proj1 M) R E No _);vm_compute;discriminate. Qed.
Lemma warm_count x:reached QG.entry_call start (entry_of warm_mark warm_loop) x ->exists n,has_word x (strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct warm_anchor as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma copy_count x:reached QG.entry_call start (entry_of copy_mark copy_loop) x ->exists n,has_word x (strlit "nal")(n2w n) /\n<=address_limit.
Proof. destruct copy_anchor as(A & B & C);exact(proj1 Counts _ _ x A B C). Qed.
Lemma slots_count x:reached QG.entry_call start (entry_of slots_mark slots_loop) x ->exists n,has_word x (strlit "nkeys")(n2w n) /\n<=slot_room.
Proof. destruct slots_anchor as(A & B);apply(proj2 Counts _ _ x A B);discriminate. Qed.
Theorem warm_loop_work row:reached_budget QG.entry_call start warm_body row ->
reached_budget QG.entry_call start warm_loop (scan_cost (below (strlit "i") nal_next) warm_body row (address_limit+1)).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_warm)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;unfold nal_next in *;cbn [eval OPT_MMAP] in E |- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(local_after (strlit "nal") warm_body st u r w (proj1 loop_shapes) Way X Run)as K;cbn [eval] in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(warm_count _ Rx)as(n & H & Le).
exists(n2w (n+1));split;[unfold nal_next;cbn [eval OPT_MMAP];pose proof(bind_other_eval x (strlit "i") (strlit "nal") (ValWord (n2w 0)) _ ltac:(discriminate) H)as K;cbn [eval] in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
Theorem copy_loop_work row:reached_budget QG.entry_call start key_outer_body row ->
reached_budget QG.entry_call start copy_loop (scan_cost (below (strlit "i") nal_exp) key_outer_body row address_limit).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_copy)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nal") key_outer_body st u r pos (proj1(proj2 loop_shapes)) Way E Run).
- intros q u s R E No;destruct(copy_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(copy_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(bind_other_eval x (strlit "i") (strlit "nal") (ValWord (n2w 0)) _ ltac:(discriminate) H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
Theorem slots_loop_work row:reached_budget QG.entry_call start slots_body row ->
reached_budget QG.entry_call start slots_loop (scan_cost (below (strlit "i") nkeys_exp) slots_body row slot_room).
Proof.
apply counted_sites;[discriminate|exact (loop_stride_slots)|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nkeys") slots_body st u r pos (proj1(proj2(proj2 loop_shapes))) Way E Run).
- intros q u s R E No;destruct(slots_entry q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(slots_count _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(bind_other_eval x (strlit "i") (strlit "nkeys") (ValWord (n2w 0)) _ ltac:(discriminate) H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
End Loops.
End QdLV.

Module QdLW.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QacE QEW QWZ QaaO.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qae8 QahP Qadl Qahv QanO Q3j Qaas Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Qm6 Q80 QaFh QaCu QaFj Qaoy Qad2 QaaP QPh.
Import QaG8 Qatl QFX QAR Qc8.
Import QaGA QaIZ QSE QUM Qaa8 QafC QaqJ QaGz QvG Qagw QavN QhT QaI0.
Import QaGC QaI2 Qatm QaHH QaxJ Q1t QBV QL2 Qauf QhK QtZ.
Import Qaww QRP.
Import QMD.
Import QIe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q3i QOJ Q4y QK5 Qafy.
Import QY6 Qm6 Qaiz.
Import QvO QOZ Qalf QalZ QeD.
Import QSv.
Import Qzi.
Import Q0W Q7b QSE Q7K.
Import Qbk QIx QPE QOX Qbl QoJ Qd8 QxQ QIM QyD Qaw Qi3 QaP8 QaBL QzQ QEi QaG Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT QJY Qag Qn6 QVg Qma QXo QWo QaL Qkm Qme Qax Qat Qao Qxf QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck QYN QYO QFU QhZ QnZ Qdr QmD QZX QQQ QX2 QUz QZG Qbu QXp QNZ Qeu Q0m QGw QbP Qjn QaY Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF Q4x Q57 Qcy Q17 Qpx Q4M Qf9 QST QbZ Qa5 Q7L QahK Q2r QLg Qah QfL Qbb QcC Qagq QaJu Qk9 Qcd QaJ7 Qtg Qbh Qez QBu QCO Qet QcV Qb1 Qkt QM2 Qhv Qazk QaDQ QaBG QaGe Qat5 QaIQ Qafv QalW Qn1 Q7M Qamd QGq QkO Qb3 Qalq QFw QaNt QaL9 QaMM QJr Qrl QJI QNu QoC QAj QaQ6 QaR3 QFV QrW Qs7 Qakx QK1 QgL QNc QbS QbY Qaye QaML QaLv QaR4 QaS9 Qbz QLr Q0p QHG QhD QaDv QaMa QtL QaMC Qazi Qc8 QMW QHB QMb QL7 QeH QaPf QaOi Qao2 QaKI Q6m Qaf3 QfB Qoo QaPY Qan QaK QaE QaPZ QaFS Qm8 Qamr Q9A QMd Qi6 Q71 Q9Y QJM QQj Qc4 Q0l Qso QEK QlX Qdz Qcz Qau Qbx QdW QaFB Qpw Qcm Qdp QjZ QayY Qhw Qnj Qdl Qrd QeL Qfk Qhj QaX Qws QaH Qef Qe8 Qcr Qe0 Qb2 Qko Qaj Qfp QeA QfV QfN Qdx Qce Qd9 Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW Qgq Qgj QfP QfI QfJ Qgs Qga Qfz QgG Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeO Qgr QdM Qd2 QdC QzE Qei Qgx QaDl QaP7 Qaeg Qago QdJ Qkd Q7n Qcj Qqn QtK QHZ QG3 QZR QH3 QbQ Qafj Qad1 Qame QaR5 QakW QamC QafO Qanp QamD QamE Qv8 QaBC QaEw Qgu QVS QYj QYi QSG QaPe QaO7 QaN9 QaN8 QIE QBm QaLl Qdy QaOh QiC QgY Qba QaLt QaJ8 QlP Qbo QaR6 QaLu QEP QaO QaF Qah9 QV7 QbB QJ8 Qah0.
Import Qaid QaMK Qay QJZ Qky QaZ QbI Qnw QuE Qkv QSd Qbr QcI Q8T QvT Qy4 QaHo QTD Qag6 QTU QTW QB0 QaAM Ql9.
Import QrX Qsa Qvt QFv QOK QLP QHw QTC QaUL QaVM QBV QL2 Qauf Qatl Qfb Qdk QdE Qaww QUM QgU Qai QaP.
Import QaU6.
Import QYt QaM Qbc QaYG QbnX QaYH QXZ QaV QbX QO8.
Import QaSo.
Open Scope N_scope.
Import QdLV QXl QTU QaU9.
Import Qblv QaHI.
Import MarkAccessDescent.
Definition blob_row:prog 64:=(Seq
(If (Cmp asm.NotEqual (LoadByte (Op asm.Add [(panLang.Load One (Op asm.Add [(Var Local (strlit "tx")); (panLang.Const (n2w 256))])); (Panop Mul [(Var Local (strlit "j")); (panLang.Const (n2w 32))])])) (panLang.Const (n2w 1)))
(panLang.Raise (strlit "BlockErr") (panLang.Const (n2w 88)))
panLang.Skip)
(Assign Local (strlit "j") (Op asm.Add [(Var Local (strlit "j")); (panLang.Const (n2w 1))]))).
Definition nb_exp:exp 64:=Var Local(strlit "nb").
Definition blob_scan:=While (below (strlit "j") nb_exp) blob_row.
Definition blob_mark (p:prog 64):bool:=match p with While (Cmp asm.Less _ (Var Local n)) (Seq (If _ (panLang.Raise _ _) _) _)=>bool_decide(n=strlit "nb")|_=>false end.
Definition blob_seq:=Eval vm_compute in List.hd panLang.Skip(guest_sites(heads blob_mark) QG.entry_call).
Definition blob_init:=Dec(strlit "j") One(panLang.Const(n2w 0))blob_seq.
Definition blob_dec_mark (p:prog 64):bool:=match p with Dec _ _ _ a=>heads blob_mark a|_=>false end.
Definition blob_guard:prog 64:=If (Cmp asm.Lower (panLang.Const(n2w 6)) nb_exp) (panLang.Raise (strlit "BlockErr") (panLang.Const(n2w 87))) panLang.Skip.
Definition blob_site:=Seq blob_guard blob_init.
Lemma blob_origin:
(forallb(declaration_origin blob_mark no_origin)(functions guestAst)=true /\guest_sites(immediate_mark blob_mark)QG.entry_call=[blob_seq;blob_scan]) /\
sole_parent (heads blob_mark) blob_init /\blob_mark blob_scan=true /\guest_sites blob_mark QG.entry_call=[blob_scan] /\sole_parent blob_dec_mark blob_site.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma six {F} (x y:state 64 F):evaluate(blob_guard,x)=(None,y) ->
exists n,has_word y(strlit "nb")n /\ w2n n<=6.
Proof.
intros E;destruct(guard_passed _ _ x y (fun m Z=>False_rect _ (raise_ends _ _ _ _ Z)) E)as(-> & w & G & H).
assert(Z:w=n2w 0)by(apply Classical_Prop.NNPP;intro N;exact(raise_ends _ _ _ _ (H N))).
subst w;unfold nb_exp in G;cbn [eval]in G.
destruct(FLOOKUP(locals x)(strlit "nb"))as[[[n]| |]|]eqn:N;try discriminate.
exists n;split;[exact N|]. apply(lower_not (n2w 6) n). injection G;auto.
Qed.
Section Loops.
Context {F:Type}(start:state 64 F)(M:mapped start).
Lemma blob_entry q u s:reached QG.entry_call start q u ->child_run q u blob_scan s ->q<>blob_scan ->
has_word s (strlit "j") (n2w 0) /\exists n,has_word s (strlit "nb")n /\w2n n<=6.
Proof.
intros Ru Edge No.
destruct blob_origin as((D & Only) & Par & Hit & _ & Guard).
pose proof(incoming_edge blob_mark u s q _ D (path_code _ _ (proj1 M) _ _ Ru) Edge Hit)as Mk.
pose proof(reached_selected _ _ _ _ _ (proj1 M) Ru Mk)as In;rewrite Only in In;destruct In as[<-|[<-|[]]];[|congruence].
assert(s=u)as ->by(unfold blob_seq in Edge;inversion Edge;subst;reflexivity).
destruct(recover_sole_parent _ _ _ _ _ Par (proj1 M) Ru Hit)as(x & Rx & Step).
destruct(recover_sole_parent _ _ _ _ _ Guard (proj1 M) Rx eq_refl)as(y & Ry & Body).
assert(L:exists n,has_word x(strlit "nb")n /\ w2n n<=6).
{ unfold blob_site in Body;inversion Body;subst;eapply six;eassumption. }
destruct L as(n & B & Bound).
unfold blob_init in Step;inversion Step;subst.
match goal with H:eval _ _=_ |- _=>injection H as <- end;split;[apply bind_same|].
exists n;split;[apply bind_other;[discriminate|exact B]|exact Bound].
Qed.
Theorem blob_work row:reached_budget QG.entry_call start blob_row row ->
reached_budget QG.entry_call start blob_scan (scan_cost (below (strlit "j") nb_exp) blob_row row 6).
Proof.
change blob_scan with (While (below (strlit "j") nb_exp) blob_row).
apply counted_sites;[discriminate|vm_compute;reflexivity|vm_compute;reflexivity| |].
- intros st u pos r Way E Run;exact(local_after (strlit "nb") blob_row st u r pos eq_refl Way E Run).
- intros q u s R E No;destruct(blob_entry q u s R E No)as(Z & n & H & Le);split;[exact Z|].
exists n;split;assumption.
Qed.
End Loops.
End QdLW.

Module Qcsn.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Import Qa8 QGE Qat QZ Qau Qaq QaB Qdj Qaj QaC QaI.
Import QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG Qgy Qpy.
Import QHa Qcs.
Import Qe6 Qac.
Import Qc5 QLm Qa0.
Import QmT.
Import QiO Qaa QbQ Qba.
Import QAS.
Import Qss.
Import QaO QN2 QgT Qq1 QbO QE9 QmR QrG Qfs QaU QhS QbB QfG Qt4.
Import QcG QaF QN QT QU QQ.
Import Qbf QJ Q2d QIO QbV.
Import QuS QM4 Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ QarA QT2.
Import Qac8 QE5 QrX Qsa Qwv.
Import QaU7 Qawx Q2c QaXk QaTs.
Import Q0Y QgF QdG Q4p Qa9y QatG QbNO Qbbi QaMZ QbiE QaIl QbZe QrO QyE Qhm QaqK Q37 Qanc QvP QKD.
Import Qcgv Qcgw QaJJ QapR.
Open Scope N_scope. Open Scope hol_string_scope.
Import QbTS Qawb Qavp.
Import QG Qaa Qb7i Qc6H Qc6I QaU9 QaPv.
Import QdLW QcgD QcG QaF QgF QdG QbnX QO8.
Definition row_fee:=Eval vm_compute in match normal_quote (fun _=>None) blob_row with Some n=>n|None=>0 end.
Lemma row_work {F}:@fine_budget F statement_steps blob_row row_fee.
Proof. apply(normal_quote_sound (fun _=>None));[intros f ps p sh n _ Q;discriminate Q|vm_compute;reflexivity]. Qed.
Definition check_marks:=[(blob_mark,scan_cost (below (strlit "j") nb_exp) blob_row row_fee 6)].
Definition check_quote:=marked_quote check_marks(full_over intrinsic_list)(function_body guestFn_check_transaction).
Definition check_price:N:=Eval vm_compute in match check_quote with Some v=>v|None=>0 end.
Lemma check_checked:check_quote=Some check_price.
Proof. vm_cast_no_check(eq_refl(Some check_price)). Qed.
Definition check_list:=(strlit "check_transaction",check_price)::intrinsic_list.
Theorem check_ok {F:Type}(start:state 64 F) q x:
mapped start ->reached QG.entry_call start q x ->
List.Forall (given_on q x) intrinsic_list ->List.Forall (given_on q x) check_list.
Proof.
intros M R G;constructor;[|exact G].
intros ps p sh D;vm_compute in D;injection D as _ <- _.
refine(marked_quote_ok _ _ _ _ (full_over_ok _ _ intrinsic_list G) _ _ _ check_checked).
unfold check_marks;constructor;[|constructor].
intros p H;refine(budget_inner _ _ _ _ R _ _ _).
destruct blob_origin as(_ & _ & _ & Only & _).
exact(mark_priced start _ _ _ (proj1 M) Only (blob_work start M _ (everywhere_reached _ _ _ _ row_work)) p H).
Qed.
Print check_price.
End Qcsn.

Module QdLX.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QvP Q45.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGE QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QaU QHa Qcs.
Import Qac QbQ.

Import Q45.
Import QU QaB Qc5 QLm Qa0 Qaq7 QaK5.
Import Qat1 QaLM QaJK.
Import Qavo.
Import Qawa Qajp QanB.
Import QaQv QaPB QaLO.
Import QaFm QaQw QaQx.


Import QawA QaM1 QaOE.
Import QaJL Qfs QxF.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qavq.
Import QaA1.
Import Qauh.
Import QaF7.

Import QaZ8.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import QvP QW0.
Import Qae.
Import QbP.
Import QaLL.
Import QaIm.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import Qauh Qayp.
Import QaGE.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.




Import Qand Qal3 Qapi.
Import Qal4 Q45 Qajp QanB QapR QaOD QaPA.
Import QaJG QaKg Q1E QtZ Qao.
Import QaHa Qat1 QKD.
Import QaXn Qavo.
Import QaVb Qawa Qapj Qaug QasC QaLN QaXo QaXp QaVc QazJ QaUc Qawx QaDC.
Import Qavq Qa6A QaA1 QawA Qbbo QaRp Qa9J Qbbp QaJL.
Import QaVd QaIp.

Import QaF7 Qa7T QawA QaIp.
Import Qa1m QaDF Qanc QamJ Q5H QanA Qal2.
Import QMG Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc.
Import Qhm.
Import QaMj QFB Q8a QacH QatZ.
Import Lia List.

Import QkT QFo QuS QFB.
Import Q5g Qyj QdG QcG QyE Qux.
Import Qyi Qhx Qhg Qa1 Q3Q Qjh QadD QJU.
Import QL3 QaiS QacH Q8a QatZ Q3G QaXq QaDF.
Import QaOF Qayp QaVe Qa5i.

Import QbiM.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Import QbeT QaSo.
Definition warming_rows:=fold_alive lean_rate (op_rows []) op_loops [] 200 tab_names [(strlit "htab_grow",([top],0))].
Definition warming_quote p:=awalk lean_rate (op_rows []) op_loops [] warming_rows 200 [] p.
Lemma warm_cost:warming_quote warm_body=Some 16209571203249 /\ warming_quote slots_body=Some 16209571203248.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque op_rows op_loops.
Section Price.
Context {F:Type} (root:prog 64)(start:state 64 F).
Lemma warming_valid:List.Forall (alive_row lean_rate root start) warming_rows.
Proof.
unfold warming_rows;apply fold_alive_ok;[exact(op_rows_hold root start [] (List.Forall_nil _))|apply op_loops_hold|constructor|constructor;[exact(grow_alive root start)|constructor]].
Qed.
Local Opaque warming_rows.
Lemma warming_alive p n s:warming_quote p=Some n -> reached root start p s ->mapped s ->has_heap s ->alive_at lean_rate s p n.
Proof.
unfold warming_quote;intros Q R M H;refine(awalk_ok lean_rate (op_rows []) op_loops [] warming_rows root start (op_rows_hold root start [] (List.Forall_nil _)) (op_loops_hold root start) (List.Forall_nil _) warming_valid 200%nat p [] n s Q R M H _).
intros x a u Bad;discriminate Bad.
Qed.
End Price.
End QdLX.

Module QdLY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Import QvP QxF QbB.
Local Opaque evaluate guest_table.
Theorem live_rounds {F} C g body (inv:state 64 F ->N ->Prop) price last
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
forall j,source_work statement_steps body (dec_clock s)=Some j ->
match r with None|Some panSem.Continue=>j+C*room u<=price+C*room s /\ exists m,m<n /\ inv u m|_=>j+owed C r u<=last+C*room s end):
forall n s,inv s n ->forall r t k,evaluate(While g body,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps(While g body)s=Some k ->
k+owed C r t<=last+statement_steps(While g body)+(statement_steps(While g body)+price)*n+C*room s.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;injection E as <- <-;cbn [owed resumes];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn [negb andb] in E,W;[injection W as <-;injection E as <- <-;cbn [owed resumes];lia|].
destruct(clock s=?0)eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
cbn [negb andb] in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).

destruct(source_work_total statement_steps body(dec_clock s))as[j J].
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt j J)as Pd.
rewrite <-source_work_unfold,J in W.
destruct res as[res|];[destruct res|];cbn [repeats_loop] in W;
try solve[injection W as <-;injection E as <- <-;cbn [owed resumes] in *;nia].
all:destruct Pd as(X & m & smaller & next);
destruct(source_work_total statement_steps(While g body)u)as[h H];
pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as <-;nia.
Qed.
End QdLY.

Module QdLZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qcg QbR Qcx Qay Qgg QgU QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import QxF.
Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
Import QbnX QdLY QvP Qaa9 Qayp.
Theorem live_sites C last {F} root (start:state 64 F) i e b row L:root<>While (below i e) b ->
framed_stride i b=Some 1 ->L<2^63 ->
(forall (st u:state 64 F) pos r,(r=None \/r=Some Continue) ->eval st e=Some(ValWord pos) ->evaluate(b,dec_clock st)=(r,u) ->eval u e=Some(ValWord pos)) ->
(forall q u s,reached root start q u ->child_run q u (While (below i e) b) s ->q<>While (below i e) b ->
has_word s i (n2w 0) /\exists pos,eval s e=Some(ValWord pos) /\w2n pos<=L) ->
reached_budget root start b last ->
(forall s,reached root start b s ->mapped s ->has_heap s ->alive_at C s b row) ->
floor_ok b=true ->floor_ok (While (below i e) b)=true ->
returns_paid C root start (While (below i e) b) (last+scan_cost (below i e) b row L).
Proof.
intros Nr Stride Small Keep Entry Body.
set(I:=fun st:state 64 F=>exists j pos,has_word st i (n2w j) /\j<=w2n pos /\eval st e=Some(ValWord pos) /\w2n pos<=L).
assert(Next:forall (s:state 64 F) j pos (u:state 64 F) r v,has_word s i (n2w j) ->j<=w2n pos ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
eval s (below i e)=Some(ValWord v) ->v<>n2w 0 ->evaluate(b,dec_clock s)=(r,u) ->
j<w2n pos /\((r=None \/r=Some Continue) ->has_word u i (n2w (j+1)) /\eval u e=Some(ValWord pos))).
{ intros s j pos u r v Hj Le Up Fit G Nz Run.
pose proof(below_order s i e j pos v Hj Up ltac:(lia) ltac:(lia) G Nz) as Lt;split;[exact Lt|intro Way].
pose proof(framed_stride_sound _ _ _ Stride(dec_clock s)(n2w j)Hj) as X;rewrite Run in X.
split;[|exact(Keep s u pos r Way Up Run)].
rewrite <-word_add_n2w;destruct Way as[-> | ->];[exact X|destruct X]. }
assert(All:forall s,reached root start (While (below i e) b) s ->I s).
{ apply loop_facts;[exact Nr| |].
- intros q u s R E No;destruct(Entry q u s R E No) as(Z & pos & V & Le);exists 0,pos;split;[exact Z|split;[lia|split;[exact V|exact Le]]].
- intros s v t r R (j & pos & Hj & Le & Up & Fit) G Nz _ Run Way.
destruct(Next s j pos t r v Hj Le Up Fit G Nz Run) as(Lt & Go);destruct(Go Way) as(Hj' & Up').
exists(j+1),pos;split;[exact Hj'|split;[lia|split;[exact Up'|exact Fit]]]. }

intros Alive Fl Flo s R M Heap r t k E Nt W.
split;[|intro Res;exact(proj2(floor_room _ s t r Flo M Heap E Res))].
set(J:=fun st n=>reached root start (While (below i e)b) st /\ mapped st /\ has_heap st /\
exists j pos,has_word st i(n2w j) /\j<=w2n pos /\ eval st e=Some(ValWord pos) /\ w2n pos<=L /\ n=w2n pos+1-j).
destruct(All s R)as(j&pos&Word&Le&Up&Fit).
unfold scan_cost;rewrite N.add_assoc.
eapply N.le_trans with (m:=last+statement_steps(While(below i e)b)+(statement_steps(While(below i e)b)+row)*(w2n pos+1-j)+C*room s);[|nia].
refine(live_rounds C (below i e) b J row last _ (w2n pos+1-j) s _ r t k E Nt W) .
2:{unfold J;split;[exact R|split;[exact M|split;[exact Heap|exists j,pos;split;[exact Word|split;[exact Le|split;[exact Up|split;[exact Fit|reflexivity]]]]]]]. }
intros st n v a u (Rs&Ms&Hs&x&z&V&B&T&Fz&->) G Nz Cl Run Nto h Wh.
assert(Rb:reached root start b(dec_clock st))by(eapply reached_child;[exact Rs|exact(while_body_run _ _ _ _ G Nz ltac:(lia))]).
pose proof(at_flat C (dec_clock st) b last Fl Ms Hs (fun a u h=>Body _ a u h Rb Ms) a u h Run Nto Wh)as Flat.
destruct(Next st x z u a v V B T Fz G Nz Run)as(Lt&Go).
assert(Again:(a=None \/ a=Some Continue)->alive a=true->h+C*room u<=row+C*room st /\ exists m,m<w2n z+1-x /\ J u m).
{ intros Way A;destruct(Alive _ Rb Ms Hs a u h Run Nto Wh A)as[H U];split;[exact H|].
destruct(Go Way)as[P Q];exists(w2n z+1-(x+1));split;[lia|unfold J;split].
- eapply reached_child;[exact Rs|eapply while_next_run;[exact G|exact Nz|lia|exact Run|exact Way]].
- split;[exact(mapped_preserved _ _ _ _ Run Ms)|split;[exact U|]].
exists(x+1),z;split;[exact P|split;[lia|split;[exact Q|split;[exact Fz|reflexivity]]]]. }
destruct a as[[]|];try exact(proj1 Flat);apply Again;auto.
Qed.
End QdLZ.

Module Qcso.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QacE QEW QWZ QaaO.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qae8 QahP Qadl Qahv QanO Q3j Qaas Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Qm6 Q80 QaFh QaCu QaFj Qaoy Qad2 QaaP QPh.
Import QaG8 Qatl QFX QAR Qc8.
Import QaGA QaIZ QSE QUM Qaa8 QafC QaqJ QaGz QvG Qagw QavN QhT QaI0.
Import QaGC QaI2 Qatm QaHH QaxJ Q1t QBV QL2 Qauf QhK QtZ.
Import Qaww QRP.
Import QMD.
Import QIe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q3i QOJ Q4y QK5 Qafy.
Import QY6 Qm6 Qaiz.
Import QvO QOZ Qalf QalZ QeD.
Import QSv.
Import Qzi.
Import Q0W Q7b QSE Q7K.
Import Qbk QIx QPE QOX Qbl QoJ Qd8 QxQ QIM QyD Qaw Qi3 QaP8 QaBL QzQ QEi QaG Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT QJY Qag Qn6 QVg Qma QXo QWo QaL Qkm Qme Qax Qat Qao Qxf QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck QYN QYO QFU QhZ QnZ Qdr QmD QZX QQQ QX2 QUz QZG Qbu QXp QNZ Qeu Q0m QGw QbP Qjn QaY Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF Q4x Q57 Qcy Q17 Qpx Q4M Qf9 QST QbZ Qa5 Q7L QahK Q2r QLg Qah QfL Qbb QcC Qagq QaJu Qk9 Qcd QaJ7 Qtg Qbh Qez QBu QCO Qet QcV Qb1 Qkt QM2 Qhv Qazk QaDQ QaBG QaGe Qat5 QaIQ Qafv QalW Qn1 Q7M Qamd QGq QkO Qb3 Qalq QFw QaNt QaL9 QaMM QJr Qrl QJI QNu QoC QAj QaQ6 QaR3 QFV QrW Qs7 Qakx QK1 QgL QNc QbS QbY Qaye QaML QaLv QaR4 QaS9 Qbz QLr Q0p QHG QhD QaDv QaMa QtL QaMC Qazi Qc8 QMW QHB QMb QL7 QeH QaPf QaOi Qao2 QaKI Q6m Qaf3 QfB Qoo QaPY Qan QaK QaE QaPZ QaFS Qm8 Qamr Q9A QMd Qi6 Q71 Q9Y QJM QQj Qc4 Q0l Qso QEK QlX Qdz Qcz Qau Qbx QdW QaFB Qpw Qcm Qdp QjZ QayY Qhw Qnj Qdl Qrd QeL Qfk Qhj QaX Qws QaH Qef Qe8 Qcr Qe0 Qb2 Qko Qaj Qfp QeA QfV QfN Qdx Qce Qd9 Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW Qgq Qgj QfP QfI QfJ Qgs Qga Qfz QgG Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeO Qgr QdM Qd2 QdC QzE Qei Qgx QaDl QaP7 Qaeg Qago QdJ Qkd Q7n Qcj Qqn QtK QHZ QG3 QZR QH3 QbQ Qafj Qad1 Qame QaR5 QakW QamC QafO Qanp QamD QamE Qv8 QaBC QaEw Qgu QVS QYj QYi QSG QaPe QaO7 QaN9 QaN8 QIE QBm QaLl Qdy QaOh QiC QgY Qba QaLt QaJ8 QlP Qbo QaR6 QaLu QEP QaO QaF Qah9 QV7 QbB QJ8 Qah0.
Import Qaid QaMK Qay QJZ Qky QaZ QbI Qnw QuE Qkv QSd Qbr QcI Q8T QvT Qy4 QaHo QTD Qag6 QTU QTW QB0 QaAM Ql9.
Import QrX Qsa Qvt QFv QOK QLP QHw QTC QaUL QaVM QBV QL2 Qauf Qatl Qfb Qdk QdE Qaww QUM QgU Qai QaP.
Import QaU6.
Import QYt QaM Qbc QaYG QbnX QaYH QXZ QaV QbX QO8.
Import QaSo.
Open Scope N_scope.
 
Import QZH QcIW.
Import QcIX QcIY.

Import QbZ4 QdLX Qavq QvP QdLZ.
Section Loops.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start) (Counts:row_counts start).
Theorem warm_live row:reached_budget QG.entry_call start warm_body row ->
returns_paid lean_rate QG.entry_call start warm_loop (row+scan_cost (below (strlit "i") nal_next) warm_body 16209571203249 (address_limit+1)).
Proof.
intro Body;refine(live_sites _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body _ _ _);[discriminate|exact (loop_stride_warm)|vm_compute;reflexivity| | |intro st;exact(warming_alive _ _ _ _ st (proj1 warm_cost))|vm_compute;reflexivity|vm_compute;reflexivity].
- intros st u pos r Way E Run;unfold nal_next in *;cbn [eval OPT_MMAP] in E |- *.
destruct(FLOOKUP(locals st)(strlit "nal"))as[[[w]|?|? ?]|]eqn:X;cbn in E;try discriminate E.
pose proof(local_after (strlit "nal") warm_body st u r w (proj1 loop_shapes) Way X Run)as K;cbn [eval] in K;rewrite K;exact E.
- intros q u s R E No;destruct(warm_entry start M q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(warm_count start Counts _ Rx)as(n & H & Le).
exists(n2w (n+1));split;[unfold nal_next;cbn [eval OPT_MMAP];pose proof(bind_other_eval x (strlit "i") (strlit "nal") (ValWord (n2w 0)) _ ltac:(discriminate) H)as K;cbn [eval] in K;rewrite K;cbn;rewrite ?word_add_n2w;reflexivity|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
Theorem slots_live row:reached_budget QG.entry_call start slots_body row ->
returns_paid lean_rate QG.entry_call start slots_loop (row+scan_cost (below (strlit "i") nkeys_exp) slots_body 16209571203248 slot_room).
Proof.
intro Body;refine(live_sites _ _ _ _ _ _ _ _ _ _ _ _ _ _ Body _ _ _);[discriminate|exact (loop_stride_slots)|vm_compute;reflexivity| | |intro st;exact(warming_alive _ _ _ _ st (proj2 warm_cost))|vm_compute;reflexivity|vm_compute;reflexivity].
- intros st u pos r Way E Run;exact(local_after (strlit "nkeys") slots_body st u r pos (proj1(proj2(proj2 loop_shapes))) Way E Run).
- intros q u s R E No;destruct(slots_entry start M q u s R E No)as(Z & x & Rx & ->);split;[exact Z|].
destruct(slots_count start Counts _ Rx)as(n & H & Le).
exists(n2w n);split;[exact(bind_other_eval x (strlit "i") (strlit "nkeys") (ValWord (n2w 0)) _ ltac:(discriminate) H)|].
rewrite w2n_n2w;eapply N.le_trans;[apply N.Div0.mod_le|unfold address_limit,slot_limit,slot_room in *;lia].
Qed.
End Loops.
End Qcso.

Module Qcsp.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QacE QEW QWZ QaaO.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qae8 QahP Qadl Qahv QanO Q3j Qaas Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Qm6 Q80 QaFh QaCu QaFj Qaoy Qad2 QaaP QPh.
Import QaG8 Qatl QFX QAR Qc8.
Import QaGA QaIZ QSE QUM Qaa8 QafC QaqJ QaGz QvG Qagw QavN QhT QaI0.
Import QaGC QaI2 Qatm QaHH QaxJ Q1t QBV QL2 Qauf QhK QtZ.
Import Qaww QRP.
Import QMD.
Import QIe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q3i QOJ Q4y QK5 Qafy.
Import QY6 Qm6 Qaiz.
Import QvO QOZ Qalf QalZ QeD.
Import QSv.
Import Qzi.
Import Q0W Q7b QSE Q7K.
Import Qbk QIx QPE QOX Qbl QoJ Qd8 QxQ QIM QyD Qaw Qi3 QaP8 QaBL QzQ QEi QaG Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT QJY Qag Qn6 QVg Qma QXo QWo QaL Qkm Qme Qax Qat Qao Qxf QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck QYN QYO QFU QhZ QnZ Qdr QmD QZX QQQ QX2 QUz QZG Qbu QXp QNZ Qeu Q0m QGw QbP Qjn QaY Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF Q4x Q57 Qcy Q17 Qpx Q4M Qf9 QST QbZ Qa5 Q7L QahK Q2r QLg Qah QfL Qbb QcC Qagq QaJu Qk9 Qcd QaJ7 Qtg Qbh Qez QBu QCO Qet QcV Qb1 Qkt QM2 Qhv Qazk QaDQ QaBG QaGe Qat5 QaIQ Qafv QalW Qn1 Q7M Qamd QGq QkO Qb3 Qalq QFw QaNt QaL9 QaMM QJr Qrl QJI QNu QoC QAj QaQ6 QaR3 QFV QrW Qs7 Qakx QK1 QgL QNc QbS QbY Qaye QaML QaLv QaR4 QaS9 Qbz QLr Q0p QHG QhD QaDv QaMa QtL QaMC Qazi Qc8 QMW QHB QMb QL7 QeH QaPf QaOi Qao2 QaKI Q6m Qaf3 QfB Qoo QaPY Qan QaK QaE QaPZ QaFS Qm8 Qamr Q9A QMd Qi6 Q71 Q9Y QJM QQj Qc4 Q0l Qso QEK QlX Qdz Qcz Qau Qbx QdW QaFB Qpw Qcm Qdp QjZ QayY Qhw Qnj Qdl Qrd QeL Qfk Qhj QaX Qws QaH Qef Qe8 Qcr Qe0 Qb2 Qko Qaj Qfp QeA QfV QfN Qdx Qce Qd9 Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW Qgq Qgj QfP QfI QfJ Qgs Qga Qfz QgG Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeO Qgr QdM Qd2 QdC QzE Qei Qgx QaDl QaP7 Qaeg Qago QdJ Qkd Q7n Qcj Qqn QtK QHZ QG3 QZR QH3 QbQ Qafj Qad1 Qame QaR5 QakW QamC QafO Qanp QamD QamE Qv8 QaBC QaEw Qgu QVS QYj QYi QSG QaPe QaO7 QaN9 QaN8 QIE QBm QaLl Qdy QaOh QiC QgY Qba QaLt QaJ8 QlP Qbo QaR6 QaLu QEP QaO QaF Qah9 QV7 QbB QJ8 Qah0.
Import Qaid QaMK Qay QJZ Qky QaZ QaV QbI Qnw QuE Qkv QSd Qbr QcI Q8T QvT Qy4 QaHo QTD Qag6 QTU QTW QB0 QaAM Ql9.
Import QrX Qsa Qvt QFv QOK QLP QHw QTC QaUL QaVM QBV QL2 Qauf Qatl Qfb Qdk QdE Qaww QUM QgU Qai QaP.
Import QaU6.
Import QbgL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QO8 QaYG QaSo QaV4 QaYH Qa9z QbgK QXZ QYt QaM.
Import QvP QKD QaJJ QaPv QQN QT2 Q4p Qwv QDl Qaq8 QaQt Qa3I Qao Qb3 QdG.
Import QapR QaU9 QaHa QbcS QbqI.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Section Deep.
 
Variables (mark:prog 64->bool) (price:prog 64->N) (plain:prog 64->option N) (prices rate:mlstring->option N) (fuel:nat).
Fixpoint has_loop (p:prog 64):bool:=if mark p then true else match p with
|Dec _ _ _ q=>has_loop q|Seq a b=>has_loop a||has_loop b|If _ a b=>has_loop a||has_loop b|DecCall _ _ _ _ q=>has_loop q|_=>false end.
Fixpoint deep_quote (p:prog 64):option N:=if mark p then Some(price p) else if has_loop p then match p with
|Seq a b=>plus (Some 1) (plus (deep_quote a) (deep_quote b))
|If _ a b=>match deep_quote a,deep_quote b with Some x,Some y=>Some(statement_steps p+N.max x y)|_,_=>None end
|Dec _ _ _ b=>plus (Some(statement_steps p)) (deep_quote b)
|DecCall key sh f args b=>plus (Some(statement_steps p)) (plus (match callee_price prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end) (deep_quote b))
|_=>None end else row_quote plain prices rate fuel p.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis plain_ok:forall p n,plain p=Some n ->reached_budget root start p n.
Hypothesis prices_ok:reached_env root start prices.
Hypothesis rate_ok:paid_env C root start rate.
Hypothesis mark_ok:forall p,mark p=true ->returns_paid C root start p (price p).
Theorem deep_quote_ok:forall p n,deep_quote p=Some n ->returns_paid C root start p n.
Proof.
fix IH 1;intros p n Q.
destruct(mark p)eqn:Mk;[assert(price p=n)as <-by(destruct p;cbn [deep_quote] in Q;rewrite Mk in Q;injection Q as <-;reflexivity);exact(mark_ok p Mk)|].
destruct(has_loop p)eqn:Hl.
2:{ refine(row_quote_ok plain prices rate C root start plain_ok prices_ok rate_ok fuel p n _);destruct p;cbn [deep_quote] in Q;rewrite Mk,Hl in Q;exact Q. }
destruct p;cbn [deep_quote] in Q;rewrite Mk,Hl in Q;try discriminate Q.
- apply plus_some in Q as(x & y & [= <-] & Q & ->);exact(paid_dec C _ _ _ _ _ _ _ (IH _ _ Q)).
- apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->);exact(paid_seq C _ _ _ _ _ _ (IH _ _ Qa) (IH _ _ Qb)).
- destruct(deep_quote p1)as[a|] eqn:Qa;[|discriminate Q];destruct(deep_quote p2)as[b|] eqn:Qb;[|discriminate Q];injection Q as <-.
exact(paid_if C _ _ _ _ _ _ _ (IH _ _ Qa) (IH _ _ Qb)).
- apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->).
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|] eqn:Ca end.
+ injection Qa as <-;exact(paid_bind C _ _ _ _ _ _ _ _ _ (callee_ok C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+ unfold flat_call in Qa;lazymatch type of Qa with (if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa] end.
refine(Qat0.paid_bind_flat C root start _ _ _ _ _ a b _ Fl (IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Deep.
End Qcsp.

Module QcI4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QJ QEP Qb3 QaO QaF Qag Qf9 Qay Qab QQ Qax Qdy Qai Qce QbF QZ Qbr Qao Qaa QG.
Import alignment.
Import Qah9 Qnw QTW QaY QV7 QbB QaP Qah.
Import QGq QSd QaZ Qbm QkO.
Import Qbu QaV QJ8 Qah0 Q8T Qb7 Qa5 Qez QaL QcI Qan.
Import words alignment.
Import SourceSemantics.
Import Qab Qbc Qcj QaP QcV Qb3 Qqn QlX QbZ QtK QEK QmD QdW Qay.
Import QkO QHZ QQj QG3.
Import QhZ QMd QbJ Qas QdH Qez Qjn Qbx Qat QZR Qcy QaA QaY.
Import QFU Qme QcC Qa5 QaL QcI Qao.
Import QG QT QN QJ QQ Qbz Qbh Qaf QU Qai QbN QjK QiQ QSp QY QaG Qf1 Qih Qfb QG2 Qgd Qdg QSP QbY.
Import Qh2 Qe8 Qcr QcF Qib Qae QZ Qad QS4 Qaa Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qac Qak Qav Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Import Qaa8 QZI Qyr QTY.
Import finite_map alist.
Import Qsm QcA QmJ QY QT Qah QU QbZ Qap Qso QlX Qp4 QQ Qai Qaf QcC QJ QtA QeD QN Qar QG Qdh Qi6 Qad Qau.
Import HostMemory.
Import Qrh QK1.
Import Qkt Qam QaG QWQ Qpc Qez Qbu Qjn QaY QbY Qac Qbz Qi3.
Import Qae.
Import Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import QaA QkF QY Qub QaL QQ QcZ Qbh Qab Q7i QJ Que Qtb Qeu Qa5 QN QG Qo1 Qkm Qao QvT Q7U.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QOx Qmm QoZ Qj5 Qln QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 Qaa QcL.
Import Q7r QQT QO1 Qdn QbF.
Import QuE Qkv QCO QbI QaP Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qfl.
Import QBu QAg Qxq.
Import QkB QkL QbW Qkz QvG Qiq QpM QoC.
Import QQz.
Import Q7K QJ8 QZI Qnw QRj QNn QN0 Qaa8 QasB QaAd QafC.
Import QJz.
Import QwR Qid QHh QagY Qasg QakD QaQ QaR Qa2 Qbe QaJ Qar QaH QaxJ.
Import QRP Qaph Qa5c.
Import QavS QvS Qamo QawZ Qsu Qpp QqW Qa5d QbAS QavO Q8L.
Import QIr Qg5 QaX Qad QcE QaD QcO Qn0 Qef QcHn QOK Qaci.
Import QaMk QxF QeU.
Import Basic Ast HostMemory.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Qaeo Qaci.
Import QIr.
Import QazJ QaC QaD Qae QbeN QaN.
Import QavS QvS Qamo QawZ Qsu Qpp QqW Qa5d QavO Q8L.
Import QafC Qa7D Qaq8 Qbt3 QaQt Qbxk QqH Qaok Qlw Qvj QXt.
Import QagY QwR QbAS QaYI QaMk.
Import Qgz QbA3 QbiH QvP.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
 
Definition accounts_taken {F}(sys b:state 64 F):Prop:=has_heap b /\exists tx acc c,FLOOKUP(globals b)(strlit "ts")=Some(ValWord tx) /\leaf_table_slot b tx 16 acc /\leaf_table_slot b acc 24 c /\w2n c<=2097152 /\
room b+160+120*w2n c<=room sys.
Lemma taken_clock {F}c(sys b:state 64 F):accounts_taken(more_clock c sys)(more_clock c b) ->accounts_taken sys b.
Proof. exact(fun x=>x). Qed.
Lemma owned_taken (sys b:S)bs tx msg fence first owns:(forall h,heap_ptr_at sys h ->w2n h<=w2n tx) ->transaction_fields_after_record b tx ->
runtime_tables_owning b bs tx msg fence first owns ->accounts_taken sys b.
Proof.
intros Limit Name(hp & old & fresh & warm & Hp & _ & Top & _ & _ & _ & _ & _ & _ & Ts & _ & Fresh & _ & (Rdy & _) & _).
split;[exists 0,hp;split;[exact Hp|split;[apply N.le_0_l|exact Top]]|].
destruct(source_forall2_left _ _ _ Fresh(Build_record_table 16 20 24 32)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _).
change(leaf_table_slot b tx 16(table_address r))in Sr.
assert(Floor:w2n tx+72<=w2n(table_address r)).
{ apply(Name(Build_record_table 16 20 24 32));[unfold tx_rows;cbn[List.In];tauto|exact(proj2 Sr)]. }
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & _).
destruct(single_entries b hp r Rr)as(c & Cc & Dc & Le).
exists tx,(table_address r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|split;[exact Le|]]]].
pose proof(outer_space b hp r c Rr Cc)as End.
unfold room,heap_credit,heap_ptr_at in *;rewrite Hp;cbn [ValWord];rewrite (proj2(N.leb_le _ _) Top).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;
try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n heap_limit)eqn:Hi;
lia.
Qed.
Theorem taken_from_scans input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in merge_scan_inputs start lower ->
forall sys inc (b:S),reached QG.entry_call start tx_body sys ->reached tx_body sys system_incorporate_call inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->lower+1<=clock inc ->accounts_taken sys b.
Proof.
intros D start Scans sys inc b Root Route Build Frame Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
destruct(Scans sys inc Root Route Time)as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(incorporation_after_output start inc (proj1 M) (reached_trans _ _ _ _ _ _ Root Route))as(o & Init & To).
destruct(packet_scan_entry_from_work out start sys o inc b bo arr pl rows n bs cell M (declaration_base _ _ _ D) Root State Places Init Route Selected
(packet_work_at_builder out sys inc b bs pl rows n bo arr Frame Work))
as(tx & log & buf & cell0 & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & hp0 & registry & oldRegions & private & Inner &
_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Limit & Name & _ & _ & Input).
exact(owned_taken sys b _ _ _ _ _ _ Limit Name(proj1(proj1 Input))).
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem transaction_taken:covered_starts(fun _ _ s0 k=>forall sys inc (b:S),reached QG.entry_call(set_clock k s0)tx_body sys ->reached tx_body sys system_incorporate_call inc ->
reached system_incorporate_call inc builder_incorporation_call b ->state_frame b=state_frame inc ->accounts_taken sys b).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ (covered_more 1 _ covered_facts)(covered_more 1 _ covered_histories)))).
intros input ctxt s0 k (D & Facts & Meter & Runs & _) sys inc b Root Route Build Frame.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock(k+1) s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
pose proof(merge_scans_from_history input ctxt s0 (k+1) 0 D Meter Runs (N.le_0_l _) U1 P1)as Scans.
exact(taken_clock 1 sys b(taken_from_scans input ctxt s0 (k+1) 0 D Scans (more_clock 1 sys)(more_clock 1 inc)(more_clock 1 b)
(more_reached 1 _ _ _ _ Root) (more_reached 1 _ _ _ _ Route) (more_reached 1 _ _ _ _ Build) Frame (N.le_add_l _ _))).
Qed.
End Facts.
End QcI4.

Module Qb7j.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import Q1m QL4 QgF QU7 Qy9 QDm QzD QakD QaHQ Qasg QaM3 QaL QcE QaD QaC QaK6 Qid QHh QRY QagY Qamo QSn QvP.
Import Qab Qa2x QaMk.
Import QaV8 Qa5f QbY Qbz QaYI.
Import HostMemory.
Import QBv QrX Qsa Qwv QDl QVR QaCz Qvt QFv Q45.

Import Qac QrX Qsa Qvt QVY Qao Qaf Qblo QbeN QbiH.
Import Qa2y QbA4 Qaig QxF.
Import QbiK Qa9I Qbxo QbJr Qb6W QbEV.
Import QazJ QbZ3 QcI4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Definition counted_price m tail:N:=statement_steps builder_program+(statement_steps builder_after_index+(statement_steps account_scan_region+(statement_steps after_account_count+
(1+((statement_steps account_loop+(statement_steps account_loop+account_row_price)*m)+tail))))).
Local Opaque account_scan_body storage_outer_tail source_work.
Theorem builder_counted {F}(C:N)(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->leaf_table_slot s tx 16 acc ->leaf_table_slot s acc 24 m ->
(forall z,reached builder_program s storage_outer_tail z ->mapped z ->has_heap z ->paid_at C z storage_outer_tail tail) ->
paid_at C s builder_program(counted_price (w2n m) tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root builder_program s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(statement_steps builder_program)with(statement_steps(Dec(strlit "idx")One(Var Global(strlit "bal_index"))builder_after_index))by(rewrite <-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in *;unfold builder_after_index in *.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(table_loaded y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in *.
assert(Az:has_word z(strlit "aw")acc)by(unfold has_word;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:leaf_table_slot z acc 24 m)by exact Cell.
replace(statement_steps account_scan_region)with(statement_steps(Dec(strlit "cap")One(table_length_arg(strlit "aw"))after_account_count))by(rewrite <-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-* at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(read_table_count z _ acc m c Az Cz Vc)as ->.
rewrite account_loop_split in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as <-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in * end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(at_mono C u _ _ _(count_rounds C builder_program s u(strlit "i")(strlit "cap")account_scan_body account_row_price m
(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(paid_flat C _ _ _ _ account_body_floor(everywhere_reached _ _ _ _(account_row_work F)))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+ unfold has_word;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold has_word;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+ apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop storage_outer_tail)u)(seq_right_run _ _ _ _ Eq))).
Qed.
Definition small_builder:N:=Eval vm_compute in counted_price 0 scan_base.
Definition both_byte:N:=Eval vm_compute in scan_byte+(statement_steps account_loop+account_row_price)/120+1.
Eval vm_compute in (small_builder,both_byte,scan_byte).


Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.


 


End Facts.
End Qb7j.

Module QdL0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhm QT QN QQ QaO QJ Qaa Qaf Qay Qan QbX Qbr QG Qao Qbz QbY Qpc Qh2 QwR Qid QHh QagY QvT QU Qck QaV Qac.
Import Qaph.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaYI QxF QvP.
Import Lia.
Import QbA5.
Import Qab QeU QKD QaN Qae.

Theorem tx_builder_suffix {F} (s z t:state 64 F) r:
mapped s ->reached tx_body s builder_program z ->evaluate(tx_body,s)=(r,t) ->
resumes r=true ->room t<=room z.
Proof.
intros M R E Good.
assert(BuilderFloor:floor_ok builder_program=true)by(vm_compute;reflexivity).
assert(Hz:has_heap z \/ room t<=room z).
{ pose proof(room_cap t)as L;unfold room,heap_credit;change(w2n heap_limit)with 2952790016.
destruct(FLOOKUP(globals z)(strlit "heap_ptr"))as[[[hp]| |]|]eqn:X;try(right;exact L).
destruct(w2n hp<=?2952790016)eqn:U;[|right;exact L].
left;exists 0,hp;split;[exact X|split;[apply N.le_0_l|apply N.leb_le in U;exact U]]. }
destruct Hz as[Hz|Hz];[|exact Hz].
assert(P:forall p u,reached tx_body s p u ->absent p=false ->follows_scan p=true /\finishes (room t) p u).
{ intros p u At;induction At as[|a x b y Seen IH Run];intro Bad.
- split;[exact(proj1 suffix_tests)|exists r,t;split;[exact E|split;[exact Good|intros _;apply N.le_refl]]].
- assert(N:absent a=false).
{ destruct(absent a)eqn:X;[|reflexivity].
pose proof(exclusion_step tail_mark below_prep(proj1 tail_scope) a x b y (path_code _ _ (proj1 M) _ _ Seen) Run X)as Y.
unfold absent in Bad;congruence. }
destruct(IH N)as[H J];exact(suffix_step _ _ _ _ _ (path_mapped _ _ _ _ M Seen) Run Bad H J). }
destruct(P _ _ R eq_refl)as[_ (a & w & Ev & G & K)].

destruct(floor_room _ _ _ _ BuilderFloor (path_mapped _ _ _ _ M R) Hz Ev G)as[L Hw].
exact(N.le_trans _ _ _ (K Hw) L).
Qed.
End QdL0.

Module Qcsq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qhm QT QN QQ QaO QJ Qaa Qaf Qay Qan QbX Qbr QG Qao Qbz QbY Qpc Qh2 QwR Qid QHh QagY QvT QU Qck QaV Qac.
Import Qaph.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import QaYI QxF QvP.
Import Lia.

Import QbA5.
Import QOK.
Import QdL0.
Lemma exchange_both {F} rate price byte (s:state 64 F):
mapped s ->has_heap s ->floor_ok tx_body=true ->
(forall d,(forall z,reached tx_body (more_clock 1 s) storage_outer_tail z ->room s<=room z+d) ->
(forall z,reached tx_body (more_clock 1 s) builder_program z ->room s<=room z+d) ->
paid_at rate s tx_body (price+byte*d)) ->
paid_at (rate+byte) s tx_body price.
Proof.
intros M H Fl P r t k E Nt W.
destruct(resumes r)eqn:Good.
- destruct(floor_room _ _ _ _ Fl M H E Good)as[Le _].
specialize(P(room s-room t)).
assert(D:forall z,reached tx_body (more_clock 1 s) storage_outer_tail z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(tx_suffix (more_clock 1 s) z (more_clock 1 t) r M R (more_evaluate 1 _ _ _ _ E Nt) Good)as X;change(room t<=room z)in X;lia. }
assert(Ac:forall z,reached tx_body (more_clock 1 s) builder_program z ->room s<=room z+(room s-room t)).
{ intros z R;pose proof(tx_builder_suffix (more_clock 1 s) z (more_clock 1 t) r M R (more_evaluate 1 _ _ _ _ E Nt) Good)as X;change(room t<=room z)in X;lia. }
destruct(P D Ac r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in *;rewrite Good in B|-*;nia.
- destruct(P(room s)ltac:(intros;lia) ltac:(intros;lia) r t k E Nt W)as[B A];rewrite Good in A;split;[|exact A].
unfold owed in *;rewrite Good in B|-*;nia.
Qed.
End Qcsq.

Module Qcsr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import Q1m QL4 QgF QU7 Qy9 QDm QzD QakD QaHQ Qasg QaM3 QaL QcE QaD QaC QaK6 Qid QHh QRY QagY Qamo QSn QvP.
Import Qab Qa2x QaMk.
Import QaV8 Qa5f QbY Qbz QaYI.
Import HostMemory.
Import QBv QrX Qsa Qwv QDl QVR QaCz Qvt QFv Q45.

Import Qac QrX Qsa Qvt QVY Qao Qaf Qblo QbeN QbiH.
Import Qa2y QbA4 Qaig QxF.
Import QbiK Qa9I Qbxo QbJr Qb6W QbEV.
Import QazJ QbZ3 QcI4.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import Qb7j.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.


 


End Facts.
End Qcsr.

Module QbTT.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qhm Qdk QIl QHt QuY QrV Qr3 QdE QBV QL2 QzD.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK Q1v QXY QVY.
Import Qaeo Qaci.
Import QEP QaO QaF Qag Qf9 Qax Qdy Qce.
Import Qah9 QTW QV7 QbB.
Import QGq QSd QaZ Qbm.
Import Qah0 Q8T Qb7 Qan.
Import Qbc Qcj QcV Qb3 Qqn QtK QEK QmD QdW Qay.
Import QkO QHZ QQj QG3.
Import QMd QbJ Qas QdH Qbx Qat QZR Qcy.
Import QFU QcI.
Import QbN QjK QiQ QSp Qf1 Qih Qfb QG2 Qgd Qdg QSP.
Import Qh2 Qe8 Qcr QcF Qib QZ QS4 Qcz.
Import QhT Qv5 QqL Qkk QaS Qcv QuB QeT Qaq.
Import QT5 QmE QzO QoP Qh1 Qc7 QeC.
Import Qyr QTY.
Import Qsm QmJ QT QU QbZ Qap Qso QlX Qp4 Qai QcC QtA QeD Qdh Qi6 Qad Qau.
Import Qrh QK1.
Import Qkt QaD QaX Qam QaG QWQ Qpc Qez Qbu Qjn QaY QbY Qac Qbz Qi3.
Import Qae.
Import Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import QaA QkF QY Qub QaL QQ QcZ Qbh Qab Q7i QJ Que Qtb Qeu Qa5 QN QG Qo1 Qkm Qao QvT Q7U.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QOx Qmm QoZ Qj5 Qln QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 Qaa QcL.
Import Q7r QQT QO1 Qdn QbF.
Import QuE Qkv QCO QbI QaP Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qfl.
Import QBu QAg Qxq.
Import QkB QkL QbW Qkz QvG Qiq QpM QoC.
Import QQz.
Import Q7K QJ8 QZI Qnw QRj QNn QN0 Qaa8 QasB QaAd.
Import QJz.
Import Qid QHh Qasg QakD QaQ QaR Qa2 Qbe QaJ Qar QaH QaxJ.
Import QRP Qaph Qa5c.
Import QavS QvS Qamo QawZ Qsu Qpp QqW Qa5d QavO Q8L.
Import QafC Qa7D Qaq8 Qbt3 QaQt Qbxk QqH Qaok Qlw Qvj QXt.
Import QagY QwR QbAS QaYI QaMk.
Import QbqP Qbuc Qcgo Qto Qth.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import Q1m QL4 QgF QU7 Qy9 QDm QzD QakD QaHQ Qasg QaM3 QaL QcE QaD QaC QaK6 Qid QHh QRY QagY Qamo QSn QvP.
Import Qab Qa2x QaMk.
Import QbA3 QxF Q45 QaV8.

Import QbiK Qa9I Qbxo QbJr.
Import words alignment.
Import QU QdQ Qhm QQ Qhx QqZ QtE Qd0 Qli.
Import QkT QTs QaB.
Import Qgu Qrz.

Import QaM QOp.
Import QZ.
Import QRs QcG QaF QaO QZ3 QT Qyi.
Import option.
Import Qaj QN QT.
Import QZC Qd3 QQ QaF QaO QgF QdG Qhm QcG Qbf Qpy Qaa QJ Qbu Qgy QaA Qcy Qa5 Qao Qbs.
Import Qbof Qbog QbAQ QaL Qci QU QW0.
Import QkT Qgu QOp Qd0 Qyi Q2d QaU7.
Import QuS QM4 QaqK Q5H QXQ Qal2 QanA QaV5 QamJ Q37 Qanc QaMj QT2.
Import QE5 QrX Qsa Qwv.
Import Qawx QQN QxF QvP Qat0.
Import QgT Q1m QbTr QwR QaDC QaLL QaIm.

Import Q2c.
Import Q45.
Import Qcgb Qaoe Qaig.
Import Qa9I QbiK QbZj Qa5f QM4 QXQ QaV5.
Import QvP QW0.
Import Qae.
Import QbP.
Import QaLL.
Import QaIm QtQ QaOF.
Import List.
Import QgF.
Import QbqP Qbuc QcrJ QbZM Qb6X QcrM QcIe QbEU Qbxo Qa9I QbEV.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
 
Import Qc5w QcIf.
Local Opaque sharp_low sharp_rows sharp_loops paid_quote normal_lookup entry_map full_rate stride_price changed squote cquote storage_scan_body.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)tx_body sys ->reached tx_body sys storage_outer_tail z ->
settled storage_outer_tail z witness_rate lean_extra storage_scan_body lean_price).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_entries covered_facts covered_histories)(covered_both _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts & Entries & D & Env)sys z Root At.
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(reached_trans _ _ _ _ _ _ Root At)as Rz.
assert(Dec:given_on QG.entry_call(set_clock k s0)decoder_fact).
{ intros ps p sh E;change(fst decoder_fact)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map (fun d=>fst (snd d)) (FLOOKUP guest_table (strlit "decode_witness_to_mpt"))=Some QDl.decoder_body) by (vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(cquote_ok storage_outer_tail z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 storage_scan_body _ Q).
- intros p n Qp;exact(paid_inside _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(paid_inside _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q changing_bodies ->floor_ok q=true ->(forall y,reached storage_outer_tail z q y ->calm y q b) ->settled storage_outer_tail z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)calls_quoted q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
refine(calm_settled storage_outer_tail z witness_rate lean_extra q n b(paid_inside _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl _ Calm).
exact(N.le_trans n call_top lean_extra Y lean_top). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+ assert(D1:coded(strlit "idx_start_storage")=Some(function_body guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(coded_body _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(function_body guestFn_idx_start_storage)changing_bodies)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "add_storage_write")=Some(function_body guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(coded_body _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(function_body guestFn_add_storage_write)changing_bodies)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "remove_storage_write")=Some(function_body guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(coded_body _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(function_body guestFn_remove_storage_write)changing_bodies)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
 
Definition low_scan_byte:N:=Eval vm_compute in(statement_steps outer_loop+(economical_price+row_cost lean_price 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:statement_steps outer_loop+(economical_price+row_cost lean_price 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:tail_with(economical_price+row_cost lean_price 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof (N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(tail_with 0 0).
rewrite N.mul_assoc;unfold tail_with;rewrite N.mul_0_r.
revert H;generalize((statement_steps outer_loop+(economical_price+row_cost lean_price 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F) d:
mapped z ->has_heap z ->joint_counts z ->outer_delta sys z ->
room sys<=room z+d ->
returns_paid C storage_outer_tail z storage_scan_body economical_price ->
normal_paid C storage_outer_tail z storage_scan_body lean_price ->
paid_at C z storage_outer_tail(scan_base+low_scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound) D Pay Back.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite (proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite (proj2 Cell)in Y;injection Y as <-.
refine(at_mono C z _ _ _(tail_rows C z(economical_price+row_cost lean_price 1747626)tx out m M H(row_settled_paid C economical_price storage_outer_tail z lean_price 1747626 Pay Back _)Ts Slot Cell) _).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End QbTT.

Module Qcss.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import Q1m QL4 QgF QU7 Qy9 QDm QzD QakD QaHQ Qasg QaM3 QaL QcE QaD QaC QaK6 Qid QHh QRY QagY Qamo QSn QvP.
Import Qab Qa2x QaMk.
Import QaV8 Qa5f QbY Qbz QaYI.
Import HostMemory.
Import QBv QrX Qsa Qwv QDl QVR QaCz Qvt QFv Q45.

Import Qac QrX Qsa Qvt QVY Qao Qaf Qblo QbeN QbiH.
Import Qa2y QbA4 Qaig QxF.
Import QbiK Qa9I Qbxo QbJr Qb6W QbEV.
Import QazJ QbZ3 QcI4.
Import Qb7j QcIf QbTT.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Local Opaque account_scan_body storage_outer_tail source_work.
Definition low_builder:N:=Eval vm_compute in counted_price 0 scan_base.
Definition low_both:N:=Eval vm_compute in QbTT.low_scan_byte+(statement_steps account_loop+account_row_price)/120+1.
Eval vm_compute in (low_builder,low_both,QbTT.low_scan_byte).
Lemma low_counted m d:120*m<=d ->counted_price m(scan_base+QbTT.low_scan_byte*d)<=low_builder+low_both*d.
Proof.
intro H.
assert(U:statement_steps account_loop+account_row_price<=(low_both-QbTT.low_scan_byte)*120)by(vm_compute;discriminate).
assert(V:QbTT.low_scan_byte<=low_both)by(vm_compute;discriminate).
change low_builder with(counted_price 0 scan_base);unfold counted_price.
revert U V;generalize(statement_steps account_loop+account_row_price)low_both QbTT.low_scan_byte;intros r y z U V.
rewrite N.mul_0_r,!N.add_0_r.
assert(r*m+z*d<=y*d).
{ apply N.le_trans with((y-z)*120*m+z*d);[apply N.add_le_mono_r,N.mul_le_mono_r;exact U|].
rewrite <-N.mul_assoc;apply N.le_trans with((y-z)*d+z*d);[apply N.add_le_mono_r,N.mul_le_mono_l;exact H|].
rewrite <-N.mul_add_distr_r,N.sub_add by exact V;apply N.le_refl. }
lia.
Qed.
Section Facts.
Hypothesis covered_facts:covered_starts start_facts.
Hypothesis covered_histories:covered_starts start_histories.
Theorem low_heap_delta:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys builder_program z ->room sys<=room z+d) ->
(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid lean_builder_rate tx_body sys(function_body guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts(covered_both _ _(transaction_taken covered_facts covered_histories)
(covered_both _ _(transaction_joint covered_facts covered_histories)(covered_both _ _ (transaction_delta covered_facts covered_histories) (covered_both _ _ economical_rate(covered_low_row covered_facts covered_histories))))))).
intros input ctxt s0 k(Facts & Accounts & Joint & Delta & Rate & Normal)sys Root d Acc Bound s At Ms Hs.
change(reached tx_body sys builder_program s)in At;change(paid_at lean_builder_rate s builder_program (low_builder+low_both*d)).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
destruct(builder_origin sys s(path_code _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
destruct(Accounts sys inc b Root Seen Build Fb)as(_ & tx & acc & m & Ts & Slot & Cell & _ & Took).
change(room b)with(room(state_frame b))in Took;rewrite <-Fs in Took;change(room(state_frame s))with(room s)in Took.
change(FLOOKUP(globals(state_frame b))(strlit "ts")=Some(ValWord tx))in Ts;rewrite <-Fs in Ts.
change(leaf_table_slot(state_frame b)tx 16 acc)in Slot;rewrite <-Fs in Slot.
change(leaf_table_slot(state_frame b)acc 24 m)in Cell;rewrite <-Fs in Cell.
pose proof(Acc s At)as Bs.
refine(at_mono lean_builder_rate s builder_program _ _ (builder_counted lean_builder_rate s(scan_base+QbTT.low_scan_byte*d)tx acc m Ms Hs Ts Slot Cell _)(low_counted (w2n m) d ltac:(lia))).
intros z Rz Mz Hz;pose proof(reached_trans _ _ _ _ _ _ At Rz)as Z;apply (tail_from_low lean_builder_rate sys z d);[exact Mz|exact Hz|exact(Joint sys z Root Z)|exact(Delta sys z Root Z)|exact(Bound z Z)| |].
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x Rx Mx Hx;refine(rate_at witness_rate lean_builder_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(paid_inside _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- pose proof(reached_trans _ _ _ _ _ _ Root Z)as Rs.
intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Z x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 
Theorem low_heap_at rate:lean_builder_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)tx_body sys ->
forall d,(forall z,reached tx_body sys builder_program z ->room sys<=room z+d) ->
(forall z,reached tx_body sys storage_outer_tail z ->room sys<=room z+d) ->
returns_paid rate tx_body sys(function_body guestFn_update_builder_from_tx)(low_builder+low_both*d)).
Proof.
intro Le;refine(covered_map _ _ _ low_heap_delta);intros input ctxt s0 k H sys Root d Acc Bound s At Ms Hs.
refine(rate_at lean_builder_rate rate s _ _ Le _ Ms Hs(H sys Root d Acc Bound s At Ms Hs));exact builder_floor.
Qed.
End Facts.
End Qcss.

Module QdL1.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QacE QEW QWZ QaaO.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qae8 QahP Qadl Qahv QanO Q3j Qaas Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Qm6 Q80 QaFh QaCu QaFj Qaoy Qad2 QaaP QPh.
Import QaG8 Qatl QFX QAR Qc8.
Import QaGA QaIZ QSE QUM Qaa8 QafC QaqJ QaGz QvG Qagw QavN QhT QaI0.
Import QaGC QaI2 Qatm QaHH QaxJ Q1t QBV QL2 Qauf QhK QtZ.
Import Qaww QRP.
Import QMD.
Import QIe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q3i QOJ Q4y QK5 Qafy.
Import QY6 Qm6 Qaiz.
Import QvO QOZ Qalf QalZ QeD.
Import QSv.
Import Qzi.
Import Q0W Q7b QSE Q7K.
Import Qbk QIx QPE QOX Qbl QoJ Qd8 QxQ QIM QyD Qaw Qi3 QaP8 QaBL QzQ QEi QaG Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT QJY Qag Qn6 QVg Qma QXo QWo QaL Qkm Qme Qax Qat Qao Qxf QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck QYN QYO QFU QhZ QnZ Qdr QmD QZX QQQ QX2 QUz QZG Qbu QXp QNZ Qeu Q0m QGw QbP Qjn QaY Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF Q4x Q57 Qcy Q17 Qpx Q4M Qf9 QST QbZ Qa5 Q7L QahK Q2r QLg Qah QfL Qbb QcC Qagq QaJu Qk9 Qcd QaJ7 Qtg Qbh Qez QBu QCO Qet QcV Qb1 Qkt QM2 Qhv Qazk QaDQ QaBG QaGe Qat5 QaIQ Qafv QalW Qn1 Q7M Qamd QGq QkO Qb3 Qalq QFw QaNt QaL9 QaMM QJr Qrl QJI QNu QoC QAj QaQ6 QaR3 QFV QrW Qs7 Qakx QK1 QgL QNc QbS QbY Qaye QaML QaLv QaR4 QaS9 Qbz QLr Q0p QHG QhD QaDv QaMa QtL QaMC Qazi Qc8 QMW QHB QMb QL7 QeH QaPf QaOi Qao2 QaKI Q6m Qaf3 QfB Qoo QaPY Qan QaK QaE QaPZ QaFS Qm8 Qamr Q9A QMd Qi6 Q71 Q9Y QJM QQj Qc4 Q0l Qso QEK QlX Qdz Qcz Qau Qbx QdW QaFB Qpw Qcm Qdp QjZ QayY Qhw Qnj Qdl Qrd QeL Qfk Qhj QaX Qws QaH Qef Qe8 Qcr Qe0 Qb2 Qko Qaj Qfp QeA QfV QfN Qdx Qce Qd9 Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW Qgq Qgj QfP QfI QfJ Qgs Qga Qfz QgG Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeO Qgr QdM Qd2 QdC QzE Qei Qgx QaDl QaP7 Qaeg Qago QdJ Qkd Q7n Qcj Qqn QtK QHZ QG3 QZR QH3 QbQ Qafj Qad1 Qame QaR5 QakW QamC QafO Qanp QamD QamE Qv8 QaBC QaEw Qgu QVS QYj QYi QSG QaPe QaO7 QaN9 QaN8 QIE QBm QaLl Qdy QaOh QiC QgY Qba QaLt QaJ8 QlP Qbo QaR6 QaLu QEP QaO QaF Qah9 QV7 QbB QJ8 Qah0.
Import Qaid QaMK Qay QJZ Qky QaZ QaV QbI Qnw QuE Qkv QSd Qbr QcI Q8T QvT Qy4 QaHo QTD Qag6 QTU QTW QB0 QaAM Ql9.
Import QrX Qsa Qvt QFv QOK QLP QHw QTC QaUL QaVM QBV QL2 Qauf Qatl Qfb Qdk QdE Qaww QUM QgU Qai QaP.
Import QaU6.
Import QbgL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QO8 QaYG QaSo QaV4 QaYH Qa9z Qb67 QXZ QYt QaM.
Import QvP QKD QaJJ QaPv QQN QT2 Q4p Qwv QDl Qaq8 QaQt Qa3I Qao Qb3 QdG.
Import QapR QaU9 QaHa QbcS QbqI.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbEI Qb6T.

Import QbN7 Qcgc QbZG Qat0.
Import QbTI QbA5 QxF Qa2y QazJ Q45.

Import Qcge Qcgg Qcgh QOK.
Import QbTS Qcgi QaDC.
Import QbN2 QaLN QbA6 Qb6U Qajp QanB Qawx QbTJ.
Import QcIS Qcsg Qcsh.
Import Qcsi Qcsj.
Import QbEV QbZ3.
Theorem tx_frame_seed:covered_budget destroy_program destroy_given ->blob_price_fine ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall sys,reached QG.entry_call start tx_body sys ->returns_paid band_tx_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total) /\
returns_paid band_tx_rate QG.entry_call start (function_body guestFn_set_delegation) signer_flat).
Proof.
intros A C;refine(covered_map _ _ _ (covered_both _ _ (joint_frames_hold A C)(signer_delegation(signing_given_from(budget_within(function_body guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k (R & D);split.
- intros sys Root;exact(R sys Root).
- intros y At My Hy;refine(rate_at low_byte band_tx_rate y _ _ _ _ My Hy (D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.

Import QbZ4 Qcsk Qcsl.
Import Qcsm QcgC Qavp Qb7i Qc6G.
Import QcgD Qcsn.
Definition sign_tx:list(mlstring*N):=((strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",merge_heap_price)::check_list).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",signer_flat)]).
Definition pre_rows:list(mlstring*N):=Eval vm_compute in match row_table [] (full_over sign_tx) pre_seed chain_names with Some l=>l|None=>[] end.
Lemma pre_rows_are:row_table [] (full_over sign_tx) pre_seed chain_names=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Import Qcso Qcsp.
Definition live_mark (p:prog 64):=if warm_mark p then true else if slots_mark p then true else del_mark p.
Definition live_fee (p:prog 64):=if warm_mark p then QaU9.warm_row+QO8.scan_cost (QO8.below (strlit "i") nal_next) warm_body 16209571203249 (address_limit+1)
else if slots_mark p then QaU9.slots_row+QO8.scan_cost (QO8.below (strlit "i") nkeys_exp) slots_body 16209571203248 slot_room
else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee (marked_quote tx_loops (full_over sign_tx)) (full_over sign_tx) (rate_of pre_rows) 400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price [] (full_over sign_tx) [] short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:has_value(row_price [] (full_over sign_tx) [] short_exit) exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(statement_steps merge_incorporation_call+(merge_base+0)+exit_fee).
Import Qb7j Qcsq Qcsr Qcss.
Definition small_entry:=Eval vm_compute in 1+(statement_steps builder_incorporation_call+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+merge_byte.
Definition small_quote:=surcharge small_entry pre_plain (full_over sign_tx) (rate_of pre_rows).
Definition small_flat:=Eval vm_compute in match small_quote tx_body with Some n=>n|None=>0 end.
Lemma small_flat_ok:has_value(small_quote tx_body) small_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Transaction.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque full_over message_list message_rows row_table row_price row_quote marked_quote guest_sites tx_loops copy_price warm_price slots_price fixed_price del_price del_paid_price deep_quote.
Theorem both_local:List.Forall (given_on QG.entry_call start) message_list ->returns_paid band_tx_rate QG.entry_call start (function_body guestFn_set_delegation) signer_flat ->
row_counts start ->loops_priced QG.entry_call start tx_loops ->reached_budget QG.entry_call start (function_body guestFn_encode_receipt) receipt_price ->
(forall sys s,reached QG.entry_call start tx_body sys ->reached tx_body sys merge_program s ->Qf4.work_at s merge_program merge_heap_price) ->
(forall sys,reached QG.entry_call start tx_body sys ->returns_paid band_tx_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total) ->
returns_paid band_tx_rate QG.entry_call start del_loop del_paid_price ->
forall x,reached QG.entry_call start tx_body x ->mapped x ->has_heap x ->cheap_destroys tx_body x ->
forall d,returns_paid band_tx_rate tx_body x builder_body (low_builder+low_both*d) ->
reached_budget tx_body x merge_program (merge_base+merge_byte*d) ->
paid_at band_tx_rate x tx_body (small_flat+both_bytes*d).
Proof.
intros G Rows Counts Loops Receipt Merge Frames Sweep x Rx Mx Hx Destroy d Builder Cheap.
assert(Gl:List.Forall (given_on tx_body x) sign_tx).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ decl_receipt (budget_inner _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ decl_merge _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply (check_ok _ _ _ M Rx);apply (intrinsic_ok _ _ _ M Rx);apply revised_list_ok;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(given_inner _ _ _ _ Rx a). }
pose proof(full_over_ok tx_body x sign_tx Gl)as E.
assert(Seed:paid_env band_tx_rate tx_body x (rate_of pre_seed)) by exact(put_paid _ _ _ _ _ _ _ decl_frames (Frames x Rx) (put_paid _ _ _ [] _ _ _ delegation_decl (paid_inside _ _ _ _ _ _ _ Rx Rows) (nothing_paid _ _ _))).
pose proof(row_table_ok band_tx_rate tx_body x [] (full_over sign_tx) _ E (List.Forall_nil _) pre_seed pre_rows Seed pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->returns_paid band_tx_rate tx_body x p (live_fee p)).
{ intros p Mk s R;pose proof(reached_trans _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct rows_computed as(_ & R2 & R3 & _);destruct single_sites as(_ & _ & _ & S4 & S5 & _).
pose proof(full_over_ok QG.entry_call start message_list G)as Orig.
assert(Empty:loops_priced QG.entry_call start []) by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(reached_selected _ _ _ _ _ (proj1 M) Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(warm_live start M Counts _ (marked_quote_ok _ _ [] _ Orig Empty _ _ (some_value _ _ R2)) s Rs). }
destruct(slots_mark p)eqn:Sl.
{ pose proof(reached_selected _ _ _ _ _ (proj1 M) Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(slots_live start M Counts _ (marked_quote_ok _ _ [] _ Orig Empty _ _ (some_value _ _ R3)) s Rs). }
pose proof(reached_selected _ _ _ _ _ (proj1 M) Rs Mk)as In;rewrite sweep_site in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->returns_paid band_tx_rate tx_body x p n).
{ exact(deep_quote_ok live_mark live_fee _ _ (rate_of pre_rows) 400%nat band_tx_rate tx_body x (marked_quote_ok tx_body x tx_loops (full_over sign_tx) E (loops_inner _ _ _ _ Rx _ Loops)) E Paid Marked). }
assert(Body:returns_paid band_tx_rate tx_body x (function_body guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:returns_paid band_tx_rate tx_body x short_exit exit_fee).
{ exact(row_price_ok band_tx_rate tx_body x [] (full_over sign_tx) [] short_exit exit_fee E (List.Forall_nil _) (nothing_paid _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:returns_paid band_tx_rate tx_body x merge_exit (small_exit+merge_byte*d)).
{ eapply paid_mono;[refine(paid_seq _ _ _ merge_incorporation_call short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _ (merge_base+merge_byte*d) 0).
+ intros ps body rt H;pose proof decl_merge as D;rewrite H in D;injection D as ->.
exact(paid_flat band_tx_rate tx_body x merge_program (merge_base+merge_byte*d) ltac:(vm_compute;reflexivity) Cheap).
+ vm_compute;reflexivity.
+ intros;discriminate.
- unfold small_exit,merge_incorporation_call;lia. }
eapply paid_mono;[refine(paid_seq _ _ _ builder_incorporation_call merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _ (low_builder+low_both*d) 0).
+ intros ps body rt H;pose proof decl_builder as D;rewrite H in D;injection D as ->;exact Builder.
+ vm_compute;reflexivity.
+ intros;discriminate.
- change small_entry with(1+(statement_steps builder_incorporation_call+(low_builder+0)+small_exit)).
unfold builder_incorporation_call,both_bytes;rewrite N.mul_add_distr_r;lia. }
exact(surcharge_ok small_entry pre_plain _ _ _ _ _ _ Plain E Paid Body tx_body small_flat (some_value _ _ small_flat_ok) x (reached_root _ _) Mx Hx).
Qed.
End Transaction.

Import QbTJ.
Definition both_rate:=band_tx_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price [] (full_over message_list) both_iteration_rows tx_iteration with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:has_value (row_price [] (full_over message_list) both_iteration_rows tx_iteration) both_iteration_flat=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall (given_on QG.entry_call start) message_list ->returns_paid both_rate QG.entry_call start tx_body small_flat ->
returns_paid both_rate QG.entry_call start tx_iteration both_iteration_flat.
Proof.
intros G P;refine(row_price_ok both_rate QG.entry_call start [] (full_over message_list) both_iteration_rows tx_iteration both_iteration_flat (full_over_ok _ _ _ G) (List.Forall_nil _) _ (some_value _ _ both_iteration_computed)).
refine(put_paid _ _ _ _ _ _ _ decl_tx P (put_paid _ _ _ [] _ (function_body guestFn_decode_transaction) _ _ _ (nothing_paid _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(rate_at decode_rate both_rate _ _ _ _ _ Ms Hs (QbN2.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.
Theorem both_transactions_phase:covered_budget destroy_program destroy_given ->blob_price_fine ->phase_ok Transactions both_transactions_price.
Proof.
intros G Bl;
assert(D:deletions_bounded) by(refine(covered_map _ _ _ (deletion_counts covered_facts covered_histories));intros input ctxt s0 k H u R _;exact(H u R)).
rewrite <-both_price_is;apply arena_loop_covered.
refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ (covered_both _ _ covered_facts marked_transactions) (raw_vector_budget covered_facts covered_histories))(covered_both _ _ (covered_lists G Bl)(covered_both _ _ covered_row_counts(covered_both _ _ covered_receipt(covered_both _ _ (transaction_merge_work covered_facts covered_histories)(covered_both _ _ (low_heap_at covered_facts covered_histories band_tx_rate ltac:(vm_compute;discriminate))(covered_both _ _ (covered_both _ _ (transaction_merge_delta covered_facts covered_histories) D)(covered_both _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k (((Facts & Destroy) & Log) & (L & _) & Counts & Receipt & Merge & Bld & (Mrg & Dels) & (Frames & Rows) & Sweep).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
refine(both_iteration_paid _ L _).
intros x Rx Mx Hx;refine(exchange_both band_tx_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M L Rows Counts (tx_loops_ok _ M Counts Dels L Log) Receipt Merge Frames Sweep x Rx Mx Hx (Destroy x Rx) d (Bld x Rx d _ _) _).
- intros z Rz;exact(Acc(more_clock 1 z)(more_reached 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(more_clock 1 z)(more_reached 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.

Print both_iteration_flat.

Eval vm_compute in (joint_frames_total,signer_flat,receipt_price,merge_base,low_builder,del_paid_price,small_entry,small_flat,both_iteration_flat,copy_price,warm_price,slots_price,both_rate).

Print pre_rows.
End QdL1.

Module QcI5.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qgb QaL Qce QcK Qcl Qjr QaZ4.
Definition warm_site (p:prog 64):=match p with
|DecCall k _ f _ _=>bool_decide(k=strlit "aa") && bool_decide(f=strlit "htab_new")
|_=>false end.
Definition warm_tail:=Eval vm_compute in match prefix_target warm_site [] (transaction_after_fresh false) with Some p=>p|_=>panLang.Skip end.
Definition warm_rest:=match warm_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.



Lemma suffix_globals {F} mark p target:prefix_target mark [] p=Some target ->
forall(root:prog 64)(start s t:state 64 F)ret,reached root start p s ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last,reached root start target u /\evaluate(target,u)=(Some(panSem.Return ret),last) /\globals t=globals last.
Proof.
induction p;intros Q root start st t ret Reach E;cbn [prefix_target] in Q;
match type of Q with context [if ?m then _ else _]=>destruct m eqn:Mark end;
try solve[injection Q as <-;exists st,t;auto];try discriminate Q.
- rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval st e)as[val|]eqn:V;[|discriminate].
destruct(bool_decide _)eqn:Shape;[apply bool_decide_spec in Shape|discriminate].
destruct(evaluate(p,_))as[r z]eqn:Tail;injection E as -> <-.
exact(IHp Q _ _ _ _ _ (reached_child _ _ _ _ _ _ Reach (dec_run _ _ _ _ _ _ V Shape)) Tail).
- destruct (_ && _)%bool eqn:Check;[|discriminate Q];apply Bool.andb_true_iff in Check as[No Fr].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p1,st))as[[r|] z]eqn:A.
+ injection E as -> ->;exfalso;exact(all_returns_sound (fun _=>false) (fun _=>False) ltac:(intros e H;discriminate H) _ No _ _ _ A).
+ exact(IHp2 Q _ _ _ _ _ (reached_child _ _ _ _ _ _ Reach (seq_right_run _ _ _ _ A)) E).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock st=?0)eqn:Clock;[discriminate|apply N.eqb_neq in Clock];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|] z]eqn:Call;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as [S T].
apply bool_decide_spec in S,T.
destruct(evaluate(p,_))as[r endst]eqn:Tail;injection E as -> <-.
assert(Called:QJ.entry_call st m0 l b ls rt)by(exists vs;auto).
exact(IHp Q _ _ _ _ _ (reached_child _ _ _ _ _ _ Reach (continuation_run _ _ _ _ _ st _ _ _ _ _ Called Call S T)) Tail).
Qed.
End QcI5.

Module QcI6.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qgb QaL Qce QcK Qcl Qjr QaZ4.
Import QcI5 QiC Qgg.
Definition hot (p:prog 64):=match p with
|DecCall k _ f _ _=>(bool_decide(k=strlit "aa") || bool_decide(k=strlit "ak")) && bool_decide(f=strlit "htab_new")
|_=>false end.
Lemma hot_tables: forallb(excluded_entry hot arena_family)(functions guestAst)=true /\
forallb(excluded_entry hot init_only)(functions guestAst)=true /\
excludes_site hot init_only first_initializer=true /\
forallb(excluded_entry hot writer_family)(functions guestAst)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Section Rows.
Context {F:Type}(start:state 64 F).
Hypothesis M:mapped start.
Hypothesis B:base_addr start=n2w sourceBase.
Hypothesis U:unpaired_releases_from QG.entry_call start 0.
Hypothesis P:saved_pair_words QG.entry_call start 0.
Lemma next_hot p (s t:state 64 F) h ret q:
check_marks [] p=true ->writes_other_heap p=true ->excludes_site mem_init_mark after_memory_init p=true ->
prefix_target hot [] p=Some q ->hot q=true ->
reached QG.entry_call start p s ->heap_at s h ->
evaluate(p,s)=(Some(panSem.Return ret),t) ->
exists u last ptr,reached QG.entry_call start q u /\ heap_at u ptr /\ w2n h<=w2n ptr /\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Marks Pure No Cut Target At (H & Al & Low & High) E.
destruct(suffix_globals _ _ _ Cut _ _ _ _ _ (reached_root p s) E)as(u & last & Visit & Run & G).
assert(C:code s=guest_table)by exact(path_code _ _ (proj1 M) _ _ At).
set(low:=w2n h).
assert(Init:allocated_through low(globals s))by exact(ex_intro _ h(conj H(conj(N.le_refl _)High))).
assert(NoInit:forall q y args,reached p s q y ->calls_here q(strlit "mem_init")args ->False).
{ intros q0 y args Visit0 Here;destruct permanent_sponge_checks as(Closed & _).
pose proof(excluded_reach _ _ Closed _ _ _ _ C No Visit0)as Off.
destruct q0;cbn[calls_here]in Here;try contradiction;destruct Here as[-> _];discriminate Off. }
assert(Saved:saved_floor_from p s low 0).
{ apply(all_saved_floors p s low C Marks);intros lower Old key sh tail st Site Bound.
exact(reached_pointer_property p s lower (above_floor low) C (reachable_floor_writer p s low C NoInit lower Old)
heap_observer observer_table Init Pure _ _ Site eq_refl Bound). }
destruct hot_tables as(A1 & A2 & A3 & A4).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Site.
pose proof(reached_pointer_property p s 0 (above_floor low) C (reachable_floor_writer p s low C NoInit 0 Saved)
hot A4 Init Pure _ _ Visit Target (N.le_0_l _))as Floor.
change(allocated_through low(globals u))in Floor.
destruct Floor as(ptr & Ptr & Bound & Top).
assert(Ar:guest_arenas u).
{ refine(paired_source_arena hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site (N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity. }
destruct Ar as(hp & fp & sp & (Hh & _ & _) & (_ & _ & _ & _ & _ & Ah & _ & _)).
change(heap_ptr_at u ptr)in Ptr.
assert(hp=ptr)by(unfold heap_ptr_at in Ptr;rewrite Hh in Ptr;now injection Ptr).
subst hp;exists u,last,ptr;split;[exact Site|split;[|auto]].
exact(conj Ptr (conj Ah (conj (N.le_trans _ _ _ Low Bound) Top))).
Qed.
End Rows.
End QcI6.

Module Qc6J.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qgb QaL Qce QcK Qcl Qjr QaZ4.

Definition binding k n half q:=DecCall k One(strlit "htab_new")(constructor_operands n half)q.
Lemma bind_growth {F} root (start s t:state 64 F) k n stride half q ret h:
table_constructor_ok n stride half=true ->mapped s ->heap_at s h ->
reached root start (binding k n half q) s ->
evaluate(binding k n half q,s)=(Some(panSem.Return ret),t) ->
exists u last ptr,reached root start q u /\ heap_at u ptr /\ w2n h+table_bytes stride half<=w2n ptr /\
evaluate(q,u)=(Some(panSem.Return ret),last) /\ globals t=globals last.
Proof.
intros Ok Ms H At E;unfold binding in *.
destruct(returning_binding _ _ _ _ _ _ _ _ _ _ At E)as(vs & b & ls & rt & val & z & last & A & L & R & New & Site & Tail).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E)as(vs' & b' & ls' & rt' & val' & z' & last' & A' & L' & New' & Tail' & ->).
rewrite A in A';injection A' as <-. rewrite L in L';injection L' as <- <- <-.
rewrite New in New';injection New' as <- <-. rewrite Tail in Tail';injection Tail' as <-.
cbn[constructor_operands extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),constructor_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(table_grows en z h _ _ _ val Ms H Ok eq_refl eq_refl New)as(h1 & H1 & G1).
do 3 eexists;split;[exact Site|split;[exact H1|split;[exact G1|split;[exact Tail|reflexivity]]]].
Qed.
End Qc6J.

Module QdL2.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qgb QaL Qce QcK Qcl Qjr QaZ4.
Import QcI5 QiC Qgg.
Import QcI6 Qc6J.
Definition key_tail:=Eval vm_compute in match prefix_target hot [] warm_rest with Some p=>p|_=>panLang.Skip end.
Definition key_rest:=match key_tail with DecCall _ _ _ _ p=>p|_=>panLang.Skip end.
Lemma warm_growth {F} (start s t:state 64 F) h ret:
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start(transaction_after_fresh false)s ->heap_at s h ->
evaluate(transaction_after_fresh false,s)=(Some(panSem.Return ret),t) ->
exists ptr,heap_ptr_at t ptr /\ w2n h+5968<=w2n ptr<=w2n heap_limit.
Proof.
intros M B U P At H E.
destruct(next_hot start M B U P (transaction_after_fresh false) s t h ret warm_tail
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) eq_refl At H E)as(a & ta & ha & Ra & Ha & La & Ea & Ga).
destruct(bind_growth _ _ a ta (strlit "aa") 20 24 32 warm_rest ret ha
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Ra) Ha Ra Ea)as(b & tb & hb & Rb & Hb & Lb & Eb & Gb).
destruct(next_hot start M B U P warm_rest b tb hb ret key_tail
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
ltac:(vm_compute;reflexivity) eq_refl Rb Hb Eb)as(c & tc & hc & Rc & Hc & Lc & Ec & Gc).
destruct(bind_growth _ _ c tc (strlit "ak") 52 56 8 key_rest ret hc
ltac:(vm_compute;reflexivity) (path_mapped _ _ _ _ M Rc) Hc Rc Ec)as(d & td & hd & Rd & Hd & Ld & Ed & Gd).
destruct(returning_marked_heap_floor key_rest d td(w2n hd)ret (path_code _ _ (proj1 M) _ _ Rd)
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
(ex_intro _ hd(conj(proj1 Hd)(conj(N.le_refl _)(proj2(proj2(proj2 Hd)))))) Ed)as(ptr & Ptr & Grow).
exists ptr;split;[unfold heap_ptr_at;rewrite Ga,Gb,Gc,Gd;exact Ptr|].
change(table_bytes 24 32)with 4248 in Lb;change(table_bytes 56 8)with 1720 in Ld;lia.
Qed.
End QdL2.

Module Qcst.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import QaZ4 QdL2.
Definition row_bytes:=27968.
Theorem body_grows {F}(start s t:state 64 F) h fp sp ret:mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start tx_body s ->mapped s ->arena_pointers s h fp sp ->ordered_arenas h fp sp ->
evaluate(tx_body,s)=(Some(panSem.Return ret),t) ->
exists h',heap_ptr_at t h' /\w2n h+row_bytes<=w2n h'<=w2n heap_limit.
Proof.
intros M0 B U P Site M Ptr O E.
change(evaluate(Seq QcC.fresh_tx_call(transaction_after_fresh false),s)=(Some(panSem.Return ret),t))in E.
destruct(returning_sequence QcC.fresh_tx_call _ s t ret eq_refl E)as(mid & New & Tail).
destruct(returning_local_call s mid None _ _ New)as(p & ls & sh & v & fin & (vs & A & L & Tick) & Run & Frame & Loc).
cbn[extra.OPT_MMAP]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),fresh_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(fresh_grows en fin h fp sp v M Ptr O Run)as(h1 & H1 & G1).
assert(Hm:heap_at mid h1).
{ apply(heap_at_frame fin mid h1);[|exact H1].
change(globals(state_frame fin)=globals(state_frame mid));rewrite Frame;reflexivity. }
destruct(warm_growth start mid t h1 ret M0 B U P
(reached_child _ _ _ _ _ _ Site (seq_right_run _ _ _ _ New)) Hm Tail)as(h2 & H2 & G2).
change(w2n h+22000<=w2n h1)in G1;exists h2;split;[exact H2|unfold row_bytes;lia].
Qed.
Theorem iteration_grows {F}(start st u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start tx_iteration st ->evaluate(tx_iteration,st)=(None,u) ->
sourceBase<=heap_pointer st /\heap_pointer st+row_bytes<=heap_pointer u<=w2n heap_limit.
Proof.
intros M B U P At Run;pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(iteration_arenas start st 0 M B U P (N.le_0_l _) At)as(h & fp & sp & (Ph & _) & (Low & High & _)).
change(heap_ptr_at st h)in Ph.
destruct(source_work_total statement_steps tx_iteration st)as(k & W).
destruct(completed_tx_iteration st u k (proj1 Ms) Run W)as
(decode & dend & entry & z & tx & rv & d & j & Dec & _ & De & Dd & Dc & Dg & Eg & Tg & Tx & Ce & _ & To & _).
pose proof(f_equal snd Dg)as G1;pose proof(f_equal snd Eg)as G2;pose proof(f_equal snd Tg)as G3;cbn[memory_globals snd]in G1,G2,G3.
assert(Hd:heap_ptr_at decode h)by(unfold heap_ptr_at;rewrite G1;exact Ph).
destruct(returning_marked_heap_floor (function_body guestFn_decode_transaction) decode dend(w2n h)tx (eq_trans Dc(proj1 Ms))
ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
(ex_intro _ h(conj Hd(conj(N.le_refl _)High))) Dec)as(h1 & H1 & Grow1).
pose proof(reached_trans _ _ _ _ _ _ At To)as En.
destruct(cut_entry_arenas start entry 0 M B U P (N.le_0_l _) En)as(h2 & fp2 & sp2 & Ptr2 & Ord2).
assert(h2=h1).
{ pose proof(proj1 Ptr2)as X;change(heap_ptr_at entry h2)in X;unfold heap_ptr_at in X;rewrite G2 in X;rewrite H1 in X;now injection X. }
subst h2.
destruct(body_grows start entry z h1 fp2 sp2 rv M B U P En (path_mapped _ _ _ _ M En) Ptr2 Ord2 Tx)as(h3 & H3 & Grow3).
assert(Hu:heap_ptr_at u h3)by(unfold heap_ptr_at;rewrite G3;exact H3).
rewrite(heap_pointer_at _ _ Ph),(heap_pointer_at _ _ Hu);split;[exact Low|lia].
Qed.
 
Definition heap_rank {F}(s:state 64 F):=(w2n heap_limit-N.max sourceBase(heap_pointer s))/row_bytes.
Definition heap_rows:=8998.
Lemma heap_rank_cap {F}(s:state 64 F):heap_rank s<=heap_rows.
Proof.
unfold heap_rank,heap_rows,row_bytes;change(w2n heap_limit)with 2952790016;unfold sourceBase.
transitivity((2952790016-2701131776)/27968);[apply N.Div0.div_le_mono;lia|vm_compute;discriminate].
Qed.
Lemma heap_rank_step {F}(s u:state 64 F):sourceBase<=heap_pointer s ->heap_pointer s+row_bytes<=heap_pointer u<=w2n heap_limit ->
heap_rank u+1<=heap_rank s.
Proof.
unfold heap_rank,row_bytes;change(w2n heap_limit)with 2952790016;unfold sourceBase;intros A B.
rewrite !N.max_r by lia.
rewrite <-(N.div_add (2952790016-heap_pointer u) 1 27968) by lia.
apply N.Div0.div_le_mono;lia.
Qed.
Definition heap_loop_price b:=(4+b)*(1+heap_rows).
End Qcst.

Module Qc6K.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa QFC QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaci.
Import QFv QaV6 Qap9 QyE QaLK QPy Q0Y Q2c QaU8 QaPu Qaeo QaEP QaV7 Qvt QDl Qwv Qyj QHt.
Import QbB QgT QaZ4 Qb6w QxF QvP QaN QnQ Qax.
Open Scope N_scope.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QKD Qae.
Import Qcst.
Definition arena_price C b:=heap_loop_price b+C*251658241.
Theorem arena_priced_loop {F}(start:state 64 F) C b:mapped start ->base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
returns_paid C QG.entry_call start tx_iteration b ->reached_budget QG.entry_call start tx_loop(4+arena_price C b).
Proof.
intros Ms Base U P Price s r t k At M E Good Work.
assert(Body:forall u,reached QG.entry_call start tx_iteration u ->has_heap u).
{ intros u Ru;destruct(iteration_arenas start u 0 Ms Base U P (N.le_0_l _) Ru)as(h & fp & sp & (Ph & _) & (Low & High & _)).
exists (w2n h);exists h;split;[exact Ph|split;[lia|exact High]]. }
destruct(enters_loop tx_guard s)eqn:En.
2:{ change tx_loop with (While tx_guard tx_iteration) in Work;rewrite source_work_unfold in Work;cbn [work_layer] in Work;rewrite En in Work.
change(Some 4=Some k)in Work;injection Work as <-;lia. }
assert(Entry:has_heap s /\ room s<=251658241).
{ unfold enters_loop in En;destruct(eval s tx_guard)as[[[v]|fs|nm fs]|]eqn:G;try discriminate En.
apply andb_true_iff in En as[Nz Ck];apply negb_true_iff in Nz,Ck;apply N.eqb_neq in Ck.
assert(Ru:reached QG.entry_call start tx_iteration (dec_clock s)).
{ refine(reached_child _ _ _ _ _ _ At (while_body_run _ _ _ v G _ Ck));intro e;apply(proj2(bool_decide_spec _))in e;congruence. }
split;[exact(Body _ Ru)|].
destruct(iteration_arenas start (dec_clock s) 0 Ms Base U P (N.le_0_l _) Ru)as(h & fp & sp & (Ph & _) & (Low & High & _)).
rewrite(room_at s h Ph High).
change(2701131776<=w2n h)in Low;change(w2n heap_limit)with 2952790016;lia. }
destruct Entry as[Hs Cap].
destruct(paid_rounds C QG.entry_call start tx_guard tx_iteration (fun st j=>j=1+heap_rank st) b Price) with (n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k) as (X & _);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map -> G Nz Tick Step NT.
assert(Row:reached QG.entry_call start tx_iteration(dec_clock st)) by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(no_continue_checked tx_iteration eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start (dec_clock st) u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(statement_steps (While tx_guard tx_iteration))with 4 in X.
pose proof(heap_rank_cap s);idtac.
unfold arena_price,heap_loop_price;nia.
Qed.
Theorem arena_loop_covered C b:covered_paid C tx_iteration b ->phase_ok Transactions (arena_price C b).
Proof.
intros Price;refine(covered_map _ _ _(covered_both _ _ covered_setup(covered_both _ _ covered_facts Price))).
intros input ctxt s0 k (D & Facts & Row).
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
exact(arena_priced_loop (set_clock k s0) C b M B U P Row).
Qed.
End Qc6K.

Module Qc6L.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QHt QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaeo Qaci.
Open Scope N_scope.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai Qpc Qao QIl QuY QrV Qr3 QaP QdE QBV QL2 QzD QwR Qid.
Import QBv QrX Qsa QFC QYh QVR Q0v QOK QRP Q1v QXY QVY.
Import Q8L Qaci.
Import QFv QaV6 Qap9 QyE QaLK QPy Q0Y Q2c QaU8 QaPu Qaeo QaEP QaV7 Qvt QDl Qwv Qyj QHt.
Import QbB QgT QaZ4 Qb6w QxF QvP QaN QnQ Qax.
Open Scope N_scope.
Local Opaque inner_limit builder_storage_scan evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QKD Qae.
Import Qcst.
Import Qb1 QaA.
Theorem beacon_room {F}(start u:state 64 F):mapped start ->base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
reached QG.entry_call start beacon_call_site u ->has_heap u /\ room u<=251658241.
Proof.
intros M B U P Site.
assert(A:guest_arenas u).
{ eapply(paired_source_arena (before_call "process_unchecked_system_transaction") start u beacon_call_site 0);try eassumption;try reflexivity;try solve[intros;reflexivity|vm_compute;reflexivity|lia]. }
destruct A as(h & fp & sp & (Ph & _) & (Low & High & _)).
split;[exists(w2n h);exists h;split;[exact Ph|split;[lia|exact High]]|].
rewrite(room_at u h Ph High);change(2701131776<=w2n h)in Low;change(w2n heap_limit)with 2952790016;lia.
Qed.
Theorem arena_priced_loop {F}(start:state 64 F) C b:mapped start ->base_addr start=n2w 2701131776 ->
unpaired_releases_from QG.entry_call start 0 ->saved_pair_words QG.entry_call start 0 ->
returns_paid C QG.entry_call start tx_iteration b ->returns_paid C QG.entry_call start tx_loop(4+heap_loop_price b).
Proof.
intros Ms Base U P Price s At M Hs r t k E Good Work.
destruct(paid_rounds C QG.entry_call start tx_guard tx_iteration (fun st j=>j=1+heap_rank st) b Price) with (n:=1+heap_rank s) (s:=s) (r:=r) (t:=t) (k:=k) as (X & Heap);
[|exact At|exact M|exact Hs|reflexivity|exact E|exact Good|exact Work|].
{ intros st j w res u Visit Map -> G Nz Tick Step NT.
assert(Row:reached QG.entry_call start tx_iteration(dec_clock st)) by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(no_continue_checked tx_iteration eq_refl _ _ Step).
- exists(1+heap_rank u);split;[|reflexivity].
destruct(iteration_grows start (dec_clock st) u Ms Base U P Row Step)as(Lo & Up).
pose proof(heap_rank_step st u Lo Up);lia. }
change(statement_steps (While tx_guard tx_iteration))with 4 in X.
pose proof(heap_rank_cap s);idtac.
split;[unfold heap_loop_price;nia|exact Heap].
Qed.
End Qc6L.

Module QdL3.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QacE QEW QWZ QaaO.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qae8 QahP Qadl Qahv QanO Q3j Qaas Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Qm6 Q80 QaFh QaCu QaFj Qaoy Qad2 QaaP QPh.
Import QaG8 Qatl QFX QAR Qc8.
Import QaGA QaIZ QSE QUM Qaa8 QafC QaqJ QaGz QvG Qagw QavN QhT QaI0.
Import QaGC QaI2 Qatm QaHH QaxJ Q1t QBV QL2 Qauf QhK QtZ.
Import Qaww QRP.
Import QMD.
Import QIe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q3i QOJ Q4y QK5 Qafy.
Import QY6 Qm6 Qaiz.
Import QvO QOZ Qalf QalZ QeD.
Import QSv.
Import Qzi.
Import Q0W Q7b QSE Q7K.
Import Qbk QIx QPE QOX Qbl QoJ Qd8 QxQ QIM QyD Qaw Qi3 QaP8 QaBL QzQ QEi QaG Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT QJY Qag Qn6 QVg Qma QXo QWo QaL Qkm Qme Qax Qat Qxf QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck QYN QYO QFU QhZ QnZ Qdr QmD QZX QQQ QX2 QUz QZG Qbu QXp QNZ Qeu Q0m QGw QbP Qjn QaY Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF Q4x Q57 Qcy Q17 Qpx Q4M Qf9 QST QbZ Qa5 Q7L QahK Q2r QLg Qah QfL Qbb QcC Qagq QaJu Qk9 Qcd QaJ7 Qtg Qbh Qez QBu QCO Qet QcV Qb1 Qkt QM2 Qhv Qazk QaDQ QaBG QaGe Qat5 QaIQ Qafv QalW Qn1 Q7M Qamd QGq QkO Qalq QFw QaNt QaL9 QaMM QJr Qrl QJI QNu QoC QAj QaQ6 QaR3 QFV QrW Qs7 Qakx QK1 QgL QNc QbS QbY Qaye QaML QaLv QaR4 QaS9 Qbz QLr Q0p QHG QhD QaDv QaMa QtL QaMC Qazi Qc8 QMW QHB QMb QL7 QeH QaPf QaOi Qao2 QaKI Q6m Qaf3 QfB Qoo QaPY Qan QaK QaE QaPZ QaFS Qm8 Qamr Q9A QMd Qi6 Q71 Q9Y QJM QQj Qc4 Q0l Qso QEK QlX Qdz Qcz Qau Qbx QdW QaFB Qpw Qcm Qdp QjZ QayY Qhw Qnj Qdl Qrd QeL Qfk Qhj QaX Qws QaH Qef Qe8 Qcr Qe0 Qb2 Qko Qaj Qfp QeA QfV QfN Qdx Qce Qd9 Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW Qgq Qgj QfP QfI QfJ Qgs Qga Qfz QgG Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeO Qgr QdM Qd2 QdC QzE Qei Qgx QaDl QaP7 Qaeg Qago QdJ Qkd Q7n Qcj Qqn QtK QHZ QG3 QZR QH3 QbQ Qafj Qad1 Qame QaR5 QakW QamC QafO Qanp QamD QamE Qv8 QaBC QaEw Qgu QVS QYj QYi QSG QaPe QaO7 QaN9 QaN8 QIE QBm QaLl Qdy QaOh QiC QgY Qba QaLt QaJ8 QlP Qbo QaR6 QaLu QEP QaO QaF Qah9 QV7 QbB QJ8 Qah0.
Import Qaid QaMK Qay QJZ Qky QaZ QbI Qnw QuE Qkv QSd Qbr QcI Q8T QvT Qy4 QaHo QTD Qag6 QTU QTW QB0 QaAM Ql9.
Import QrX Qsa Qvt QFv QLP QHw QTC QaUL QaVM QBV QL2 Qauf Qatl Qfb Qdk QdE Qaww QUM QgU Qai QaP.
Import QaU6.
Import QbgL.
Import QaV Qaa QO8 QaYG QaSo QaV4 QaYH Qa9z Qb67 QXZ QYt QaM.
Import QvP QKD QaJJ QaPv QQN QT2 Q4p Qwv QDl Qaq8 QaQt Qa3I Qao Qb3 QdG.
Import QapR QaU9 QaHa QbcS QbqI.
Import QbEI Qb6T.
Import QbN7 Qcgc QbZG Qat0.
Import QbTI QbA5 QxF Qa2y QazJ Q45.
Import Qcge Qcgg Qcgh QOK.
Import QbTS Qcgi QaDC.
Import QbN2 QaLN QbA6 Qb6U Qajp QanB Qawx.
Import QcIS Qcsg Qcsh.
Import Qcsi Qcsj.
Import QbEV QbZ3.
Import QbZ4 Qcsk Qcsl.
Import Qcsm QcgC Qavp Qb7i Qc6G.
Import QcgD Qcsn.
Import Qcso Qcsp.
Import Qb7j Qcsq Qcsr Qcss.
Import QbTJ.
Import QdL1 Qc6K.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QW0 Qc6L Qcst QcIE Qc6d Qc6e QbZS Qcrk QbN0 QcrX QazJ Qb1 QbeJ QvP QxF Qwv Qsa Qvt QFv QGQ.
Theorem pool_block (p:prices) rate a b d k total:
covered_paid rate system_program a -> covered_paid rate tx_iteration b -> covered_paid rate request_program d ->
pool(block_cost p) a (4+heap_loop_price b) d 15%nat beacon_call_site=Some k ->
region_quote (from_beacon (k+rate*251658241)) silent block_known block_body=Some total ->
joined_block p total.
Proof.
intros S T Req Price Head.
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ covered_setup covered_facts)
(covered_both _ _ (covered_bloom_call_late 17 ltac:(lia) (Qcrk.covered_exit_facts_hold covered_facts covered_histories)) (covered_both _ _ S (covered_both _ _ T Req))))).
intros input ctxt s0 r ((D & Facts) & Bloom & System & Rows & Request) Calls.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as B.
destruct(checked_pair_order (set_clock r s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
refine(priced_head _ _ _ _ Head).
intros u z v j At Mu E Nt W.
destruct(beacon_room (set_clock r s0) u M B U P At)as(H & Cap).
pose proof(Qc6L.arena_priced_loop (set_clock r s0) rate b M B U P Rows)as Loop.
pose proof(pool_ok (set_clock r s0) (block_cost p) rate a (4+heap_loop_price b) d M Bloom Calls System Request Loop k Price)as Run.
pose proof(paid_budget rate _ _ _ _ Run u z v j At Mu H E Nt W)as X.
exact(N.le_trans _ _ _ X (proj1(N.add_le_mono_l _ _ k) (N.mul_le_mono_l _ _ rate Cap))).
Qed.
End QdL3.

Module QcgE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaA3 QMG QfX.
Import QrC Qpu Qas8 QcE QpA Qgy QcS Qad QaD Qat QaC QaM.
Import QRA Qi1 QlB Qae Qaj Qft Qkl QY.
Import QanP Qba.
Import QkD Qac.
Import QaEW QbN5 Qa7R Qa3L QxF QqM.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QbqL QbcV Qcrs QHO Q5g QtT.
Import QcIc QbET Q1W Qq1 QbOl QUN QbB QMG Qba.
 
Definition step_walk (n:N):N:=4+46*(2+n).
Theorem step_walk_cost {F}(s t:state 64 F) nodes bits (next:word 64) tag root d k:
linked_nodes s nodes bits (fun i=>0<w2n i<w2n next) tag -> has_word s (strlit "nodes") nodes ->
has_word s (strlit "d") d ->w2n d<=w2n bits ->has_word s (strlit "n") root ->
(root=n2w 0 \/0<w2n root<w2n next) ->w2n next<=4194304 ->
evaluate(insert_loop,s)=(None,t) ->source_work statement_steps insert_loop s=Some k ->k<=step_walk (w2n next).
Proof.
intros O B D Cut I L Small E W.
assert(Tick:clock s<=2+w2n next+clock t).
{ destruct L as[->|L].
- rewrite insert_shape,evaluate_eqn in E;cbn [evaluate_body cursor_guard eval]in E;rewrite I in E.
cbn [ValWord word_cmp]in E;destruct(bool_decide _)eqn:Z in E;[injection E as <-;lia|vm_compute in Z;discriminate].
- pose proof(linked_insert_ticks s nodes bits next tag root d _ t O B D Cut I L E ltac:(discriminate));lia. }
destruct(loop_work_bound statement_steps (cursor_guard (strlit "n")) insert_body 42 (proj2 insert_prices) s) as (j & Loop & Bound).
pose proof(source_work_loop _ _ _ _ _ Loop) as Work.
change (source_work statement_steps insert_loop s=Some j) in Work;rewrite W in Work;injection Work as <-.
rewrite <-insert_shape in Bound;rewrite (proj1 insert_prices),E in Bound;cbn [snd] in Bound;unfold step_walk;lia.
Qed.
Theorem step_setup_credit {F} (s t:state 64 F) tail nodes root ret k bits (idx:word 64) tag d:
linked_nodes s nodes bits (fun i=>0<w2n i<w2n idx) tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->w2n idx<=4194304 ->has_word s (strlit "d") d ->w2n d<=w2n bits ->
mapped s -> eval s (table_slot 40)=Some(ValWord nodes) -> eval s (table_slot 56)=Some(ValWord root) ->
evaluate(insertion_setup tail,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps (insertion_setup tail) s=Some k ->
exists (u fin:state 64 F) h, mapped u /\ state_frame u=state_frame s /\
FLOOKUP(locals u)(strlit "t")=FLOOKUP(locals s)(strlit "t") /\
FLOOKUP(locals u)(strlit "value")=FLOOKUP(locals s)(strlit "value") /\
evaluate(tail,u)=(Some(panSem.Return ret),fin) /\ source_work statement_steps tail u=Some h /\ room t=room fin /\ k<=13+step_walk (w2n idx)+h.
Proof.
intros O Live Small D Cut M Nodes Root E W.
destruct (decl_credit _ _ _ _ _ _ _ _ E W) as (n & last & a & Read & Body & A & R1 & ->).
change (eval s (table_slot 40)=Some n) in Read;rewrite Nodes in Read;injection Read as <-.
destruct (decl_credit _ _ _ _ _ _ _ _ Body A) as (zero & next & b & [= <-] & More & B & R2 & ->).
destruct (decl_credit _ _ _ _ _ _ _ _ More B) as (i & fin & c & Read & Run & C & R3 & ->).
change (eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=Some i) in Read.
assert (Eq:eval (set_var (strlit "p") (ValWord(n2w 0)) (set_var (strlit "nodes") (ValWord nodes) s)) (table_slot 56)=eval s (table_slot 56)) by (unfold table_slot;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
rewrite Eq,Root in Read;injection Read as <-.
set (entry:=walk_entry s nodes root) in *.
destruct (returned_seq_grade _ _ _ _ _ _ (@insert_walk_no_return F) Run C) as (u & j & h & Loop & J & End & H & ->).
pose proof(step_walk_cost entry u nodes bits idx tag root d j O
ltac:(unfold entry,walk_entry;apply bind_other;[discriminate|apply bind_other;[discriminate|apply bind_same]])
ltac:(unfold entry,walk_entry;repeat(apply bind_other;[discriminate|]);exact D) Cut
(bind_same _ _ _) Live Small Loop J)as Cost.
pose proof (proj1(walk_preserves_sound (strlit "t") insert_loop eq_refl entry u _ Loop) I) as Obs.
pose proof (proj1(walk_preserves_sound (strlit "value") insert_loop eq_refl entry u _ Loop) I) as Val.
unfold walk_observation in Obs,Val;pose proof (f_equal fst Obs) as Frame;pose proof(f_equal snd Obs) as Table;pose proof(f_equal snd Val) as Value;cbn [fst snd] in Frame,Table,Value.
unfold entry,walk_entry in Table,Value;cbn [set_var set_locals locals] in Table,Value;try rewrite !FLOOKUP_UPDATE in Table;try rewrite !FLOOKUP_UPDATE in Value.
exists u,fin,h;split;[exact(mapped_preserved _ entry _ _ Loop M)|split;[exact Frame|split;[exact Table|split;[exact Value|split;[exact End|split;[exact H|]]]]]].
split;[congruence|].
change (5+(2+(5+(1+(j+h))))<=13+step_walk (w2n idx)+h);lia.
Qed.
Definition step_insert_fee n size:=option_map (fun p=>8+p+(13+step_walk n)+(1300+96*copy_units size)) (first_difference_price size).
Theorem step_new_key_credit {F} (s t:state 64 F) tab heap idx size stride keys nodes order pos cap root value ret k price tag:
linked_nodes s nodes (n2w size*n2w 8)%w (fun i=>0<w2n i<w2n idx) tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->w2n idx<=4194304 ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s (strlit "klen") (n2w size) -> size*8<dimword 64 ->
leaf_table_slot s tab 56 root -> node_header s tab (n2w 0) idx cap stride -> heap_ptr_at s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n heap_limit -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
step_insert_fee (w2n idx) size=Some price ->
evaluate(new_key_insertion,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps new_key_insertion s=Some k -> forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros O Live Small M T V K Wbit (Dr & R) Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold step_insert_fee in Quote;destruct (first_difference_price size) as [p|] eqn:Price;try discriminate Quote.
change (Some(8+p+(13+step_walk (w2n idx))+(1300+96*copy_units size))=Some price) in Quote.
assert (P:price=8+p+(13+step_walk (w2n idx))+(1300+96*copy_units size)) by congruence.
destruct (difference_credit _ _ _ _ _ _ _ M K Wbit Price E W) as
(cont & z & d & j & Same & D & Bound & Map & Setup & J & R1 & Search).
set (st:=set_clock (clock cont) (set_var (strlit "d") (ValWord d) s)) in *.
assert (Ts:has_word st (strlit "t") tab) by (unfold st,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
pose proof Layout as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (Dn & N) & _).
rewrite Same in Setup,J,D,Map.
destruct (step_setup_credit st z insertion_allocations nodes root ret j (n2w size*n2w 8)%w idx tag d O Live Small D ltac:(rewrite word_mul_n2w,w2n_n2w,N.mod_small;assumption) Map
(header_read_at st tab 40 nodes Ts Dn N) (header_read_at st tab 56 root Ts Dr R) Setup J)
as (u & fin & h & Mu & Frame & Tu & Vu & Alloc & H & R2 & Prefix).
change (state_frame u=state_frame s) in Frame.
assert (Mem:memory u=memory s) by exact(f_equal (@memory 64 F) Frame).
assert (Dom:memaddrs u=memaddrs s) by exact(f_equal (@memaddrs 64 F) Frame).
assert (Globals:globals u=globals s) by exact(f_equal (@globals 64 F) Frame).
assert (Tu':has_word u (strlit "t") tab) by (unfold has_word;rewrite Tu;exact Ts).
assert (Vu':FLOOKUP(locals u)(strlit "value")=Some(Val value)) by (rewrite Vu;unfold st;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert (Hu:node_header u tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell in *;rewrite Mem,Dom;exact Head).
assert (Lu:apart_insertion_layout u tab keys nodes order pos size stride cap) by
(unfold apart_insertion_layout,leaf_table_slot,gas_cell in *;rewrite Mem,Dom;exact Layout).
destruct (fits_of_bounds cap stride Cap Wide)as(Fit & Large).
assert(Lo:scratch_room u tab heap cap)by(unfold scratch_room,leaf_table_slot,gas_cell in *;rewrite Mem,Dom;exact Low).
pose proof Lu as(_ & _ & _ & _ & Sz & _ & (D0 & Len) & _).
pose proof(scratch_pair_credit u fin tab heap idx cap stride size ret h keys nodes order pos value Mu Tu' Hu
ltac:(unfold heap_ptr_at;rewrite Globals;exact Hp) Lo Limit D0 Len ltac:(change(cap<18446744073709551616);lia) Sz Fit Large Next Pos Lu Vu' Alloc H rate Rate) as Cost.
assert(Eq:room u=room s)by(unfold room;rewrite Globals;reflexivity).
rewrite R1,R2,<-Eq;lia.
Qed.
End QcgE.

Module QcgF.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QqM Qgy QdG Qm4.
Import Qad QfZ QZ Qae Qau Qfj Qkl Qa6 Qa0 QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1.
Import Q0J.
Import QsL.
Import QGj QRA QfX.

Import Qbok.
Import QaEW Qas8 QBD QrC QanP QR9.
Import Q0Z Qa7W QEX.
Import Qh7 QbxF.
Import QbOv Qbe2 Qa3W QaSy.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Import QkD QgB QY QaC Qcs.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import alignment.

Import QcY.
Import QS3 QTB QhM Qba.
Import Qad Q4t Qae Qgy Qi1 QTv Qfj Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY QsS Qa6 QZ Qkl QaT QaB QN QT QuZ Qlr QQ Q1W QfX Qdw.
Import Parameters SourceSemantics.
Import Qj2 Qji Q4I QjP QcS Qa0 Q5i.

Import Q3m Q39.
Import Qdw QbUi QbBl Qb0r QD7 QZ Qa6 QSY QSI Qam Qdt Qsk QbbA Q2G QFy Qrc Q3r QqK Q4N QsS Q0Z QGj Q49 QIk Q4O QTu Qcf Qau.
Import Qa1 QR9 QcG QgF QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Import QbET Q1W.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaA3 QMG QfX Qba.
Import QrC Qpu Qas8 QcE QpA Qgy QcS Qad QaD Qat QaC QaM Qac.
Import QRA Qi1 QlB Qae Qaj Qft Qkl QY.
Import QaEW QkD QqM QanP QdG Qm4 Qjt QgT.

Import Qblu Qcsb QbcV QHO.
Import Q4s QMl QPB QEX QaUg QtT Qa3L QbqL QxF QvP.
Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Lemma next_after_pair {F}(s fin:state 64 F)(tab keys nodes ord pos next root d:word 64) live tag size stride cap value ret f g:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next+1<=cap ->w2n pos<cap ->cap<dimword 64 ->size*8<dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->
leaf_table_slot s tab 56 root ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
w2n d<size*8 ->evaluate(insertion_setup insertion_allocations,set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) ->
gas_cell fin tab 64=panSem.Word(next+n2w 1+n2w 1)%w.
Proof.
intros Lay Head KN Mapped Nx Ps Small Bsz Live O Lr Rs M T V Dsm New.
pose proof Lay as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(insertion_setup_linked pre fin insertion_allocations nodes root(n2w size*n2w 8)%w live tag d ret O Lr
ltac:(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) ltac:(rewrite Bits;lia)
(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) New)
as(u & fin2 & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Tu:has_word u(strlit "t")tab)by(unfold has_word;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:has_word u(strlit "d")d)by(unfold has_word;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
destruct(allocation_pair_linked u fin2 tab keys nodes ord pos next i p d root size stride cap value ret live tag
ltac:(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)
ltac:(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head) KN
ltac:(intros j k Bj In;change(memaddrs(state_frame u)(node_field_word nodes j(n2w k)));rewrite Fr;exact(Mapped j k Bj In))
Nx Ps Small Live ltac:(change(linked_nodes(state_frame u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)
Li Lp ltac:(rewrite Bits;lia) ltac:(change(leaf_table_slot(state_frame u)tab 56 root);rewrite Fr;exact Rs)
Mu Tu Du Vu I P Tail)as(Lf & Hf & Yf & Rf & Df).
change(gas_cell(state_frame fin)tab 64=panSem.Word(next+n2w 1+n2w 1)%w);rewrite <-End;exact(proj2(Hf 64 _(or_intror(or_introl eq_refl)))).
Qed.
Lemma next_after_cross {F}(s fin:state 64 F)(tab keys nodes ord pos next root d heap:word 64) live tag size stride cap value ret f g:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->node_header s tab(n2w 0)next cap stride ->
segment_apart keys((cap+1)*stride)nodes((cap+1)*32) ->
(forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs s(node_field_word nodes i(n2w k))) ->
w2n next=cap ->1<=cap ->w2n pos<cap ->2*cap<dimword 64 ->size*8<dimword 64 ->
heap_ptr_at s heap ->sourceBase<=w2n heap ->w2n heap<=w2n heap_limit ->w2n heap_limit<=w2n tab ->aligned 3 nodes ->
((w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n heap) ->
growth_fits cap stride ->allocated_growth_fits cap stride ->
(forall i,live i ->0<w2n i<w2n next) ->linked_nodes s nodes(n2w size*n2w 8)%w live tag ->live root ->
leaf_table_slot s tab 56 root ->mapped s ->has_word s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
w2n d<size*8 ->evaluate(insertion_setup insertion_allocations,set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) ->
gas_cell fin tab 64=panSem.Word(next+n2w 1+n2w 1)%w.
Proof.
intros Lay Head KN Mapped Nx Cap1 Ps Small Bsz Hp Base Lim Hi An Place Fit Large Live O Lr Rs M T V Dsm New.
pose proof Lay as(Dist & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Tp:has_word pre(strlit "t")tab)by(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Bits:w2n(n2w size*n2w 8:word 64)=size*8)by(rewrite word_mul_n2w,w2n_n2w,N.mod_small;[reflexivity|exact Bsz]).
destruct(insertion_setup_linked pre fin insertion_allocations nodes root(n2w size*n2w 8)%w live tag d ret O Lr
ltac:(unfold pre,has_word;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity) ltac:(rewrite Bits;lia)
(header_read_at _ _ _ _ Tp(proj1 Ns)(proj2 Ns))(header_read_at _ _ _ _ Tp(proj1 Rs)(proj2 Rs)) New)
as(u & fin2 & (i & p & I & Li & P & Lp) & Fr & Keep & Tail & End).
assert(Mu:mapped u)by(change(mapped(state_frame u));rewrite Fr;exact M).
assert(Tu:has_word u(strlit "t")tab)by(unfold has_word;rewrite Keep;[exact Tp|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Du:has_word u(strlit "d")d)by(unfold has_word;rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite Keep;[unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V|vm_compute;reflexivity|discriminate|discriminate|discriminate]).
assert(Hpu:heap_ptr_at u heap)by(unfold heap_ptr_at;change(FLOOKUP(globals(state_frame u))(strlit "heap_ptr")=Some(ValWord heap));rewrite Fr;exact Hp).
destruct(crossing_pair_linked u fin2 tab keys nodes ord pos next i p d root heap size stride cap value ret live tag
ltac:(change(apart_insertion_layout(state_frame u)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay)
ltac:(change(node_header(state_frame u)tab(n2w 0)next cap stride);rewrite Fr;exact Head) KN
Nx Cap1 Ps Small Hpu Base Lim Hi An Place Fit Large Live ltac:(change(linked_nodes(state_frame u)nodes(n2w size*n2w 8)%w live tag);rewrite Fr;exact O)
Li Lp ltac:(rewrite Bits;lia) ltac:(change(leaf_table_slot(state_frame u)tab 56 root);rewrite Fr;exact Rs)
Mu Tu Du Vu I P Tail)as(ns & os & hp & Arr & Lf & Hf & Yf & Rf & Df).
change(gas_cell(state_frame fin)tab 64=panSem.Word(next+n2w 1+n2w 1)%w);rewrite <-End;exact(proj2(Hf 64 _(or_intror(or_introl eq_refl)))).
Qed.
Theorem split_compare {F} (s t:state 64 F) a b size p ret k rate:
has_heap s ->mapped s ->has_word s(strlit "key")b ->eval s existing_key_address=Some(ValWord a) ->
has_word s(strlit "klen")(n2w size) ->(size=20 \/size=52) ->compare_length_price size=Some p ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->source_work statement_steps set_comparison s=Some k ->
k+rate*room t<=8+p+19+rate*room s \/
exists f u h,evaluate(new_key_insertion,set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))=(Some(panSem.Return ret),u) /\
source_work statement_steps new_key_insertion(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))=Some h /\
state_frame t=state_frame u /\k<=8+p+6+h /\
exists g d fin,w2n d<size*8 /\evaluate(insertion_setup insertion_allocations,
set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))s))))=(Some(panSem.Return ret),fin) /\state_frame u=state_frame fin.
Proof.
intros Hs M B A Len Width Price E W;rewrite set_comparison_shape in E,W.
destruct(bind_credit _ _ _ _ _ _ _ _ _ E W) as (vs & body & ls & sh & val & z & u & j & h & Args & Look & Call & J & Tail & H & Same & ->).
destruct(returned_bind_state _ _ _ _ _ _ _ _ E) as (vs2 & pc2 & ls2 & sh2 & val2 & z2 & u2 & Args2 & Look2 & Call2 & Tail2 & Et).
rewrite Args in Args2;injection Args2 as <-;rewrite Look in Look2;injection Look2 as <- <- <-;rewrite Call in Call2;injection Call2 as <- <-;rewrite Tail in Tail2;injection Tail2 as <-.
cbn [extra.OPT_MMAP] in Args;change(eval s(Var Local(strlit "key"))=Some(ValWord b)) in B;
change(eval s(Var Local(strlit "klen"))=Some(ValWord(n2w size))) in Len;rewrite A,B,Len in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(function_body guestFn_memeq,One))) by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st) in * end.
assert(Fit:size+32<dimword 64) by(change(dimword 64) with 18446744073709551616;lia).
pose proof(compare_length_bound entry size p j Price eq_refl Fit J) as Cmp.
pose proof(comparison_preserves_frame entry z _ (proj1 M) Call) as Frame.
lazymatch type of Tail with evaluate(_,?st)=_=>set(cont:=st) in * end.
assert(Recover:cont=set_clock(clock cont)(set_var(strlit "eq")val s)) by(apply recover_clock;[reflexivity|exact Frame]).
assert(Frames:state_frame t=state_frame u) by(rewrite Et;reflexivity).
rewrite Recover in Tail,H;set(pre:=set_clock(clock cont)(set_var(strlit "eq")val s)) in *.
assert(Mp:mapped pre) by exact M.
assert(V:FLOOKUP(locals pre)(strlit "eq")=Some val) by(unfold pre;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
unfold after_set_comparison in Tail,H;rewrite evaluate_eqn in Tail;cbn [evaluate_body] in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _)) in Tail;cbn [evaluate_body] in Tail.
rewrite source_work_unfold in H;cbn [work_layer] in H;rewrite (evaluate_eqn (If _ _ _)) in H;cbn [evaluate_body] in H.
unfold same_key_guard in Tail,H;cbn [eval] in Tail,H;rewrite V in Tail,H;destruct val as [[w]| | ];try discriminate Tail.
cbn [ValWord word_cmp] in Tail,H;destruct(bool_decide(w=n2w 0)) eqn:Zero.
- apply bool_decide_spec in Zero;subst w;right.
change(evaluate(new_key_insertion,pre)=(Some(panSem.Return ret),u)) in Tail.
change (negb(bool_decide((if negb true then n2w 1 else n2w 0:word 64)=n2w 0))) with false in H;cbn iota in H;rewrite (evaluate_eqn panLang.Skip) in H;cbn [evaluate_body] in H.
rewrite <-source_work_unfold in H;destruct (source_work_total statement_steps new_key_insertion pre) as (h1 & H1);rewrite H1 in H;injection H as <-.
assert(Key:eval pre existing_key_address=Some(ValWord a)) by(unfold pre,existing_key_address in *;cbn [eval extra.OPT_MMAP set_clock set_var set_locals locals] in *;rewrite !FLOOKUP_UPDATE;exact A).
assert(Bp:has_word pre(strlit "key")b) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "key")b);apply bind_other;[discriminate|exact B]).
assert(Lp:has_word pre(strlit "klen")(n2w size)) by(change(has_word (set_var(strlit "eq")(ValWord(n2w 0))s)(strlit "klen")(n2w size));apply bind_other;[discriminate|exact Len]).
pose proof(rejected_access_key entry z a b size M eq_refl eq_refl eq_refl Width Call) as D.
destruct(strict_difference_continuation pre u (insertion_setup insertion_allocations) a b size ret M Bp Key Lp
ltac:(destruct Width as [->| ->];reflexivity) (different_keys_frame pre entry _ _ _ eq_refl D) Tail) as (d & g & fin & Small & Run & Fr).
exists(clock cont),u,h1;split;[exact Tail|split;[exact H1|split;[exact Frames|split;[|exists g,d,fin;auto]]]].
change(8+(j+(1+(5+h1)))<=8+p+6+h1);lia.
- left;change (negb(bool_decide((if negb false then n2w 1 else n2w 0:word 64)=n2w 0))) with true in Tail,H;cbn iota in Tail,H.
destruct(evaluate(update_existing,pre)) as [[rr|] fin] eqn:Up;[injection Tail as -> <-|contradiction(update_existing_exits _ _ Up)].
rewrite <-source_work_unfold in H;destruct (source_work_total statement_steps update_existing pre) as (h1 & H1);rewrite H1 in H;injection H as <-.
pose proof(normal_quote_sound _ empty_prices_sound _ _ update_existing_price pre _ _ _ Mp Up ltac:(discriminate) H1).
pose proof(N.mul_le_mono_l _ _ rate(proj1(floor_room update_existing pre fin _ ltac:(vm_compute;reflexivity) Mp Hs Up eq_refl))) as Drop.
rewrite Same;change(rate*room fin<=rate*room s) in Drop;change(8+(j+(1+(4+h1)))+rate*room fin<=8+p+19+rate*room s);lia.
Qed.
End QcgF.

Module Qc6M.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QqM Qgy QdG Qm4.
Import Qad QfZ QZ Qae Qau Qfj Qkl Qa6 Qa0 QcP Qha Qa8.
Import Qji QgZ Qj2 QcS Qi1.
Import Qhf.
Import QjP Qpu.
Import Qdt.
Import QaD QqK.
Import QlB Qsy.
Import QcE QCe QFy.
Import Qa1.
Import Q0J.
Import QsL.
Import QGj QRA QfX.

Import Qbok.
Import QaEW Qas8 QBD QrC QanP QR9.
Import Q0Z Qa7W QEX.
Import Qh7 QbxF.
Import QbOv Qbe2 Qa3W QaSy.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Import QkD QgB QY QaC Qcs.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import alignment.

Import QcY.
Import QS3 QTB QhM Qba.
Import Qad Q4t Qae Qgy Qi1 QTv Qfj Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY QsS Qa6 QZ Qkl QaT QaB QN QT QuZ Qlr QQ Q1W QfX Qdw.
Import Parameters SourceSemantics.
Import Qj2 Qji Q4I QjP QcS Qa0 Q5i.

Import Q3m Q39.
Import Qdw QbUi QbBl Qb0r QD7 QZ Qa6 QSY QSI Qam Qsk QbbA Q2G QFy Qrc Q3r QqK Q4N QsS Q0Z QGj Q49 QIk Q4O QTu Qcf Qau.
Import Qa1 QR9 QcG QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Import QbET Q1W.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaA3 QMG QfX Qba.
Import QrC Qpu Qas8 QcE QcS Qad QaD Qat QaC QaM Qac.
Import QRA QlB Qae Qaj Qft Qkl QY.
Import QaEW QkD QanP QdG Qm4 Qjt QgT.


Import Q4s QMl QPB QaUg QbqL.
Import QEX Qdt Qhf QpA Qi1 Qgy Qj2.
Import Qa3L Qa7R Qblu QxF QvP QqM.
Import QbqM QbcV QbA2 QHO QtT QDu.
Import QgF Qq1 QcgE QcgF.

Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Lemma leaf_ticks_price m:from_ticks (function_body guestFn_htab_find_leaf) m=Some (24+43*m).
Proof.
unfold from_ticks;assert(Q:loop_prices statement_steps (function_body guestFn_htab_find_leaf)=Some(24,43)) by(vm_compute;reflexivity).
rewrite Q;reflexivity.
Qed.

Definition step_compare_fee n size:=
match step_insert_fee n size with Some rest=>set_compare_price size rest|None=>None end.
Theorem step_occupied_credit {F} (s t:state 64 F) tab heap idx size stride keys nodes order pos cap root value ret k price tag:
linked_nodes s nodes (n2w size*n2w 8)%w (fun i=>0<w2n i<w2n idx) tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->0<w2n idx<=4194304 ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
has_word s (strlit "klen") (n2w size) -> size*8<dimword 64 ->
leaf_table_slot s tab 56 root -> node_header s tab (n2w 0) idx cap stride -> heap_ptr_at s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n heap_limit -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
step_compare_fee (w2n idx) size=Some price ->
evaluate(set_comparison,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps set_comparison s=Some k -> forall rate,96<=rate ->k+rate*room t<=price+rate*room s.
Proof.
intros Link Live Num M T V K Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold step_compare_fee in Quote;destruct (step_insert_fee (w2n idx) size) as [rest|] eqn:R;try discriminate Quote.
assert (Fit:size+32<dimword 64) by (change (dimword 64) with 18446744073709551616 in *;lia).
eapply (compare_credit s t size rest price ret k rate ltac:(exists 0,heap;split;[exact Hp|lia]) M K Fit);[|exact Quote|exact E|exact W].
intros fuel val u h;cbv zeta;intros Run Work;set (cont:=set_clock fuel (set_var (strlit "eq") val s)) in *.
refine(step_new_key_credit cont u tab heap idx size stride keys nodes order pos cap root value ret h rest tag Link Live (proj2 Num) M _ _ _ Bits Slot Head Hp Low Limit Min Next Pos Cap Wide Layout R Run Work rate Rate).
all:unfold cont,has_word;cbn [set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption.
Qed.


Definition step_set_fee n size:=
option_map (fun comparison=>18+(67+43*n)+
N.max (5+(655+96*copy_units size)) (6+comparison))
(step_compare_fee n size).
Theorem step_set_credit {F} (s t:state 64 F) tab heap idx size stride keys nodes order pos cap root value ret k price tag:
linked_nodes s nodes (n2w size*n2w 8)%w (fun i=>0<w2n i<w2n idx) tag -> (root=n2w 0 \/0<w2n root<w2n idx) ->0<w2n idx<=4194304 ->
mapped s -> has_word s (strlit "t") tab -> FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
leaf_table_slot s tab 56 root ->
node_header s tab (n2w 0) idx cap stride -> heap_ptr_at s heap ->
scratch_room s tab heap cap -> w2n heap<=w2n heap_limit -> 2<=cap -> w2n idx<=cap -> w2n pos<cap ->cap<134217728 ->stride<1048576 ->
apart_insertion_layout s tab keys nodes order pos size stride cap ->
step_set_fee (w2n idx) size=Some price ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps (function_body guestFn_htab_set) s=Some k -> forall rate,96<=rate -> k+rate*room t<=price+rate*room s.
Proof.
intros Link Live Num M T V Root Head Hp Low Lim Min Next Pos Cap Wide Layout Quote E W.
intros rate Rate;unfold step_set_fee in Quote;destruct (step_compare_fee (w2n idx) size) as [cmp|] eqn:Cmp;try discriminate Quote.
change (Some(18+(67+43*w2n idx)+N.max (5+(655+96*copy_units size)) (6+cmp))=Some price) in Quote.
assert (P:price=18+(67+43*w2n idx)+N.max (5+(655+96*copy_units size)) (6+cmp)) by congruence.
pose proof Layout as (_ & _ & _ & Width & _ & _ & Len & _).
pose proof(fits_of_bounds cap stride Cap Wide)as Fits.
assert (Small:cap<dimword 64 /\ size+32<dimword 64 /\ size*8<dimword 64) by (change (dimword 64) with 18446744073709551616;split;[lia|split;nia]).
destruct (decl_credit _ _ _ _ _ _ _ _ E W) as (len & u & a & Read & Body & A & R1 & ->).
change (eval s (table_arg 0)=Some len) in Read;rewrite (header_read_at s tab 0 _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct (decl_credit _ _ _ _ _ _ _ _ Body A) as (v & mid & b & _ & B & J & R2 & ->).
lazymatch type of B with evaluate(_,?st)=_=>set (before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (bind_credit _ _ _ _ _ _ _ _ _ B J) as (vs & body & ls & sh & val & z & u2 & j & h & Args & L & Call & Cost & Tail & H & R3 & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Tb in Args;destruct (FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change (code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (Price:j<=(67+43*w2n idx)).
{ pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof(lookup_ticks entry z tab (n2w size) nodes root idx tag val ltac:(reflexivity) Len Ns Root Link Live (proj1 Num) Call)as Tick.
pose proof(local_price _ (1+w2n idx) _ entry z _ _ (leaf_ticks_price _) Tick Call Cost);lia. }
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct (decl_credit _ _ _ _ _ _ _ _ Tail H) as (keyptr & last & h1 & _ & End & H1 & R4 & ->).
lazymatch type of End with evaluate(_,?st)=_=>set (st0:=st) in * end.
assert (Mem:memory st0=memory s) by exact(f_equal (@memory 64 F) Frame).
assert (Dom:memaddrs st0=memaddrs s) by exact(f_equal (@memaddrs 64 F) Frame).
assert (Gl:globals st0=globals s) by exact(f_equal (@globals 64 F) Frame).
assert (Map:mapped st0) by exact(mapped_preserved _ entry _ _ Call M).
assert (Ts:has_word st0 (strlit "t") tab) by (unfold st0,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert (Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Len0:has_word st0 (strlit "klen") (n2w size)) by (unfold st0,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert (Hu:node_header st0 tab (n2w 0) idx cap stride) by (unfold node_header,gas_cell in *;rewrite Mem,Dom;exact Head).
assert (Hp0:heap_ptr_at st0 heap) by (unfold heap_ptr_at;rewrite Gl;exact Hp).
assert (Slots:forall off w,leaf_table_slot s tab off w -> leaf_table_slot st0 tab off w) by (unfold leaf_table_slot,gas_cell;intros;rewrite Mem,Dom;assumption).
assert (Lu:apart_insertion_layout st0 tab keys nodes order pos size stride cap) by (unfold apart_insertion_layout,leaf_table_slot,gas_cell in *;rewrite Dom,Mem;exact Layout).
assert (Lo:scratch_room st0 tab heap cap)by(unfold scratch_room,leaf_table_slot,gas_cell in *;rewrite Mem,Dom;exact Low).
assert(Li:linked_nodes st0 nodes (n2w size*n2w 8)%w (fun i=>0<w2n i<w2n idx) tag)by
(unfold linked_nodes,valid_field,Qba.node_link in *;rewrite Mem,Dom;exact Link).
pose proof(branch_credit st0 last ret h1 (655+96*copy_units size) cmp rate
(fun u n=>Qcsc.scratch_publish_credit st0 u tab heap idx size stride cap ret n rate Rate Map Ts Hu Hp0 Lo Lim (Slots _ _ Len) (proj1 Small) (proj1(proj2 Small)) (proj1 Fits) (proj2 Fits))
(fun u n Run Work=>step_occupied_credit st0 u tab heap idx size stride keys nodes order pos cap root value ret n cmp tag Li Live Num Map Ts Vs Len0 (proj2(proj2 Small)) (Slots _ _ Root) Hu Hp0 Lo Lim Min Next Pos Cap Wide Lu Cmp Run Work rate Rate) End H1) as Branch.
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
rewrite R1,R2,R3,R4,<-Same;change (5+(5+(3+(j+(5+h1))))+rate*room last<=price+rate*room st0);lia.
Qed.
End Qc6M.

Module QdL4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import alignment.

Import QcY.
Import QS3 QTB QhM Qba.
Import Qad Q4t Qae Qgy Qi1 QTv Qfj Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY QsS Qa6 QZ Qkl QaT QaB QN QT QuZ Qlr QQ Q1W QfX Qdw.
Import Parameters SourceSemantics.
Import Qj2 Qji Q4I QjP QcS Qa0 Q5i.

Import Q3m QFy Q39 Q2G QHO QSI QSY Q3r Qpu QqK Q4N Qrc Qba QD7 QcS QQ Qdt Q4s Q0Z QEX QBD QrC QGj Qac Q49 QIk QkD QpA Q4O.
Import QPB QMl QjB QaN QTu Qcf QsS QTv Qsk QiK QGf Qab QCa Qsz QCP.
Import SourceAllocation.

Import QfZ Qfj Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ.

Import QjP.


Import Qsy.
Import QCe.

Import Q0J.
Import QsL.


Import Qbok.

Import Qa7W.
Import Qh7 QbxF.
Import QbOv Qbe2 Qa3W QaSy.
Import Qdw QbUi QbBl Qb0r QD7 QZ Qa6 QSY QSI Qam Qsk QbbA Q2G QFy Qrc Q3r QqK Q4N QsS Q0Z QGj Q49 QIk Q4O QTu Qcf Qau.
Import Qa1 QR9 QcG QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Import QbET Q1W.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaA3 QMG QfX Qba.
Import QrC Qpu Qas8 QcE QcS Qad QaD Qat QaC QaM Qac.
Import QRA QlB Qae Qaj Qft Qkl QY.
Import QaEW QkD QanP QdG Qm4 Qjt QgT.

Import Qcsb.
Import Q4s QMl QPB QaUg QbqL.

Import QEX Qdt Qhf QpA Qi1 Qgy Qj2.
Import Qa3L Qa7R Qblu QxF QvP QqM.
Import QbqM QbcV QbA2 QHO QtT QDu.
Import QgF Qq1 QcgE QcgF.

Import QbqM QbcV QbA2 Qb6Q QHO QtT QDu.
Import Qcsc QaN.
Import QcgE QcgF Qc6M.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Lemma decl_frame {F} key sh e q (s t:state 64 F) out k :
evaluate(Dec key sh e q,s)=(Some(panSem.Return out),t) -> source_work statement_steps (Dec key sh e q) s=Some k ->
exists v u j,eval s e=Some v /\ evaluate(q,set_var key v s)=(Some(panSem.Return out),u) /\
source_work statement_steps q (set_var key v s)=Some j /\ state_frame t=state_frame u /\ k=1+operand_steps e+j.
Proof.
intros E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite source_work_unfold in W;cbn [work_layer] in W.
destruct (eval s e) as [v|];[|discriminate E];destruct (bool_decide _);[|discriminate E].
set (entry:=set_locals _ s) in *;rewrite <-source_work_unfold in W.
destruct (source_work_total statement_steps q entry) as (j & J);rewrite J in W.
destruct (evaluate(q,entry)) as [r u] eqn:R;injection E as -> <-;injection W as <-.
exists v,u,j;auto.
Qed.
Lemma bind_frame {F} key sh f es q (s t:state 64 F) out k :
evaluate(DecCall key sh f es q,s)=(Some(panSem.Return out),t) ->
source_work statement_steps (DecCall key sh f es q) s=Some k ->
exists vs b ls rt val z u j h,extra.OPT_MMAP(eval s) es=Some vs /\ lookup_code(code s) f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls (dec_clock s))=(Some(panSem.Return val),z) /\ source_work statement_steps b (set_locals ls (dec_clock s))=Some j /\
let cont:=set_var key val (set_locals(locals s) z) in
evaluate(q,cont)=(Some(panSem.Return out),u) /\ source_work statement_steps q cont=Some h /\
state_frame t=state_frame u /\ k=statement_steps(DecCall key sh f es q)+(j+h).
Proof.
intros E W;rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E].
destruct (clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
set (entry:=set_locals ls (dec_clock s)) in *.
destruct (evaluate(b,entry)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct (_ && _)%bool;[|discriminate E].
lazymatch type of E with context[evaluate(q,?st)]=>set (cont:=st) in * end.
destruct (evaluate(q,cont)) as [o u] eqn:Q;injection E as -> <-.
destruct (source_work_total statement_steps b entry) as (j & J);rewrite J in W.
destruct (source_work_total statement_steps q cont) as (h & H);rewrite H in W;injection W as <-.
exists vs,b,ls,rt,v,z,u,j,h;repeat split;assumption.
Qed.
 
Theorem populated_split {F}(s t:state 64 F)(tab keys nodes ord pos next root b:word 64) tag size stride cap value ret k rate p:
apart_insertion_layout s tab keys nodes ord pos size stride cap ->
(size=20 \/size=52) ->cap<134217728 ->
linked_nodes s nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n next)tag ->0<w2n root<w2n next ->
leaf_table_slot s tab 56 root ->
mapped s ->has_heap s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
(forall (st fin:state 64 F) f g d,state_frame st=state_frame s ->has_word st(strlit "t")tab ->FLOOKUP(locals st)(strlit "value")=Some(Val value) ->
w2n d<size*8 ->evaluate(insertion_setup insertion_allocations,set_clock g(set_var(strlit "d")(ValWord d)(set_clock f(set_var(strlit "eq")(ValWord(n2w 0))st))))=(Some(panSem.Return ret),fin) ->
gas_cell fin tab 64=panSem.Word(next+n2w 1+n2w 1)%w) ->
compare_length_price size=Some p ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps (function_body guestFn_htab_set) s=Some k ->
k+rate*room t<=122+p+43*w2n next+rate*room s \/gas_cell t tab 64=panSem.Word(next+n2w 1+n2w 1)%w.
Proof.
intros Layout Sz Cap Link Rr Root M Hs T K V Grow Price E W.
assert(Live:root=n2w 0 \/0<w2n root<w2n next)by(right;exact Rr).
assert(Num:0<w2n next)by lia.
pose proof Layout as (_ & _ & _ & Width & _ & _ & Len & _).
assert (Small:cap<dimword 64 /\ size+32<dimword 64 /\ size*8<dimword 64) by (change (dimword 64) with 18446744073709551616;lia).
destruct (decl_frame _ _ _ _ _ _ _ _ E W) as (len & u & a & Read & Body & A & R1 & ->).
change (eval s (table_arg 0)=Some len) in Read;rewrite (header_read_at s tab 0 _ T (proj1 Len) (proj2 Len)) in Read;injection Read as <-.
destruct (decl_frame _ _ _ _ _ _ _ _ Body A) as (v & mid & bw & RV & B & J & R2 & ->).
lazymatch type of B with evaluate(_,?st)=_=>set (before:=st) in * end.
assert (Tb:has_word before (strlit "t") tab) by (unfold before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct (bind_frame _ _ _ _ _ _ _ _ _ B J) as (vs & body & ls & sh & val & z & u2 & j & h & Args & L & Call & Cost & Tail & H & R3 & ->).
cbn [extra.OPT_MMAP eval] in Args;rewrite Tb in Args;destruct (FLOOKUP(locals before)(strlit "key"));try discriminate Args;injection Args as <-.
assert (Fn:FLOOKUP guest_table (strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(function_body guestFn_htab_find_leaf,One))) by (vm_compute;reflexivity).
unfold lookup_code in L;change (code before) with (code s) in L;rewrite (proj1 M),Fn in L;destruct (_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set (entry:=st) in * end.
assert (PriceJ:j<=(67+43*w2n next)).
{ pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
pose proof(lookup_ticks entry z tab (n2w size) nodes root next tag val ltac:(reflexivity) Len Ns Root Link Live Num Call)as Tick.
pose proof(local_price _ (1+w2n next) _ entry z _ _ (leaf_ticks_price _) Tick Call Cost);lia. }
pose proof(leaf_preserves_frame entry z _ (proj1 M) Call) as Frame.
destruct (decl_frame _ _ _ _ _ _ _ _ Tail H) as (keyptr & last & h1 & KR & End & H1 & R4 & ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q) in * end.
lazymatch type of End with evaluate(_,?st)=_=>set (st0:=st) in * end.
assert (Mem:memory st0=memory s) by exact(f_equal (@memory 64 F) Frame).
assert (Dom:memaddrs st0=memaddrs s) by exact(f_equal (@memaddrs 64 F) Frame).
assert (Gl:globals st0=globals s) by exact(f_equal (@globals 64 F) Frame).
assert (Map:mapped st0) by exact(mapped_preserved _ entry _ _ Call M).
assert (Ts:has_word st0 (strlit "t") tab) by (unfold st0,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert (Vs:FLOOKUP(locals st0)(strlit "value")=Some(Val value)) by (unfold st0,before;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert (Len0:has_word st0 (strlit "klen") (n2w size)) by (unfold st0,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Hs0:has_heap st0) by(destruct Hs as(lo & hp & Hp & Rest);exists lo,hp;split;[unfold heap_ptr_at in *;rewrite Gl;exact Hp|exact Rest]).
pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
assert(NZ:forall i:word 64,0<w2n i<w2n next ->i<>n2w 0)by(intros i Li Eq;subst;change(w2n(n2w 0:word 64))with 0 in Li;lia).
destruct(lookup_linked_result entry z tab (n2w size) nodes root (fun i:word 64=>0<w2n i<w2n next) tag val eq_refl Len Ns Root Link Rr Call) as (leaf & Lval & Valid & Tag).
assert(Lf:has_word st0(strlit "leaf")leaf) by(subst val;unfold st0,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Kb:has_word st0(strlit "key")b) by(unfold st0,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
assert(Split:exists h2,h1=6+h2 /\evaluate(set_comparison,st0)=(Some(panSem.Return ret),last) /\source_work statement_steps set_comparison st0=Some h2).
{ change(evaluate(Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison,st0)=(Some(panSem.Return ret),last)) in End.
change(source_work statement_steps (Seq(If zero_leaf_guard first_insert_arm panLang.Skip)set_comparison) st0=Some h1) in H1.
rewrite evaluate_eqn in End;cbn [evaluate_body] in End;rewrite fix_clock_evaluate,(evaluate_eqn (If _ _ _)) in End;cbn [evaluate_body] in End.
rewrite source_work_unfold in H1;cbn [work_layer] in H1;rewrite (evaluate_eqn (If _ _ _)) in H1;cbn [evaluate_body] in H1.
assert(G:eval st0 zero_leaf_guard=Some(ValWord(if bool_decide(leaf=n2w 0)then n2w 1 else n2w 0))).
{ unfold zero_leaf_guard;cbn [eval];rewrite Lf;reflexivity. }
rewrite G in End,H1;destruct(bool_decide(leaf=n2w 0))eqn:Z.
{ apply bool_decide_spec in Z;exfalso;exact(NZ leaf Valid Z). }
unfold ValWord in End,H1;cbn iota beta in End,H1.
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End,H1;cbn iota in End,H1.
rewrite (evaluate_eqn panLang.Skip) in End,H1;cbn [evaluate_body] in End,H1.
rewrite <-source_work_unfold in H1;destruct (source_work_total statement_steps set_comparison st0) as (h2 & H2);rewrite H2 in H1;injection H1 as <-.
exists h2;split;[change(1+(5+h2)=6+h2);lia|split;[exact End|exact H2]]. }
assert(Rt:room t=room last)by(change(room(state_frame t)=room(state_frame last));rewrite R1,R2,R3,R4;reflexivity).
destruct Split as(h2 & -> & Cmp & H2).
assert(Adr:exists a,eval st0 existing_key_address=Some(ValWord a)).
{ pose proof Layout as(_ & _ & _ & _ & _ & _ & _ & Str & Ks & _).
assert(Tl:has_word lookup_end(strlit "t")tab) by(unfold lookup_end,before,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:leaf_table_slot lookup_end tab 32 keys) by(change(leaf_table_slot(state_frame z)tab 32 keys);rewrite Frame;exact Ks).
assert(T1:has_word (set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab) by(apply bind_other;[discriminate|exact T]).
change(eval lookup_end(table_arg 32)=Some keyptr) in KR;rewrite(header_read_at _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot)) in KR;injection KR as <-.
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(table_arg 8)=Some v) in RV.
rewrite(header_read_at _ _ _ _ T1 (proj1 Str)(proj2 Str)) in RV;injection RV as <-.
exists(keys+leaf*n2w stride)%w;subst val.
unfold existing_key_address,st0,lookup_end,before;cbn [eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(keys+leaf*n2w stride)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct Adr as(a & Adr).
assert(Same:room st0=room s)by(unfold room;rewrite Gl;reflexivity).
destruct(split_compare st0 last a b size p ret h2 rate Hs0 Map Kb Adr Len0 Sz Price Cmp H2) as [Low|(f & u3 & h & _ & _ & Fr & _ & g & d & fin & Dsm & New & Fr2)].
- left;rewrite Rt,<-Same;change (5+(5+(3+(j+(5+(6+h2)))))+rate*room last<=122+p+43*w2n next+rate*room st0);lia.
- right;change(gas_cell(state_frame t)tab 64=panSem.Word(next+n2w 1+n2w 1)%w);rewrite R1,R2,R3,R4,Fr,Fr2.
exact(Grow st0 fin f g d ltac:(exact Frame) Ts Vs Dsm New).
Qed.
End QdL4.

Module QcI7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Import QkD QgB QY QaC Qcs.
Import asm.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import alignment.

Import QcY.
Import QS3 QTB QhM Qba.
Import Qad Q4t Qae Qgy Qi1 QTv Qfj Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY QsS Qa6 QZ Qkl QaT QaB QN QT QuZ Qlr QQ Q1W QfX Qdw.
Import Parameters SourceSemantics.
Import Qj2 Qji Q4I QjP QcS Qa0 Q5i.

Import Q3m QFy Q39 Q2G QHO QSI QSY Q3r Qpu QqK Q4N Qrc Qba QD7 QcS QQ Qdt Q4s Q0Z QEX QBD QrC QGj Qac Q49 QIk QkD QpA Q4O.
Import QPB QMl QjB QaN QTu Qcf QsS QTv Qsk QiK QGf Qab QCa Qsz QCP.
Import SourceAllocation.

Import QfZ Qfj Qa0 Qaq QcP Qha Qa8.
Import Qji QgZ.

Import QjP.


Import Qsy.
Import QCe.

Import Q0J.
Import QsL.


Import Qbok.

Import Qa7W.
Import Qh7 QbxF.
Import QbOv Qbe2 Qa3W QaSy.
Import Qdw QbUi QbBl Qb0r QD7 QZ Qa6 QSY QSI Qam Qsk QbbA Q2G QFy Qrc Q3r QqK Q4N QsS Q0Z QGj Q49 QIk Q4O QTu Qcf Qau.
Import Qa1 QR9 QcG QQ Qhx QaF QaO QT QU QtU Qxo QaB QN QTs QaI Qf4.
Import QbET Q1W.
Import QgB QBD Qyi QbB QaT QdQ.
Import QaA3 QMG QfX Qba.
Import QrC Qpu Qas8 QcE QcS Qad QaD Qat QaC QaM Qac.
Import QRA QlB Qae Qaj Qft Qkl QY.
Import QaEW QkD QanP QdG Qm4 Qjt QgT.

Import Qcsb.
Import Q4s QMl QPB QaUg QbqL.

Import QEX Qdt Qhf QpA Qi1 Qgy Qj2.
Import Qa3L Qa7R Qblu QxF QvP QqM.
Import QbqM QbcV QbA2 QHO QtT QDu.
Import QgF Qq1 QcgE QcgF.

Import QbqM QbcV QbA2 Qb6Q QHO QtT QDu.
Import Qcsc QaN.
Import QcgE QcgF Qc6M QdL4.
Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Definition step_base:N:=16077.
Definition step_costs (n m c:N):=
(c<=step_base+43*n /\(m=n \/m=n+2 \/(n=1 /\m=2))) \/(c<=step_base+89*n /\m=n+2).
Definition table_size {F}(s:state 64 F)(tab:word 64)(n:N):=exists w,gas_cell s tab 64=panSem.Word w /\w2n w=n.
Lemma table_size_unique {F}(s:state 64 F) tab n m:table_size s tab n ->table_size s tab m ->n=m.
Proof. intros(a & A & <-)(b & B & <-);rewrite A in B;injection B as ->;reflexivity. Qed.
Lemma step_fees size n:size=20 \/size=52 ->exists p q,step_set_fee n size=Some p /\p<=15988+89*n /\compare_length_price size=Some q /\122+q<=step_base.
Proof.
assert(A:first_difference_price 20=Some 4591)by(vm_compute;reflexivity).
assert(B:first_difference_price 52=Some 11919)by(vm_compute;reflexivity).
assert(C:compare_length_price 20=Some 1075)by(vm_compute;reflexivity).
assert(D:compare_length_price 52=Some 1587)by(vm_compute;reflexivity).
intros[->| ->];unfold step_set_fee,step_compare_fee,step_insert_fee,set_compare_price;[rewrite A,C|rewrite B,D];cbn [option_map];
do 2 eexists;(split;[reflexivity|split;[unfold step_walk;change(copy_units 20) with ltac:(let x:=eval vm_compute in (copy_units 20) in exact x);change(copy_units 52) with ltac:(let x:=eval vm_compute in (copy_units 52) in exact x);lia|split;[reflexivity|vm_compute;discriminate]]]).
Qed.
Lemma ready_size {F}(s:state 64 F) tab ks ns os c size stride:deletion_ready s tab ks ns os c size stride ->c<=4194304 ->
exists n,table_size s tab n /\0<n<=4194304.
Proof.
intros(keys & nodes & ord & pos & next & root & tag & cap & (_ & Head & Lay & _) & _ & _ & Shape & Next & _ & _ & _ & _ & _ & Sizes & _ & _ & _ & Place) Origin.
exists(w2n next);split;[exists next;split;[exact(proj2(Head 64 _(or_intror(or_introl eq_refl))))|reflexivity]|].
split;[destruct Shape as[(A & _)|(A & _)];lia|].
destruct Place as[(_ & _ & _ & Eq & _)|(A & B & C & h & _ & U & L)].
- lia.
- assert(S20:20<=stride) by(pose proof Lay as(_ & _ & _ & Wid & _);clear -Sizes Wid;destruct Sizes as[-> | ->];lia).
pose proof(N.mul_le_mono_l _ _ (cap+1) S20)as Mul.
change(2701131776<=w2n keys)in A;change(w2n h<=2952790016)in L;clear -A B C U L Mul Next;lia.
Qed.
Theorem deletion_step_cost {F}(s t:state 64 F) tab okeys onodes oord b ocap size stride value ret k rate n:
ocap<=4194304 ->deletion_ready s tab okeys onodes oord ocap size stride ->table_size s tab n ->
mapped s ->has_word s(strlit "t")tab ->has_word s(strlit "key")b ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->96<=rate ->
evaluate(function_body guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
source_work statement_steps(function_body guestFn_htab_set)s=Some k ->
exists m c,table_size t tab m /\step_costs n m c /\k+rate*room t<=c+rate*room s.
Proof.
intros Origin Ready Size M T K V Rate Run W.
pose proof(ready_size _ _ _ _ _ _ _ _ Ready Origin)as(n1 & Size1 & Num);rewrite(table_size_unique _ _ _ _ Size1 Size)in Num;clear Size1 n1.
destruct Ready as(keys & nodes & ord & pos & next & root & tag & cap & Post & KN & Mapped & Shape & Nc & Ev & C2 & Cb & Sb & Bsz & Width & An & Hi & Floor & Place).
pose proof Post as(O & Head & Lay & Rs).
pose proof(proj2(Head 64 _(or_intror(or_introl eq_refl))))as Cell.
assert(Sn:table_size s tab(w2n next))by(exists next;auto).
pose proof(table_size_unique _ _ _ _ Size Sn)as ->;clear Sn Size.
pose proof Lay as Lay0;destruct Lay0 as((End & _ & _ & Apart & _) & _ & _ & _ & _ & _ & _ & _ & _ & Ns & _).
destruct(fits_of_bounds cap stride Cb Sb)as(Fit & Large).
assert(Small:cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Small2:2*cap<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct Floor as(hp & Hpg & Lo & Up).
assert(Heap:has_heap s)by(exists 0,hp;split;[exact Hpg|lia]).
assert(PlaceX:(w2n heap_limit<=w2n nodes /\w2n nodes+(cap+1)*32<=dimword 64) \/w2n nodes+(cap+1)*32<=w2n hp).
{ destruct Place as[(_ & _ & _ & _ & P1 & P2)|(_ & _ & NO & (hp2 & Hpg2 & L2 & _))];[left;exact(conj P1 P2)|right].
rewrite Hpg in Hpg2;injection Hpg2 as <-;lia. }
assert(Room:scratch_room s tab hp cap).
{ split;[exact Hi|split;[exact End|exists nodes;split;[exact Ns|split;[exact An|split;[exact Apart|]]]]].
destruct PlaceX as[P|P];[left;exact P|right;lia]. }
assert(Pos:w2n pos<cap)by(clear -Shape C2 Nc;destruct Shape as[(_ & _ & Z)|(_ & N)];lia).
destruct(step_fees size(w2n next)Width)as(p & q & P & Pb & Q & Qb).
assert(Live:root=n2w 0 \/0<w2n root<w2n next)by(destruct Shape as[(_ & A & _)|(A & _)];auto).
pose proof(step_set_credit s t tab hp next size stride keys nodes ord pos cap root value ret k p tag O Live Num M T V Rs Head Hpg Room Up C2 Nc Pos Cb Sb Lay P Run W rate Rate)as High.
assert(After:forall w,(gas_cell t tab 64=panSem.Word w) ->table_size t tab(w2n w))by(intros w G;exists w;auto).
assert(Next2:w2n next+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(Two:w2n(next+n2w 1+n2w 1)%w=w2n next+2).
{ rewrite plus_one_word with(n:=dimword 64);try rewrite plus_one_word with(n:=dimword 64);lia. }
destruct Shape as[(N1 & -> & P0)|(Rr & Np)].
- destruct(empty_set_post s t tab next size stride keys nodes ord pos cap value ret M T V(proj2 Rs) Head ltac:(lia) Pos Lay Run)as(_ & (_ & Ht & _)).
exists(w2n(next+n2w 1)%w),p;split;[apply After;exact(proj2(Ht 64 _(or_intror(or_introl eq_refl))))|].
split;[left;unfold step_base;rewrite plus_one_word with(n:=dimword 64);lia|exact High].
- assert(Grow:w2n next<cap \/w2n next=cap)by lia.
assert(Keep:gas_cell t tab 64=panSem.Word next \/gas_cell t tab 64=panSem.Word(next+n2w 1+n2w 1)%w).
{ destruct Grow as[Lt|Eq].
- destruct(populated_set_post s t tab keys nodes ord pos next root b(fun i=>0<w2n i<w2n next)tag size stride cap value ret Lay Head KN Mapped ltac:(lia) Pos Small Bsz Width
ltac:(intros i L;exact L) O Rr Rs M T K V Run)as(_ & [(_ & Ht & _)|(bit & root' & _ & _ & (_ & Ht & _))]);
[left|right];exact(proj2(Ht 64 _(or_intror(or_introl eq_refl)))).
- destruct(populated_set_post_cross s t tab keys nodes ord pos next root b hp(fun i=>0<w2n i<w2n next)tag size stride cap value ret
Lay Head KN Mapped Eq ltac:(lia) Pos Small2 Bsz Width Hpg Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L) O Rr Rs M T K V Run)
as(_ & [(_ & Ht & _)|(bit & root' & ns & os & hp' & _ & _ & _ & (_ & Ht & _))]);
[left|right];exact(proj2(Ht 64 _(or_intror(or_introl eq_refl)))). }
assert(Two':gas_cell t tab 64=panSem.Word(next+n2w 1+n2w 1)%w ->exists m c,table_size t tab m /\step_costs(w2n next)m c /\k+rate*room t<=c+rate*room s).
{ intros G;exists(w2n next+2),p;split;[rewrite <-Two;apply After;exact G|split;[right;unfold step_base;lia|exact High]]. }
destruct(populated_split s t tab keys nodes ord pos next root b tag size stride cap value ret k rate q Lay Width Cb O Rr Rs M Heap T K V)as[Low|G];[|exact Q|exact Run|exact W| |exact(Two' G)].
+ intros st fin f g d Fr Tst Vst Dsm New.
assert(L0:apart_insertion_layout st tab keys nodes ord pos size stride cap)by(change(apart_insertion_layout(state_frame st)tab keys nodes ord pos size stride cap);rewrite Fr;exact Lay).
assert(H0:node_header st tab(n2w 0)next cap stride)by(change(node_header(state_frame st)tab(n2w 0)next cap stride);rewrite Fr;exact Head).
assert(M0:forall i k,w2n i<=cap ->List.In k[0;8;16;24] ->memaddrs st(node_field_word nodes i(n2w k)))by(intros i k0 Bi In;change(memaddrs(state_frame st)(node_field_word nodes i(n2w k0)));rewrite Fr;exact(Mapped i k0 Bi In)).
assert(O0:linked_nodes st nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n next)tag)by(change(linked_nodes(state_frame st)nodes(n2w size*n2w 8)%w(fun i=>0<w2n i<w2n next)tag);rewrite Fr;exact O).
assert(R0:leaf_table_slot st tab 56 root)by(change(leaf_table_slot(state_frame st)tab 56 root);rewrite Fr;exact Rs).
assert(Mm:mapped st)by(change(mapped(state_frame st));rewrite Fr;exact M).
destruct Grow as[Lt|Eq].
* exact(next_after_pair st fin tab keys nodes ord pos next root d _ tag size stride cap value ret f g L0 H0 KN M0 ltac:(lia) Pos Small Bsz ltac:(intros i L;exact L) O0 Rr R0 Mm Tst Vst Dsm New).
* exact(next_after_cross st fin tab keys nodes ord pos next root d hp _ tag size stride cap value ret f g L0 H0 KN M0 Eq ltac:(lia) Pos Small2 Bsz
ltac:(change(heap_ptr_at(state_frame st)hp);rewrite Fr;exact Hpg) Lo Up Hi An PlaceX Fit Large ltac:(intros i L;exact L) O0 Rr R0 Mm Tst Vst Dsm New).
+ destruct Keep as[G|G];[|exact(Two' G)].
exists(w2n next),(122+q+43*w2n next);split;[apply After;exact G|split;[left;split;[lia|left;reflexivity]|exact Low]].
Qed.
End QcI7.

Module Qc6N.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import QbB QJ QxF QvP.
Open Scope N_scope.
Import Lia ZArith.
Local Opaque evaluate guest_table.
 
Theorem paid_potential {F} C root (start:state 64 F) g body (inv:state 64 F ->N ->Prop) terminal:0<statement_steps(While g body) ->returns_paid C root start body terminal ->
(forall s V v r u k,reached root start (While g body) s ->mapped s ->has_heap s ->inv s V ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(body,dec_clock s)=(r,u) ->(r=None \/r=Some panSem.Continue) ->source_work statement_steps body(dec_clock s)=Some k ->
exists W,inv u W /\statement_steps(While g body)+k+C*room u+W<=V+C*room s) ->
forall n s V,V+C*room s<=n ->reached root start (While g body) s ->mapped s ->has_heap s ->inv s V ->
paid_at C s (While g body) (terminal+statement_steps(While g body)+V).
Proof.
intros S1 Pay step;induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s V Le Re M H I r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
pose proof(evaluate_eqn (While g body) s)as E0;rewrite E in E0;cbn [evaluate_body] in E0;rewrite fix_clock_evaluate in E0.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;injection E0 as -> ->;split;[cbn [owed resumes];lia|discriminate]].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn [negb andb] in E0,W;[injection W as <-;injection E0 as -> ->;split;[cbn [owed resumes];lia|intros _;exact H]|].
destruct(clock s=?0)eqn:K;[injection E0 as -> ->;contradiction|apply N.eqb_neq in K].
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
cbn [negb andb] in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E0 as -> _;contradiction).
destruct(source_work_total statement_steps body(dec_clock s))as[j J].
destruct(Pay (dec_clock s) (reached_child _ _ _ _ _ _ Re (while_body_run g body s v G Nz K)) M H _ _ _ B nt J)as(X & Y);change(room(dec_clock s))with(room s)in X.
assert(Next:(res=None \/res=Some panSem.Continue) ->exists W',inv u W' /\statement_steps(While g body)+j+C*room u+W'<=V+C*room s)
by(intros Go;exact(step s V v res u j Re M H I G Nz ltac:(lia) B Go J)).
rewrite <-source_work_unfold,J in W.
destruct res as[res|];[destruct res|];cbn [repeats_loop] in W;cbn [owed resumes] in X;
try solve[injection W as <-;injection E0 as -> ->;split;[cbn [owed resumes];lia|first[discriminate|intros _;exact(Y eq_refl)]]].
all:destruct(Next ltac:(auto))as(W' & Iu & Drop);
destruct(source_work_total statement_steps(While g body)u)as[h Hw];
destruct(IH (W'+C*room u) ltac:(lia) u W' ltac:(lia) (reached_child _ _ _ _ _ _ Re (while_next_run g body s v _ u G Nz K B ltac:(auto))) (mapped_preserved _ _ _ _ B M) (Y eq_refl) Iu _ _ _ (eq_sym E0) good Hw)as(X2 & Y2);
rewrite Hw in W;injection W as <-;split;[lia|exact Y2].
Qed.
 
Definition rest_four (M r n:N):N:=
if 2*r<=?M-n then 356*(n*r+r*r) else 89*(M-n)*(2*n+(M-n))+86*M*(2*r-(M-n)).
Lemma rest_low M r n:n<=M ->172*n+rest_four M r n<=rest_four M (r+1) n.
Proof.
intros L;unfold rest_four;remember(M-n)as d eqn:D;assert(EM:M=n+d)by lia;clear D L;subst M.
destruct(N.leb_spec(2*r)d);destruct(N.leb_spec(2*(r+1))d);try lia.
assert(C:d=2*r \/d=2*r+1)by lia;destruct C as[-> | ->];
[replace(2*(r+1)-2*r)with 2 by lia|replace(2*(r+1)-(2*r+1))with 1 by lia];lia.
Qed.
Lemma rest_high M r n:n+2<=M ->356*n+rest_four M r (n+2)<=rest_four M (r+1) n.
Proof.
intros L;unfold rest_four;remember(M-(n+2))as e eqn:D;assert(EM:M=n+2+e)by lia;clear D L;subst M.
replace(n+2+e-n)with(e+2)by lia.
destruct(N.leb_spec(2*r)e);destruct(N.leb_spec(2*(r+1))(e+2));try lia.
Qed.
Lemma rest_first M r:2<=M ->172+rest_four M r 2<=rest_four M (r+1) 1.
Proof.
intros L;unfold rest_four;remember(M-2)as e eqn:D;assert(EM:M=2+e)by lia;clear D L;subst M.
replace(2+e-1)with(e+1)by lia.
destruct(N.leb_spec(2*r)e);destruct(N.leb_spec(2*(r+1))(e+1));try lia.
- assert(e=2*r)as ->by lia;replace(2*(r+1)-(2*r+1))with 1 by lia;lia.
Qed.
Lemma rest_bound M r n:n<=M ->2*r<=M ->356*rest_four M r n<=39080*(M*M).
Proof.
intros L R;unfold rest_four;remember(M-n)as d eqn:D;assert(EM:M=n+d)by lia;clear D L;subst M.
destruct(N.leb_spec(2*r)d)as[A|A].
- assert(P:4*(n*r+r*r)<=2*n*d+d*d).
{ pose proof(N.mul_le_mono _ _ _ _ A A);pose proof(N.mul_le_mono_l _ _ (2*n) A);lia. }
lia.
- assert(B:2*r-d<=n)by lia;pose proof(N.mul_le_mono_l _ _ (86*(n+d)) B)as C.
assert(Q:356*86*(n+d)*n<=31684*(n*n)+7396*((n+d)*(n+d))).
{ apply N2Z.inj_le;rewrite ?N2Z.inj_add,?N2Z.inj_mul,?N2Z.inj_add;pose proof(Z.square_nonneg(178*Z.of_N n-86*(Z.of_N n+Z.of_N d)));lia. }
remember(86*(n+d)*(2*r-d))as w;lia.
Qed.
End Qc6N.

Module Qcsu.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaT Qaj QY Qmy Qi4 Qau QhG Qa1 Qdj QaI QaC QQ Qm4.
Import Q3n Qd0 QaM Qa0 QcR.
Import QaZi QaB Qg4 Qdg QGf QwP.
Import Parameters.
Import Qcz Qa2A QaZ7 Qlr Qar QcO QxF QvP QgT QaF QaO QJ.
Import QtT QiK.
Import QdG QqM.
Import QdQ Qcs QbgN QaIl QadR QcG Qyi Qf4.
Import lemmas.
Import Qda QaB QT QN QU Qaj Qdj Qaq Qac QaT Qat Qhx Qft QaM.
Import QkD QgB QY QaC Qcs.
Import QGc QoE QaI Qhz.
Import QGF Qgu.
Import Qdw.
Import Qba.
Import QH6.
Import QDu QQ QcG QbB QaF QaO QfG.
Import QuX QJ QGX.
Import alignment.

Import QcY.
Import QS3 QTB QhM Qba.
Import Qad Q4t Qae Qgy Qi1 QTv Qfj Qa8 QaC QaI Qaj QU Qau Qaq QcP Qha QaD Qam QY QsS Qa6 QZ Qkl QaT QaB QN QT QuZ Qlr QQ Q1W QfX Qdw.
Import Parameters SourceSemantics.
Import Qj2 Qji Q4I QjP QcS Qa0 Q5i.

Import Q3m QFy Q39 Q2G QHO QSI QSY Q3r Qpu QqK Q4N Qrc Qba QD7 QcS QQ Qdt Q4s Q0Z QEX QBD QrC QGj Qac Q49 QIk QkD QpA Q4O.
Import QPB QMl QjB QaN QTu Qcf QsS QTv Qsk QiK QGf Qab QCa Qsz QCP.
Import SourceAllocation.
Import QtT QcI7 QkD.
Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Section Row.
Context {F:Type} (start:state 64 F) (tab ks ns os:word 64) (c size stride rate:N).
Local Abbreviation root:=(function_body guestFn_htab_union_into).
Hypothesis Code:code start=guest_table.
Hypothesis Dst:has_word start(strlit "dst")tab.
Hypothesis Origin:c<=4194304.
Hypothesis Rate:96<=rate.
Definition holds (s:state 64 F) n:=deletion_ready s tab ks ns os c size stride /\table_size s tab n.
Lemma holds_frame s t n:state_frame t=state_frame s ->holds s n ->holds t n.
Proof. intros E H;change(holds(state_frame t)n);rewrite E;exact H. Qed.
Definition moves (fee:N)(s t:state 64 F)(n k:N):=
exists m p,holds t m /\step_costs n m p /\k+rate*room t<=p+fee+rate*room s.
Theorem write_moves s t k n:holds s n ->reached root start union_write_site s ->mapped s ->
evaluate(union_write_site,s)=(None,t) ->source_work statement_steps union_write_site s=Some k ->moves 10 s t n k.
Proof.
intros [Ready Size] At M Run Work.
destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & b & ls & rt & rv & z & Args & Look & Exec & _ & ->).
rewrite(proj1 M)in Look;lookup_merge_table_body Look (function_body guestFn_htab_set).
assert(Entry:QJ.entry_call s(strlit "htab_set")union_args(function_body guestFn_htab_set)ls rt).
{ exists vs;split;[exact Args|rewrite(proj1 M);exact(conj Look(returned_discard_has_clock _ _ _ _ Run))]. }
set(en:=set_locals ls(dec_clock s)) in *.
destruct(union_setter_arguments start en tab Code Dst (reached_child _ _ _ _ _ _ At (called_run _ _ _ _ _ _ _ Entry))) as(caller & key & val & _ & T & K & V & _).
destruct(source_work_total statement_steps (function_body guestFn_htab_set)en)as(j & J).
destruct(deletion_step en z tab ks ns os key c size stride (Word val) rv Ready M T K V Exec)as(Ready' & _).
destruct(deletion_step_cost en z tab ks ns os key c size stride (Word val) rv j rate n Origin Ready Size M T K V Rate Exec J)as(m & p & Size' & Cost & Paid).
unfold union_write_site in Work;rewrite source_work_unfold in Work;cbn [work_layer]in Work;unfold call_work in Work.
rewrite Args,(proj1 M),Look in Work;fold en in Work;rewrite (proj2(N.eqb_neq _ _)(returned_discard_has_clock _ _ _ _ Run)),Exec,J in Work;injection Work as <-.
exists m,p;split;[exact(conj Ready' Size')|split;[exact Cost|]].
change (6+(j+0)+rate*room z<=p+10+rate*room en);lia.
Qed.
Lemma stays fee s t n k:state_frame t=state_frame s ->0<n ->holds s n ->k<=fee ->moves fee s t n k.
Proof.
intros E Z H K;exists n,0;split;[exact(holds_frame _ _ _ E H)|split;[left;split;[lia|left;reflexivity]|]].
replace(room t)with(room s)by(change(room(state_frame s)=room(state_frame t));rewrite E;reflexivity);lia.
Qed.
Lemma select_moves s t k n:0<n ->holds s n ->reached root start item_if s ->mapped s ->
evaluate(item_if,s)=(None,t) ->source_work statement_steps item_if s=Some k ->moves 15 s t n k.
Proof.
intros Z H A M E W;rewrite guard_shape in A,E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body]in E.
rewrite source_work_unfold in W;cbn [work_layer]in W.
destruct(eval s item_guard)as[[[w]| |]|]eqn:G;try discriminate E.
pose proof(reached_child _ _ _ _ _ _ A(branch_run _ union_write_site Skip s w G))as At.
destruct(negb _).
- rewrite <-source_work_unfold in W.
destruct(source_work_total statement_steps union_write_site s)as(j & J);rewrite J in W;injection W as <-.
destruct(write_moves s t j n H At M E J)as(m & p & H' & C & B);exists m,p;split;[exact H'|split;[exact C|]].
change(5+j+rate*room t<=p+15+rate*room s);lia.
- rewrite evaluate_eqn in E;injection E as <-;injection W as <-;apply stays;[reflexivity|exact Z|exact H|vm_compute;discriminate].
Qed.
Lemma item_moves s t k n:0<n ->holds s n ->reached root start item_seq s ->mapped s ->
evaluate(item_seq,s)=(None,t) ->source_work statement_steps item_seq s=Some k ->moves 20 s t n k.
Proof.
intros Z H A M E W;rewrite item_shape in A,E,W.
destruct(seq_done _ _ _ _ E)as(u & L & R).
rewrite source_work_unfold in W;cbn [work_layer]in W;rewrite L,<- !source_work_unfold in W.
destruct(source_work_total statement_steps item_if s)as(j & J).
destruct(source_work_total statement_steps item_advance u)as(h & Hw).
rewrite J,Hw in W;injection W as <-.
pose proof(mapped_preserved _ _ _ _ L M)as Mu.
destruct(select_moves s u j n Z H (reached_child _ _ _ _ _ _ A(seq_left_run _ _ _)) M L J)as(m & p & H' & C & B).
pose proof(normal_quote_sound no_prices empty_prices_sound item_advance 4 eq_refl u _ _ h Mu R ltac:(discriminate) Hw).
assert(Fr:state_frame t=state_frame u)by exact(@pure_frame F item_advance eq_refl u t _ (proj1 Mu) R).
exists m,p;split;[exact(holds_frame _ _ _ Fr H')|split;[exact C|]].
replace(room t)with(room u)by(change(room(state_frame u)=room(state_frame t));rewrite Fr;reflexivity).
change(1+(j+h)+rate*room u<=p+20+rate*room s);lia.
Qed.
Theorem row_moves s t k n:0<n ->holds s n ->reached root start item_binding s ->mapped s ->
evaluate(item_binding,s)=(None,t) ->source_work statement_steps item_binding s=Some k ->moves 76 s t n k.
Proof.
intros Z Hs At M E W;rewrite binding_shape in At,E,W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:A;[|discriminate E].
destruct (lookup_code _ _ _) as [[b [ls rt]]|] eqn:L;[|discriminate E].
destruct (clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E.
assert(Entry:QJ.entry_call s(strlit "htab_item")[Var Local(strlit "src");Var Local(strlit "i")] b ls rt).
{exists vs;split;[exact A|split;[exact L|now apply N.eqb_neq]]. }
rewrite(proj1 M)in L;lookup_merge_table_body L (function_body guestFn_htab_item).
set (entry:=set_locals ls (dec_clock s)) in *.
destruct (evaluate(_,entry)) as [[r|] z] eqn:B;[destruct r|];try discriminate E.
destruct (_ && _)%bool eqn:Shapes;[|discriminate E].
apply Bool.andb_true_iff in Shapes as(S1 & S2);apply bool_decide_spec in S1,S2.
lazymatch type of E with context[evaluate(item_seq,?st)]=>set (cont:=st) in * end.
destruct (evaluate(item_seq,cont)) as [o u] eqn:Q;injection E as -> <-.
destruct (source_work_total statement_steps (function_body guestFn_htab_item) entry) as (j & J);rewrite J in W.
destruct (source_work_total statement_steps item_seq cont) as (h & H);rewrite H in W;injection W as <-.
assert(C:reached root start item_seq cont)by(eapply reached_child;[exact At|eapply continuation_run;eassumption]).
assert(Fr:state_frame cont=state_frame s)by exact(@pure_frame F (function_body guestFn_htab_item) eq_refl entry z _ (proj1 M) B).
destruct(item_moves cont u h n Z (holds_frame _ _ _ Fr Hs) C (mapped_preserved _ _ _ _ B M) Q H)as(m & p & H' & Cs & Bd).
pose proof(normal_quote_sound no_prices empty_prices_sound (function_body guestFn_htab_item) 53 eq_refl entry _ _ j M B ltac:(discriminate) J).
exists m,p;split;[exact H'|split;[exact Cs|]].
replace(room s)with(room cont)by(change(room(state_frame cont)=room(state_frame s));rewrite Fr;reflexivity).
change(3+(j+h)+rate*room u<=p+76+rate*room cont);lia.
Qed.
End Row.
End Qcsu.

Module Qc6O.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaT Qaj QY Qmy Qi4 Qau QhG Qa1 Qdj QaI QaC QQ Qm4.
Import Q3n Qd0 QaM Qa0 QcR.
Import QaZi QaB Qg4 Qdg QGf QwP.
Import Parameters.
Import Qcz Qa2A QaZ7 Qlr Qar QcO QxF QvP QgT QaF QaO QJ.
Import QdG QqM.
Import QdQ Qcs QbgN QaIl QadR QcG Qyi Qf4.
Import lemmas.
Import Qb7f QL4 Qaih Qae.
Import alignment.
Import QNs QayX Qar QeL QcQ QjS QaX Qam QQ QG QJ Qaf QU Qae Qad QT QN Q0K QadY QaH QuG QGf QjN Qay Qlr Qa0k QbAt Qaq Qg4 QbX QAh Qdg.
Import Qb6N.
Import Qab Qac Qaa QtT QiK Qalh QQN.
Import Qb7f QcI7 Qc6N Qcsu.
Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Definition most_nodes:N:=4194304.
Definition union_rest (r n:N):N:=16157*r+rest_four most_nodes r n/4.
Lemma quarter a x y:4*a+x<=y ->a+x/4<=y/4.
Proof.
intros L;pose proof(N.Div0.div_le_mono _ _ 4 L)as D;rewrite N.mul_comm,N.div_add_l in D by discriminate;exact D.
Qed.
Lemma union_rest_step r n m p:0<n ->n<=most_nodes ->m<=most_nodes ->step_costs n m p ->80+p+union_rest r m<=union_rest (r+1) n.
Proof.
intros Z Ln Lm C;unfold union_rest,step_costs,step_base in *.
destruct C as[(C & [->|[->|(-> & ->)]])|(C & ->)].
- pose proof(quarter (43*n) _ _ ltac:(rewrite N.mul_assoc;exact(rest_low most_nodes r n Ln)));lia.
- pose proof(quarter (89*n) _ _ ltac:(rewrite N.mul_assoc;exact(rest_high most_nodes r n Lm)));lia.
- pose proof(quarter 43 _ _ (rest_first most_nodes r Lm));lia.
- pose proof(quarter (89*n) _ _ ltac:(rewrite N.mul_assoc;exact(rest_high most_nodes r n Lm)));lia.
Qed.
Definition most_rest:N:=16157*deletion_limit+39080*(most_nodes*most_nodes)/1424.
Lemma union_rest_bound r n:n<=most_nodes ->r<=deletion_limit ->union_rest r n<=most_rest.
Proof.
intros Ln Lr;unfold union_rest,most_rest.
assert(R:2*r<=most_nodes)by(unfold deletion_limit,most_nodes in *;lia).
pose proof(rest_bound most_nodes r n Ln R)as B.
assert(D:rest_four most_nodes r n/4<=39080*(most_nodes*most_nodes)/1424).
{ apply N.div_le_lower_bound;[discriminate|].
pose proof(N.Div0.mul_div_le(rest_four most_nodes r n)4);lia. }
lia.
Qed.
Section Loop.
Context {F:Type} (start:state 64 F) (tab ks ns os:word 64) (c size stride rate:N).
Local Abbreviation root:=(function_body guestFn_htab_union_into).
Hypothesis Code:code start=guest_table.
Hypothesis Dst:has_word start(strlit "dst")tab.
Hypothesis Origin:c<=4194304.
Hypothesis Rate:96<=rate.
Local Abbreviation ready:=(fun (s:state 64 F) n=>Qcsu.holds tab ks ns os c size stride s n).
Lemma ready_range s n:ready s n ->0<n<=most_nodes.
Proof.
intros [R S];destruct(ready_size _ _ _ _ _ _ _ _ R Origin)as(m & Sm & B);rewrite(table_size_unique _ _ _ _ S Sm);exact B.
Qed.
Theorem scan_rest s count n:
reached root start union_scan s ->mapped s ->has_heap s ->ready s n ->
has_word s(strlit "cap")count ->has_word s(strlit "i")(n2w 0) ->
paid_at rate s union_scan (union_step+4+union_rest (log_visits count) n).
Proof.
intros A M H Hs Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=item_binding).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
set(Inv:=fun (st:state 64 F) v=>has_word st bound count /\exists i m,has_word st index_key i /\ready st m /\v=union_rest(signed_index count-signed_index i)m).
refine(paid_potential rate root start scan_guard body Inv union_step eq_refl _ _ _ s _ (N.le_refl _) A M H _).
- apply paid_flat;[vm_compute;reflexivity|].
intros x r t k _;exact(@normal_quote_sound F _ free_env _ _ union_step_checked x r t k).
- intros st v flag res u k R Ms Hp (Nval & i & m & Ival & Hm & ->) G NZ Live B Good Work.
destruct Good as[->| ->];[|exfalso;exact(falls_through_sound body eq_refl _ _ _ B)].
change (eval st (Cmp Less (Var Local index_key) (Var Local bound))=Some(ValWord flag)) in G.
pose proof G as Gd;cbn [eval] in G;rewrite Ival,Nval in G;cbn [word_cmp ValWord] in G;rewrite word_lt_Zs in G.
destruct (Z.ltb_spec (Zs i) (Zs count));[|injection G as <-;contradiction].
assert (Lt:signed_index i<signed_index count) by (pose proof (signed_index_Z i);pose proof (signed_index_Z count);lia).
pose proof (nested_stride_sound index_key body 1 Stride (dec_clock st) i Ival) as Next;rewrite B in Next.
pose proof (signed_index_step i 1 (signed_index count) Lt ltac:(rewrite N.add_0_r;unfold signed_index;apply N.mod_lt;discriminate)) as Step.
pose proof(ready_range _ _ Hm)as(Z & Lm).
destruct(row_moves start tab ks ns os c size stride rate Code Dst Origin Rate (dec_clock st) u k m Z Hm
(reached_child _ _ _ _ _ _ R (while_body_run scan_guard body st flag Gd NZ ltac:(lia))) Ms B Work)as(m' & p & Hu & Cost & Paid).
pose proof(ready_range _ _ Hu)as(_ & Lu).
change(room(dec_clock st))with(room st)in Paid.
pose proof(union_rest_step(signed_index count-signed_index(i+n2w 1)%w)m m' p Z Lm Lu Cost)as Drop.
replace(signed_index count-signed_index(i+n2w 1)%w+1)with(signed_index count-signed_index i)in Drop by lia.
exists(union_rest(signed_index count-signed_index(i+n2w 1)%w)m');split.
+ split;[unfold has_word;rewrite (framed_sound bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists (i+n2w 1)%w,m';auto.
+ change(4+k+rate*room u+union_rest(signed_index count-signed_index(i+n2w 1)%w)m'<=union_rest(signed_index count-signed_index i)m+rate*room st);lia.
- split;[exact Count|exists(n2w 0),n;auto].
Qed.
End Loop.
End Qc6O.

Module QcI8.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import Qauh Qayp.

Import Qbn6.
Import QbqV.
Import words.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxo QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.

Import Qah4 Qhx QrO QqZ Qagy.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import QvP QW0.
Import Qae.
Import QbP.
Import QaLL.
Import QaIm.
Import List.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Import Qali Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.

Import Qa8 QGE QT Qat Qau QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QaU QHa Qcs.
Import QbQ.

Import Q45.
Import QU QaB Qc5 QLm Qa0 Qaq7 QaK5.
Import Qat1 QaLM QaJK.
Import Qavo.
Import Qawa Qajp QanB.
Import QaQv QaPB QaLO.
Import QaFm QaQw QaQx.



Import QbeU QaM1 QaOE.
Import Qbxs Qfs QxF.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QaGE Qapj Qaug Qawb Qbbq.
Import Qbbr.
Import Qauh.
Import Qbn7.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.




Import Qand Qal3 Qapi.
Import Qal4 Q45 Qajp QanB QapR QaOD QaPA.
Import QaJG QaKg Q1E QtZ Qao.
Import QaHa Qat1 QKD.
Import QaXn Qavo.
Import QaVb Qawa Qapj Qaug QasC QaLN QaXo QaXp QaVc QazJ QaUc Qawx QaDC.
Import Qbbq Qb7a Qbbr QbeU Qb7b QaRp QbZ0 Qb7c Qbxs.
Import QaVd Qbxt.

Import Qbn7 Qb7d QbeU Qbxt.
Import Qa1m QaDF Qanc QamJ Q5H QanA Qal2.
Import QMG Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc.
Import Qhm.
Import QaMj QFB Q8a QacH QatZ.
Import Lia List.

Import QkT QFo QuS QFB.
Import Q5g Qyj QdG QcG QyE Qux.
Import Qyi Qhx Qhg Qa1 Q3Q Qjh QadD QJU.
Import QL3 QaiS QacH Q8a QatZ Q3G QaXq QaDF.
Import QaOF Qayp QaVe QcgA.

Import Qayp.

Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 
Definition none_called (f:funname):bool:=false.
Section Code.
Variable names:list mlstring.
Definition listed f:bool:=List.existsb (fun g=>name_eqb f g) names.
Fixpoint quiet (p:prog 64):bool:=match p with
| Seq a b|If _ a b=>quiet a && quiet b
| While _ a|Dec _ _ _ a=>quiet a
| DecCall _ _ f _ a=>listed f && quiet a
| panLang.Call (Some (_,Some (_,(_,h)))) f _=>listed f && quiet h
| panLang.Call _ f _=>listed f
| panLang.Break|panLang.Continue=>true
| _=>QaKq.avoids_exception evm_tag none_called p end.
End Code.
Fixpoint callees (p:prog 64):list mlstring:=match p with
| Seq a b|If _ a b=>List.app (callees a) (callees b)
| While _ a|Dec _ _ _ a=>callees a
| DecCall _ _ f _ a=>f::callees a
| panLang.Call (Some (_,Some (_,(_,h)))) f _=>f::callees h
| panLang.Call _ f _=>[f]
| _=>[] end.
Fixpoint gather n (seen todo:list mlstring):list mlstring:=match n with O=>seen|S n=>match todo with []=>seen|f::r=>if listed seen f then gather n seen r else
gather n (f::seen) (match FLOOKUP guest_table f with Some (_,(b,_))=>List.app (callees b) r|None=>r end) end end.
Definition quiet_of:=gather 2000 [] [strlit "htab_set";strlit "htab_item"].
Definition table_names:=Eval vm_compute in quiet_of.
Definition loud:=List.filter (fun f=>match FLOOKUP guest_table f with Some (_,(b,_))=>negb (quiet table_names b)|None=>true end) table_names.
Eval vm_compute in (List.length table_names,loud).
Lemma quiet_checked:List.forallb (fun f=>match FLOOKUP guest_table f with Some (_,(b,_))=>quiet table_names b|None=>true end) table_names=true.
Proof. vm_cast_no_check(eq_refl true). Qed.

Local Opaque evaluate guest_table table_names evm_tag.
Section Sound.
Context {F:Type}.
Implicit Types s t u:state 64 F.
Lemma listed_quiet f ps b sh:listed table_names f=true ->FLOOKUP guest_table f=Some (ps,(b,sh)) ->quiet table_names b=true.
Proof.
intros L D;apply List.existsb_exists in L as (g & Ig & Q);destruct(name_eqb_spec f g)as[<-|];[|discriminate Q].
pose proof(proj1(List.forallb_forall _ _) quiet_checked f Ig)as X;cbv beta in X;rewrite D in X;exact X.
Qed.
Lemma looked f (vs:list (panSem.v 64)) b ls rt:listed table_names f=true ->lookup_code guest_table f vs=Some (b,(ls,rt)) ->quiet table_names b=true.
Proof.
intros L D;unfold lookup_code in D;destruct(FLOOKUP guest_table f)as[[ps[q sh]]|] eqn:E;[|discriminate D];destruct(andb _ _);[|discriminate D];injection D as <- _ _.
exact(listed_quiet _ _ _ _ L E).
Qed.
Lemma leaf_quiet p s t v:QaKq.avoids_exception evm_tag none_called p=true ->mapped s ->evaluate(p,s)<>(Some (Exception evm_tag v),t).
Proof. intros Q M;refine(@QaKq.avoids_exception_sound evm_tag none_called _ F p Q s t v (proj1 M));intros F0 f0 vs0 b0 ls0 rt0 X _;discriminate X. Qed.
Theorem quiet_ok n:forall p s t v,clock s<=n ->mapped s ->quiet table_names p=true ->evaluate(p,s)=(Some (Exception evm_tag v),t) ->False.
Proof.
induction n as [n IHn] using (well_founded_induction N.lt_wf_0);intro p;induction p as [|y sh e p IHp|vk y e|y op es|d e|d e|d e|p1 IHp1 p2 IHp2|e p1 IHp1 p2 IHp2|e p IHp| | |o f args|y sh f args p IHp|f e1 e2 e3 e4|y e|e|op vk y e|op d e| |n1 n2];intros s t w Ck M Q E;
try solve[rewrite evaluate_eqn in E;cbn [evaluate_body] in E;discriminate E];
try solve[exact(leaf_quiet _ s t w Q M E)];cbn [quiet] in Q.
-   rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[v|];[|discriminate E];destruct(bool_decide _);[|discriminate E].
destruct(evaluate(p,_))as[r u] eqn:R;injection E as -> _;refine(IHp _ _ _ _ _ Q R);[exact Ck|exact M].
-   apply andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E;destruct(evaluate(p1,s))as[[r|] u] eqn:R.
+ injection E as -> _;exact(IHp1 _ _ _ Ck M A R).
+ pose proof(evaluate_clock _ _ _ _ R)as Lk;refine(IHp2 u t w ltac:(lia) (mapped_preserved _ _ _ _ R M) B E).
-   apply andb_true_iff in Q as [A B];rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[exact(IHp1 _ _ _ Ck M A E)|exact(IHp2 _ _ _ Ck M B E)].
-   pose proof E as E0;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;destruct(eval s e)as[[[c]| |]|];try discriminate E.
destruct(negb _);[|discriminate E];destruct(N.eqb_spec (clock s) 0)as[|C0];[discriminate E|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,dec_clock s))as[o u] eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock (dec_clock s))with(clock s-1)in Lk.
pose proof(mapped_preserved _ _ _ _ R (M:mapped (dec_clock s)))as Mu.
assert(Again:evaluate(While e p,u)=(Some (Exception evm_tag w),t) ->False) by(intro X;exact(IHn (clock u) ltac:(lia) (While e p) u t w ltac:(lia) Mu Q X)).
destruct o as[[]|];try discriminate E;try exact(Again E).
injection E as -> -> _;exact(IHn (clock s-1) ltac:(lia) p (dec_clock s) u w (N.le_refl _) M Q R).
-  
assert(Lf:listed table_names f=true) by(destruct o as[[? [[? [? ?]]|]]|];[apply andb_true_iff in Q;exact(proj1 Q)|exact Q|exact Q]).
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M) in E;destruct(lookup_code _ _ _)as[[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(N.eqb_spec (clock s) 0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u] eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock (set_locals ls (dec_clock s)))with(clock s-1)in Lk.
pose proof(mapped_preserved _ _ _ _ R (M:mapped (set_locals ls (dec_clock s))))as Mu.
pose proof(fun x y z=>IHn (clock s-1) ltac:(lia) b (set_locals ls (dec_clock s)) x y z M (looked _ _ _ _ _ Lf L))as Sub.
destruct o0 as[[]|];try discriminate E.
+ destruct(negb _) in E;[discriminate E|];destruct o as[[[[k x]|] h]|];try discriminate E;destruct(is_valid_value _ _ _ _) in E;discriminate E.
+ destruct o as[[d [[tag [x h]]|]]|].
* destruct(bool_decide(_=tag)) eqn:Tg in E.
-- destruct(FLOOKUP _ _)in E;[|discriminate E];destruct(_ && _)%bool in E;[|discriminate E].
apply andb_true_iff in Q as [_ Qh].
lazymatch type of E with evaluate(_,?en)=_=>exact(IHn (clock u) ltac:(lia) h en t w (N.le_refl _) Mu Qh E) end.
-- injection E as -> -> _;exact(Sub _ _ (N.le_refl _) R).
* injection E as -> -> _;exact(Sub _ _ (N.le_refl _) R).
* injection E as -> -> _;exact(Sub _ _ (N.le_refl _) R).
-   apply andb_true_iff in Q as [Lf Qp];rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E];rewrite(proj1 M) in E;destruct(lookup_code _ _ _)as[[b [ls rt]]|] eqn:L;[|discriminate E].
destruct(N.eqb_spec (clock s) 0)as[|C0];[discriminate E|];rewrite ?fix_clock_evaluate in E;destruct(evaluate(b,_))as[o0 u] eqn:R.
pose proof(evaluate_clock _ _ _ _ R)as Lk;change(clock (set_locals ls (dec_clock s)))with(clock s-1)in Lk.
pose proof(mapped_preserved _ _ _ _ R (M:mapped (set_locals ls (dec_clock s))))as Mu.
destruct o0 as[[]|];try discriminate E.
+ destruct(andb _ _) in E;[|discriminate E];destruct(evaluate(p,_))as[r z] eqn:T;injection E as -> _;refine(IHp _ _ _ _ _ Qp T);[|exact Mu].
cbn [set_var set_locals clock];lia.
+ injection E as -> -> _;exact(IHn (clock s-1) ltac:(lia) b (set_locals ls (dec_clock s)) u _ (N.le_refl _) M (looked _ _ _ _ _ Lf L) R).
Qed.
Theorem called_quiet f ps b sh s t v:listed table_names f=true ->FLOOKUP guest_table f=Some (ps,(b,sh)) ->mapped s ->evaluate(b,s)=(Some (Exception evm_tag v),t) ->False.
Proof. intros L D M E;exact(quiet_ok (clock s) b s t v (N.le_refl _) M (listed_quiet _ _ _ _ L D) E). Qed.
End Sound.
End QcI8.

Module Qcsv.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import list.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import words.
Import QT QN QU QaT Qaj QY Qmy Qi4 Qau QhG Qa1 Qdj QaI QaC QQ Qm4.
Import Q3n Qd0 QaM Qa0 QcR.
Import QaZi QaB Qg4 Qdg QGf QwP.
Import Parameters.
Import Qcz Qa2A QaZ7 Qlr Qar QcO QxF QvP QgT QaF QaO QJ.
Import QdG QqM.
Import QdQ Qcs QbgN QaIl QadR QcG Qyi Qf4.
Import Qb7f QL4 Qaih Qae.
Import alignment.
Import QNs QayX Qar QeL QcQ QjS QaX Qam QQ QG QJ Qaf QU Qae Qad QT QN Q0K QadY QaH QuG QGf QjN Qay Qlr Qa0k QbAt Qaq Qg4 QbX QAh Qdg.
Import Qb6N.
Import Qab Qac Qaa QtT QiK Qalh QQN.
Import Qb7f QcI7 Qc6N Qcsu.
Import Qayp Qc6O.

Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Theorem alive_potential {F} C (inv:state 64 F ->N ->Prop) g p:0<statement_steps(While g p) ->
(forall st V v u j,inv st V ->eval st g=Some(ValWord v) ->v<>n2w 0 ->0<clock st ->evaluate(p,dec_clock st)=(None,u) ->source_work statement_steps p (dec_clock st)=Some j ->
exists W,inv u W /\statement_steps(While g p)+j+C*room u+W<=V+C*room st) ->
(forall st V r u,inv st V ->evaluate(p,dec_clock st)=(r,u) ->alive r=true ->r=None) ->(forall st V,inv st V ->has_heap st) ->
forall n s V,V+C*room s<=n ->inv s V ->alive_at C s (While g p) (statement_steps (While g p)+V).
Proof.
intros S1 Step Only Heap n;induction n as [n IH] using (well_founded_induction N.lt_wf_0);intros s V Le I0 r t k E Nt W A.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold enters_loop in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s g)as[v|] eqn:Ev;[|injection E as <- <-;discriminate A].
destruct v as[[v]| |];try(injection E as <- <-;discriminate A).
destruct(bool_decide(v=n2w 0)) eqn:Z;cbn [negb andb] in *.
- injection W as <-;injection E as <- <-;split;[lia|exact(Heap s V I0)].
- assert(Nz:v<>n2w 0) by(intro X;pose proof(proj2 (bool_decide_spec (v=n2w 0)) X);congruence).
destruct(N.eqb_spec (clock s) 0)as[C0|C0];cbn [negb] in *;[injection E as <- _;contradiction|].
rewrite ?fix_clock_evaluate in E;destruct(evaluate(p,dec_clock s))as[o u] eqn:Q.
rewrite <-?source_work_unfold in W;destruct(source_work_total statement_steps p (dec_clock s))as[j Jq];rewrite Jq in W.
assert(On:o=None).
{ refine(Only s V o u I0 Q _);destruct o as[[]|];try reflexivity;injection E as <- _;exact A. }
subst o;cbn [repeats_loop] in W.
destruct(Step s V v u j I0 Ev Nz ltac:(lia) Q Jq)as(V' & Iu & Pay).
destruct(source_work_total statement_steps (While g p) u)as[h Hh].
change(source_work statement_steps (While g p) u)with(source_work statement_steps (While g p) u) in W;rewrite Hh in W.
assert(Qk:statement_steps (While g p)+(j+h)=k) by(injection W as X;lia).
destruct(IH (V'+C*room u) ltac:(lia) u V' (N.le_refl _) Iu r t h E Nt Hh A)as(X & Y);split;[lia|exact Y].
Qed.
Lemma row_quiet:QcI8.quiet QcI8.table_names item_binding=true.
Proof. vm_compute;reflexivity. Qed.
Lemma row_alive_none {F} (s t:state 64 F) r:mapped s ->evaluate(item_binding,s)=(r,t) ->alive r=true ->r=None.
Proof.
intros M E A;pose proof(falls_through_sound item_binding ltac:(vm_compute;reflexivity) _ _ _ E)as X;destruct r as[[]|];try discriminate A;try reflexivity;try(exfalso;exact X).
cbn [alive] in A;destruct(QuS.name_eqb_spec m evm_tag)as[->|];[|discriminate A].
destruct(QcI8.quiet_ok (clock s) item_binding s t _ (N.le_refl _) M row_quiet E).
Qed.
Section Loop.
Context {F:Type} (start:state 64 F) (tab ks ns os:word 64) (c size stride rate:N).
Local Abbreviation root:=(function_body guestFn_htab_union_into).
Hypothesis Code:code start=guest_table.
Hypothesis Dst:has_word start(strlit "dst")tab.
Hypothesis Origin:c<=4194304.
Hypothesis Rate:96<=rate.
Local Abbreviation ready:=(fun (s:state 64 F) n=>Qcsu.holds tab ks ns os c size stride s n).
Theorem scan_live s count n:
reached root start union_scan s ->mapped s ->has_heap s ->ready s n ->
has_word s(strlit "cap")count ->has_word s(strlit "i")(n2w 0) ->
alive_at rate s union_scan (4+union_rest (log_visits count) n).
Proof.
intros A M H Hs Count Start.
set(index_key:=strlit "i");set(bound:=strlit "cap");set(body:=item_binding).
assert(Stride:nested_stride index_key body=Some 1)by reflexivity.
assert(Keeps:framed bound body=true)by reflexivity.
set(Inv:=fun (st:state 64 F) v=>(reached root start union_scan st /\mapped st /\has_heap st) /\has_word st bound count /\exists i m,has_word st index_key i /\ready st m /\v=union_rest(signed_index count-signed_index i)m).
refine(alive_potential rate Inv scan_guard body eq_refl _ _ _ _ s _ (N.le_refl _) _).
- intros st v flag u k ((R & Ms & Hp) & Nval & i & m & Ival & Hm & ->) G NZ Live B Work.
change (eval st (Cmp Less (Var Local index_key) (Var Local bound))=Some(ValWord flag)) in G.
pose proof G as Gd;cbn [eval] in G;rewrite Ival,Nval in G;cbn [word_cmp ValWord] in G;rewrite word_lt_Zs in G.
destruct (Z.ltb_spec (Zs i) (Zs count));[|injection G as <-;contradiction].
assert (Lt:signed_index i<signed_index count) by (pose proof (signed_index_Z i);pose proof (signed_index_Z count);lia).
pose proof (nested_stride_sound index_key body 1 Stride (dec_clock st) i Ival) as Next;rewrite B in Next.
pose proof (signed_index_step i 1 (signed_index count) Lt ltac:(rewrite N.add_0_r;unfold signed_index;apply N.mod_lt;discriminate)) as Step.
pose proof(ready_range tab ks ns os c size stride Origin _ _ Hm)as(Z & Lm).
destruct(row_moves start tab ks ns os c size stride rate Code Dst Origin Rate (dec_clock st) u k m Z Hm
(reached_child _ _ _ _ _ _ R (while_body_run scan_guard body st flag Gd NZ ltac:(lia))) Ms B Work)as(m' & p & Hu & Cost & Paid).
pose proof(ready_range tab ks ns os c size stride Origin _ _ Hu)as(_ & Lu).
change(room(dec_clock st))with(room st)in Paid.
pose proof(union_rest_step(signed_index count-signed_index(i+n2w 1)%w)m m' p Z Lm Lu Cost)as Drop.
replace(signed_index count-signed_index(i+n2w 1)%w+1)with(signed_index count-signed_index i)in Drop by lia.
exists(union_rest(signed_index count-signed_index(i+n2w 1)%w)m');split.
+ split;[split;[exact(reached_child _ _ _ _ _ _ R (while_next_run _ _ _ _ _ _ Gd NZ ltac:(lia) B (or_introl eq_refl)))|split;[exact(mapped_preserved _ _ _ _ B Ms)|exact(proj2(floor_room body (dec_clock st) u _ ltac:(vm_compute;reflexivity) Ms Hp B eq_refl))]]|].
split;[unfold has_word;rewrite (framed_sound bound body Keeps _ _ _ B Logic.I);exact Nval|].
exists (i+n2w 1)%w,m';auto.
+ change(4+k+rate*room u+union_rest(signed_index count-signed_index(i+n2w 1)%w)m'<=union_rest(signed_index count-signed_index i)m+rate*room st);lia.
- intros st v r u ((_ & Ms & _) & _) B Al;exact(row_alive_none (dec_clock st) u r Ms B Al).
- intros st v ((_ & _ & Hp) & _);exact Hp.
- split;[auto|split;[exact Count|exists(n2w 0),n;auto]].
Qed.

End Loop.
Definition live_union_price:N:=14+most_rest.
Theorem live_union_work {F} C (s:state 64 F) tab ks ns os c size stride src count:96<=C ->
mapped s ->has_word s(strlit "dst")tab ->c<=4194304 ->deletion_ready s tab ks ns os c size stride ->
has_word s(strlit "src")src ->gas_cell s src 24=panSem.Word count ->w2n count<=deletion_limit ->
alive_at C s counted_union_body live_union_price.
Proof.
intros Rate M Dst Origin Rd Src Count Le.
assert(H:has_heap s).
{ destruct Rd as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & hpinfo & _).
destruct hpinfo as(hp & Hp & Bounds);exists 0,hp;split;[exact Hp|lia]. }
destruct(ready_size _ _ _ _ _ _ _ _ Rd Origin)as(n & Sn & Bn).
refine(alive_more C s _ (5+(2+(1+((4+most_rest)+2)))) _ _ _);[|unfold live_union_price;lia].
refine(alive_dec C s _ _ _ _ (2+(1+((4+most_rest)+2))) _);intros cap A _.
pose proof(list_field_value _ _ _ _ _ _ Src Count A)as ->.
refine(alive_dec C _ _ _ _ _ (1+((4+most_rest)+2)) _);intros i Ei _;injection Ei as <-.
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
assert(At:reached counted_union_body s union_scan entry).
{ unfold entry.
eapply reached_child;[|apply seq_left_run with(q:=panLang.Return(Const(n2w 0)))].
eapply reached_child;[|exact(dec_run _ One (Const(n2w 0)) _ _ _ eq_refl eq_refl)].
eapply reached_child;[|exact(dec_run _ One _ _ _ _ A eq_refl)].
apply reached_root. }
refine(alive_seq C entry union_scan _ _ _ _ _).
- refine(alive_more C _ _ _ _ (scan_live s tab ks ns os c size stride C (proj1 M) Dst Origin Rate entry count n At M H (conj Rd Sn) _ _) _).
1,2:unfold entry,has_word;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
pose proof(union_rest_bound _ _ (proj2 Bn) (log_visits_count count deletion_limit Le eq_refl));lia.
- intros u R Hu;pose proof(mapped_preserved _ entry _ _ R M)as Mu;apply alive_flat;[reflexivity|exact Mu|exact Hu|].
intros r0 t0 k0 E0 N0 W0;exact(@normal_quote_sound F _ free_env(panLang.Return(Const(n2w 0)))2 eq_refl u r0 t0 k0 Mu E0 N0 W0).
Qed.
End Qcsv.

Module QcgG.
Import Qa5B.
Import Qagr QNw.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qow Qoq QlN QhD QmT QNw QVn Q9I Qo0 Q1n.
Open Scope N_scope.

Import QavT.
Import QaSE Qav Qfb Qdy Qax QbM QaOQ Qms QmP QaUo QyV Qzl QaUn.

Import QYx QaWw Qpk Qv4 Qxx Qai Qaa QaS QbS.
Import QvK Qdm Qec QbD.
Import QQ QG QT QN QJ Qak Qoq Qow QlN Qdk QoB QVn Q3U Q5j Qu9 QDw Q1n QZ4 Qo0 QCY QZT QB5.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst.
Import Q6i QoD QyO QgQ Qb1.

Local Opaque capped_header_block_score baselineSubmission with_budget.
Import QBz QnN QuQ.
Import Qagh Qoc QaUv.
Import Lia.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import SourceSemantics.
Import alignment.
Import lemmas.
Import extra.

Import asm.
Import list.
Import alist.
Import panSem.
Import Base.
Import panProps.
Import finite_map alist.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import QG QN Qaq QaK QaS QJ Qaf.
Import Qaa QbM QdL QbB QbN Qc2 QbI.
Import Qqq Qq0 Qai QbS QaP QR3 QnN.
Import QiV QahF QEE QZL.
Open Scope N_scope.
Open Scope N_scope.
Import QbM QbB QaK Qc2 Qqq Qaq Qb4 Qcn QaZ QJ Qaa QZL QEE.
Import QbpP.
Import QAz QeS QrX Qah3 Qsa QuX.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QT QU QQ QJ Qab QblZ Qa1 Qft QXb QaXI Qbx8 QbFS QPI QbE QaG.

Import QY Qad Qaj QgT Qmy Qpy Qgy Qcs Qaq Qa0 Qa6D QamM QuX Q1w QGX.
Import QbKv Qb0 Qd1 QbKw QbFV Qh4 Qar Qbi Qef Qa1p Qkl Qac.
Import QbUP Quo QaH Qam QaX QZ QcE Qcq Qvr.
Import QaJd QaSE Qa72.
Import Qu9 QafF QbTg Qae QaD Qax QaO QaF Qwv.
Open Scope N_scope.
Import QaXk.
 
Definition thin_cut:N:=2655900401679.
Lemma thin_cut_checked:(truncate_row_quote 20(2^27)=Some(cut_rows_price 20) /\cut_rows_price 20<=thin_cut) /\
truncate_row_quote 52(2^27)=Some(cut_rows_price 52) /\cut_rows_price 52<=thin_cut.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma thin_cut_work {F}(s:state 64 F)hp r saved:mapped s ->has_word s(strlit "t")(table_address r) ->has_word s(strlit "n")saved ->
truncate_row s hp r ->table_bytes r=20 \/table_bytes r=52 ->Qf4.work_at s(function_body guestFn_htab_truncate)thin_cut.
Proof.
intros M T N Row Size.
assert(Fit:table_bytes r+32<dimword 64)by(destruct Size as[-> | ->];vm_compute;reflexivity).
set(d:=w2n(load_table(memory s)(table_address r)24)-w2n saved).
assert(L:d<=2^27)by(pose proof(heap_row_count s hp r Row);unfold d;lia).
destruct thin_cut_checked as((Q1 & B1) & Q2 & B2).
assert(Q:exists bound,truncate_row_quote(table_bytes r)d=Some bound /\bound<=thin_cut).
{ destruct Size as[-> | ->].
- destruct(truncate_row_quote 20 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(truncate_quote_mono _ _ _ _ _ L X Q1);lia]|].
exfalso;unfold truncate_row_quote in X,Q1;destruct(deletion_key_price _ _);discriminate.
- destruct(truncate_row_quote 52 d)as[x|]eqn:X;[exists x;split;[reflexivity|pose proof(truncate_quote_mono _ _ _ _ _ L X Q2);lia]|].
exfalso;unfold truncate_row_quote in X,Q2;destruct(deletion_key_price _ _);discriminate. }
destruct Q as(bound & Q & Le);intros x t k E Ok W.
pose proof(truncate_row_quote_sound s hp r saved bound M T N Row Fit Q x t k E Ok W);lia.
Qed.
Theorem thin_rows_cut {F}(start:state 64 F):mapped start ->separated_rollback_entry_rows start ->
reached_budget QG.entry_call start(function_body guestFn_htab_truncate)thin_cut.
Proof.
intros Map Rows en x t k At _ E Ok W.
destruct(reached_truncate_operands start en(proj1 Map)At)as(caller & child & ti & ni & Prefix & Here & Ch & _ & _ & Mem & T & N).
pose proof(path_mapped _ _ _ _ Map At)as Men.
destruct(path_data _ _ _ _ At)as(Da & Be);destruct(path_data _ _ _ _ Here)as(Da1 & Be1).
assert(R:exists hp r,table_address r=load_table(memory caller)child ti /\truncate_row caller hp r /\(table_bytes r=20 \/table_bytes r=52)).
{ destruct Prefix as[(-> & -> & Site)|(-> & -> & s & Site & A)].
- destruct(Rows caller child Site Ch)as(hp & account & storage & Outside & Ac & St & A20 & S52 & AR & SR & Away).
exists hp,account;auto.
- assert(C:has_word s(strlit "child")child)by(unfold has_word in *;rewrite(discard_call_locals _ _ _ _ A)in Ch;exact Ch).
destruct(Rows s child Site C)as(hp & account & storage & Outside & Ac & St & A20 & S52 & AR & SR & Away).
pose proof(path_mapped _ _ _ _ Map Site)as M.
destruct(source_work_total statement_steps(trunc_call 168 264)s)as(j & J).
destruct(priced_truncate_call s caller child 168 264 hp account 8234 j M C Ac AR ltac:(rewrite A20;reflexivity)ltac:(rewrite A20;vm_compute;reflexivity)A J)as(Loc & AM & Write & AC).
pose proof(truncate_row_apart s caller hp account storage SR Away(proj1(evaluate_invariants _ _ _ _ A))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ A))))Write)as SM.
assert(Slot:load_table(memory caller)child 176=load_table(memory s)child 176)by(unfold load_table;f_equal;exact(Write _ Outside)).
exists hp,storage;rewrite Slot;auto. }
destruct R as(hp & r & Addr & Row & Size).
refine(thin_cut_work en hp r(load_table(memory caller)child ni)Men _ N _ Size x t k E Ok W).
- rewrite Addr;exact T.
- exact(truncate_row_data caller en hp r Mem(eq_trans Da(eq_sym Da1))(eq_trans Be(eq_sym Be1))Row).
Qed.
Theorem thin_cut_covered:covered_budget(function_body guestFn_htab_truncate)thin_cut.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_setup rollback_rows_covered)).
intros input ctxt s0 k (D & Rows);unfold start_setup in D;refine(thin_rows_cut _ _ Rows).
exact(conj(evaluate_decls_functions _ guestAst s0 D)(declaration_domain guestAst _ s0 D)).
Qed.
End QcgG.

Module QdL5.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QvP Q45.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGE QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QaU QHa Qcs.
Import Qac QbQ.

Import Q45.
Import QU QaB Qc5 QLm Qa0 Qaq7 QaK5.
Import Qat1 QaLM QaJK.
Import Qavo.
Import Qawa Qajp QanB.
Import QaQv QaPB QaLO.
Import QaFm QaQw QaQx.


Import QawA QaM1 QaOE.
Import QaJL Qfs QxF.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QbgQ Qapj Qaug Qawb Qavq.
Import QaA1.
Import Qauh.
Import QaF7.

Import QaZ8.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import QvP QW0.
Import Qae.
Import QbP.
Import QaLL.
Import QaIm.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import Qauh Qayp.
Import QbgQ.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.




Import Qand Qal3 Qapi.
Import Qal4 Q45 Qajp QanB QapR QaOD QaPA.
Import QaJG QaKg Q1E QtZ Qao.
Import QaHa Qat1 QKD.
Import QaXn Qavo.
Import QaVb Qawa Qapj Qaug QasC QaLN QaXo QaXp QaVc QazJ QaUc Qawx QaDC.
Import Qavq Qa6A QaA1 QawA Qbbo QaRp Qa9J Qbbp QaJL.
Import QaVd QaIp.

Import QaF7 Qa7T QawA QaIp.
Import Qa1m QaDF Qanc QamJ Q5H QanA Qal2.
Import QMG Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc.
Import Qhm.
Import QaMj QFB Q8a QacH QatZ.
Import Lia List.

Import QkT QFo QuS QFB.
Import Q5g Qyj QdG QcG QyE Qux.
Import Qyi Qhx Qhg Qa1 Q3Q Qjh QadD QJU.
Import QL3 QaiS QacH Q8a QatZ Q3G QaXq QaDF.
Import QaOF Qayp QaVe Qa5i.

Import QbiM.
Import QbeT.


Import QmT.
Import QiO Qaa QbQ Qba.
Import QAS.
Import Qss.
Import QaF QaO QN2 QgT QdG Qq1 QbO QE9 QmR QrG QhS QN QT QbB QfG Qt4.
Import QJ Q2d QIO QbV.
Import QuS QaqK Qaw0 Q5H Qamw Qal2 QanA QamJ Q37 Qanc QarA QT2.
Import Qhm Qac8 QE5 QrX Qsa Qwv.
Import QaU7 Qawx Q2c QaXk QaTs.
Import QLm QG1 QQ QQN QxF QvP Qat0 Qaa9 QXQ QM4.
Import QaU QHa Qbf Qfs Qac.
Import Q9E.
Import QbJu.

Import QaOE QaM1.
Import Qal4.
Import Qbuf QbJv.
Import QbBb.
Import Parameters SourceSemantics.
Import QKC Qacz QadP QaoJ QFm QpX Q0F QaWQ Qas Qc2 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagM QaCQ QwX QaD1 Qhu Qaa Qbk.
Import QbG QaAq QaxY QmN Qhv QnM QbU Qq7 Q1K Qni Qam QDH Qae.
Import Qaw Q8H QFT QaIL Qdd Q9c Qavg QAf Qzt QU Qac Qay5 QaH QqI.
Import QY QT QQ QS8 Qab QJ QaY Qag Qaon QabY QN Qdq.
Import SourceSemantics Parameters.
Import QaUF Qik QMw Qani QaCq QaD2 QaD3 QaD4 QS2 Qw8.
Import QaJ.
Import QaxY Q9c QaE Qa01 Qhu Qhq Qj3 Qad.
Import Qac4.
Import Qaon Qdd.
Import QacB QjH Qrg Qaz.
Import Qaxh Qd8 Qab.
Import Qaw QbG QY QT QU Qc2 Qap QZ Qaq QaK QQ QJ QaY QU4 QaLy QabY Qhl Qaa QaH QN Qam QG Qbk Qdq Qae.
Import Parameters.
Import HostMemory.
Import QFT QaZB Qjm QxY QIo QcZ QaHu Qa00 Qhr.
Import Qa8.

Import QAd Qhq QaGm QaRJ Qwp.


Import Qfp.
Import QeA QfV QfN.
Import QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl QbY Qay.
Import Qbb Qfa QeG.
Import Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 QbR.
Import QcH QdF Qa3 Qdl QcF Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import Qat Qaj QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qao Qcp.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM.
Import QeH.
Import Qet Qcd Qd2 QdC Qe0 QaE.
Import Qbj Qcq QcO.
Import Qey Qgx QbG.
Import QbT Qbd QeL.
Import QbJ Qfk Qb8.
Import Qrd.
Import Qbl.
Import Qcm.
Import QkD Qjd Quo Qh4 Qef Qb5 QgW Qn2 ProtectedGlobal Qah.
Import QLC Qwo QIT Qcf Qlw.
Import QazS.
Import Qani.
Import QaY6.
Import QbK Qbw QaD Qa2 Qaf.
Import Qa0H.
Import Qdp QaA Qp6 QGg QaJ QaR Qa1.
Import Qpr.
Import Q1V Qauy QqE Qg6 QbE.
Import Qai QFu QPl QFE Qbi QaQ QOF Qb6 QauD Qd1 Qb0 QaX Qap Qcb Qan QgY QbN Qar.
Import QaZa QaoW QaZs QaZt QLE Qgo Qak Qav.
Import QKZ QML Q6g Qj3 Qacu.
Import QaJZ.
Import QaD1 Qaon QaCq Qac4 QaD4 QaD3 QaD2 Qaxh QacB QaZH QarT Qrg Qja QaXU QaDm QO3 QaAk QaZm QaBJ QB1 QaCh QaWK QaXN QIu Qf8 Qbe QaCd QcP QaAq Qfw Qa7 QsH Qcy QR5 Qk6 QLc.
Import Qaw QiF Q8H QlL QaCj QaFN Q70 QaS0 Qacz QWj QaDt QagM QabM QabN Q0F Q0R Qdd QmN Q3a QNy QgR Qas Qc6 QY QT QU Q1X QJt Qd8 Q2P QxK QOc QjA Qc2 Qr1 QZ Qaq QpP Qdm QaK Ql7 QRd QiL QQ Qq0 QbA QJ Qac Qag QaEG QaT3 Q75 Q1s QaFW QaPl QHq Qaqm QwX Q6Q QYS QaQf QaRa Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdq Qae.
Import Qaa Qab QkW QEE QahF.
Import QaZX QaGx.
Import QaOq Qa06 Qri Qv2 QrA QjH Q9c QaY Qa9 Qaic QKC QabY Qbv QaoJ.

Import QaGx QaUB Qdb QaI Q4f Qft QKt QYn QadM QzT.
Import QxB QdR.
Import QzM.
Import Qa4v QHP.
Import Qdd QtX QHq.

Import QI6 QjA Ql7 Qmy Qaj Qau Qg1 QAc QsD Qo6 Qqb QaN QmN.
Import Qqq Qbbk QeS QcW Qip Quc QgR QiN QbM QbB QaS Qb4 QaAv QazH Qax2 Qwy QR3 Qaoc Qsg Qij QIy QyL QaGs Q9Z Qq0 QbI Qdm.
Import QPr QOK Qalh QQN Qajp Qbbl Qa9B QrX Qsa Qvt QFv Qwv QaV3 QBV Qak2 QZL QEE Qagr QbX QeE Qqr QadR Qai Qa42 Q2d Qan Qfb Qav Qa6u Qdk QtZ QAR Qaej QdE Qh8 Q41 QaV Qay Qa9 QdL.
Import QbZC QbTH QbZD.
Import QN QT QG QQ Qdp Qbw QaJ Qb9 Qeb Qac QaD QU QZ.
Import QcF Qe7 Qfq Qgh QhF Qt2 QcO.
Import QcS Qe8 Qcr QaC QmU QmF QcE QeN.
Import Qbx QaA QeZ Qat Qp5 Qi2.
Import QjZ Qei QbG Qqk.
Import Qfe QaZ Qhk Qb6 Qs2 QcU QaR.
Import QdP Qe4.
Import Qba Qao QOO QEk Qbp Qaf QcP QqB Qcv Qbn Qfx.
Import QFp Qi9 Qa8.
Import QXa QIR.
Import Qxp Qqg.
Import QSR.
Import Qfy QfB QVT QbJ Qaz.
Import Qvy Qbd.
Import QsG Q1Q.
Import Qg6 QI9 QgW Qcf.
Import Qar Qbe Qup.
Import QaX Qph Qb0 Qaw.
Import QQC QWO.
Import Qsi.
Import Qh3 Qj3 QIG Qs3 Qd1.
Import Qgo.
Import QDC.
Import Qhj Qko Qa2 QbT.
Import QhW QPa.
Import QaH QjJ Qja Q2i QbE.
Import Qa1D Qazw.
Import QaRG Qeg Qbi QeP.
Import Qbk Qmd.
Import Qdi Qam.
Import Qb8 Qa3 Qh4 QaNZ QabF Qbaf Quo Qf8 Qc6 Qvg Qnz QZy.
Import Qcu Qacs QJE QbK.
Import QhG QK6 QLR Qa5N QasJ QEQ Q2o Qct.
Import Q1d.
Import QFH Q9R Qfu Qor.
Import Qcrq Q4p QdG.
Import Qa4l Qbt QcR QbC Qyn Qag Qa4 Qp8 Qjw Qm2 Qbdf Qah Qcn ProtectedGlobal.
Import QQk Qbf Qpy QmR Qdv QaO QaF QgT.
Import Qab QhH QdQ Qa0d QL4 QaM.
Import QcY.
Import QlY.
Import QJA QKb Qd0 Qyi QcG Qcs Qf4 QtU.
Import Qaq QaK Qnu Qad Qae Qi4 QbqK QtM QJ Qaa Qc0 QaNc QH8 QaG.
Import QaJI Qcrr QY.
Import QbA1 Qb6M Qbxl Qayp.
Import QaOF.

Import Qa9B.
Import Qi4 QanB.
Import QbAt.
Import QbZC QbTH QbZD Qbxl QbA1 QbEZ.
Import Qauh Qayp QaVe.
Import QuS QaqK Qaw0 Q5H Qamw Qal2 QanA QamJ Q37 Qanc QarA QT2.
Import Qhm Qac8 QE5 QrX Qsa Qwv.
Import QaU7 Qawx Q2c QaXk QaTs.
Import QLm QG1 QQ QQN QxF QvP Qat0 Qaa9 QXQ QM4.
Import QaU QHa Qbf Qfs Qac.
Import Q9E.
Import QbJu.

Import QaOE QaM1.
Import Qal4.

Import QbBb.
Import Qbuf Qc6v QbJv QbZ2.

Import Qavq QbEY.
Import QbOh.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
 

Definition log_mark (p:prog 64):option N:=match p with Seq (While _ (Seq (panLang.Call _ f _) _)) _=>if name_eqb f (strlit "log_append") then Some QbEZ.scan_steps else None|_=>None end.
Definition log_selected p:bool:=match log_mark p with Some _=>true|None=>false end.
Lemma log_sites:QaV.guest_sites log_selected frame_iteration=[Seq log_while log_loop_tail].
Proof. vm_compute;reflexivity. Qed.
Definition cut_merge_given:=List.app more_extras [List.last restore_given (strlit "state_restore",0);(strlit "htab_truncate",QcgG.thin_cut)].
Definition cut_union_row:rate_row:=(strlit "htab_union_into",([top;top],Qcsv.live_union_price)).
Definition cut_merge_plan:=(strlit "incorporate_child_on_success",[top])::exit_plan.
Definition cut_merge_exit T X P:=fold_marked lean_rate T X P log_mark 200 cut_merge_plan (cut_union_row::low_base T X P).
Definition cut_merge_quote:=let T:=op_rows cut_merge_given in let X:=op_loops in let P:=few_paid (op_rows more_extras) X in mwalk lean_rate T X P (cut_merge_exit T X P) log_mark 200 [] frame_finish_select.
Definition cut_merge_flat_of:=match cut_merge_quote with Some n=>n|None=>0 end.
Definition cut_merge_flat:=Eval vm_compute in cut_merge_flat_of.
Print cut_merge_flat.
Eval vm_compute in (QbEZ.scan_steps,Qcsv.live_union_price,List.map (fun a=>(fst a,snd (snd a))) (List.firstn 5 (cut_merge_exit (op_rows cut_merge_given) op_loops (few_paid (op_rows more_extras) op_loops)))).
Lemma cut_merge_checked:is_some cut_merge_quote cut_merge_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.

Local Opaque evaluate guest_table guestAst source_work fixed fixed_rows sharp_rows known upper_map walk awalk lwalk mwalk fold_live fold_marked op_rows op_loops fold_rates fold_alive grow.
Lemma log_mark_site a b n:log_mark (Seq a b)=Some n ->n=QbEZ.scan_steps.
Proof. cbn [log_mark];intro Q;repeat match type of Q with context[match ?x with _=>_ end]=>destruct x end;first[discriminate Q|injection Q as <-;reflexivity]. Qed.
Section Alive.
Context {F:Type} (start:state 64 F).
Let root:=frame_iteration.
Hypothesis Cst:panSem.code start=guest_table.
Hypothesis Given:List.Forall (given_on root start) more_extras.
Hypothesis Pre:rate_holds lean_rate root start (with_pre few_pre).
Hypothesis Hot:paid_env witness_rate root start (QKD.rate_of hot_layers).
Hypothesis Logs:forall en,reached root start (Seq log_while log_loop_tail) en ->has_heap en ->alive_at lean_rate en log_while QbEZ.scan_steps.
Hypothesis Union:alive_row lean_rate root start cut_union_row.
Lemma marks_hold a b n (s:state 64 F):log_mark (Seq a b)=Some n ->reached root start (Seq a b) s ->mapped s ->has_heap s ->alive_at lean_rate s a n.
Proof.
intros Q Re _ H.
assert(Sel:log_selected (Seq a b)=true) by(unfold log_selected;rewrite Q;reflexivity).
pose proof(QaV.reached_selected log_selected root start s (Seq a b) Cst Re Sel)as In.
unfold root in In;rewrite log_sites in In;destruct In as[Eq|[]].
rewrite(log_mark_site _ _ _ Q);rewrite<-Eq in Re.
assert(Ea:log_while=a) by exact(f_equal (fun p=>match p with Seq x _=>x|_=>p end) Eq).
rewrite<-Ea;exact(Logs s Re H).
Qed.
Lemma cut_merge_exit_alive s:List.Forall (given_on root start) cut_merge_given ->reached root start frame_finish_select s ->mapped s ->has_heap s ->alive_at lean_rate s frame_finish_select cut_merge_flat.
Proof.
intros G Site M H;refine(mwalk_ok _ _ _ _ _ log_mark root start (op_rows_hold root start cut_merge_given G) (op_loops_hold root start) (few_paid_hold root start Given Pre Hot) _ marks_hold 200%nat _ _ _ s (is_some_eq _ _ cut_merge_checked) Site M H (knows_none F s)).
unfold cut_merge_exit;apply fold_marked_ok;[exact(op_rows_hold root start cut_merge_given G)|apply op_loops_hold|exact (few_paid_hold root start Given Pre Hot)|exact marks_hold|constructor;[exact Union|exact(low_base_hold root start Given Pre Hot cut_merge_given G)]].
Qed.
End Alive.
End QdL5.

Module Qc6P.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import extra.
Import alist.
Import QKC Qacz QadP QaoJ QFm QpX Q0F QaWQ Qas Qc2 QZ Qaq Qbg QaK QaE QaQ QbD QhV Qad.
Import QiF QagM QaCQ QwX QaD1 Qhu Qaa Qbk.
Import QbG QaAq QaxY QmN Qhv QnM QbU Qq7 Q1K Qni Qam QDH Qae.
Import Qaw Q8H QFT QaIL Qdd Q9c Qavg QAf Qzt QU Qac Qay5 QaH QqI.
Import QY QT QQ QS8 Qab QJ QaY Qag Qaon QabY QN Qdq.
Import list.
Import pan_commonProps.
Import SourceSemantics Parameters.
Import Qaw QaUF Qik QT QMw Qani Qd8 QaE QQ QJ QaCq QaD2 QaD3 QaD4 QabY QS2 QaH QN QG Qaz Qw8 Qdq.
Import QaJ.
Import words alignment.
Import QaxY Q9c QaE Qa01 Qhu Qhq Qj3 Qad.
Import Qac4.
Import Qaon Qdd.
Import QacB QjH Qrg Qaz.
Import Qaxh Qd8 Qab.
Import Qaw QbG QY QT QU Qc2 Qap QZ Qaq QaK QQ QJ QaY QU4 QaLy QabY Qhl Qaa QaH QN Qam QG Qbk Qdq Qae.
Import Parameters.
Import SourceSemantics.
Import HostMemory.
Import Qk6 QFT QjH QaZB QR5 Qjm QxY Q9c QIo Qrg Qja QcZ QaHu QLc Qa00 Qhr Qdq.
Import QcP Qa8 Qd1.
Import QaBJ Qfw.
Import QaDm QAd Qhq QaGm QaAk QaRJ Qwp Qri.
Import QO3.
Import QaY.
Import Qfp.
Import Qai QeA QfV QfN.
Import QN QT QJ QaL Qdx Qce Qd9 Qeo Qch QcL Qbz Qbh Qc8 QaN QcK Qcl Qbv QbY Qay.
Import Qbb Qfa QbN QeG Qa1 QQ.
Import Qaa Qcz Qew Qfc QcI QdX Qbq QaZ Qa5 Qad Qae Qan QbR.
Import Qak QcH QdF Qa3 Qdl QcF QG Qcr.
Import Qdh QdP Qb9.
Import QdA.
Import Qav QU Qat Qaj QZ QdZ Qdc.
Import QcN QeJ QaV Qbr QdU Qbm Qex Qfi Qc9 Qfm Qbc Qao Qcp Qag.
Import QfR Qfo QfO Qfh.
Import QfY QeW.
Import Qf0 QfK.
Import Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV QfD Qap.
Import Qgc Qge.
Import QaP Qf7 Qgf Qcg.
Import Qgn Qgl Qgm Qfr QaA.
Import Qgp Qgi Qc1 QfW QcT Qau.
Import Qgq Qgj QfP QfI QfJ Qbu Qb7 Qdz QbI Qek Qax.
Import Qgs Qb3 QdW.
Import Qga Qfz QbF QgG Qb1.
Import Qgv Qdr Qgk QgD QfQ QgE.
Import QgI Qgw QdY QeO.
Import Qb2 Qgr Qc4 QcV QdM Qac.
Import Qaz QeH.
Import Qet Qar Qcd Qd2 QdC Qe0 QaE.
Import Qbj QaR Qcq QcO.
Import QaX Qey Qgx QbG Qam.
Import QbT Qbd QeL Qdp.
Import Qbe QbJ Qfk Qb8.
Import Qrd.
Import Qaw Qbl.
Import Qcm.
Import QkD Qjd Quo Qh4 QaH Qbi Qef Qb5 QgW Qn2 ProtectedGlobal Qah.
Import QLC Qwo QIT Qcf Qlw Qb0.
Import Qaq Qf8 QazS QbE.
Import QB1 Qani Qab Qq0.
Import QaY6.
Import QaJ QbK QY QaQ QqE Qbw QaD Qa2 Qaf.
Import Qa0H.
Import panSem.
Import Qas Qdp QaA QT QU QQ Qp6 QGg Qab QJ Qac QaH QN QaJ Qae QaR Qaw Qa1.
Import Qpr.
Import Q1V Qq0 Qf8 Qc6 Qauy QqE Qg6 Qaq QbE.
Import QG Qai QaCh QFu QPl QFE Qbi QaQ QOF Qb6 QauD Qd1 Qb0 QaX Qap Qcb Qan QgY QbN QZ Qar.
Import QaZa QaoW QaZs QaZt QLE Qgo QaY Qaa Qak Qav.
Import panProps.
Import QKZ QML Q6g Qj3 Qacu.
Import QaJZ.
Import QaD1 Qaon QaCq Qac4 QaD4 QaD3 QaD2 Qaxh QacB QaZH QarT Qrg Qja QaXU QaDm QO3 QaAk QaZm QaBJ QB1 QaCh QaWK QaXN QIu Qf8 Qbe QaCd QcP QaAq Qfw Qa7 QsH Qcy QR5 Qk6 QLc.
Import Qaw QiF Q8H QlL QaCj QaFN Q70 QaS0 Qacz QWj QaDt QagM QabM QabN Q0F Q0R Qdd QmN Q3a QNy QgR Qas Qc6 QY QT QU Q1X QJt Qd8 Q2P QxK QOc QjA Qc2 Qr1 QZ Qaq QpP Qdm QaK Ql7 QRd QiL QQ Qq0 QbA QJ Qac Qag QaEG QaT3 Q75 Q1s QaFW QaPl QHq Qaqm QwX Q6Q QYS QaQf QaRa Qhl QiZ QaH QqI QN Qam QG QbD QhV QtX Qaz Qad Qbk Qdq Qae.
Import Qaa Qab QkW QEE QahF.
Import QaZX QaGx.
Import QaOq Qa06 Qri Qv2 QrA QjH Q9c QaY Qa9 Qaic QKC QabY Qbv QaoJ.

Import QaGx QaUB Qi4 Qdb QaM QaI Q4f Qab QaC Qag QaG Qam Qaq Qft Qah Qcn Qad QKt QYn QadM QtM QzT QFH QEQ.
Import QxB QdR.
Import QzM Qdv QlY.
Import Qa4v QHP QaK Qac.
Import Qdd QtX QHq.

Import QI6 QjA Ql7 Qmy Qaj Qau Qcs Qg1 QAc QsD Qo6 Qqb QaN QmN Qae QZ.
Import Qqq Qbbk Qfu QeS QcW Qip Quc QgR QiN QbM QbB QaS Qb4 QaAv QazH Qax2 Qwy QR3 Qaoc Qsg Qij QIy QyL QaGs Q9Z Qq0 QbI Qdm.
Import QPr QOK Qalh QQN Qajp Qbbl Qa9B QrX Qsa Qvt QFv Qwv QaV3 QBV Qak2 QZL QEE Qagr QN QT QJ QbX QU QQ QY QeE Qqr QcG QadR QaF QaO Qai Qa42 Qaf Qaa Q2d Qbn Qan Qfb Qav Qa6u Qdk QtZ QAR Qaej QdE Qh8 Q41 Qnu QaV Qay Qao Qa9 Qbf QdL.
Import QanB Qbt6 QbZF Qc6w Qc6O QcZ.
Import Qayp Qcsv QaCz QvP.
Open Scope N_scope.
Local Opaque evaluate guest_table.
 
Definition alive_inside C (region p:prog 64) n:Prop:=covered_starts(fun _ _ s0 k=>
forall s,reached QG.entry_call (set_clock k s0) region s ->forall x,reached region s p x ->mapped x ->has_heap x ->alive_at C x p n).
Theorem alive_inside_late C d region p n:
covered_starts(fun _ _ s0 k=>ends_late d s0 k ->forall s,reached QG.entry_call(set_clock k s0)region s ->forall x,reached region s p x ->mapped x ->has_heap x ->alive_at C x p n) ->alive_inside C region p n.
Proof.
intro A;refine(covered_late d _ _ A _).
intros input ctxt s0 k Calm B s Hs x At M Hp r t w Run N W Al.
pose proof(calm_reached _ _ _ _ Calm(reached_trans _ _ _ _ _ _ Hs At))as Cs.
refine(B(raised d s)(raised_reached d _ _ _ _ Hs)(raised d x)(raised_reached d _ _ _ _ At)M Hp r(raised d t)w(raised_run d _ _ _ _ Run N)N _ Al).
rewrite(raised_work _ d p x Cs);exact W.
Qed.
Theorem thin_union_live C:96<=C ->alive_inside C frame_iteration(function_body guestFn_htab_union_into) live_union_price.
Proof.
intro Rate;refine(alive_inside_late C 3 _ _ _ _).
refine(covered_map _ _ _(covered_both _ _ covered_priced_heads(covered_both _ _ covered_setup(covered_both _ _ loop_head_storage(covered_both _ _ covered_facts covered_histories))))).
intros input ctxt s0 k (Price & D & Open & Facts & Meter & _) (result & last & Top & _ & Ztime) s At en Inside Men Hen.
unfold start_setup in D;unfold start_facts in Facts;cbv zeta in Facts,Open,Meter;destruct Facts as(M & Sites & _).
pose proof(declaration_base _ _ _ D)as Bs.
destruct(checked_pair_order (set_clock k s0) M Bs(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
set(start:=set_clock k s0)in *.
destruct(raised_transaction_cut _ _ _ U P)as(U1 & P1).
destruct(raised_transaction_cut _ _ _ U1 P1)as(U2 & P2).
pose proof Meter as(Tr & Hist).
destruct(Hist 0 U1 P1)as((_ & Inn) & Above0).
destruct(Hist 1 U2 P2)as(_ & Above1).
pose proof(proj1(proj2 Above0))as Heads1;pose proof(proj2(proj2 Above0))as Clean0.
pose proof(proj1(proj2 Above1))as Heads2.
destruct(Inn(N.le_0_l _))as(_ & Setters & Auth & _).
assert(Roots1:driver_roots_from start(0+1))
by(intros q Late R;exact(payment_root_at_timed_exited input ctxt s0 k (0+1)D (setter_tables_next _ _ Setters)
(proj1(completed_authorizations_up start 0(0+1) ltac:(lia) Auth)) (Tr _ U1 P1) U1 P1 q ltac:(lia)R)).
assert(Roots2:driver_roots_from start(1+1))by(intros q Late R;exact(Roots1 q ltac:(lia)R)).
pose proof(creation_heads_from_receipt input ctxt s0 k 1 D U2 P2 Roots2 Heads2 Open)as Made.
pose proof(finish_facts_next input ctxt s0 k 0 D Heads1 Made)as Facts0.
assert(Lv:live_union_heads start).
{ intros head pre Hd Px On Late Op.
pose proof(path_clock_bound _ _ _ _(QeE.buffer_prefix_reached head pre Px))as Bd;change(clock pre<=clock head)in Bd.
destruct(Open head Hd ltac:(lia)Op)as(bs & pl & rows & n & bo & arr & tx & log & buf & msg & fence & first & floor & Live & _ & Keep & Active & _).
destruct(Keep pre Px On Late)as(His & _).
destruct(Active pre His On Late)as((Bank & _) & (Pack & _) & _);exact(conj Bank Pack). }
assert(St:stopped_union_heads start).
{ intros head pre Hd Px On Late Dn;exact(stopped_head_first input ctxt s0 k 0 head pre D U1 P1 Roots1 Heads1 Hd Dn Px On ltac:(lia)). }
destruct(round_union_route s en(path_code _ _ (proj1 M:code (set_clock k s0)=guest_table) _ _ At)Inside)as(fin & u & Fin & Vu & Ven).

pose proof(reached_trans _ _ _ _ _ _ At Fin)as LF.
destruct(evaluate(Qc2.finish_body,fin))as[rr zz]eqn:E.
pose proof(reached_subrun_clock _ _ _ _ _ _ _ _ LF Top E)as End.
pose proof(path_clock_bound _ _ _ _ LF)as Hi;change(clock fin<=k)in Hi.
assert(Late:2<=clock fin)by(pose proof(evaluate_clock _ _ _ _ E);lia).
destruct(finish_union_count input ctxt s0 k fin u en D Heads1 Facts0 Clean0 U1 P1 Lv St LF Late Vu Ven)as(src & count & Src & Cell & Small).
destruct(finish_destination input ctxt s0 k fin u en D Heads1 (Price ltac:(lia)) (ex_intro _ result(ex_intro _ last(conj Top (N.le_trans 2 3 _ ltac:(lia) Ztime)))) U1 P1 Lv St LF Late Vu Ven)as(dst & keys & nodes & ord & cap & size & stride & Dst & Origin & Ready).
exact(live_union_work C en dst keys nodes ord cap size stride src count Rate Men Dst Origin Ready Src Cell Small).
Qed.
End Qc6P.

Module Qb7k.
Import Base Classical.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit HostMemory.
Import Submission.
Import QG Qow Qoq QlN QMu Qaai.
Import QaO QaF QN2 QN QT QQ QJ Qak Qhg QN1 QE5 QzH QadE QaaT Q9r Qb3 QHX QuY Q7v QaaU QQ4 QvK Qoc Q8t QuX Q9H QCY QwY Qbs QbM QaS.
Import QHY Q7u Q94 Qaaj Qbf Qyj QSx QGQ Qxl Qlx QcH Qaba QgF QU7 QWL Qacp QeS QDw Q8M QbD QAX QrV Q9s Qao Qpc QB5 QHt Qr3 Qax QIl.
Import QBv QrX Qsa Qwv QFC.
Import QDl Qvt Qah3 QFv QO8 Qak3.
Import QbB QyO QoD QgQ Qf4.
Import QgT Qaa.

Import Qali QxF Qaor Q4p Qamx Qac8 Q2c QJ Qaa.
Import Qamk QanC Qaig QapA.
Import QapB Qaod Qvt QyE QacI.
Import Qaos QaoO QKD.
Import Qaqa.
Import Qaoe QT2 QQN Q9E QM4 Qbf QdG Qhm.
Import QarB.
Import Qaa9 Q37 Qacj.
Import QvP Q45.
Import words.
Import lemmas.
Import asm.
Import Ast.
Import Qa8 QGE QT Qat QZ Qau Qaq QN QQ Qdj Qaj QaC QaI Qba.
Import QaF QaO QhC QaT QaD QY Qa6 Qty QeB QPR QPX QEI Qc0.
Import QiG QbO Qgy Qpy QgT.
Import QaU QHa Qcs.
Import Qac QbQ.

Import Q45.
Import QU QaB Qc5 QLm Qa0 Qaq7 QaK5.
Import Qat1 QaLM QaJK.
Import Qavo.
Import Qawa Qajp QanB.
Import QaQv QaPB QaLO.
Import QaFm QaQw QaQx.


Import QawA QaM1 QaOE.
Import QaJL Qfs QxF.
Import QuS Qau0 QXQ QvP.
Import Qe6.
Import Qaxm.
Import QaEQ.
Import QaIo Qal4 QrX Qsa.
Import QasC QbgQ Qapj Qaug Qawb Qavq.
Import QaA1.
Import Qauh.
Import QaF7.

Import QaZ8.
Import panSem.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.
Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.
Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Import QvP QW0.
Import Qae.
Import QbP.
Import QaLL.
Import QaIm.
Import List.
Import words alignment.
Import Qf4 QbB Qjt QU QaO QgT QaF Qhm QT QN.
Import QYt QaM QaDj QdG.
Import QuS QFB QM4 QadC QgF QrL.
Import QkT QaKk QaFk Q5H.
Import QaJI.
Import QdQ QcG QQ Qamw QXQ.
Import QxF QvP Qat0 QJ Qaa QcB Qcx QbR Qay QbV Qah QaN.
Import alist.
Import Qaa9.

Import Qauh Qayp.
Import QbgQ.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
Import Lia.
Import pan_commonProps.
Import Ast HostMemory GasLimit.
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.




Import Qand Qal3 Qapi.
Import Qal4 Q45 Qajp QanB QapR QaOD QaPA.
Import QaJG QaKg Q1E QtZ Qao.
Import QaHa Qat1 QKD.
Import QaXn Qavo.
Import QaVb Qawa Qapj Qaug QasC QaLN QaXo QaXp QaVc QazJ QaUc Qawx QaDC.
Import Qavq Qa6A QaA1 QawA Qbbo QaRp Qa9J Qbbp QaJL.
Import QaVd QaIp.

Import QaF7 Qa7T QawA QaIp.
Import Qa1m QaDF Qanc QamJ Q5H QanA Qal2.
Import QMG Q5g.

Import Qa2B.
Import Base.
Import QcG QaF QN QT QU QQ QdG QgF.
Import QuS QM4 QaqK Qaw0 Q5H Qamw QXQ Qal2 QanA QamJ Q37 Qanc.
Import Qhm.
Import QaMj QFB Q8a QacH QatZ.
Import Lia List.

Import QkT QFo QuS QFB.
Import Q5g Qyj QdG QcG QyE Qux.
Import Qyi Qhx Qhg Qa1 Q3Q Qjh QadD QJU.
Import QL3 QaiS QacH Q8a QatZ Q3G QaXq QaDF.
Import QaOF Qayp QaVe Qa5i.

Import QbiM.
Import QbeT.


Import QmT.
Import QiO Qaa QbQ Qba.
Import QAS.
Import Qss.
Import QaF QaO QN2 QgT QdG Qq1 QbO QE9 QmR QrG QhS QN QT QbB QfG Qt4.
Import QJ Q2d QIO QbV.
Import QuS QaqK Qaw0 Q5H Qamw Qal2 QanA QamJ Q37 Qanc QarA QT2.
Import Qhm Qac8 QE5 QrX Qsa Qwv.
Import QaU7 Qawx Q2c QaXk QaTs.
Import QLm QG1 QQ QQN QxF QvP Qat0 Qaa9 QXQ QM4.
Import QaU QHa Qbf Qfs Qac.
Import Q9E.
Import QbJu.

Import QaOE QaM1.
Import Qal4.
Import Qbuf.
Import QbBb.

Import QbZ2 QbJv QdL5 QcgG.

Import Qavq QbEY.
Import QbOh.
Open Scope N_scope.
Open Scope hol_string_scope.
Import ListNotations.
Local Opaque evaluate guest_table guestAst evaluate_decls source_work walk awalk lwalk upper_map low_opcodes.
 
Definition cut_merge_cleanup_price:=Eval vm_compute in 31+cut_merge_flat.
Definition cut_merge_done_exit:=Eval vm_compute in 2+(1+N.max(low_select_flat+5)(28+cut_merge_flat)).
Print cut_merge_cleanup_price.
Print cut_merge_done_exit.
Lemma rate_pays:QbA1.reserve_price<=lean_rate*16.
Proof. vm_compute;discriminate. Qed.
Lemma cut_merge_from {F} (s:state 64 F):List.Forall (given_on frame_iteration s) more_extras ->
given_on frame_iteration s (List.last restore_given (strlit "state_restore",0)) ->
reached_budget frame_iteration s (function_body guestFn_htab_truncate) QcgG.thin_cut ->List.Forall (given_on frame_iteration s) cut_merge_given.
Proof.
intros Gm Un Ct;unfold cut_merge_given;apply List.Forall_app;split;[exact Gm|constructor;[exact Un|constructor;[|constructor]]].
refine(given_one _ _ "htab_truncate" _ _ _ Ct);vm_compute;reflexivity.
Qed.
 
Lemma cut_inside:budget_inside frame_iteration (function_body guestFn_htab_truncate) QcgG.thin_cut.
Proof.
refine(covered_map _ _ _ QcgG.thin_cut_covered);intros input ctxt s0 k H s At u r t j Re.
exact(H u r t j (reached_trans _ _ _ _ _ _ At Re)).
Qed.
Lemma union_code:FLOOKUP guest_table (strlit "htab_union_into")=Some(match FLOOKUP guest_table (strlit "htab_union_into") with Some(ps,_)=>ps|None=>[] end,(function_body guestFn_htab_union_into,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma union_row {F} (s:state 64 F):(forall x,reached frame_iteration s (function_body guestFn_htab_union_into) x ->mapped x ->has_heap x ->alive_at lean_rate x (function_body guestFn_htab_union_into) Qcsv.live_union_price) ->
QaVe.alive_row lean_rate frame_iteration s cut_union_row.
Proof.
intros U ps body sh D x vs Re M H _ _ _;change(FLOOKUP guest_table (strlit "htab_union_into")=Some(ps,(body,sh)))in D;rewrite union_code in D.
assert(E:body=function_body guestFn_htab_union_into)by congruence.
subst body;exact(U x Re M H).
Qed.
Section Premises.
Hypothesis Sm:budget_inside frame_iteration (function_body guestFn_destroy_storage) marked_price.
Hypothesis Given:given_in_rounds round_given.
Theorem cut_merge_cleanup_paid:QaIp.cleanup_bound lean_rate cut_merge_cleanup_price.
Proof.
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ Given cut_inside) done_pairs_hold) (covered_both _ _ Sm (Qc6P.thin_union_live lean_rate ltac:(vm_compute;discriminate)))) (covered_both _ _ hot_environment (covered_both _ _ (Qcsf.logs_alive_in_rounds lean_rate rate_pays) undo_inside_rounds)))).
intros input ctxt s0 k ((((G & Ct) & Pair) & Site & Union) & E & Logs & Undo) s t j At Run M H (mid & u & n & L & _ & Eq & Exit & W & End & Fee).
specialize(G s At);pose proof(more_from s G (Site s At))as Gm.
assert(G4:List.Forall (given_on frame_iteration s) cut_merge_given).
{ refine(cut_merge_from s Gm _ (Ct s At)).
refine(given_one _ _ "state_restore" _ _ _ (Undo s At));vm_compute;reflexivity. }
assert(Hm:has_heap mid)by(change(has_heap(state_frame mid));rewrite Eq;exact H).
pose proof(proj1(cut_merge_exit_alive s (proj1 M:panSem.code s=guest_table) Gm (pre_entry _ _ _ (few_precompile_paid _ _ G (Pair s t At Run))) (hot_inside _ _ _ At E) (Logs s At) (union_row s (Union s At)) mid G4 (reached_child _ _ _ _ _ _ (select_edge s) (seq_right_run _ _ _ _ L)) (mapped_preserved _ _ _ _ L (M:mapped (before_selection s))) Hm None u n Exit ltac:(discriminate) W eq_refl))as Bound.
change(room mid)with(room(state_frame mid))in Bound;rewrite Eq in Bound;change(room(state_frame s))with(room s)in Bound.
change(room t)with(room(state_frame t));rewrite End;change(room(state_frame u))with(room u).
change cut_merge_cleanup_price with(31+cut_merge_flat);lia.
Qed.
Theorem cut_merge_finished_dear:QawA.finished_rounds cut_merge_done_exit.
Proof.
refine(covered_map _ _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ Given cut_inside) done_pairs_hold) (covered_both _ _ Sm (Qc6P.thin_union_live lean_rate ltac:(vm_compute;discriminate)))) (covered_both _ _ hot_environment (covered_both _ _ (Qcsf.logs_alive_in_rounds lean_rate rate_pays) undo_inside_rounds)))).
intros input ctxt s0 k ((((G & Ct) & Pair) & Site & Union) & E & Logs & Undo) s t At Run M H.
specialize(G s At);pose proof(more_from s G (Site s At))as Gm.
pose proof(pre_entry _ _ _ (few_precompile_paid _ _ G (Pair s t At Run)))as Pre;pose proof(hot_inside _ _ _ At E)as Hot.
assert(G4:List.Forall (given_on frame_iteration s) cut_merge_given).
{ refine(cut_merge_from s Gm _ (Ct s At)).
refine(given_one _ _ "state_restore" _ _ _ (Undo s At));vm_compute;reflexivity. }
assert(Parts:exists u v,evaluate(frame_step_select,before_selection s)=(None,u) /\evaluate(frame_finish_select,u)=(None,v)).
{ change(evaluate(Dec (strlit "done") One (panLang.Const(n2w 0)) (Seq frame_step_select frame_finish_select),s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn [evaluate_body] in Run;change(eval s (panLang.Const(n2w 0)))with(Some(ValWord(n2w 0):panSem.v 64))in Run;cbv beta iota in Run.
destruct(bool_decide _)in Run;[|discriminate Run].
match type of Run with context[evaluate(_,?en)]=>change en with(before_selection s)in Run end.
destruct(evaluate(Seq frame_step_select frame_finish_select,before_selection s))as[o z]eqn:B;injection Run as -> _.
rewrite evaluate_eqn in B;cbn [evaluate_body] in B;rewrite fix_clock_evaluate in B.
destruct(evaluate(frame_step_select,before_selection s))as[[o|] u]eqn:L;[discriminate B|exists u,z;split;[reflexivity|exact B]]. }
destruct Parts as(u0 & v0 & L0 & X0).
refine(dec_at lean_rate s (strlit "done") One (panLang.Const(n2w 0)) (ValWord(n2w 0)) (Seq frame_step_select frame_finish_select) (1+N.max(low_select_flat+5)(28+cut_merge_flat)) eq_refl _).
refine(exclusive_sequence _ s low_select_flat cut_merge_flat _ (proj1 M) M H (N.le_max_l _ _) (N.le_max_r _ _) _ _).
- exact(paid_none _ _ _ _ _ L0 (low_select_alive frame_iteration s Gm Pre Hot (before_selection s) (reached_child _ _ _ _ _ _ (select_edge s) (seq_left_run _ _ _)) M H)).
- intros u L Hu;rewrite L0 in L;injection L as <-.
exact(paid_none _ _ _ _ _ X0 (cut_merge_exit_alive s (proj1 M:panSem.code s=guest_table) Gm Pre Hot (Logs s At) (union_row s (Union s At)) u0 G4 (reached_child _ _ _ _ _ _ (select_edge s) (seq_right_run _ _ _ _ L0)) (mapped_preserved _ _ _ _ L0 (M:mapped (before_selection s))) Hu)).
Qed.
End Premises.
End Qb7k.

Module QdL6.
Import QGy Qt9 QAc QY QC7 Qvz Qd6 Qwy QNC QhB QjA Qc2.
Import Q3z Qqq Q30 QR3 QUJ Qnu QHC QdT QcY QZ Qaq Qdm.
Import QaK QeE QaZ Qb4 QcW QdL QrS QdN QBL QWI Q5X.
Import QZL Qqb Qy8 Q0q QakY Qsg Qac QaC3 QaEM QHV QaEa QaD8.
Import QaEN QaEO QaC4 QbE QKG Q4l QKb Qa9 QjF QIy Qad Qae.
Import Basic.
Import Qhm Qav Qpc Qao QIl QHt QuY QrV Qr3 QzD QwR Qid.
Import QFC QDl QYh QVR Q0v QOK QRP Q1v QXY Qv4.
Import QBz QQ4 QgF QvK QWL QaF3.
Import lemmas.
Import asm.
Import extra.
Import finite_map alist.
Import alignment.
Import option.
Import SourceAllocation.
Import list rich_list.
Import Qss QjR QOS QXh QKC QsK QGN QgR QT QMc QNT Qj4.
Import QU Qm5 QFF QaU Qec QiW QbM QIa Qaj Qak QaG QVU QPs.
Import QPz Qa4 QpV QQ QgB QaCv QaCZ QaC0 QaC1 QaAy QaBu Qap8 QaBt.
Import QaCw Qaq6 QaC2 QaCy QazI QaCx QGi Q0t Q2R Qro Qab Qte.
Import QeI Qol QPA Qun Qsx QkY QAR Qaoq Qas7 Qasd.
Import QLM Qs8 Qagr QNw Qanz QFX QatY QEE Qagh.
Import Lia.
Import ffi.
Import pan_commonProps.
Import List.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory GasLimit.
Import Submission.
Import Qo0.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import QG Q0u Q80 QnY QkC QoT QkG Qb1 Qxr.
Import QzC Qoq QgQ Ql9 QoD Qai.
Import Qow Qjz QjI QhK QtZ QhQ QAz QlN.
Import QeS QMt QCc Qy3 Qzh QqT QtN QYW QvX QMr QJF.
Import QAQ QvH QA7 QAK QzV QasO QaP QPh QY2.
Import Qm6 Qaa QN Qaxl Qaq5 QaxK Qav8 QaAA QaGD Qayo QBV Qazm.
Import QRv QSZ Qaz QalJ QrB QhV Qoc QaS QdG QaF QaO.
Import QN2 QJ QbO QhS QaB Qc5 Qbf Qfs QrG QdE Qax8.
Import Qax7 QbB QQo QaCX Qwv QBv QrX Qsa Qvt QFv QVY Qase.
Import QaAB QarA QasP Qdy QE1 Qtw Qauv Q35 QL2 Qdk Qfb.
Import Qax QTp Qku Qi0 QbD QaBv Qpk QaDD QaEc QaEd QaF4 Qap9.
Import QT2 QQN Qan Qavn QaAz QeM Qbp QPe QJf QeY Qmg.
Import QbC QxF QvP QKD QaDE QaKl Qaq7 Qacj Q9E Qand Qal3 Qapi.






Import Qand Qal3 Qapi.
Open Scope N_scope.
Import ListNotations.
Import Qal4 Q45 Qajp QanB QapR QaOD QaPA.
Import QaJG QaKg Q1E QtZ Qao.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QaHa Qat1 QKD.
Import QaXn Qavo.
Import QaVb Qawa Qapj Qaug QasC QaLN QaXo QaXp QaVc QazJ QaUc Qawx QaDC.
Import Qavq Qa6A QaA1 QawA Qc6k QaRp Qcgz Qc6l QaJL.
Import QbZX QaIp.



Definition small_round:=Eval vm_compute in N.max quick_price (139+Qcgy.storage_cheap).
Definition unit_fee:=Eval vm_compute in N.max ((Qb7e.read_fee+4)/5) (N.max ((Qb7k.cut_merge_done_exit+97)/98-small_round) ((N.max Qb7k.cut_merge_cleanup_price QbBb.low_quick_price+31)/32)).
Definition joint_frames_total:=Eval vm_compute in ledger_total small_round unit_fee revert_exit tx_credit (tx_credit+130).
Definition joint_frames_paid:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) tx_body sys ->
returns_paid lean_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total).
Lemma expanded:given_in_rounds round_given ->covered_starts(fun _ _ s0 k=>Qcr6.five_split QG.entry_call (set_clock k s0) lean_rate small_round).
Proof.
intro G;refine(covered_map _ _ _ (quick_given quick_price Qcgz.checked G)).
assert(Le:quick_price<=small_round)by(vm_compute;discriminate).
intros input ctxt s0 k Rows a b i Reach Map Has Run W;destruct(Rows a b i Reach Map Has Run W)as[H [K|K]];split;auto;left;lia.
Qed.
Theorem joint_frames:given_in_rounds round_given ->joint_frames_paid.
Proof.
intro G;change joint_frames_paid with(covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call (set_clock k s0) tx_body sys ->
returns_paid lean_rate tx_body sys (function_body guestFn_run_frames) (ledger_total small_round unit_fee revert_exit tx_credit (tx_credit+130)))).
refine(hot_frames_from Qb7e.read_fee lean_rate small_round unit_fee revert_exit QbBb.low_quick_price Qb7k.cut_merge_done_exit Qb7k.cut_merge_cleanup_price _ _ _ (QbZ2.low_quick_given all_marked G) (Qb7k.cut_merge_cleanup_paid all_marked G) _ _ (Qb7e.read_price all_marked G) _ (expanded G) (revert_dear all_marked G) (Qb7k.cut_merge_finished_dear all_marked G));vm_compute;discriminate.
Qed.
 
Theorem joint_frames_hold:covered_budget destroy_program destroy_given ->blob_price_fine ->joint_frames_paid.
Proof. intros A C;exact(joint_frames(rounds_given_from(budget_within frame_iteration _ _ A)C)). Qed.




Print joint_frames_total.
Print unit_fee.
End QdL6.

Module QdL7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import extra.
Import Ast.
Import Qa1 QU QT QdG Qf4 QQ QN Qhm QgT QaO QJ Qaa Q0Y QyE QeU Qae Qjt QaM QbV Q2d Qah.
Import QO8 QxF QvP QKD QaPv.
Import QaN QwY Qax QdS Qcx QaF.

Open Scope N_scope.
Local Opaque evaluate guest_table source_work.
 
Definition outs:=(option N*N)%type.
Definition out_price (o:outs) (r:option(panSem.result 64)):option N:=match r with None=>fst o|Some _=>Some(snd o) end.
Definition add_outs (n:N) (o:outs):outs:=(option_map (N.add n) (fst o),n+snd o).
Definition fall_max (a b:option N):option N:=match a,b with Some x,Some y=>Some(N.max x y)|Some x,None=>Some x|None,_=>b end.
Definition join_outs (a b:outs):outs:=(fall_max (fst a) (fst b),N.max (snd a) (snd b)).
Definition seq_outs (a b:outs):outs:=match fst a with None=>(None,1+snd a)|Some x=>(option_map (fun y=>1+(x+y)) (fst b),1+N.max (snd a) (x+snd b)) end.
Definition call_outs (n:N) (h:outs):outs:=(Some(n+match fst h with Some x=>x|None=>0 end),n+snd h).
Definition worst (o:outs):N:=match fst o with Some x=>N.max x (snd o)|None=>snd o end.
 
Definition ends (p:prog 64):bool:=match p with panLang.Return _|Raise _ _=>true|_=>false end.
Lemma ends_sound {F} p:ends p=true ->forall s t:state 64 F,evaluate(p,s)=(None,t) ->False.
Proof.
destruct p;try discriminate;intros _ s t E;rewrite evaluate_eqn in E;cbn [evaluate_body] in E;
repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E.
Qed.
Section Rate.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Abbreviation owed:=(owed C).
Definition outs_at (s:state 64 F) p (o:outs):=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work statement_steps p s=Some k ->
exists n,out_price o r=Some n /\k+owed r t<=n+C*room s /\(resumes r=true ->has_heap t).
Definition returns_outs p o:=forall s,reached root start p s ->mapped s ->has_heap s ->outs_at s p o.
Local Abbreviation paid:=(returns_paid C root start).
Lemma outs_worst p o:returns_outs p o ->paid p (worst o).
Proof.
intros P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(n & Q & X & Y);split;[|exact Y].
unfold worst;destruct r as[r|];cbn [out_price] in Q;[injection Q as <-;destruct(fst o);lia|rewrite Q;lia].
Qed.
Lemma paid_outs p n:paid p n ->returns_outs p (Some n,n).
Proof. intros P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X & Y);exists n;split;[destruct r;reflexivity|split;assumption]. Qed.
Lemma paid_leaves p n:ends p=true ->paid p n ->returns_outs p (None,n).
Proof.
intros L P s Re M H r t k E Nt W;destruct(P s Re M H r t k E Nt W)as(X & Y);exists n;split;[|split;assumption].
destruct r as[r|];[reflexivity|exfalso;exact(ends_sound p L s t E)].
Qed.
Lemma outs_seq p q a b:returns_outs p a ->returns_outs q b ->returns_outs (Seq p q) (seq_outs a b).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(P s (reached_child _ _ _ _ _ _ Re (seq_left_run p q s)) M H)as Ps.
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(n & N0 & X & Y);injection W as <-;cbn [out_price] in N0;injection N0 as <-.
destruct a as [[x|] y];cbn [seq_outs fst snd] in *.
+ exists(1+N.max y (x+snd b));split;[reflexivity|split;[change(1+j+owed (Some z) u<=1+N.max y (x+snd b)+C*room s);lia|exact Y]].
+ exists(1+y);split;[reflexivity|split;[change(1+j+owed (Some z) u<=1+y+C*room s);lia|exact Y]].
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate) J)as(n & N0 & X & Y);cbn [out_price] in N0;cbn [QvP.owed resumes] in X.
destruct a as [[x|] y];cbn [fst] in N0;[injection N0 as <-|discriminate N0].
destruct(Q u (reached_child _ _ _ _ _ _ Re (seq_right_run p q s u L)) (mapped_preserved _ _ _ _ L M) (Y eq_refl) _ _ _ E Nt Hw)as(m & M0 & X2 & Y2).
injection W as <-;cbn [seq_outs fst snd];destruct r as[r|];cbn [out_price fst snd] in *.
+ injection M0 as <-;eexists;split;[reflexivity|split;[change(1+(j+h)+owed (Some r) t<=1+N.max y (x+snd b)+C*room s);lia|exact Y2]].
+ rewrite M0;eexists;split;[reflexivity|split;[change(1+(j+h)+owed None t<=1+(x+m)+C*room s);lia|exact Y2]].
Qed.
Lemma outs_left a b n r:out_price a r=Some n ->exists m,out_price (join_outs a b) r=Some m /\n<=m.
Proof. destruct a as[[x|] y],b as[[u|] v],r;cbn;intro E;try discriminate E;injection E as <-;eexists;(split;[reflexivity|lia]). Qed.
Lemma outs_right a b n r:out_price b r=Some n ->exists m,out_price (join_outs a b) r=Some m /\n<=m.
Proof. destruct a as[[x|] y],b as[[u|] v],r;cbn;intro E;try discriminate E;injection E as <-;eexists;(split;[reflexivity|lia]). Qed.
Lemma outs_added n o r m:out_price o r=Some m ->out_price (add_outs n o) r=Some(n+m).
Proof. destruct o as[[x|] y],r;cbn;intro E;try discriminate E;injection E as <-;reflexivity. Qed.
Local Ltac stuck:=eexists;split;[reflexivity|split;[cbn [QvP.owed resumes add_outs snd];lia|discriminate]].
Lemma outs_if e p q a b:returns_outs p a ->returns_outs q b ->returns_outs (If e p q) (add_outs (statement_steps(If e p q)) (join_outs a b)).
Proof.
intros P Q s Re M H r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[[[w]| |]|] eqn:G;try solve[injection W as <-;injection E as <- <-;stuck].
rewrite <-?source_work_unfold in W.
pose proof(reached_child _ _ _ _ _ _ Re (branch_run e p q s w G))as Edge.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn [negb] in *.
- destruct(source_work_total statement_steps q s)as[j J];rewrite J in W;injection W as <-.
destruct(Q s Edge M H _ _ _ E Nt J)as(n & N0 & X & Y);destruct(outs_right a b n r N0)as(m & M0 & Le).
exists(statement_steps(If e p q)+m);split;[exact(outs_added _ _ _ _ M0)|split;[lia|exact Y]].
- destruct(source_work_total statement_steps p s)as[j J];rewrite J in W;injection W as <-.
destruct(P s Edge M H _ _ _ E Nt J)as(n & N0 & X & Y);destruct(outs_left a b n r N0)as(m & M0 & Le).
exists(statement_steps(If e p q)+m);split;[exact(outs_added _ _ _ _ M0)|split;[lia|exact Y]].
Qed.
Lemma outs_dec key sh e q o:returns_outs q o ->returns_outs (Dec key sh e q) (add_outs (statement_steps(Dec key sh e q)) o).
Proof.
intros Q s Re M H r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct(eval s e)as[v|] eqn:V;[|injection W as <-;injection E as <- <-;stuck].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;stuck].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?source_work_unfold in W.
change(set_locals (locals s |+ (key,v)) s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o1 z]eqn:B;injection E as <- <-.
destruct(source_work_total statement_steps q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
destruct(Q (set_var key v s) (reached_child _ _ _ _ _ _ Re (dec_run _ _ _ _ _ _ V Shp)) M H o1 z j B Nt J)as(n & N0 & P & G).
change(room(set_var key v s))with(room s)in P.
exists(statement_steps(Dec key sh e q)+n);split;[exact(outs_added _ _ _ _ N0)|split;[change(statement_steps(Dec key sh e q)+j+owed o1 z<=statement_steps(Dec key sh e q)+n+C*room s);lia|exact G]].
Qed.
Lemma outs_bind key sh f args q a o:
(forall ps body rt,FLOOKUP guest_table f=Some(ps,(body,rt)) ->paid body a) ->returns_outs q o ->
returns_outs (DecCall key sh f args q) (add_outs (statement_steps (DecCall key sh f args q)+a) o).
Proof.
intros P Q s Re M H r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;injection E as <- <-;stuck].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection W as <-;injection E as <- <-;stuck].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
assert(Body:paid body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP guest_table f)as[[ps [b0 r0]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body (set_locals ls (dec_clock s)) (reached_child _ _ _ _ _ _ Re (bound_run key sh f args q s body ls rt En)) M H)as Bd.
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o1 z] eqn:B.
assert (Good:o1<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ B M).
destruct o1 as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;cbn [QvP.owed resumes] in X;
try solve [injection W as <-;injection E as <- <-;eexists;split;[reflexivity|split;[cbn [QvP.owed resumes add_outs snd];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]]].
destruct (andb _ _) eqn:Sh;[|injection W as <-;injection E as <- <-;stuck].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context [source_work _ q ?entry] =>
destruct (source_work_total statement_steps q entry) as [h Hw];rewrite Hw in W;
destruct (evaluate(q,entry)) as [o2 y] eqn:Qe;
destruct(Q entry (reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption)) Mz (Y eq_refl) o2 y h Qe) as (n & N0 & X2 & Y2);
[injection E as <- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
injection E as <- <-;injection W as <-;eexists;split;[exact(outs_added _ _ _ _ N0)|split;[lazymatch goal with |-context[QvP.owed C o2 ?w]=>change(owed o2 w)with(owed o2 y) end;nia|exact Y2]].
Qed.
 
Lemma call_least n h r:exists m,out_price (call_outs n h) r=Some m /\n<=m.
Proof. destruct r;cbn;eexists;(split;[reflexivity|lia]). Qed.
Lemma call_handled n h r m:out_price h r=Some m ->exists x,out_price (call_outs n h) r=Some x /\n+m<=x.
Proof. destruct h as[[a|] b],r;cbn;intro E;try discriminate E;injection E as <-;eexists;(split;[reflexivity|lia]). Qed.
Lemma outs_call kind f args a h:
(forall ps body rt,FLOOKUP guest_table f=Some(ps,(body,rt)) ->paid body a) ->writes_other_heap(panLang.Call kind f args)=true ->
(forall dst tag key p,kind=Some(dst,Some(tag,(key,p))) ->returns_outs p h) ->
returns_outs (panLang.Call kind f args) (call_outs (statement_steps (panLang.Call kind f args)+a) h).
Proof.
intros P Pure Hd s Re M H r t k E good W.
assert(Reduce:(exists dst tag key p x (u:state 64 F) j i,kind=Some(dst,Some(tag,(key,p))) /\reached p x p x /\True /\
evaluate(p,x)=(r,t) /\source_work statement_steps p x=Some i /\reached root start p x /\mapped x /\has_heap x /\
k=statement_steps(panLang.Call kind f args)+(j+i) /\j+C*room x<=a+C*room s) \/
(k+owed r t<=statement_steps(panLang.Call kind f args)+a+C*room s /\(resumes r=true ->has_heap t))).
2:{ destruct Reduce as[(dst & tag & key & p & x & u & j & i & Kd & _ & _ & Ev & Wk & Rx & Mx & Hx & -> & Le)|(X & Y)].
- destruct(Hd _ _ _ _ Kd x Rx Mx Hx r t i Ev good Wk)as(m & M0 & X & Y).
destruct(call_handled (statement_steps (panLang.Call kind f args)+a) h r m M0)as(y & Y0 & Ly);exists y;split;[exact Y0|split;[lia|exact Y]].
- destruct(call_least (statement_steps (panLang.Call kind f args)+a) h r)as(y & Y0 & Ly);exists y;split;[exact Y0|split;[lia|exact Y]]. }
destruct kind as[[dst [[tag [key p]]|]]|].
2,3:right;refine(eq_rect _ (fun v=>k+owed r t<=v+C*room s /\_) (paid_call C root start _ f args a 0 P Pure _ s Re M H r t k E good W) _ _);[intros;discriminate|lia].
pose proof E as E0;pose proof W as W0.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E.
 
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|right;injection W as <-;injection E as <- <-;split;[cbn [QvP.owed resumes];lia|discriminate]].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|right;injection W as <-;injection E as <- <-;split;[cbn [QvP.owed resumes];lia|discriminate]].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
assert(Body:paid body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP guest_table f)as[[ps [b0 r0]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(Body (set_locals ls (dec_clock s)) (reached_child _ _ _ _ _ _ Re (called_run _ f args s body ls rt En)) M H)as Bd.
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:B.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
destruct(Bd _ _ _ B Good J)as(X & Y);change(room(set_locals ls (dec_clock s)))with(room s)in X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ B M).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W,E;cbn [QvP.owed resumes] in X;
try solve [right;injection W as <-;injection E as <- <-;split;[cbn [QvP.owed resumes];try change(room(empty_locals z))with(room z);nia|try discriminate;intros _;exact(Y eq_refl)]].
- right;assert(W1:Some(statement_steps(panLang.Call (Some(dst,Some(tag,(key,p)))) f args)+(j+0))=Some k)by exact W;rewrite N.add_0_r in W1;injection W1 as <-;clear W W0.
destruct(negb _) in E;[injection E as <- <-;split;[cbn [QvP.owed resumes];lia|discriminate]|].
destruct dst as[[kd name]|];[|injection E as <- <-;split;[cbn [QvP.owed resumes];change(room(set_locals (locals s) z))with(room z);nia|intros _;exact(Y eq_refl)]].
destruct(is_valid_value _ _ _ _) in E;injection E as <- <-;[|split;[cbn [QvP.owed resumes];lia|discriminate]].
destruct(Y eq_refl)as(low & Al);destruct kd.
+ split;[lazymatch goal with |- ?l+_ <= ?w=>change(l+C*room z<=w) end;nia|intros _;exists low;exact Al].
+ assert(Ne:name<>strlit "heap_ptr").
{ unfold writes_other_heap in Pure;cbn [keeps_key] in Pure;apply andb_true_iff in Pure as[_ Rest];apply andb_true_iff in Rest as[D _].
cbn [destination_ok] in D;apply bool_decide_spec in D;congruence. }
destruct(room_pointer low z Al)as(hp & Hp & Rz).
lazymatch goal with |-context[QvP.owed C _ ?u]=>assert(Au:allocated_through(w2n hp)(globals u))by
(destruct Hp as(h0 & H0 & B0);exists h0;split;[change(FLOOKUP(globals z |+ (name,v))(strlit "heap_ptr")=Some(ValWord h0));rewrite FLOOKUP_UPDATE;destruct(decide _);[congruence|exact H0]|exact B0]);
pose proof(room_floor _ u Au)as Ru end.
split;[cbn [QvP.owed resumes];nia|intros _;eexists;exact Au].
- destruct(bool_decide(eid=tag)) eqn:Tag;[apply bool_decide_spec in Tag;subst tag|
right;injection W as <-;injection E as <- <-;split;[cbn [QvP.owed resumes];change(room(empty_locals z))with(room z);nia|intros _;exact(Y eq_refl)]].
destruct(FLOOKUP(eshapes s)eid) as [shape|] eqn:Sh;[|right;injection W as <-;injection E as <- <-;split;[cbn [QvP.owed resumes];lia|discriminate]].
destruct(_ && _)%bool eqn:Hv in E;rewrite Hv in W;[|right;injection W as <-;injection E as <- <-;split;[cbn [QvP.owed resumes];lia|discriminate]].
apply andb_true_iff in Hv as [T1 V];apply bool_decide_spec in T1.
rewrite <-?source_work_unfold in W.
lazymatch type of E with evaluate(_,?entry)=_=>
destruct (source_work_total statement_steps p entry) as [i Hw];
left;exists dst,eid,key,p,entry,entry,j,i;split;[reflexivity|split;[apply reached_root|split;[exact Logic.I|split;[exact E|split;[exact Hw|
split;[exact(reached_child _ _ _ _ _ _ Re (handler_run _ _ _ _ _ _ _ _ _ _ _ _ _ En B Sh T1 V))|split;[exact Mz|split;[exact(Y eq_refl)|split;[|change(room entry)with(room z);lia]]]]]]]]];
change(source_work statement_steps p entry)with(source_work statement_steps p entry)in W;rewrite Hw in W;injection W as <-;reflexivity end.
Qed.
End Rate.
 
Section Quote.
Variables (plain:prog 64->option N) (prices rate:mlstring->option N).
Definition atom_outs p:option outs:=match QaPv.row_quote plain prices rate 400%nat p with Some n=>Some(if ends p then None else Some n,n)|None=>None end.
Definition lift2 (g:outs->outs->outs) a b:=match a,b with Some x,Some y=>Some(g x y)|_,_=>None end.
Fixpoint exit_quote (p:prog 64):option outs:=match p with
|Seq a b=>lift2 seq_outs (exit_quote a) (exit_quote b)
|If _ a b=>option_map (add_outs (statement_steps p)) (lift2 join_outs (exit_quote a) (exit_quote b))
|Dec _ _ _ b=>option_map (add_outs (statement_steps p)) (exit_quote b)
|DecCall _ _ f _ b=>match callee_price prices rate f with Some n=>option_map (add_outs (statement_steps p+n)) (exit_quote b)|None=>atom_outs p end
|panLang.Call (Some(_,Some(_,(_,h)))) f _=>if writes_other_heap p then match callee_price prices rate f,exit_quote h with Some n,Some o=>Some(call_outs (statement_steps p+n) o)|_,_=>None end else None
|_=>atom_outs p end.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Hypothesis plain_ok:forall p n,plain p=Some n ->reached_budget root start p n.
Hypothesis prices_ok:reached_env root start prices.
Hypothesis rate_ok:paid_env C root start rate.
Lemma atom_outs_ok p o:atom_outs p=Some o ->returns_outs C root start p o.
Proof.
unfold atom_outs;destruct(QaPv.row_quote _ _ _ _ p)as[n|]eqn:Q;[|discriminate];intro E;injection E as <-.
pose proof(QaPv.row_quote_ok plain prices rate C root start plain_ok prices_ok rate_ok _ p n Q)as P.
destruct(ends p)eqn:L;[exact(paid_leaves C root start p n L P)|exact(paid_outs C root start p n P)].
Qed.
Theorem exit_quote_ok:forall p o,exit_quote p=Some o ->returns_outs C root start p o.
Proof.
fix rec 1;intros p o Q;destruct p;try exact(atom_outs_ok _ _ Q);cbn [exit_quote] in Q.
- destruct(exit_quote p)as[a|]eqn:Qa;[|discriminate Q];injection Q as <-;exact(outs_dec C _ _ _ _ _ _ _ (rec _ _ Qa)).
- destruct(exit_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(exit_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-;exact(outs_seq C _ _ _ _ _ _ (rec _ _ Qa) (rec _ _ Qb)).
- destruct(exit_quote p1)as[a|]eqn:Qa;[|discriminate Q];destruct(exit_quote p2)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-;exact(outs_if C _ _ _ _ _ _ _ (rec _ _ Qa) (rec _ _ Qb)).
- destruct o0 as[[dst [[tag [key h]]|]]|];try exact(atom_outs_ok _ _ Q).
lazymatch type of Q with (if ?w then _ else _)=_=>destruct w eqn:Pure;[|discriminate Q] end.
destruct(callee_price prices rate _)as[n|]eqn:Qa;[|discriminate Q];destruct(exit_quote h)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-.
refine(outs_call C _ _ _ _ _ _ _ (callee_ok C prices rate root start prices_ok rate_ok _ _ Qa) Pure _);intros d tg ky p0 E;injection E as <- <- <- <-;exact(rec _ _ Qb).
- destruct(callee_price prices rate _)as[n|]eqn:Qa;[|exact(atom_outs_ok _ _ Q)].
destruct(exit_quote p)as[b|]eqn:Qb;[|discriminate Q];injection Q as <-;exact(outs_bind C _ _ _ _ _ _ _ _ _ (callee_ok C prices rate root start prices_ok rate_ok _ _ Qa) (rec _ _ Qb)).
Qed.
Definition exit_price p:=option_map worst (exit_quote p).
Theorem exit_price_ok p n:exit_price p=Some n ->returns_paid C root start p n.
Proof. unfold exit_price;destruct(exit_quote p)as[o|]eqn:Q;[|discriminate];intro E;injection E as <-;exact(outs_worst C root start p o (exit_quote_ok p o Q)). Qed.
End Quote.
End QdL7.

Module QdL8.
Import QaJe.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfj Qes.
Import QGn QUd.
Import Parameters.

Import Q81 QaEk Q6r Qa0 QGn QUd.
Import QaDM QaFy QgB.
Import QaB QaxR QaFz QaB6 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGO QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRD QarC QazP Qae Qaqb QsM QeF QbU QaG Qa1 Qag QmB.
Import QaTG Qj7 Qah Qie.
Import QaUu Qlq.
Import QarH QaPK.

Import QaRE QbkW QaND Qayl Qauu QaEJ.


Import QatE QaYz QaoN Qbll Qau.


Import QbeI QgB.
Import QbZg QcG Qhv QaM Qd0 QcR QaF QaO.
Local Abbreviation row:=QarH.bloom_log_row.
Local Abbreviation rows:=QarH.bloom_rows.

Import QcfJ Q4G Qf4 QFB QL3 Q3G QaEb QbAP QuS.
Import QbqK QbZf QadR Qi4.
 
Definition topics_at_most {F}(s:state 64 F) m:=forall v u n,eval s row_lookup=Some v ->
evaluate(address_add,set_var(strlit "log")v s)=(None,u) ->eval u nt_lookup=Some n ->
exists nt,n=ValWord nt /\w2n nt<=m.
Theorem exact_count {F}(s:state 64 F)hp out st pad front data i n:
bloom_setup s hp out st pad front ->has_word s(strlit "p")data ->has_word s(strlit "i")(n2w i) ->
i<n ->row_limits s data n ->receipt_source front out (log_record_at s data i+n2w 16)%w ->
topics_at_most s (w2n(QbE.load_table(memory s)(log_record_at s data i) 16)).
Proof.
intros(M & O & H & S & Hi & Cap & Fit) P I Active (_ & Rows) (High & Free) v u z Read Run Field.
pose proof(budget_read s data i v P I Read)as ->.
set(row:=log_record_at s data i)in *;set(a:=(row+n2w 16)%w)in *.
set(b:=set_var(strlit "log")(ValWord row)s)in *.
assert(Ob:has_word b(strlit "out")out)by(unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O).
assert(L:has_word u(strlit "log")row).
{ destruct(ordinary_call_exit _ _ _ _ _ Run Logic.I)as(vs & pc & ls & sh & val & t & Args & Look & Exec & _ & ->).
unfold b,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Keep:memory u a=memory s a).
{ destruct Free as[Lo|Lo].
- assert(Inv:QarH.bloom_inv s hp out st pad front a u).
{ refine(QarH.bloom_add s hp out st pad front a Hi Cap High ltac:(lia) Lo (QaxR.log_field 0) 20 ltac:(vm_compute;reflexivity) b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))).
- assert(Inv:QaND.bloom_inv s hp out st pad front a u).
{ refine(QaND.bloom_add s hp out st pad front a Hi Cap High Lo ltac:(lia) (QaxR.log_field 0) 20 ltac:(vm_compute;reflexivity) b u _ Run).
exact(conj M(conj Ob(conj H(conj S eq_refl)))). }
exact(proj2(proj2(proj2(proj2 Inv)))). }
exists(QbE.load_table(memory s)row 16);split;[|exact(N.le_refl _)].
rewrite(budget_field u row 16 z L Field);unfold QbE.load_table;unfold a in Keep;rewrite Keep;reflexivity.
Qed.

Lemma few_topics {F}(s:state 64 F)nt m:mapped s ->has_word s(strlit "nt")nt ->
has_word s(strlit "j")(n2w 0) ->w2n nt<=m ->m<=1048576 ->Qf4.work_at s topic_walk (4+1000004*m).
Proof.
intros M Nt J Le Small r t k E Good W.
pose proof(signed_variable_loop s(strlit "j")(strlit "nt")topic_round nt 1000000 eq_refl eq_refl eq_refl(topic_round_budget F) M Nt J r t k E Good W)as B.
change(k<=4+(4+1000000)*log_visits nt)in B.
pose proof(log_visits_count nt m Le ltac:(change(2^63)with 9223372036854775808;lia));lia.
Qed.
Lemma work_shift p:forall a b,declaration_work p (a+b)=declaration_work p a+b.
Proof. induction p;intros;cbn [declaration_work];try lia;rewrite IHp;lia. Qed.
Definition row_base:=declaration_work QarH.bloom_log_row (1+(1000000+declaration_work row_suffix (1+(4+4)))).
Theorem sized_row {F}(s:state 64 F) m:mapped s ->topics_at_most s m ->m<=1048576 ->
Qf4.work_at s QarH.bloom_log_row (row_base+1000004*m).
Proof.
intros M Count Small.
assert(Eq:row_base+1000004*m=declaration_work QarH.bloom_log_row (1+(1000000+declaration_work row_suffix (1+((4+1000004*m)+4))))).
{ unfold row_base;replace(1+(4+1000004*m+4))with((1+(4+4))+1000004*m) by lia;rewrite(work_shift row_suffix (1+(4+4)) (1000004*m)).
generalize(declaration_work row_suffix (1+(4+4)))as a;intro a;replace(1+(1000000+(a+1000004*m)))with((1+(1000000+a))+1000004*m) by lia;rewrite(work_shift QarH.bloom_log_row (1+(1000000+a)) (1000004*m));reflexivity. }
rewrite Eq;set(k:=declaration_work row_suffix (1+((4+1000004*m)+4))).
rewrite whole_row;apply declaration_work_sound;intros v V.
apply seq_work_after;[intros r t j;apply(address_add_price F);exact M|].
intros u Run;pose proof(mapped_preserved _ _ _ _ Run M)as Mu.
unfold k;apply declaration_work_sound;intros n N0 z[= <-].
destruct(Count v u n V Run N0)as(nt & -> & Le).
apply seq_work_after.
- apply(few_topics _ nt);[exact Mu| | |exact Le|exact Small];unfold has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros y Step r t j;apply(next_row_price F);exact(mapped_preserved _ _ _ _ Step Mu).
Qed.
Lemma row_base_small:row_base+4<=40000*64.
Proof. vm_compute;discriminate. Qed.
Definition row_inv {F}(s:state 64 F)hp out st pad front logs n fuel:=
bloom_setup s hp out st pad front /\ log_layout s logs(receipt_source front out) /\
log_count_at s logs=n /\ has_word s(strlit "p")(log_data_at s logs) /\
has_word s(strlit "n")(n2w n) /\ exists i,i<=n /\has_word s(strlit "i")(n2w i) /\fuel=n-i.
Definition size_inv {F}(s:state 64 F)hp out st pad front logs n (total m:N):=
bloom_setup s hp out st pad front /\ log_layout s logs(receipt_source front out) /\
log_count_at s logs=n /\ has_word s(strlit "p")(log_data_at s logs) /\
has_word s(strlit "n")(n2w n) /\ exists i,i<=n /\has_word s(strlit "i")(n2w i) /\
log_budget s(log_data_at s logs)n=total /\m=40000*(total-log_budget s(log_data_at s logs)i).
Lemma budget_grows {F}(s:state 64 F) d i n:i<=n ->log_budget s d i<=log_budget s d n.
Proof.
intro L;replace n with(i+(n-i)) by lia;generalize(n-i) as e;intro e;rewrite <-(N2Nat.id e);induction(N.to_nat e)as[|k IH];[rewrite N.add_0_r;lia|].
rewrite Nat2N.inj_succ,<-N.add_1_r,N.add_assoc,budget_next;lia.
Qed.
Lemma budget_memory {F}(s t:state 64 F) d n:memory t=memory s ->log_budget t d n=log_budget s d n.
Proof.
intro E;rewrite <-(N2Nat.id n);induction(N.to_nat n)as[|k IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r,!budget_next,IH;unfold row_size_at,log_record_at;rewrite E;reflexivity.
Qed.
Lemma sized_rows {F}(s:state 64 F)hp out st pad front logs n total m:
size_inv s hp out st pad front logs n total m ->Qf4.work_at s rows (4+m).
Proof.
intros Init r t k E Good W.
refine(N.le_trans _ (4+0+m) _ (spent_loop_work statement_steps (Cmp asm.Less(Var Local(strlit "i"))(Var Local(strlit "n"))) row
(fun s fuel=>size_inv s hp out st pad front logs n total fuel) 0 _ m s r t Init E Good k W) _);[|lia].
intros x fuel flag res u (Setup & Layout & Len & P & Nn & i & Le & I & Tot & ->) G NZ Live B Ok h Work.
pose proof Layout as(D & C & Bounds & Cells);rewrite Len in Bounds,Cells;pose proof(proj1 Bounds)as Lim.
pose proof(eval_cmp_less x (Var Local(strlit "i")) (Var Local(strlit "n")) (n2w i)(n2w n) I Nn)as Guard.
rewrite small_lt_warm in Guard by lia;rewrite Guard in G.
destruct(N.ltb_spec i n)as[L|Ge];[|injection G as <-;contradiction].
pose proof(sized_row (dec_clock x) _ (proj1 Setup)
(exact_count (dec_clock x) hp out st pad front (log_data_at x logs) i n Setup P I L Bounds (proj1(proj2(Cells i L)))) (proj1(proj2 Bounds i L)) res u h B Ok Work)as Row.
change(memory(dec_clock x))with(memory x)in Row;change(log_record_at(dec_clock x)(log_data_at x logs)i)with(log_record_at x(log_data_at x logs)i)in Row.
pose proof(budget_next x (log_data_at x logs) i)as Next;unfold row_size_at in Next;cbv zeta in Next.
pose proof(budget_grows x (log_data_at x logs)(i+1)n ltac:(lia))as Grow;rewrite Tot in Grow.
pose proof row_base_small as Base;unfold QbE.load_table in *.
destruct res as[v|];[pose proof(byte_flow_sound row eq_refl _ _ _ B)as Fl;destruct v;try contradiction;lia|].
destruct(row_step_frame (dec_clock x) u hp out st pad front Setup B)as(Su & Keep).
destruct(log_layout_frame x u logs _ Layout Keep)as(LayoutU & _).
assert(Cn:log_count_at u logs=log_count_at x logs)by(unfold log_count_at,QbE.load_table;rewrite Keep by exact C;reflexivity).
assert(Cp:log_data_at u logs=log_data_at x logs)by(unfold log_data_at,QbE.load_table;rewrite Keep by exact D;reflexivity).
assert(Same:forall j,j<=n ->log_budget u(log_data_at x logs)j=log_budget x(log_data_at x logs)j).
{ intros j Lj;rewrite <-(N2Nat.id j) in *;induction(N.to_nat j)as[|q IH];[reflexivity|].
rewrite Nat2N.inj_succ,<-N.add_1_r in *;rewrite !budget_next,IH by lia;f_equal.
destruct(Cells (N.of_nat q) ltac:(lia))as(C1 & C2 & C3);cbv zeta in C2,C3.
unfold row_size_at,log_record_at,QbE.load_table in *;cbv zeta;rewrite(Keep _ C1);change(memory(dec_clock x))with(memory x);rewrite(Keep _ C2),(Keep _ C3);reflexivity. }
exists(40000*(total-log_budget x(log_data_at x logs)(i+1)));split;[lia|split;[|change(statement_steps(While _ _))with 4;lia]].
unfold size_inv;split;[exact Su|split;[exact LayoutU|rewrite Cn,Cp;split;[exact Len|]]].
split;[unfold has_word;rewrite(framed_sound (strlit "p")row eq_refl _ _ _ B Logic.I);exact P|].
split;[unfold has_word;rewrite(framed_sound (strlit "n")row eq_refl _ _ _ B Logic.I);exact Nn|].
exists(i+1);split;[lia|split;[|split;[rewrite Same by lia;exact Tot|rewrite Same by lia;reflexivity]]].
pose proof(nested_stride_sound (strlit "i")row 1 eq_refl (dec_clock x)(n2w i) I)as Nxt.
rewrite B in Nxt;rewrite <-word_add_n2w;exact Nxt.
Qed.
Definition clear_bloom:=dynamic_clear(loc "out")(Const(n2w 256)).
Definition bloom_tail:=match function_body guestFn_logs_bloom with Seq _ q=>q|_=>panLang.Skip end.
Lemma clear_bloom_price F:@fine_budget F statement_steps clear_bloom 1000000.
Proof.
refine(goes_budget F sharp_log_table 4 _ [] _ (sharp_log_table_ok F) _).
intros vs w L;destruct vs;[|discriminate L].
unfold sharp_log_table,clear_bloom,dynamic_clear,loc;open_step;gwalk;try solve[settle|few_bytes].
all:known_prices;unfold after in *;lia.
Qed.
Lemma bloom_return F:@fine_budget F statement_steps (panLang.Return(Const(n2w 0))) 2.
Proof.
refine(goes_budget F [] 2 _ [] _ specs_nil _).
intros vs w L;destruct vs;[|discriminate L];open_step;gwalk;unfold after;lia.
Qed.
Import Qayl.
Lemma count_by_budget {F}(s:state 64 F) logs:
64*log_count_at s logs<=receipt_budget s logs.
Proof.
unfold receipt_budget,log_budget.
generalize (log_data_at s logs) as d;intro d.
generalize (log_count_at s logs) as n;intro n.
rewrite <-(N2Nat.id n) at 1.
induction (N.to_nat n) as [|i IH].
- cbn;lia.
- rewrite Nat2N.inj_succ;cbn [row_prefix];unfold row_size_at;lia.
Qed.
Theorem priced_bloom {F}(s:state 64 F)hp out st pad front logs:
bloom_setup s hp out st pad front ->has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front out) ->
receipt_budget s logs<=w2n heap_limit ->
Qf4.work_at s (function_body guestFn_logs_bloom) 118120000000000.
Proof.
intros Setup Logs Data Budget;pose proof Setup as(M & O & H & S & Hi & Cap & Fit).
set(cost:=118120000000000-2000000).
assert(Q:Qf4.work_at s (Seq clear_bloom bloom_tail)(1+(1000000+declaration_work bloom_tail(1+(cost+2))))).
{ apply seq_work_after;[intros r t j;apply(clear_bloom_price F);exact M|].
intros u Clear.
assert(Phys:heapEnd+256<dimword 64)by(vm_compute;reflexivity).
destruct(dynamic_clear_range s u (loc "out")(Const(n2w 256)) out 256 (proj1 M) O eq_refl ltac:(vm_compute;reflexivity) ltac:(lia) Clear)as(L & G & Keep).
assert(Mu:mapped u)by exact(mapped_preserved _ _ _ _ Clear M).
assert(Lu:has_word u(strlit "logs")logs)by(unfold has_word;rewrite L;exact Logs).
assert(Preserve:forall a,receipt_source front out a ->memory u a=memory s a).
{ intros a (_ & [Lo|Lo]);apply Keep;[left;exact Lo|right;lia]. }
destruct(log_layout_frame s u _ _ Data Preserve)as(Layout & Same).
pose proof(count_by_budget u logs)as Count;rewrite Same in Count;change(w2n heap_limit)with 2952790016 in Budget.
apply declaration_work_sound;intros n Nv p Pv i [= <-].
pose proof(QatQ.loaded_word _ _ _ _ _ (increment_eval u _ _ (n2w 8) Lu)(QbE.loaded_word _ _) Nv)as NE.
set(d:=set_var(strlit "n")n u)in *.
assert(Ld:has_word d(strlit "logs")logs)by(unfold d,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Lu).
pose proof(QatQ.loaded_word _ _ _ _ _ (increment_eval d _ _ (n2w 0) Ld)(QbE.loaded_word _ _) Pv)as PE.
change(p=ValWord(log_data_at u logs))in PE;subst p.
set(head:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "p")(ValWord(log_data_at u logs))d)).
assert(Init:size_inv head hp out st pad front logs (log_count_at u logs)(log_budget head (log_data_at u logs)(log_count_at u logs))(40000*(log_budget head (log_data_at u logs)(log_count_at u logs)-log_budget head (log_data_at u logs) 0))).
{ assert(Hu:heap_ptr_at u hp)by(unfold heap_ptr_at;rewrite G;exact H).
assert(Su:keccak_scratch_layout u st pad front)by(unfold keccak_scratch_layout;rewrite G;exact S).
unfold row_inv;split.
- split;[exact Mu|split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE,L;exact O|]].
exact(conj Hu(conj Su(conj Hi(conj Cap Fit)))).
- split;[exact Layout|split;[reflexivity|]].
split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity|].
split;[unfold head,d,has_word;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold log_count_at;rewrite n2w_w2n,NE;reflexivity|].
exists 0;split;[lia|split;[unfold head,has_word;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|split;reflexivity]]. }
apply(seq_work_after rows (panLang.Return(Const(n2w 0))) head cost 2).
- intros r t j E Good W;pose proof(sized_rows _ _ _ _ _ _ _ _ _ _ Init r t j E Good W)as B.
pose proof(budget_memory u head (log_data_at u logs)(log_count_at u logs) eq_refl)as Hb;change(log_budget u (log_data_at u logs)(log_count_at u logs))with(receipt_budget u logs)in Hb;rewrite Same in Hb;unfold cost;lia.
- intros y Step r t j;apply(bloom_return F);exact(mapped_preserved _ _ _ _ Step Mu). }
intros r t j E Good W;refine(N.le_trans _ _ _ (Q r t j E Good W) _);vm_compute;discriminate.
Qed.
End QdL8.

Module QcI9.
Import QaJe.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfj Qes.
Import QGn QUd.
Import Parameters.

Import Q81 QaEk Q6r Qa0 QGn QUd.
Import QaDM QaFy QgB.
Import QaB QaxR QaFz QaB6 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGO QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRD QarC QazP Qae Qaqb QsM QeF QbU QaG Qa1 Qag QmB.
Import QaTG Qj7 Qah Qie.
Import QaUu Qlq.
Import QarH QaPK.

Import QaRE QbkW QaND Qayl Qauu QaEJ.


Import QatE QaYz QaoN Qbll Qau.


Import Qa9 QJ Qat QaPK QaRE.

Import QbNP QdL8 QbeI Qf4.
Definition bloom_site_budget {F}(en:state 64 F):=forall p ls rt,QJ.entry_call en(strlit "logs_bloom")[loc "logs";loc "bloom"]p ls rt ->
Qf4.work_at (set_locals ls(dec_clock en)) p 118120000000000.
Import Qayl.
Lemma bloom_ready {F}(s en:state 64 F)hp buf st pad front g yes no logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
w2n buf<=w2n hp ->has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
receipt_budget s logs<=w2n heap_limit ->
lreach (receipt_bloom_scope g yes no) s receipt_bloom_call en ->bloom_site_budget en.
Proof.
intros M H Fit S Older Logs Data Budget R.
destruct(lexical_alloc s en (strlit "bloom")(Const(n2w 256)) _ 256 hp M H Fit ltac:(vm_compute;reflexivity) eq_refl R)
as(b & Mb & L & Mem & Hb & Room & Top & Body & G).
pose proof(bloom_lexical_site _ _ _ _ _ Body)as ->.
assert(Ob:has_word en(strlit "bloom")hp)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Lb:has_word en(strlit "logs")logs)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact Logs).
assert(Layout:keccak_scratch_layout en st pad front)by(unfold keccak_scratch_layout in *;rewrite G,!FLOOKUP_UPDATE;exact S).
intros pc ls sh (vs & Args & Look & _).
cbn [OPT_MMAP eval loc]in Args;rewrite Lb,Ob in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_bloom")=Some([(strlit "logs",One);(strlit "out",One)],(function_body guestFn_logs_bloom,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mb),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
match goal with |- Qf4.work_at ?e _ _=>set(entry:=e)end.
assert(O:has_word entry(strlit "out")hp)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(B:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Cap:w2n heap_limit<=heapEnd)by(vm_compute;discriminate || reflexivity).
refine(priced_bloom entry _ hp st pad front logs (conj Mb(conj O(conj Hb(conj Layout(conj Top(conj (N.le_trans _ _ _ Fit Cap) Room)))))) B _ _).
all: destruct(log_layout_frame s entry logs _ Data ltac:(intros a _;change(memory en a=memory s a);rewrite Mem;reflexivity))as((D & C & Bounds & Cells) & Same).
2: rewrite Same;exact Budget.
assert(Shift:forall a,receipt_source front buf a ->receipt_source front hp a).
{ intros a (Hi & Free);split;[exact Hi|unfold log_cell_free in *;lia]. }
split;[exact(Shift _ D)|split;[exact(Shift _ C)|split;[exact Bounds|]]].
intros i I;destruct(Cells i I)as(P & A & Z);exact(conj(Shift _ P)(conj(Shift _ A)(Shift _ Z))).
Qed.
End QcI9.

Module QdL9.
Import QaJe.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfj Qes.
Import QGn QUd.
Import Parameters.

Import Q81 QaEk Q6r Qa0 QGn QUd.
Import QaDM QaFy QgB.
Import QaB QaxR QaFz QaB6 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGO QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRD QarC QazP Qae Qaqb QsM QeF QbU QaG Qa1 Qag QmB.
Import QaTG Qj7 Qah Qie.
Import QaUu Qlq.
Import QarH QaPK.
Import QaRE QaxR Qbjp.

Import QatE QbuZ Qauu Qayl QaEJ.
Import QbD7 QbNP QcI9 Qa9.

Theorem lexical_fields {F}(s t:state 64 F) buf hp st pad front guard g yes no logs:
mapped s ->heap_ptr_at s hp ->w2n buf<=w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "start")(buf+n2w 1)%w ->has_word s(strlit "p")(buf+n2w 10)%w ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front buf) ->
w2n buf+receipt_budget s logs+400<=w2n hp ->
lreach(receipt_fields guard g yes no) s receipt_bloom_call t ->bloom_site_budget t.
Proof.
intros M H Room S St P Logs Data Budget Run;assert(Phys:w2n heap_limit+256<=heapEnd /\heapEnd+256<dimword 64)by(vm_compute;split;discriminate || reflexivity).
set(p:=(buf+n2w 10)%w)in *;assert(Pos:w2n p=w2n buf+10)by(unfold p;apply frame_slot_offset;lia).
destruct(QdR.lreach_seq _ _ _ _ _ Run)as[(Bad & _)|[Bad|(u & Status & Tail)]];[discriminate Bad|no_bloom Bad|].
destruct(QdR.lreach_seq _ _ _ _ _ Tail)as[(Bad & _)|[Bad|(v & Advance & Tail2)]];[discriminate Bad|no_bloom Bad|].
destruct(status_frame s u guard p P Status)as(L & G & W).
assert(Pu:has_word u(strlit "p")p)by(unfold has_word;rewrite L,FLOOKUP_UPDATE;exact P).
assert(Wu:has_word u(strlit "w")(n2w 1))by(unfold has_word;rewrite L,FLOOKUP_UPDATE;reflexivity).
pose proof(copy_width_effect "p" "p" u v p 1 Pu Wu Advance)as ->;set(p1:=(p+n2w 1)%w);set(v:=set_var(strlit "p")(ValWord p1)u)in *.
assert(V:has_word v(strlit "p")p1)by(unfold v;at_words).
assert(Pos1:w2n p1=w2n p+1)by(unfold p1;apply frame_slot_offset;lia).
assert(Sv:has_word v(strlit "start")(buf+n2w 1)%w)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact St).
destruct(QdR.lreach_seq _ _ _ _ _ Tail2)as[(Bad & _)|[Bad|(x & Word & Tail3)]];[discriminate Bad|no_bloom Bad|].
destruct(QdR.lreach_seq _ _ _ _ _ Tail3)as[(Bad & _)|[Bad|(y & Inc & Scope)]];[discriminate Bad|no_bloom Bad|].
assert(Both:evaluate(emit_word(loc "cumulative_gas"),v)=(None,y))by(exact(join_normal_steps _ _ _ _ _ Word Inc)).
assert(Mv:mapped v)by exact(mapped_preserved _ _ _ _ Status M).
destruct(word_emission_range v y p1 (loc "cumulative_gas")(proj1 Mv) V ltac:(lia) Both)as(n & Size & Py & Gy & Area).
assert(Pos2:w2n(p1+n2w n)%w=w2n p1+n)by(apply frame_slot_offset;lia).
assert(Sy:has_word y(strlit "start")(buf+n2w 1)%w)by(unfold has_word;rewrite(framed_sound(strlit "start")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Sv).
assert(Gy':globals y=globals s)by exact(eq_trans Gy G).
assert(Hy:heap_ptr_at y hp)by(unfold heap_ptr_at;rewrite Gy';exact H).
assert(Layout:keccak_scratch_layout y st pad front)by(unfold keccak_scratch_layout;rewrite Gy';exact S).
assert(Lv:has_word v(strlit "logs")logs)by(unfold v,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,L,FLOOKUP_UPDATE;exact Logs).
assert(Ly:has_word y(strlit "logs")logs)by(unfold has_word;rewrite(framed_sound(strlit "logs")(emit_word(loc "cumulative_gas"))eq_refl _ _ _ Both Logic.I);exact Lv).
assert(Keep:forall a,receipt_source front buf a ->memory y a=memory s a).
{ intros a (_&Free);unfold log_cell_free in Free;rewrite Area by lia;apply W;lia. }
destruct(log_layout_frame s y logs _ Data Keep)as(DataY&Eq).
exact(bloom_ready y t hp buf st pad front g yes no logs (mapped_preserved _ _ _ _ Both Mv) Hy (proj2 Room) Layout (proj1 Room) Ly DataY ltac:(rewrite Eq;lia) Scope).
Qed.
End QdL9.

Module QdMa.
Import QaJe.
Import alist.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import finite_map.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.

Import Ast.
Import Qaj Qaa.
Import QN QT QU QaA QQ Qa8 QLZ QL0 QQt Qes QwZ Qat Qkc QZ Qcy QbQ.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import QdD Qa1 QarY QcP Qha Qau Qci Qfj Qes.
Import QGn QUd.
Import Parameters.

Import Q81 QaEk Q6r Qa0 QGn QUd.
Import QaDM QaFy QgB.
Import QaB QaxR QaFz QaB6 QsB.
Local Ltac at_words:=unfold has_word;cbn [set_var set_locals dec_clock locals];rewrite !FLOOKUP_UPDATE;reflexivity || assumption.
Import QaGO QcR QaM Qau QaT Qaj.
Import ast.
Import Qad QaRD QarC QazP Qae Qaqb QsM QeF QbU QaG Qa1 Qag QmB.
Import QaTG Qj7 Qah Qie.
Import QaUu Qlq.
Import QarH QaPK.
Import QaRE QaxR Qbjp.
Import QbuZ Qbp QnC.

Import QNW QbD7 Qauu Qayl QatE QaEJ.

Import QbNP QcI9 QdL9 Qa9 QJ.

Theorem receipt_reached_bloom {F}(s t:state 64 F) hp st pad front logs:
mapped s ->heap_ptr_at s hp ->w2n hp<=w2n heap_limit ->keccak_scratch_layout s st pad front ->
has_word s(strlit "logs")logs ->log_layout s logs(receipt_source front hp) ->
lreach (function_body guestFn_encode_receipt) s receipt_bloom_call t ->bloom_site_budget t.
Proof.
intros M H Fit S Logs Rows Run.
destruct(QdR.lreach_deccall _ _ _ _ _ _ _ _ Run)as[(Bad & _)|(pc & ls & sh & val & mid & (vs & Args & Look & _) & Bound & _ & Alloc)];[discriminate Bad|].
rewrite(proj1 M)in Look;lazymatch type of Bound with evaluate(_,?en)=_=>pose proof(arithmetic_reader_sound 8(strlit "logs_encoded_bound")ltac:(vm_compute;reflexivity)vs pc ls sh Look en mid _ (proj1 M)Bound)as Data end.
injection Data as Mem G;lazymatch type of Alloc with lreach _ ?en _ _=>set(b:=en)in * end.
assert(Mb:mapped b)by exact(mapped_preserved _ _ _ _ Bound M).
assert(Hb:heap_ptr_at b hp)by(unfold heap_ptr_at;change(globals b)with(globals mid);rewrite G;exact H).
change(OPT_MMAP(eval s)[loc "logs"]=Some vs)in Args;cbn [OPT_MMAP eval loc]in Args;rewrite Logs in Args;injection Args as <-.
assert(Fn:FLOOKUP guest_table(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(function_body guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Bound with evaluate(_,?en)=_=>set(entry:=en)in * end.
assert(Le:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(log_layout_frame s entry logs _ Rows ltac:(intros;reflexivity))as(Re&Eq).
destruct(logs_bound_return entry mid logs val Le (proj1(proj2(proj2 Re))) Bound)as(V&Small).
rewrite Eq in V,Small.
assert(B:has_word b(strlit "bound")(n2w(receipt_budget s logs)))by(unfold b,has_word;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE,V;reflexivity).
assert(Sz:eval b receipt_alloc_size=Some(ValWord(n2w(receipt_budget s logs+400)))).
{ unfold receipt_alloc_size;cbn [eval OPT_MMAP loc];rewrite B;rewrite <-word_add_n2w;reflexivity. }
destruct(lexical_alloc b t (strlit "buf")receipt_alloc_size _ (receipt_budget s logs+400) hp Mb Hb Fit Small Sz Alloc)as(c & Mc & Lc & Mcb & Hc & Room & Top & Body & Gc).
assert(Buf:has_word c(strlit "buf")hp)by(unfold has_word;rewrite Lc,FLOOKUP_UPDATE;reflexivity).
assert(Layout:keccak_scratch_layout c st pad front)by(unfold keccak_scratch_layout in *;rewrite Gc,!FLOOKUP_UPDATE;change(globals b)with(globals mid);rewrite G;exact S).
destruct(Qls.lreach_dec _ _ _ _ _ _ _ Body)as[(Bad & _)|(start & Read & Run1)];[discriminate Bad|].
change(eval c(increment(strlit "buf")(n2w 1))=Some start)in Read;rewrite(increment_eval _ _ _ _ Buf)in Read;injection Read as <-.
set(d:=set_var(strlit "start")(ValWord(hp+n2w 1)%w)c)in *.
assert(St:has_word d(strlit "start")(hp+n2w 1)%w)by(unfold d;at_words).
destruct(Qls.lreach_dec _ _ _ _ _ _ _ Run1)as[(Bad & _)|(p & Read & Run2)];[discriminate Bad|].
change(eval d(increment(strlit "start")(n2w 9))=Some p)in Read;rewrite(increment_eval _ _ _ _ St),<-WORD_ADD_ASSOC,word_add_n2w in Read;injection Read as <-.
destruct(Qls.lreach_dec _ _ _ _ _ _ _ Run2)as[(Bad & _)|(w & _ & Fields)];[discriminate Bad|].
lazymatch type of Fields with lreach _ ?en _ _=>set(head:=en)in * end.
assert(A:has_word head(strlit "start")(hp+n2w 1)%w)by(unfold head,d;at_words).
assert(P:has_word head(strlit "p")(hp+n2w 10)%w)by(unfold head;at_words).
change(lreach(receipt_fields(nonzero_receipt "succeeded")(nonzero_receipt "tx_type")typed_receipt_pair plain_receipt_pair) head receipt_bloom_call t)in Fields.
assert(Lh:has_word head(strlit "logs")logs).
{ unfold head,d,has_word;cbn [set_var set_locals locals];rewrite !FLOOKUP_UPDATE,Lc,FLOOKUP_UPDATE.
unfold b;cbn [set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Logs. }
assert(Keep:forall a,receipt_source front hp a ->memory head a=memory s a).
{ intros a _;change(memory c a=memory s a);rewrite Mcb;exact(f_equal(fun m=>m a)Mem). }
destruct(log_layout_frame s head logs _ Rows Keep)as(Rh&Eqh).
exact(lexical_fields head t hp _ st pad front _ _ _ _ logs Mc Hc ltac:(lia) Layout A P Lh Rh ltac:(lia) Fields).
Qed.
End QdMa.

Module QdMb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QT QU QaB Qat QQ Qag Qcc QaM QaG Qae QbP QaC QZ QfZ QeZ Qdg QcD Qba QaI Qad.

Open Scope N_scope.
Local Opaque evaluate guest_table.

Import QJ Qaf Qbs Qch Qjc Qbz Qf1 Qai QbN QG.
Import QZI Qgd QfE QbY Qeo.
Import QY QG2 Qfb QagG QaM QjK QiQ Qih.
Import alignment.
Import QvT Qa5 QeW QaL Qb7 Qbu Qbp Qag Qbt Quk QeY Qan QbC Qbo QbH.
Import Qi3 Qbh Qao Qd9 QhT.
Import Qtr QcL Qc8 Qab.
Import QFl Qpe.
Import Qf9 Qbr Qbb QdU QaV Qbv QcP Qa8 Qaf.
Import Qay Qch Qce Qnd Qcx Qnq QcB QbR Qdx Qcl ProtectedGlobal QaP QcK Qjr Qgg QalA.
Import QzQ QNW QI2 Qie Qah QbU Qap QLX Qke QaG.

Import QwB QawF QbkX QatE Qauu.

Import Qba7 QcHi QdMa QcI9.
Theorem receipt_bloom_bound {F}(s en:state 64 F) out:
mapped s ->pointer_property(above_floor(w2n out+96))s ->receipt_sponge s out ->
reached receipt_prefix s (function_body guestFn_encode_receipt)en ->
receipt_log_inputs en ->
forall t,reached (function_body guestFn_encode_receipt)en (function_body guestFn_logs_bloom)t ->
Qf4.work_at t (function_body guestFn_logs_bloom) 118120000000000.
Proof.
intros M Floor (Physical & Layout) At Inputs t Path.
destruct(encoder_entry_heap s out M Floor en At)as(hp & H & Low & Hi).
pose proof(encoder_entry_layout s M en At Layout)as Actual.
destruct(Inputs hp H Hi)as(logs&L&Rows).
pose proof(path_mapped _ _ _ _ M At)as Me.
destruct(bloom_at_encoder en t (proj1 Me) Path)as(u & ls & rt & Lex & Ent & ->).
exact(receipt_reached_bloom en u hp _ _ _ logs Me H Hi Actual L Rows Lex _ ls rt Ent).
Qed.
End QdMb.

Module Qc6Q.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import alignment.
Import words alignment.
Import SourceSemantics.
Import SourceSemantics.
Import finite_map alist.
Import HostMemory.

Import QEP QaO QaF Qf9 Qax Qdy Qce Qah9 QTW QV7 QbB QGq QSd QaZ Qbm Qah0 Q8T Qcj QcV Qb3 Qqn QtK QEK QmD QdW QkO QHZ QQj QG3 QMd QbJ QdH Qbx QZR Qcy QFU QSp QSP Qe8 Qcr QcF Qib Qcz Qv5 QqL Qkk QaS Qcv QuB QeT Qaq QT5 QmE QzO QoP Qh1 Qc7 QeC Qyr QTY Qsm QbZ Qso QlX Qp4 QcC QtA Qdh Qi6 Qrh QK1 Qkt Qa2 QaD QaX QWQ Qpc Qez Qjn Qtg QhZ QS6 QKx Qzi QaA Qub Q7i Que Qeu Qo1 Qkm Q7U Ql9 QsY Qby Q2T QGP QOx Qmm QoZ Qj5 Qln QnI Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qgo Qik Qsf Qrx QlV Qn1 Q7r QQT QO1 QbF QuE Qkv QCO QbI Q8S Qb1 Qfl QBu QAg Qxq QvG QpM QQz Q7K QJ8 Qnw QRj QNn QN0 QaAd Qa0w Q1p QaUx QaZb Qqs Qmx Qa0v QaHi Qat Qcc QaG QbP QaC QfZ QeZ Qdg QcD Qba QaI Qbs Qch Qjc Qf1 QbN Qgd QfE QbY Qeo QG2 QagG QaM QjK QiQ Qih QeW Qb7 Qbu Qbp Quk QeY QbC Qbo QbH Qao QhT QalA Qtr QFl Qpe QaGp QaW1 QLX QkF Qaqe QoC Qwx Qa0E QJW QaLY Qfu Qaj QI2 QawF QaPX QaNh Qajy Qarc QdK QpH QbS ProtectedGlobal QazC QwB Qbt QxM Qa1H QaGb Qo2 QVC Qyt QTk QjE Qh2 QjC QS4 QajX QaWu QaRh QkL QbK QbW Qdi Q2A QcA QkH QhR Q4k Qu2 Q33 Qb6 QY Qah QZN Qap QaU QcZ Qtp Qp6 QNi Qab QjV Qde QFE QFu Qam Qad QsX QcJ Qcb QYe QTO QeD Qcd Qbb Qbr Qke QkS QZU Qhe QhY QjM QdU Qau Q6c Q5W Qdn QmJ QhW QaJ QtX Qaz QaE Qa7 Qbv Qas Qdd QFJ Qar Qaw QaR QyN QgW Qae Qpr Q4o Qag Qiq QEZ Qac QVH Qbj Qbq Qbc QIs Q0f Q7s Qtb QHD QHd Q08 QG0 QHE Q6Y Qbk QZ QxY ReceiptHistoryRelocationStep ReceiptHistoryCoveredTransfer ReceiptHistoryCoveredDestroy QT0 Q5G Qym Qcg QaN Q7a Q4D QU Q79 Q5Y Qaaq Q8K QaaM Qaar Qabm Qaad Qab2 QacD Qaa7 Qadk Q3F Qaem Q9o Q3P QaaN Qae7 Q8r Q5f Q2U QbU QaY QalN QlR Qaen Qiz Qhu QVQ QaQ Qh5 Qpp QqW Qh6 Qjd QaqF QkB Qhr Qgz Qkz QZI QafC QasA Qaa8 QasB QaqJ.
Import QfS.
Import QN QT Qhm QG QQ QJ Qaa Qak Qav Qfb Qdk Qai QaL Qan QbX QaV Qay QaB QvT Qa5 Qbz Qi3 QcI QcU Qbh QcK Qcl QzQ Qba7 QaH QaP QdE QBV QL2 Q36.
Import Qaf Qc8 Qd9 Qab1 QcL QMQ.
Import Basic HostMemory.
Import QBv QrX Qsa Qwv QFC QDl QYh QVR QOK QVY Qvt QFv QaCz.
Import Qa9A Qbbj.
Import QdMb QcIG QcfK QaJJ QKD QT2 Q4p QdG QyE Q0Y Qao.
Import QbX Qay Qbr QaV Qan Qaa Qi3 Qa5 QvT Qbu Qa2w.

Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Local Abbreviation enc:=(function_body guestFn_encode_receipt).
Import Qb67 Qc6F QaF Qayl Qauu QwB Qba7.
Definition receipt_table:list(mlstring*N):=[(strlit "logs_bloom",118120000000000);(strlit "encode_logs",enc_price)].
Definition rest:=match enc with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition rest_price:N:=Eval vm_compute in match counted_quote (full_over receipt_table) 2 rest with Some n=>n|None=>0 end.
Definition receipt_price:=statement_steps enc+(bound_charge+rest_price).
Lemma receipt_computed:counted_quote (full_over receipt_table) 2 rest=Some rest_price.
Proof. vm_compute;reflexivity. Qed.
Theorem receipt_work {F}(en:state 64 F):
(forall t,reached enc en (function_body guestFn_logs_bloom)t ->Qf4.work_at t (function_body guestFn_logs_bloom) 118120000000000) ->
reached_budget enc en rest rest_price.
Proof.
intro Bloom;refine(reached_counted_quote enc en _ 2 (full_over_ok enc en receipt_table _) rest _ receipt_computed).
repeat apply List.Forall_cons;[| |apply List.Forall_nil];intros ps p sh D;cbn [fst snd] in *.
- assert(E:p=function_body guestFn_logs_bloom)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
intros s r t k R _;exact(Bloom s R r t k).
- assert(E:p=function_body guestFn_encode_logs)by(vm_compute in D;injection D as <- <- <-;reflexivity);subst p.
apply everywhere_reached,enc_work.
Qed.

Lemma price_encoder {F}(en:state 64 F) logs safe:mapped en ->has_word en(strlit "logs")logs ->log_layout en logs safe ->
reached_budget enc en rest rest_price -> Qf4.work_at en enc receipt_price.
Proof.
intros M L Rows Tail.
assert(Args:extra.OPT_MMAP(eval en)[Var Local(strlit "logs")]=Some[ValWord logs])by(cbn [extra.OPT_MMAP eval];rewrite L;reflexivity).
refine(live_bound_call (strlit "bound") One (strlit "logs_encoded_bound") _ rest bound_charge rest_price en _ Args _).
intros p ls rt C Look.
assert(Ent:QJ.entry_call en(strlit "logs_encoded_bound")[Var Local(strlit "logs")]p ls rt)by(exists[ValWord logs];auto).
assert(Fn:FLOOKUP guest_table(strlit "logs_encoded_bound")=Some([(strlit "logs",One)],(function_body guestFn_logs_encoded_bound,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Ent with QJ.entry_call _ _ _ _ ?ll _=>set(entry:=set_locals ll(dec_clock en))in * end.
assert(Le:has_word entry(strlit "logs")logs)by(unfold entry,has_word;cbn [set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(log_layout_frame en entry logs _ Rows ltac:(intros;reflexivity))as(Re & _).
pose proof(proj1(proj2(proj2 Re)))as Limits.
split;[exact(cost_bound entry logs M Le (proj1 Limits))|].
intros val u Run;destruct(logs_bound_return entry u logs val Le Limits Run)as(-> & _).
intros r t j;refine(Tail _ r t j _ _).
- eapply reached_child;[exact(reached_root enc en)|];eapply continuation_run;[exact Ent|exact Run|reflexivity|reflexivity].
- exact(mapped_preserved _ _ _ _ Run (M:mapped entry)).
Qed.
Theorem covered_receipt:covered_budget enc receipt_price.
Proof.
refine(covered_map _ _ _(covered_both _ _ covered_facts (receipt_callers_all covered_facts covered_histories)));intros input ctxt s0 k (Facts & Callers).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & _).
intros en r t j At Me E Ok W;destruct(encoder_caller _ en (proj1 M) At)as(caller & Rc & Way).
destruct(Callers caller Rc)as(out & _ & Floor & Sponge & Inputs).
destruct(encoder_entry_heap caller out (path_mapped _ _ _ _ M Rc) Floor en Way)as(hp & H & Low & Hi).
destruct(Inputs I en Way hp H Hi)as(logs & L & Rows).
refine(price_encoder en logs _ Me L Rows (receipt_work en _) r t j E Ok W).
exact(receipt_bloom_bound caller en out (path_mapped _ _ _ _ M Rc) Floor Sponge Way (Inputs I en Way)).
Qed.


Print receipt_price.
End Qc6Q.

Module QdMc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.

Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate guest_table root_lookup.
Import QvP Qat0.
Section Bind.
Context {F:Type} (C:N).
Lemma saving_bind root (start:state 64 F) key sh f args q a b d:
(forall s body ls rt v z,reached root start (DecCall key sh f args q) s -> mapped s ->QJ.entry_call s f args body ls rt -> evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s) ->
(forall ps body rt,FLOOKUP guest_table f=Some(ps,(body,rt)) ->reached_budget root start body a) ->floor_ok (DecCall key sh f args panLang.Skip)=true ->returns_paid C root start q b ->
returns_paid C root start (DecCall key sh f args q) (statement_steps (DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Grow P Ok Q s Re M H r t k E good W.
rewrite source_work_unfold in W;cbn [work_layer] in W;unfold call_work in W.
destruct(evaluate(DecCall key sh f args panLang.Skip,s))as[r0 t0]eqn:D0;pose proof(floor_room _ s t0 r0 Ok M H D0)as Fl.
rewrite evaluate_eqn in E,D0;cbn [evaluate_body] in E,D0.
destruct (extra.OPT_MMAP _ _) as [vs|] eqn:Args;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (lookup_code _ _ _) as [[body [ls rt]]|] eqn:L;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
destruct (clock s=?0) eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E,D0.
apply N.eqb_neq in Z.
assert (En:QJ.entry_call s f args body ls rt) by (exists vs;auto).
assert(Body:reached_budget root start body a).
{ unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP guest_table f)as[[ps [b0 r1]]|] eqn:D;[|discriminate L].
destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L];exact(P _ _ _ eq_refl). }
pose proof(reached_child _ _ _ _ _ _ Re (bound_run key sh f args q s body ls rt En))as Rb.
destruct (evaluate(body,set_locals ls (dec_clock s))) as [o z] eqn:Bd.
assert (Good:o<>Some TimeOut) by (intros ->;injection E as <- _;contradiction).
destruct (source_work_total statement_steps body (set_locals ls (dec_clock s))) as [j J];rewrite J in W.
pose proof(Body _ _ _ _ Rb M Bd Good J)as X.
assert (Mz:mapped z) by exact(mapped_preserved _ _ _ _ Bd M).
destruct o as [res|];[destruct res as [| | | |v|eid exn|ev]|];cbn beta iota in W;
try solve [injection W as <-;injection E as <- <-;injection D0 as <- <-;split;[unfold owed;destruct(resumes _)eqn:R;[destruct(Fl eq_refl)as(U & _);nia|lia]|intro R;exact(proj2(Fl R))]].
destruct (andb _ _) eqn:Sh;[|injection W as <-;injection E as <- <-;split;[cbn [owed resumes];lia|discriminate]].
apply Bool.andb_true_iff in Sh as [S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
rewrite evaluate_eqn in D0;cbn [evaluate_body] in D0;injection D0 as <- <-;destruct(Fl eq_refl)as(U & Y);change(room z<=room s)in U.
lazymatch type of W with context [source_work _ q ?entry] =>
destruct (source_work_total statement_steps q entry) as [h Hw];rewrite Hw in W;
destruct (evaluate(q,entry)) as [o2 y] eqn:Qe;
destruct(Q entry (reached_child _ _ _ _ _ _ Re ltac:(eapply continuation_run;eassumption)) Mz Y o2 y h Qe) as (X2 & Y2);
[injection E as <- _;exact good|exact Hw|];change(room entry)with(room z)in X2 end.
pose proof(Grow _ _ _ _ _ _ Re M En Bd)as G.
pose proof(N.mul_le_mono_l _ _ C G)as Space;rewrite N.mul_add_distr_l in Space.
injection E as <- <-;injection W as <-;split;[change(owed C o2 (set_locals ?l y))with(owed C o2 y);nia|exact Y2].
Qed.
End Bind.
End QdMc.

Module Qcsw.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate guest_table guestAst.
Import Qgb QaL Qce QcK Qcl Qjr QaZ4.
Import QcI5 QiC Qgg.
Import QcI6 Qc6J QxF QvP.
Definition warm_sites {F} root (start:state 64 F):=forall p s,hot p=true ->reached root start p s ->guest_arenas s.
Lemma hot_here {F} (start:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->
unpaired_releases_from QG.entry_call start 0 ->
saved_pair_words QG.entry_call start 0 ->
warm_sites QG.entry_call start.
Proof.
intros M B U P q u Target Site.
destruct hot_tables as(A1 & A2 & A3 & A4).
refine(paired_source_arena hot start u q 0 A1 A2 eq_refl eq_refl A3 _ _ M B U P Target Site (N.le_0_l _)).
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
Lemma saving_space {F} root (start:state 64 F) k sh n stride half q:
warm_sites root start ->
hot(DecCall k sh (strlit "htab_new")(constructor_operands n half) q)=true ->
table_constructor_ok n stride half=true ->
forall s body ls rt v z,reached root start (DecCall k sh (strlit "htab_new")(constructor_operands n half) q) s ->
mapped s ->QJ.entry_call s (strlit "htab_new")(constructor_operands n half) body ls rt ->
evaluate(body,set_locals ls (dec_clock s))=(Some(panSem.Return v),z) ->room z+table_bytes stride half<=room s.
Proof.
intros Sites Target Ok s body ls rt v z R Ms (vs & A & L & _) New.
destruct(Sites _ _ Target R)as(h & fp & sp & Ptr & O).
assert(H:heap_at s h).
{ destruct Ptr as(Hh & _ & _);destruct O as(Low & Top & _ & _ & _ & Ah & _ & _).
exact(conj Hh(conj Ah(conj Low Top))). }
cbn[constructor_operands extra.OPT_MMAP eval]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 Ms),constructor_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of New with evaluate(_,?st)=_=>set(en:=st)in New end.
destruct(table_grows en z h _ _ _ v Ms H Ok eq_refl eq_refl New)as(h1 & H1 & G1).
rewrite(room_at z h1 (proj1 H1) (proj2(proj2(proj2 H1)))).
rewrite(room_at s h (proj1 H) (proj2(proj2(proj2 H)))).
pose proof(proj2(proj2(proj2 H1)));lia.
Qed.
End Qcsw.

Module QdMd.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QacE QEW QWZ QaaO.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qae8 QahP Qadl Qahv QanO Q3j Qaas Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Qm6 Q80 QaFh QaCu QaFj Qaoy Qad2 QaaP QPh.
Import QaG8 Qatl QFX QAR Qc8.
Import QaGA QaIZ QSE QUM Qaa8 QafC QaqJ QaGz QvG Qagw QavN QhT QaI0.
Import QaGC QaI2 Qatm QaHH QaxJ Q1t QBV QL2 Qauf QhK QtZ.
Import Qaww QRP.
Import QMD.
Import QIe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q3i QOJ Q4y QK5 Qafy.
Import QY6 Qm6 Qaiz.
Import QvO QOZ Qalf QalZ QeD.
Import QSv.
Import Qzi.
Import Q0W Q7b QSE Q7K.
Import Qbk QIx QPE QOX Qbl QoJ Qd8 QxQ QIM QyD Qaw Qi3 QaP8 QaBL QzQ QEi QaG Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT QJY Qag Qn6 QVg Qma QXo QWo QaL Qkm Qme Qax Qat Qao Qxf QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck QYN QYO QFU QhZ QnZ Qdr QmD QZX QQQ QX2 QUz QZG Qbu QXp QNZ Qeu Q0m QGw QbP Qjn QaY Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF Q4x Q57 Qcy Q17 Qpx Q4M Qf9 QST QbZ Qa5 Q7L QahK Q2r QLg Qah QfL Qbb QcC Qagq QaJu Qk9 Qcd QaJ7 Qtg Qbh Qez QBu QCO Qet QcV Qb1 Qkt QM2 Qhv Qazk QaDQ QaBG QaGe Qat5 QaIQ Qafv QalW Qn1 Q7M Qamd QGq QkO Qb3 Qalq QFw QaNt QaL9 QaMM QJr Qrl QJI QNu QoC QAj QaQ6 QaR3 QFV QrW Qs7 Qakx QK1 QgL QNc QbS QbY Qaye QaML QaLv QaR4 QaS9 Qbz QLr Q0p QHG QhD QaDv QaMa QtL QaMC Qazi Qc8 QMW QHB QMb QL7 QeH QaPf QaOi Qao2 QaKI Q6m Qaf3 QfB Qoo QaPY Qan QaK QaE QaPZ QaFS Qm8 Qamr Q9A QMd Qi6 Q71 Q9Y QJM QQj Qc4 Q0l Qso QEK QlX Qdz Qcz Qau Qbx QdW QaFB Qpw Qcm Qdp QjZ QayY Qhw Qnj Qdl Qrd QeL Qfk Qhj QaX Qws QaH Qef Qe8 Qcr Qe0 Qb2 Qko Qaj Qfp QeA QfV QfN Qdx Qce Qd9 Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW Qgq Qgj QfP QfI QfJ Qgs Qga Qfz QgG Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeO Qgr QdM Qd2 QdC QzE Qei Qgx QaDl QaP7 Qaeg Qago QdJ Qkd Q7n Qcj Qqn QtK QHZ QG3 QZR QH3 QbQ Qafj Qad1 Qame QaR5 QakW QamC QafO Qanp QamD QamE Qv8 QaBC QaEw Qgu QVS QYj QYi QSG QaPe QaO7 QaN9 QaN8 QIE QBm QaLl Qdy QaOh QiC QgY Qba QaLt QaJ8 QlP Qbo QaR6 QaLu QEP QaO QaF Qah9 QV7 QbB QJ8 Qah0.
Import Qaid QaMK Qay QJZ Qky QaZ QaV QbI Qnw QuE Qkv QSd Qbr QcI Q8T QvT Qy4 QaHo QTD Qag6 QTU QTW QB0 QaAM Ql9.
Import QrX Qsa Qvt QFv QOK QLP QHw QTC QaUL QaVM QBV QL2 Qauf Qatl Qfb Qdk QdE Qaww QUM QgU Qai QaP.
Import QaU6.
Import QbgL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QO8 QaYG QaSo QaV4 QaYH Qa9z QbgK QXZ QYt QaM.
Import QvP QKD QaJJ QaPv QQN QT2 Q4p Qwv QDl Qaq8 QaQt Qa3I Qao Qb3 QdG.
Import QapR QaU9 QaHa QbcS QbqI.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbEI Qcga.

Import QbN7 QcrB Qcgd Qat0.
Import QbTI QdMc Qcsw QcI6 QaZ4 Qbw.
Definition same_operands (args:list(exp 64)) (n h:N):bool:=
match args with
|panLang.Const x::panLang.Const y::nil=> N.eqb (w2n x) n && N.eqb (w2n y) (2*h)
|_=>false end.
Lemma same_correct args n h:same_operands args n h=true ->args=constructor_operands n h.
Proof.
destruct args as[|a l];[discriminate|];destruct a;try discriminate.
destruct l as[|b l];[discriminate|];destruct b;try discriminate.
destruct l;[|discriminate].
cbn[same_operands];rewrite Bool.andb_true_iff,!N.eqb_eq;intros [A B].
unfold constructor_operands;rewrite <-A,<-B,!n2w_w2n;reflexivity.
Qed.
Definition warm_size k sh f args (q:prog 64):option N:=
if hot(DecCall k sh f args q) then
if same_operands args 20 32 then Some 4248 else
if same_operands args 52 8 then Some 1720 else None
else None.
Lemma bind_saving {F} C root (start:state 64 F) k sh f args q a b d:
warm_sites root start ->warm_size k sh f args q=Some d ->
(forall ps body rt,FLOOKUP guest_table f=Some(ps,(body,rt)) ->reached_budget root start body a) ->
floor_ok(DecCall k sh f args panLang.Skip)=true ->
returns_paid C root start q b ->
returns_paid C root start (DecCall k sh f args q) (statement_steps (DecCall k sh f args q)+(a+(b-C*d))).
Proof.
intros S G;apply saving_bind;unfold warm_size in G.
destruct(hot _)eqn:H;[|discriminate].
assert(Fn:f=strlit "htab_new") by (unfold hot in H;apply Bool.andb_true_iff in H;destruct H as[_ H];apply bool_decide_spec in H;exact H).
subst f.
destruct(same_operands _ _ _)eqn:A in G.
- injection G as <-;apply same_correct in A;subst args.
exact(saving_space _ _ k sh 20 24 32 q S H ltac:(vm_compute;reflexivity)).
- destruct(same_operands _ _ _)eqn:D in G;[|discriminate].
injection G as <-;apply same_correct in D;subst args.
exact(saving_space _ _ k sh 52 56 8 q S H ltac:(vm_compute;reflexivity)).
Qed.
End QdMd.

Module Qcsx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QacE QEW QWZ QaaO.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qae8 QahP Qadl Qahv QanO Q3j Qaas Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Qm6 Q80 QaFh QaCu QaFj Qaoy Qad2 QaaP QPh.
Import QaG8 Qatl QFX QAR Qc8.
Import QaGA QaIZ QSE QUM Qaa8 QafC QaqJ QaGz QvG Qagw QavN QhT QaI0.
Import QaGC QaI2 Qatm QaHH QaxJ Q1t QBV QL2 Qauf QhK QtZ.
Import Qaww QRP.
Import QMD.
Import QIe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q3i QOJ Q4y QK5 Qafy.
Import QY6 Qm6 Qaiz.
Import QvO QOZ Qalf QalZ QeD.
Import QSv.
Import Qzi.
Import Q0W Q7b QSE Q7K.
Import Qbk QIx QPE QOX Qbl QoJ Qd8 QxQ QIM QyD Qaw Qi3 QaP8 QaBL QzQ QEi QaG Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT QJY Qag Qn6 QVg Qma QXo QWo QaL Qkm Qme Qax Qat Qao Qxf QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck QYN QYO QFU QhZ QnZ Qdr QmD QZX QQQ QX2 QUz QZG Qbu QXp QNZ Qeu Q0m QGw QbP Qjn QaY Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF Q4x Q57 Qcy Q17 Qpx Q4M Qf9 QST QbZ Qa5 Q7L QahK Q2r QLg Qah QfL Qbb QcC Qagq QaJu Qk9 Qcd QaJ7 Qtg Qbh Qez QBu QCO Qet QcV Qb1 Qkt QM2 Qhv Qazk QaDQ QaBG QaGe Qat5 QaIQ Qafv QalW Qn1 Q7M Qamd QGq QkO Qb3 Qalq QFw QaNt QaL9 QaMM QJr Qrl QJI QNu QoC QAj QaQ6 QaR3 QFV QrW Qs7 Qakx QK1 QgL QNc QbS QbY Qaye QaML QaLv QaR4 QaS9 Qbz QLr Q0p QHG QhD QaDv QaMa QtL QaMC Qazi Qc8 QMW QHB QMb QL7 QeH QaPf QaOi Qao2 QaKI Q6m Qaf3 QfB Qoo QaPY Qan QaK QaE QaPZ QaFS Qm8 Qamr Q9A QMd Qi6 Q71 Q9Y QJM QQj Qc4 Q0l Qso QEK QlX Qdz Qcz Qau Qbx QdW QaFB Qpw Qcm Qdp QjZ QayY Qhw Qnj Qdl Qrd QeL Qfk Qhj QaX Qws QaH Qef Qe8 Qcr Qe0 Qb2 Qko Qaj Qfp QeA QfV QfN Qdx Qce Qd9 Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW Qgq Qgj QfP QfI QfJ Qgs Qga Qfz QgG Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeO Qgr QdM Qd2 QdC QzE Qei Qgx QaDl QaP7 Qaeg Qago QdJ Qkd Q7n Qcj Qqn QtK QHZ QG3 QZR QH3 QbQ Qafj Qad1 Qame QaR5 QakW QamC QafO Qanp QamD QamE Qv8 QaBC QaEw Qgu QVS QYj QYi QSG QaPe QaO7 QaN9 QaN8 QIE QBm QaLl Qdy QaOh QiC QgY Qba QaLt QaJ8 QlP Qbo QaR6 QaLu QEP QaO QaF Qah9 QV7 QbB QJ8 Qah0.
Import Qaid QaMK Qay QJZ Qky QaZ QaV QbI Qnw QuE Qkv QSd Qbr QcI Q8T QvT Qy4 QaHo QTD Qag6 QTU QTW QB0 QaAM Ql9.
Import QrX Qsa Qvt QFv QOK QLP QHw QTC QaUL QaVM QBV QL2 Qauf Qatl Qfb Qdk QdE Qaww QUM QgU Qai QaP.
Import QaU6.
Import QbgL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QO8 QaYG QaSo QaV4 QaYH Qa9z QbgK QXZ QYt QaM.
Import QvP QKD QaJJ QaPv QQN QT2 Q4p Qwv QDl Qaq8 QaQt Qa3I Qao Qb3 QdG.
Import QapR QaU9 QaHa QbcS QbqI.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbEI Qcga.

Import QbN7 QcrB Qcgd Qat0.
Import QbTI QdMd Qcsw.
Section Surcharge.
Variable C:N.
Variables (flat:N)(plain:prog 64->option N)(prices rate:mlstring->option N).
Fixpoint surcharge (p:prog 64):option N:=
match p with
|Seq a b=>plus(Some 1)(plus(if has_loop pivot a then surcharge a else plain a)
(if has_loop pivot a then plain b else surcharge b))
|Dec _ _ _ b=>plus(Some(statement_steps p))(surcharge b)
|DecCall key sh f args b=>match warm_size key sh f args b with
|Some d=>plus(Some(statement_steps p))(plus(flat_call prices key sh f args)(option_map(fun cost=>cost-C*d)(surcharge b)))
|None=>plus(Some(statement_steps p))(plus(match callee_price prices rate f with Some n=>Some n|None=>flat_call prices key sh f args end)(surcharge b)) end
|panLang.Call(Some(None,None)) f _=>if bool_decide(f=strlit "incorporate_tx_into_block") then Some(statement_steps p+flat) else None
|_=>None end.
Context {F:Type} (root:prog 64) (start:state 64 F) (extra:N).
Hypothesis Sites:warm_sites root start.
Hypothesis plain_ok:forall p n,plain p=Some n ->returns_paid C root start p n.
Hypothesis prices_ok:reached_env root start prices.
Hypothesis rate_ok:paid_env C root start rate.
Hypothesis body_ok:returns_paid C root start (function_body guestFn_incorporate_tx_into_block) (flat+extra).
Theorem surcharge_ok:forall p n,surcharge p=Some n ->returns_paid C root start p (n+extra).
Proof.
fix IH 1;intros p n Q;destruct p;cbn[surcharge]in Q;try discriminate Q.
- apply plus_some in Q as(x & y & [= <-] & Q & ->).
eapply paid_mono;[exact(paid_dec C _ _ _ _ _ _ _ (IH _ _ Q))|lia].
- apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->).
destruct(has_loop pivot p1).
+ eapply paid_mono;[exact(paid_seq C _ _ _ _ _ _ (IH _ _ Qa)(plain_ok _ _ Qb))|lia].
+ eapply paid_mono;[exact(paid_seq C _ _ _ _ _ _ (plain_ok _ _ Qa)(IH _ _ Qb))|lia].
- lazymatch type of Q with context[match ?o with _=>_ end]=>destruct o as[[[d|][h|]]|];try discriminate Q end.
destruct(bool_decide _)eqn:D in Q;[|discriminate Q];injection Q as <-;apply bool_decide_spec in D;subst.
eapply paid_mono;[apply (paid_call C root start _ _ _ (flat+extra) 0)|lia].
+ intros ps body rt H;rewrite incorporated_lookup in H;injection H as <- <- <-;exact body_ok.
+ vm_compute;reflexivity.
+ intros;discriminate.
- lazymatch type of Q with context[warm_size ?key ?sh ?f ?args ?tail]=>destruct(warm_size key sh f args tail)as[d|]eqn:Size end.
{ apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->).
lazymatch type of Qb with context[surcharge ?u]=>destruct(surcharge u)as[c|]eqn:Qc;[|discriminate Qb] end.
injection Qb as <-;unfold flat_call in Qa;lazymatch type of Qa with (if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa] end.
eapply paid_mono;[refine(bind_saving C root start _ _ _ _ _ a (c+extra) d Sites Size _ Fl (IH _ _ Qc))|lia].
intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa). }
apply plus_some in Q as(x & y & [= <-] & Q & ->);apply plus_some in Q as(a & b & Qa & Qb & ->).
rewrite <-!N.add_assoc.
lazymatch type of Qa with match ?w with _=>_ end=_=>destruct w as[a0|] eqn:Ca end.
+ injection Qa as <-;exact(paid_bind C _ _ _ _ _ _ _ _ _ (callee_ok C prices rate root start prices_ok rate_ok _ _ Ca) (IH _ _ Qb)).
+ unfold flat_call in Qa;lazymatch type of Qa with (if ?w then _ else _)=_=>destruct w eqn:Fl;[|discriminate Qa] end.
refine(Qat0.paid_bind_flat C root start _ _ _ _ _ a (b+extra) _ Fl (IH _ _ Qb));intros ps body rt D;exact(prices_ok _ _ _ _ _ D Qa).
Qed.
End Surcharge.
End Qcsx.

Module QdMe.
Import Base Classical.
Import string.
Import finite_map.
Import words alignment.
Import lemmas.
Import extra.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QN QT QU QaB Qat QQ QaM QaG Qae QaC QZ Qad Qp5 QJ Qaf Qaa QG QaN Qb9 QcE QcS.
Import QY Qdt QaD QfX Qdw Qrb Qbx Qbw QaJ QFe QaA Qaj Qdl QiS Qpq Qb8 Qjb QaR Qcx Qnd QaP Ql4 QnQ Qan QbR Qjl Qjs Qay Qbc Qit Qkr QcH Qak Qav QhL QcB Qe9 QgY Qcg Qb3 Qao Qme Qab QaI Qdy QgU Qax QaY Qdk Qfb QeZ QaTr QaTB QfZ QcG Qbs QaO QaF Qac QgO Qai QbN Qhh Qag.
Open Scope N_scope.
Import Qa1 QU QT QdG Qxo Qf4 QaF QQ QN Qhm QgF Qm4 QIj QL4 QcG Qm1 Qlk QP5 QdQ Qq1 QgT QaO.
Open Scope N_scope.
Local Opaque evaluate guest_table.
Import extra.
Import SourceSemantics.
Import Qalj QafS QagA Q1m QalO QFo Qgy QtU.
Import Qlx.
Import Qah4 Qhx QrO QqZ Qagy.
Import list.

Import Qhg Qvi Qfn Qlx.
Import QJU QPS QyE.
Import QKQ QvQ Qrz.
Import QzH QalP QJw QwY.
Import Qaot.
Import QrV QIO.
Import Qr3 Q0Y.
Import Qasf Qd0 QY.
Import QwR QSx QDw QCY QB5 QAX.
Import Q4G Qf4.

Import QO8 QeU QdS QaN Qgg QJ Qaa Qjt QaF QbV Qax QaM QiT QbB QbP Qhn QW0 Q2d Qae Qat Qiv QYt QadC.
Import Qah QxF Qsw Qcg QcB Qcx QbR Qay QgU.
Import Classical.
Open Scope N_scope.
Local Opaque evaluate guest_table root_lookup.
Import QvP QaZ4.
Local Opaque evaluate guest_table.
Lemma fresh_room {F}(s mid:state 64 F):
mapped s ->guest_arenas s ->evaluate(QcC.fresh_tx_call,s)=(None,mid) ->
room mid + row_bytes <= room s.
Proof.
intros M (h & fp & sp & Ptr & O) New.
destruct(returning_local_call s mid None _ _ New)as(p & ls & sh & v & fin & (vs & A & L & Tick) & Run & Frame & Loc).
cbn[extra.OPT_MMAP]in A;injection A as <-.
unfold lookup_code in L;rewrite(proj1 M),fresh_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(fresh_grows en fin h fp sp v M Ptr O Run)as(h1 & H1 & G1).
assert(Hm:heap_at mid h1).
{ apply(heap_at_frame fin mid h1);[|exact H1].
change(globals(state_frame fin)=globals(state_frame mid));rewrite Frame;reflexivity. }

rewrite(room_at mid h1 (proj1 Hm) (proj2(proj2(proj2 Hm)))).
rewrite(room_at s h (proj1 Ptr) ltac:(pose proof(proj2(proj2(proj2 Hm)));lia)).
pose proof(proj2(proj2(proj2 Hm)));lia.
Qed.

Lemma prefix_credit {F} C root (start:state 64 F) p q a b flat:
returns_paid C root start p a ->returns_paid 0 root start p flat ->
returns_paid C root start q b ->
forall s,reached root start (Seq p q) s ->mapped s ->has_heap s ->
(forall mid,evaluate(p,s)=(None,mid)->room mid+row_bytes<=room s) ->
paid_at C s (Seq p q) (1+N.max a (flat+b-C*row_bytes)).
Proof.

intros P Flat Q s Re M H Grow r t k E Nt W;rewrite source_work_unfold in W;cbn [work_layer] in W.
rewrite evaluate_eqn in E;cbn [evaluate_body] in E;rewrite fix_clock_evaluate in E.
pose proof(P s (reached_child _ _ _ _ _ _ Re (seq_left_run p q s)) M H)as Ps.
destruct(evaluate(p,s))as[[z|] u]eqn:L;rewrite <-?source_work_unfold in W;
destruct(source_work_total statement_steps p s)as[j J];rewrite J in W.
- injection E as <- <-;destruct(Ps _ _ _ L Nt J)as(X & Y);injection W as <-;split;[change(1+j+owed C (Some z) u<=1+N.max a (flat+b-C*row_bytes)+C*room s);lia|exact Y].
- destruct(source_work_total statement_steps q u)as[h Hw];rewrite Hw in W.
destruct(Ps _ _ _ L ltac:(discriminate) J)as(X & Y);cbn [owed resumes] in X.
destruct(Q u (reached_child _ _ _ _ _ _ Re (seq_right_run p q s u L)) (mapped_preserved _ _ _ _ L M) (Y eq_refl) _ _ _ E Nt Hw)as(X2 & Y2).
pose proof(proj1(Flat s (reached_child _ _ _ _ _ _ Re (seq_left_run p q s)) M H None u j L ltac:(discriminate) J))as Cost.
pose proof(N.mul_le_mono_l _ _ C (Grow u eq_refl)) as Space;rewrite N.mul_add_distr_l in Space.
injection W as <-;split;[change(1+(j+h)+owed C r t<=1+N.max a (flat+b-C*row_bytes)+C*room s);lia|exact Y2].
Qed.
End QdMe.

Module Qc6R.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QacE QEW QWZ QaaO.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qae8 QahP Qadl Qahv QanO Q3j Qaas Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Qm6 Q80 QaFh QaCu QaFj Qaoy Qad2 QaaP QPh.
Import QaG8 Qatl QFX QAR Qc8.
Import QaGA QaIZ QSE QUM Qaa8 QafC QaqJ QaGz QvG Qagw QavN QhT QaI0.
Import QaGC QaI2 Qatm QaHH QaxJ Q1t QBV QL2 Qauf QhK QtZ.
Import Qaww QRP.
Import QMD.
Import QIe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q3i QOJ Q4y QK5 Qafy.
Import QY6 Qm6 Qaiz.
Import QvO QOZ Qalf QalZ QeD.
Import QSv.
Import Qzi.
Import Q0W Q7b QSE Q7K.
Import Qbk QIx QPE QOX Qbl QoJ Qd8 QxQ QIM QyD Qaw Qi3 QaP8 QaBL QzQ QEi QaG Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qaa Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT QJY Qag Qn6 QVg Qma QXo QWo QaL Qkm Qme Qax Qat Qao Qxf QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck QYN QYO QFU QhZ QnZ Qdr QmD QZX QQQ QX2 QUz QZG Qbu QXp QNZ Qeu Q0m QGw QbP Qjn QaY Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF Q4x Q57 Qcy Q17 Qpx Q4M Qf9 QST QbZ Qa5 Q7L QahK Q2r QLg Qah QfL Qbb QcC Qagq QaJu Qk9 Qcd QaJ7 Qtg Qbh Qez QBu QCO Qet QcV Qb1 Qkt QM2 Qhv Qazk QaDQ QaBG QaGe Qat5 QaIQ Qafv QalW Qn1 Q7M Qamd QGq QkO Qb3 Qalq QFw QaNt QaL9 QaMM QJr Qrl QJI QNu QoC QAj QaQ6 QaR3 QFV QrW Qs7 Qakx QK1 QgL QNc QbS QbY Qaye QaML QaLv QaR4 QaS9 Qbz QLr Q0p QHG QhD QaDv QaMa QtL QaMC Qazi Qc8 QMW QHB QMb QL7 QeH QaPf QaOi Qao2 QaKI Q6m Qaf3 QfB Qoo QaPY Qan QaK QaE QaPZ QaFS Qm8 Qamr Q9A QMd Qi6 Q71 Q9Y QJM QQj Qc4 Q0l Qso QEK QlX Qdz Qcz Qau Qbx QdW QaFB Qpw Qcm Qdp QjZ QayY Qhw Qnj Qdl Qrd QeL Qfk Qhj QaX Qws QaH Qef Qe8 Qcr Qe0 Qb2 Qko Qaj Qfp QeA QfV QfN Qdx Qce Qd9 Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW Qgq Qgj QfP QfI QfJ Qgs Qga Qfz QgG Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeO Qgr QdM Qd2 QdC QzE Qei Qgx QaDl QaP7 Qaeg Qago QdJ Qkd Q7n Qcj Qqn QtK QHZ QG3 QZR QH3 QbQ Qafj Qad1 Qame QaR5 QakW QamC QafO Qanp QamD QamE Qv8 QaBC QaEw Qgu QVS QYj QYi QSG QaPe QaO7 QaN9 QaN8 QIE QBm QaLl Qdy QaOh QiC QgY Qba QaLt QaJ8 QlP Qbo QaR6 QaLu QEP QaO QaF Qah9 QV7 QbB QJ8 Qah0.
Import Qaid QaMK Qay QJZ Qky QaZ QaV QbI Qnw QuE Qkv QSd Qbr QcI Q8T QvT Qy4 QaHo QTD Qag6 QTU QTW QB0 QaAM Ql9.
Import QrX Qsa Qvt QFv QOK QLP QHw QTC QaUL QaVM QBV QL2 Qauf Qatl Qfb Qdk QdE Qaww QUM QgU Qai QaP.
Import QaU6.
Import QbgL.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
 
Import QaV Qaa QO8 QaYG QaSo QaV4 QaYH Qa9z Qb67 QXZ QYt QaM.
Import QvP QKD QaJJ QaPv QQN QT2 Q4p Qwv QDl Qaq8 QaQt Qa3I Qao Qb3 QdG.
Import QapR QaU9 QaHa QbcS QbqI.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import QbEI Qb6T.

Import QbN7 Qcgc QbZG Qat0.
Import QbTI QbA5 QxF Qa2y QazJ Q45.

Import Qcge Qcgg Qcgh QOK.
Import QbTS Qcgi QaDC.
Import QbN2 QaLN QbA6 Qb6U Qajp QanB Qawx QbTJ.
Import QdL6 Qcsg Qcsh.
Import QdL7.
Import Qcsi Qcsj.
Import QbEV QbZ3.
Theorem tx_frame_seed:covered_budget destroy_program destroy_given ->blob_price_fine ->
covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
(forall sys,reached QG.entry_call start tx_body sys ->returns_paid band_tx_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total) /\
returns_paid band_tx_rate QG.entry_call start (function_body guestFn_set_delegation) signer_flat).
Proof.
intros A C;refine(covered_map _ _ _ (covered_both _ _ (joint_frames_hold A C)(signer_delegation(signing_given_from(budget_within(function_body guestFn_set_delegation)_ _ A)C)))).
intros input ctxt s0 k (R & D);split.
- intros sys Root;exact(R sys Root).
- intros y At My Hy;refine(rate_at low_byte band_tx_rate y _ _ _ _ My Hy (D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.

Import QbZ4 Qcsk Qcsl.
Import Qcsm QcgC Qavp Qb7i Qc6Q.
Import QcgD Qcsn.
 
Definition way_price loops c l p:=exit_price (marked_quote loops c) c (rate_of l) p.
Fixpoint way_table loops (c:mlstring ->option N) (l:list(mlstring*N)) (names:list mlstring):option(list(mlstring*N)):=match names with []=>Some l|f::fs=>
match FLOOKUP guest_table f with Some(_,(p,_))=>match way_price loops c l p with Some n=>way_table loops c ((f,n)::l) fs|None=>None end|None=>None end end.
Section Table.
Context {F:Type} (C:N) (root:prog 64) (start:state 64 F).
Local Opaque exit_price marked_quote rate_of.
Theorem way_table_ok loops c names:reached_env root start c ->loops_priced root start loops ->forall l m,paid_env C root start (rate_of l) ->
way_table loops c l names=Some m ->paid_env C root start (rate_of m).
Proof.
intros E L;induction names as[|f fs IH];intros l m R Q;cbn [way_table] in Q;[injection Q as <-;exact R|].
destruct(FLOOKUP guest_table f)as[[ps [p sh]]|] eqn:D;[|discriminate Q].
destruct(way_price loops c l p)as[n|] eqn:W;[|discriminate Q].
refine(IH _ _ (paid_env_put C root start l f n R _) Q);intros ps0 p0 rt0 D0;rewrite D in D0;injection D0 as <- <- <-.
exact(exit_price_ok _ c (rate_of l) C root start (marked_quote_ok root start loops c E L) E R p n W).
Qed.
End Table.
Definition sign_tx:list(mlstring*N):=((strlit "encode_receipt",receipt_price)::(strlit "merge_tx_into_block",merge_heap_price)::check_list).
Definition pre_seed:list(mlstring*N):=((strlit "run_frames",joint_frames_total)::[(strlit "set_delegation",signer_flat)]).
Definition pre_rows:list(mlstring*N):=Eval vm_compute in match way_table [] (full_over sign_tx) pre_seed chain_names with Some l=>l|None=>[] end.
Lemma pre_rows_are:way_table [] (full_over sign_tx) pre_seed chain_names=Some pre_rows.
Proof. vm_cast_no_check(eq_refl(Some pre_rows)). Qed.
Import Qcso Qcsp.
Definition live_mark (p:prog 64):=if warm_mark p then true else if slots_mark p then true else del_mark p.
Definition live_fee (p:prog 64):=if warm_mark p then QaU9.warm_row+QO8.scan_cost (QO8.below (strlit "i") nal_next) warm_body 16209571203249 (address_limit+1)
else if slots_mark p then QaU9.slots_row+QO8.scan_cost (QO8.below (strlit "i") nkeys_exp) slots_body 16209571203248 slot_room
else del_paid_price.
Definition pre_plain:=deep_quote live_mark live_fee (marked_quote tx_loops (full_over sign_tx)) (full_over sign_tx) (rate_of pre_rows) 400%nat.
Definition short_exit:prog 64:=panLang.Return(panLang.Const(words.n2w 0)).
Definition exit_fee:=Eval vm_compute in match row_price [] (full_over sign_tx) [] short_exit with Some n=>n|None=>0 end.
Lemma exit_ok:has_value(row_price [] (full_over sign_tx) [] short_exit) exit_fee=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_exit:=1+(statement_steps merge_incorporation_call+(merge_base+0)+exit_fee).
Import Qb7j Qcsq Qcsr Qcss.
Definition small_entry:=Eval vm_compute in 1+(statement_steps builder_incorporation_call+(low_builder+0)+small_exit).
Definition both_bytes:=low_both+merge_byte.
Import Qcsx Qcsw.
Definition small_quote:=Qcsx.surcharge band_tx_rate small_entry pre_plain (full_over sign_tx) (rate_of pre_rows).
Import QdMe QaZ4 QaTr Qax.
Definition first_op:=QcC.fresh_tx_call.
Definition later_op:=transaction_after_fresh false.
Definition first_quote:=row_price [] (full_over sign_tx) [] first_op.
Definition first_cost:=Eval vm_compute in match first_quote with Some n=>n|None=>0 end.
Definition later_cost:=Eval vm_compute in match small_quote later_op with Some n=>n|None=>0 end.
Lemma first_ok:has_value first_quote first_cost=true.
Proof. vm_compute;reflexivity. Qed.
Lemma later_ok:has_value(small_quote later_op) later_cost=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition small_flat:=Eval vm_compute in 1+N.max first_cost (first_cost+later_cost-band_tx_rate*22000).
Lemma reduced:forall d,1+N.max first_cost (first_cost+(later_cost+both_bytes*d)-band_tx_rate*22000)<=small_flat+both_bytes*d.
Proof.
intros d;change small_flat with (1+N.max first_cost (first_cost+later_cost-band_tx_rate*22000));lia.
Qed.
Print small_flat.
Section Transaction.
Context (start:state 64 HostMemory.HostMemory) (M:mapped start).
Local Opaque Qcsx.surcharge full_over message_list message_rows row_table way_table exit_price row_price row_quote marked_quote guest_sites tx_loops copy_price warm_price slots_price fixed_price del_price del_paid_price deep_quote.
Theorem both_local:warm_sites QG.entry_call start ->(forall x,reached QG.entry_call start tx_body x ->guest_arenas x) ->List.Forall (given_on QG.entry_call start) message_list ->returns_paid band_tx_rate QG.entry_call start (function_body guestFn_set_delegation) signer_flat ->
row_counts start ->loops_priced QG.entry_call start tx_loops ->reached_budget QG.entry_call start (function_body guestFn_encode_receipt) receipt_price ->
(forall sys s,reached QG.entry_call start tx_body sys ->reached tx_body sys merge_program s ->Qf4.work_at s merge_program merge_heap_price) ->
(forall sys,reached QG.entry_call start tx_body sys ->returns_paid band_tx_rate tx_body sys (function_body guestFn_run_frames) joint_frames_total) ->
returns_paid band_tx_rate QG.entry_call start del_loop del_paid_price ->
forall x,reached QG.entry_call start tx_body x ->mapped x ->has_heap x ->cheap_destroys tx_body x ->
forall d,returns_paid band_tx_rate tx_body x builder_body (low_builder+low_both*d) ->
reached_budget tx_body x merge_program (merge_base+merge_byte*d) ->
paid_at band_tx_rate x tx_body (small_flat+both_bytes*d).
Proof.
intros Hot Arenas G Rows Counts Loops Receipt Merge Frames Sweep x Rx Mx Hx Destroy d Builder Cheap.
assert(Gl:List.Forall (given_on tx_body x) sign_tx).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ decl_receipt (budget_inner _ _ _ _ Rx _ _ Receipt))|].
apply List.Forall_cons;[refine(put_given _ _ _ _ _ decl_merge _);intros s r t k R _;exact(Merge x s Rx R r t k)|].
apply (check_ok _ _ _ M Rx);apply (intrinsic_ok _ _ _ M Rx);apply revised_list_ok;[exact Destroy|];refine(List.Forall_impl _ _ G);intros a;exact(given_inner _ _ _ _ Rx a). }
pose proof(full_over_ok tx_body x sign_tx Gl)as E.
assert(Seed:paid_env band_tx_rate tx_body x (rate_of pre_seed)) by exact(put_paid _ _ _ _ _ _ _ decl_frames (Frames x Rx) (put_paid _ _ _ [] _ _ _ delegation_decl (paid_inside _ _ _ _ _ _ _ Rx Rows) (nothing_paid _ _ _))).
pose proof(way_table_ok band_tx_rate tx_body x [] (full_over sign_tx) _ E (List.Forall_nil _) pre_seed pre_rows Seed pre_rows_are)as Paid.
assert(Marked:forall p,live_mark p=true ->returns_paid band_tx_rate tx_body x p (live_fee p)).
{ intros p Mk s R;pose proof(reached_trans _ _ _ _ _ _ Rx R)as Rs.
unfold live_mark in Mk;unfold live_fee.
destruct rows_computed as(_ & R2 & R3 & _);destruct single_sites as(_ & _ & _ & S4 & S5 & _).
pose proof(full_over_ok QG.entry_call start message_list G)as Orig.
assert(Empty:loops_priced QG.entry_call start []) by apply List.Forall_nil.
destruct(warm_mark p)eqn:Wa.
{ pose proof(reached_selected _ _ _ _ _ (proj1 M) Rs Wa)as In;rewrite S4 in In;destruct In as[<-|[]].
exact(warm_live start M Counts _ (marked_quote_ok _ _ [] _ Orig Empty _ _ (some_value _ _ R2)) s Rs). }
destruct(slots_mark p)eqn:Sl.
{ pose proof(reached_selected _ _ _ _ _ (proj1 M) Rs Sl)as In;rewrite S5 in In;destruct In as[<-|[]].
exact(slots_live start M Counts _ (marked_quote_ok _ _ [] _ Orig Empty _ _ (some_value _ _ R3)) s Rs). }
pose proof(reached_selected _ _ _ _ _ (proj1 M) Rs Mk)as In;rewrite sweep_site in In;destruct In as[<-|[]];exact(Sweep s Rs). }
assert(Plain:forall p n,pre_plain p=Some n ->returns_paid band_tx_rate tx_body x p n).
{ exact(deep_quote_ok live_mark live_fee _ _ (rate_of pre_rows) 400%nat band_tx_rate tx_body x (marked_quote_ok tx_body x tx_loops (full_over sign_tx) E (loops_inner _ _ _ _ Rx _ Loops)) E Paid Marked). }
assert(Body:returns_paid band_tx_rate tx_body x (function_body guestFn_incorporate_tx_into_block) (small_entry+both_bytes*d)).
{ rewrite incorporation_body_exact.
assert(Ret:returns_paid band_tx_rate tx_body x short_exit exit_fee).
{ exact(row_price_ok band_tx_rate tx_body x [] (full_over sign_tx) [] short_exit exit_fee E (List.Forall_nil _) (nothing_paid _ _ _) (some_value _ _ exit_ok)). }
assert(Exit:returns_paid band_tx_rate tx_body x merge_exit (small_exit+merge_byte*d)).
{ eapply paid_mono;[refine(paid_seq _ _ _ merge_incorporation_call short_exit _ _ _ Ret)|].
- apply(paid_call _ _ _ _ _ _ (merge_base+merge_byte*d) 0).
+ intros ps body rt H;pose proof decl_merge as D;rewrite H in D;injection D as ->.
exact(paid_flat band_tx_rate tx_body x merge_program (merge_base+merge_byte*d) ltac:(vm_compute;reflexivity) Cheap).
+ vm_compute;reflexivity.
+ intros;discriminate.
- unfold small_exit,merge_incorporation_call;lia. }
eapply paid_mono;[refine(paid_seq _ _ _ builder_incorporation_call merge_exit _ _ _ Exit)|].
- apply(paid_call _ _ _ _ _ _ (low_builder+low_both*d) 0).
+ intros ps body rt H;pose proof decl_builder as D;rewrite H in D;injection D as ->;exact Builder.
+ vm_compute;reflexivity.
+ intros;discriminate.
- change small_entry with(1+(statement_steps builder_incorporation_call+(low_builder+0)+small_exit)).
unfold builder_incorporation_call,both_bytes;rewrite N.mul_add_distr_r;lia. }
assert(First:forall c,returns_paid c tx_body x first_op first_cost).
{ intro c;exact(row_price_ok c tx_body x [] (full_over sign_tx) [] first_op first_cost E (List.Forall_nil _) (nothing_paid _ _ _) (some_value _ _ first_ok)). }
assert(LocalHot:warm_sites tx_body x).
{ intros pp uu h rr;exact(Hot pp uu h (reached_trans _ _ _ _ _ _ Rx rr)). }
pose proof(some_value _ _ later_ok)as Computed. unfold small_quote in Computed.
pose proof(Qcsx.surcharge_ok band_tx_rate small_entry pre_plain (full_over sign_tx) (rate_of pre_rows) tx_body x (both_bytes*d) LocalHot)as StageOne.
pose proof(StageOne Plain E Paid Body)as StageTwo.
pose proof(StageTwo later_op later_cost Computed)as Later.
pose proof(prefix_credit band_tx_rate tx_body x first_op later_op first_cost (later_cost+both_bytes*d) first_cost
(First _) (First _) Later x (reached_root _ _) Mx Hx (fun mid=>fresh_room x mid Mx (Arenas x Rx)))as Z.
intros r t n Ev Nt W;destruct(Z _ _ _ Ev Nt W)as[X H];split;[|exact H].
exact(N.le_trans _ _ _ X (proj1(N.add_le_mono_r _ _ _) (reduced d))).
Qed.
End Transaction.

Import QbTJ.
Definition both_rate:=band_tx_rate+both_bytes.
Definition both_iteration_rows:list(mlstring*N):=[(strlit "process_transaction",small_flat);(strlit "decode_transaction",transaction_paid)].
Definition both_iteration_flat:=Eval vm_compute in match row_price [] (full_over message_list) both_iteration_rows tx_iteration with Some n=>n|None=>0 end.
Definition both_transactions_price:=Eval vm_compute in arena_price both_rate both_iteration_flat.
Lemma both_iteration_computed:has_value (row_price [] (full_over message_list) both_iteration_rows tx_iteration) both_iteration_flat=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma both_price_is:arena_price both_rate both_iteration_flat=both_transactions_price.
Proof. vm_compute;reflexivity. Qed.
Section Transaction.
Context(start:state 64 HostMemory.HostMemory).
Theorem both_iteration_paid:List.Forall (given_on QG.entry_call start) message_list ->returns_paid both_rate QG.entry_call start tx_body small_flat ->
returns_paid both_rate QG.entry_call start tx_iteration both_iteration_flat.
Proof.
intros G P;refine(row_price_ok both_rate QG.entry_call start [] (full_over message_list) both_iteration_rows tx_iteration both_iteration_flat (full_over_ok _ _ _ G) (List.Forall_nil _) _ (some_value _ _ both_iteration_computed)).
refine(put_paid _ _ _ _ _ _ _ decl_tx P (put_paid _ _ _ [] _ (function_body guestFn_decode_transaction) _ _ _ (nothing_paid _ _ _))).
- vm_compute;reflexivity.
- intros s At Ms Hs;refine(rate_at decode_rate both_rate _ _ _ _ _ Ms Hs (QbN2.transaction_ok _ _ s At Ms Hs));vm_compute;[discriminate|reflexivity].
Qed.
End Transaction.

Print both_iteration_flat.
End Qc6R.

Module Qc6S.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import HostMemory.
Import Qrh QK1 Qkm Qn1.
Import Qkt Qa2 QaD Qar QaX Qam QY QaG QWQ Qpc Qez QaL Qbu Qjn QaY QbY Qaa QJ Qac Qa5 Qbz Qi3.
Import QQ Qab Qao Qae QcL.
Import QaA Qtg QhZ.
Import QS6 QKx.
Import Qzi.
Import Qaf.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import Ql9 QsY Qby Qaz.
Import Q2T QGP QRj QOx Qmm QoZ Qj5 Qln QpM QnI QcA Qsb QD5 Qra Qd4 QdJ Qb2 QLh Qho Qme Qde.
Import Qgo Qik Qav Qak Qsf Qrx QlV Qn1 QcL.
Import QNn Q7r QQT QO1 Qdn QbF.
Import Qnw QuE QoC Qkv QCO QbI Q8S Qbr QaV Qcd Qbb QkS Qbv Qah Qb1.
Import Qiq Qfl.
Import Qanx QN0 QXC QamI QCy QBu QAg Qxq QafQ Qf9 Qc8 QZ QnZ QwB QQz.
Import QOT Qany QanY QamX QMQ QrW Qc4 QQ2.
Import QaiQ.
Import QahO.
Import Qr8.
Import QII.
Import QY2 QdE QaP.
Import Qaa.
Import QabP Qm6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import asm.
Import Lia.
Import Ast HostMemory.
Import SourceSemantics.
Import panLang.
Import panSem panProps.
Import QG QN Qai QQ QY QaL Qb1 QbZ QnZ QhQ Qao Qa5 Qbh QJ Qac Qi3 Qbz QeD Qn1 Qzi QE4 QvO QNE QFK QacE QEW QWZ QaaO.
Import Qsb QrW Qav Qak Qab QaeA Qaly Q0u QN0 QMQ QUt Ql9 QsY Qfl QXC QwB QCy.
Import QaqH QOT QVQ QqC.
Import Qae8 QahP Qadl Qahv QanO Q3j Qaas Qaud Qaue QajQ QIb QBj Qr8 QsN QwM Qw5 QajP QoA QcC QcB QJz Qkt QfS Qtb QHV QII Qm8.
Import Qm6 Q80 QaFh QaCu QaFj Qaoy Qad2 QaaP QPh.
Import QaG8 Qatl QFX QAR Qc8.
Import QaGA QaIZ QSE QUM Qaa8 QafC QaqJ QaGz QvG Qagw QavN QhT QaI0.
Import QaGC QaI2 Qatm QaHH QaxJ Q1t QBV QL2 Qauf QhK QtZ.
Import Qaww QRP.
Import QMD.
Import QIe.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics.
Import Base.
Import SourceSemantics.
Import extra.
Import list.
Import SourceSemantics SubmissionModel NatE Challenge Observations.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import panSem.
Import lemmas.
Import asm.
Import alignment.
Import finite_map alist.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import alist.
Import panProps.
Import words alignment.
Import SourceSemantics.
Import option.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import pan_commonProps.
Import HostMemory.
Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Q3i QOJ Q4y QK5 Qafy.
Import QY6 Qm6 Qaiz.
Import QvO QOZ Qalf QalZ QeD.
Import QSv.
Import Qzi.
Import Q0W Q7b QSE Q7K.
Import Qbk QIx QPE QOX Qbl QoJ Qd8 QxQ QIM QyD Qaw Qi3 QaP8 QaBL QzQ QEi QaG Qx3 Qxy QnO QnU Qds Qcw QdH Qd7 Qlp Qff Qe3 Qcb Qap Qak QQ QG QN QJ Qaf Qad Qbj Qa2 Qbe QbW Qb8 Qbd QaR QaJ QbT Qa3 Qcq Qar Qam Qaz Qas QbJ QZ QY QaD Qac QU Qae Qab Qb6 QB9 QUy QW3 Qp3 QKz QUP QaW ProtectedGlobal QcT Qav QU0 Qby QVt Qfy Qbg QbG QT QJY Qag Qn6 QVg Qma QXo QWo QaL Qkm Qme Qax Qat Qxf QX1 QHR QX0 QVf Qo1 Qwx QIV QfS Qqp QaC QkF QBd QlR Qb7 Qck QYN QYO QFU QhZ QnZ Qdr QmD QZX QQQ QX2 QUz QZG Qbu QXp QNZ Qeu Q0m QGw QbP Qjn QaY Q2y Q3s QTe Qbp Q14 QgQ Qa9 QpC QdK QeT Qke Qbn QaA QbF Q4x Q57 Qcy Q17 Qpx Q4M Qf9 QST QbZ Qa5 Q7L QahK Q2r QLg Qah QfL Qbb QcC Qagq QaJu Qk9 Qcd QaJ7 Qtg Qbh Qez QBu QCO Qet QcV Qb1 Qkt QM2 Qhv Qazk QaDQ QaBG QaGe Qat5 QaIQ Qafv QalW Qn1 Q7M Qamd QGq QkO Qalq QFw QaNt QaL9 QaMM QJr Qrl QJI QNu QoC QAj QaQ6 QaR3 QFV QrW Qs7 Qakx QK1 QgL QNc QbS QbY Qaye QaML QaLv QaR4 QaS9 Qbz QLr Q0p QHG QhD QaDv QaMa QtL QaMC Qazi Qc8 QMW QHB QMb QL7 QeH QaPf QaOi Qao2 QaKI Q6m Qaf3 QfB Qoo QaPY Qan QaK QaE QaPZ QaFS Qm8 Qamr Q9A QMd Qi6 Q71 Q9Y QJM QQj Qc4 Q0l Qso QEK QlX Qdz Qcz Qau Qbx QdW QaFB Qpw Qcm Qdp QjZ QayY Qhw Qnj Qdl Qrd QeL Qfk Qhj QaX Qws QaH Qef Qe8 Qcr Qe0 Qb2 Qko Qaj Qfp QeA QfV QfN Qdx Qce Qd9 Qeo Qch QcL QaN QcK Qcl Qbv Qfa Qbm QbN QeG Qa1 Qew Qfc QdX Qbq QbR QcH QdF Qbw QcF Qbc Qdh QdP Qb9 QdA QdZ Qdc QcN QeJ QdU Qex Qfi Qc9 Qfm Qcp QfR Qfo QfO QfD Qfh QfY QeW Qf0 QfK Qf5 QfT QfM Qf6 QfU Qfv QfA Qd5 QeV Qgc Qge Qf7 Qgf Qcg Qgn Qgl Qgm Qfr Qek Qgp Qgi Qc1 QfW Qgq Qgj QfP QfI QfJ Qgs Qga Qfz QgG Qgv Qgk QgD QfQ QgE QgI Qgw QdY QeO Qgr QdM Qd2 QdC QzE Qei Qgx QaDl QaP7 Qaeg Qago QdJ Qkd Q7n Qcj Qqn QtK QHZ QG3 QZR QH3 QbQ Qafj Qad1 Qame QaR5 QakW QamC QafO Qanp QamD QamE Qv8 QaBC QaEw Qgu QVS QYj QYi QSG QaPe QaO7 QaN9 QaN8 QIE QBm QaLl Qdy QaOh QiC QgY Qba QaLt QaJ8 QlP Qbo QaR6 QaLu QEP QaO QaF Qah9 QV7 QbB QJ8 Qah0.
Import Qaid QaMK Qay QJZ Qky QaZ QbI Qnw QuE Qkv QSd Qbr QcI Q8T QvT Qy4 QaHo QTD Qag6 QTU QTW QB0 QaAM Ql9.
Import QrX Qsa Qvt QFv QLP QHw QTC QaUL QaVM QBV QL2 Qauf Qatl Qfb Qdk QdE Qaww QUM QgU Qai QaP.
Import QaU6.
Import QbgL.
Import QaV Qaa QO8 QaYG QaSo QaV4 QaYH Qa9z Qb67 QXZ QYt QaM.
Import QvP QKD QaJJ QaPv QQN QT2 Q4p Qwv QDl Qaq8 QaQt Qa3I Qao Qb3 QdG.
Import QapR QaU9 QaHa QbcS QbqI.
Import QbEI Qb6T.
Import QbN7 Qcgc QbZG Qat0.
Import QbTI QbA5 QxF Qa2y QazJ Q45.
Import Qcge Qcgg Qcgh QOK.
Import QbTS Qcgi QaDC.
Import QbN2 QaLN QbA6 Qb6U Qajp QanB Qawx.
Import QcIS Qcsg Qcsh.
Import Qcsi Qcsj.
Import QbEV QbZ3.
Import QbZ4 Qcsk Qcsl.
Import Qcsm QcgC Qavp Qb7i Qc6Q.
Import QcgD Qcsn.
Import Qcso Qcsp.
Import Qb7j Qcsq Qcsr Qcss.
Import QbTJ.
Import Qc6R Qcsw Qc6K.
Open Scope N_scope.
Local Opaque evaluate guest_table guestAst panSem.evaluate evaluate_decls.
Import Qfb Qdk QaTr Qsa.
Definition warm_tx_bound:=Eval vm_compute in arena_price both_rate both_iteration_flat.


Theorem warm_tx_paid:covered_budget destroy_program destroy_given ->blob_price_fine ->covered_paid both_rate tx_iteration both_iteration_flat.
Proof.
intros G Bl;
assert(D:deletions_bounded) by(refine(covered_map _ _ _ (deletion_counts covered_facts covered_histories));intros input ctxt s0 k H u R _;exact(H u R)).

refine(covered_map _ _ _(covered_both _ _ (covered_both _ _ (covered_both _ _ (covered_both _ _ covered_setup covered_facts) marked_transactions) (raw_vector_budget covered_facts covered_histories))(covered_both _ _ (covered_lists G Bl)(covered_both _ _ covered_row_counts(covered_both _ _ covered_receipt(covered_both _ _ (transaction_merge_work covered_facts covered_histories)(covered_both _ _ (low_heap_at covered_facts covered_histories band_tx_rate ltac:(vm_compute;discriminate))(covered_both _ _ (covered_both _ _ (transaction_merge_delta covered_facts covered_histories) D)(covered_both _ _(tx_frame_seed G Bl)(deletions_paid G Bl)))))))))).
intros input ctxt s0 k ((((Setup & Facts) & Destroy) & Log) & (L & _) & Counts & Receipt & Merge & Bld & (Mrg & Dels) & (Frames & Rows) & Sweep).
unfold start_facts in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
unfold start_setup in Setup;pose proof(declaration_base _ _ _ Setup)as B.
destruct(checked_pair_order (set_clock k s0) M B(live_saved_pairs_sound _ (proj1 M) Sites))as(U & P).
refine(both_iteration_paid _ L _).
intros x Rx Mx Hx;refine(exchange_both band_tx_rate small_flat both_bytes x Mx Hx tx_floor_ok _).
intros d Delta Acc;refine(both_local _ M (hot_here _ M B U P) (fun x R=>cut_entry_arenas _ x 0 M B U P (N.le_0_l _) R) L Rows Counts (tx_loops_ok _ M Counts Dels L Log) Receipt Merge Frames Sweep x Rx Mx Hx (Destroy x Rx) d (Bld x Rx d _ _) _).
- intros z Rz;exact(Acc(more_clock 1 z)(more_reached 1 _ _ _ _ Rz)).
- intros z Rz;exact(Delta(more_clock 1 z)(more_reached 1 _ _ _ _ Rz)).
- intros s r t j Rs _;exact(Mrg x s Rx Rs d Delta r t j).
Qed.


Print warm_tx_bound.
End Qc6S.

Module QdMf.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import QblA QMu Qo0 Qwv QBv Qbm9 QbMp QbJa QbJc QbTt QbTx QbJb QbTz QbcS QbNY QbEH QbN1 Qajp QapR QQN Qbf QJ QrX Qsa Qvt QFv.
Open Scope N_scope.

Import QN1 QbZt QbZv QbZw Qbt6 QbcU QbZx QbEO QbqJ.
Import QbZB Qamk QcHH QbeK QbeJ Qa3J QbNT.
Import Qb6K Qaod.
Import Qcf5 Qaos.

Import Qc4O Qc5c.
Import QdJr Qc5i Qc5j Qbn5 QbZH QcH0.
Definition sys_phases:=replaced (replaced cache_phases
SystemCall small_system) Requests Qbn5.requests_price.
Lemma sys_phases_ok:phases_ok sys_phases.
Proof.
refine(replace_phase _ _ _ _ (Qbn5.requests_phase (destroy_everywhere all_launches outside_done) sharp_blob_price system_merge_small_ok precise_builder_ok)).
exact(replace_phase _ _ _ cache_phases_ok (small_system_phase (destroy_everywhere all_launches outside_done) sharp_blob_price system_merge_small_ok precise_builder_ok)).
Qed.
Import Qc5A Qb6Y.
Definition ledger_phases:=replaced sys_phases Withdrawals Qb6Y.withdrawal_cost.
Lemma ledger_phases_ok:phases_ok ledger_phases.
Proof. refine(replace_phase _ _ _ _ (Qc5A.withdrawal_phase covered_facts covered_histories)). exact sys_phases_ok. Qed.
Import QcIj QcIn.
Definition union_phases:=replaced (replaced ledger_phases StateRoot QcIj.state_low_cost) AccessList QcIn.few_list_literal.
Lemma union_phases_ok:phases_ok union_phases.
Proof. exact(replace_phase _ _ _ (replace_phase _ _ _ ledger_phases_ok QcIj.state_root_low) QcIn.access_list_few). Qed.
Import QbZO.
Import Qc5J.
Definition hash_phases:=replaced union_phases Merkle thin_merkle.
Lemma hash_phases_ok:phases_ok hash_phases.
Proof. exact(replace_phase _ _ _ union_phases_ok Qc5J.thin_merkle_phase). Qed.
Import Qc5W QdKp.
Definition cheaper_phases:=replaced hash_phases Attempt (fast_attempt_rest+hashes_price).
Lemma cheaper_ok:phases_ok cheaper_phases.
Proof. exact(replace_phase _ _ _ hash_phases_ok (fast_attempt_phase _ hashes_covered)). Qed.
Import QbZS.
Definition bloom_phases:=replaced cheaper_phases Block QbZS.log_block_price.
Lemma bloom_ok:phases_ok bloom_phases.
Proof. exact(replace_phase _ _ _ cheaper_ok QbZS.log_block_closed). Qed.
Import Qc5Z Qcr0 QdKC Qbe0.
Import Qcgu.
Definition indexed_phases:=replaced (replaced bloom_phases Header Qcgu.payload_price) PayloadTrie Qcgu.trie_price.
Lemma indexed_ok:phases_ok indexed_phases.
Proof. exact(replace_phase _ _ _ (replace_phase _ _ _ bloom_ok Qcgu.sharp_header_phase) Qcgu.sharp_trie_phase). Qed.
Import QcrU QcID.
Import QcIE Qc6d Qc6e QdL3 Qcst QvP QKD QazJ Qavq Qc6R Qc6S Qb1 QW0.

Definition request_fee:=200+Qcrn.receipt_extra+Qbn5.tail_small.
Lemma shared_system:covered_paid both_rate system_program Qbn5.system_flat.
Proof.
refine(covered_map _ _ _ (Qbn5.system_paid (destroy_everywhere all_launches outside_done) sharp_blob_price system_merge_small_ok precise_builder_ok)).
intros input ctxt s0 k Paid s At M H.
exact(rate_at Qavq.lean_rate both_rate s system_program Qbn5.system_flat ltac:(vm_compute;discriminate) ltac:(vm_compute;reflexivity) M H (Paid s At M H)).
Qed.
Lemma shared_requests:covered_paid both_rate request_program request_fee.
Proof.
refine(covered_map _ _ _ (covered_both _ _ QaLK.covered_table shared_system)).
intros input ctxt s0 k (Env & Sys).
exact(QcHH.requests_paid both_rate _ _ Env Qbn5.checked_small Qbn5.tail_small
(QcHH.checked_paid both_rate _ _ Env Qbn5.system_flat Qbn5.checked_small Sys (QaU9.some_value _ _ (proj1 Qbn5.small_computed))) (QaU9.some_value _ _ (proj2 Qbn5.small_computed))).
Qed.
Definition pooled:=pool (block_cost indexed_phases) Qbn5.system_flat (4+heap_loop_price both_iteration_flat) request_fee 15%nat beacon_call_site.
Definition allowance:=Eval vm_compute in match pooled with Some n=>n|None=>0 end.
Print allowance.
Lemma allowance_eq:pool (block_cost indexed_phases) Qbn5.system_flat (4+heap_loop_price both_iteration_flat) request_fee 15%nat beacon_call_site=Some allowance.
Proof. vm_cast_no_check(eq_refl(Some allowance)). Qed.
Definition spent:=allowance+both_rate*251658241.
Definition pooled_block:=Eval vm_compute in match pre_quote spent with Some n=>n|None=>0 end.
Print pooled_block.
Lemma full_eq:region_quote (from_beacon (allowance+both_rate*251658241)) silent QbZS.block_known Qb3.block_body=Some pooled_block.
Proof. vm_cast_no_check(eq_refl(Some pooled_block)). Qed.
Theorem pooled_ok:joined_block indexed_phases pooled_block.
Proof.
refine(pool_block _ both_rate Qbn5.system_flat both_iteration_flat request_fee allowance _
shared_system (Qc6S.warm_tx_paid (destroy_everywhere all_launches outside_done) sharp_blob_price) shared_requests allowance_eq full_eq).
Qed.
Definition union_quote:=QcID.word_quote(10*N.succ(Qcr0.budget_ticks(joint_work indexed_phases pooled_block))).

Definition lowered_bound:=Eval vm_compute in union_quote.
Example lowered_checked:union_quote=lowered_bound.
Proof. vm_cast_no_check(eq_refl lowered_bound). Qed.
Theorem lowered_literal_certificate:
Certificate(with_budget baselineSubmission lowered_bound)(finite lowered_bound).
Proof. rewrite <-lowered_checked;apply QcID.metered_word_certificate,QcrU.clock_word_inputs,Qc5Z.charged_inputs.
- intros input gas out events src ok.
apply Qcr0.work_clock;intros c st k r t n D I E O W.
exact (joint_cover _ _ indexed_ok pooled_ok input gas out events src ok c st k r t n D I E O W).
- intros input gas out events src ok.
pose proof(Qcr0.shadow_paid input out events _ src (joint_cover _ _ indexed_ok pooled_ok input gas out events src ok))as Run.
destruct(local_crep_run input installed_pan_memory out events _ installed_pan_agreement Run)as(r&u&E&O&_).
exists r,u;split;[exact E|split;intros ->;exact O].
Qed.
Print lowered_bound.
End QdMf.

Module IRPhaseSaving.
Import Base.
Import Challenge NatE SubmissionModel.
Import Submission.
Import Qo0 QdMf.
Open Scope N_scope.
Definition phase_literal : N := 1240767731726108660255306371.
Theorem phase_literal_certificate:Certificate(with_budget baselineSubmission phase_literal)(finite phase_literal).
Proof. exact lowered_literal_certificate. Qed.
End IRPhaseSaving.
