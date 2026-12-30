From Candidate Require Import ProofBatch0000 ProofBatch0014 ProofBatch0015 ProofBatch0001 ProofBatch0035 ProofBatch0044 ProofBatch0042 ProofBatch0021 ProofBatch0040 ProofBatch0041 ProofBatch0019 ProofBatch0020 ProofBatch0024 ProofBatch0087 ProofBatch0148 ProofBatch0150 ProofBatch0068 ProofBatch0119 ProofBatch0154 ProofBatch0151 ProofBatch0128 ProofBatch0138 ProofBatch0155 ProofBatch0156 ProofBatch0026 ProofBatch0018 ProofBatch0046 ProofBatch0069 ProofBatch0005 ProofBatch0067 ProofBatch0054 ProofBatch0008 ProofBatch0152 ProofBatch0137 ProofBatch0062 ProofBatch0023 ProofBatch0059 ProofBatch0053 ProofBatch0090 ProofBatch0064 ProofBatch0016 ProofBatch0022 ProofBatch0157 ProofBatch0159 ProofBatch0166 ProofBatch0086 ProofBatch0084 ProofBatch0094 ProofBatch0124 ProofBatch0096 ProofBatch0099 ProofBatch0009 ProofBatch0121 ProofBatch0077 ProofBatch0118 ProofBatch0076 ProofBatch0091 ProofBatch0072 ProofBatch0126 ProofBatch0127 ProofBatch0123 ProofBatch0060 ProofBatch0047 ProofBatch0136 ProofBatch0145 ProofBatch0037 ProofBatch0149 ProofBatch0065 ProofBatch0056 ProofBatch0102 ProofBatch0043 ProofBatch0052 ProofBatch0027 ProofBatch0055 ProofBatch0063 ProofBatch0030 ProofBatch0147 ProofBatch0160 ProofBatch0003 ProofBatch0007 ProofBatch0017 ProofBatch0025 ProofBatch0004 ProofBatch0013 ProofBatch0034 ProofBatch0012 ProofBatch0006 ProofBatch0070 ProofBatch0039 ProofBatch0011 ProofBatch0036 ProofBatch0083 ProofBatch0162 ProofBatch0163 ProofBatch0010 ProofBatch0028 ProofBatch0038 ProofBatch0075 ProofBatch0078 ProofBatch0106 ProofBatch0045 ProofBatch0073 ProofBatch0146 ProofBatch0093 ProofBatch0125 ProofBatch0051 ProofBatch0061 ProofBatch0132 ProofBatch0114 ProofBatch0133 ProofBatch0129 ProofBatch0079 ProofBatch0120 ProofBatch0057 ProofBatch0089 ProofBatch0139 ProofBatch0112 ProofBatch0058 ProofBatch0104 ProofBatch0071 ProofBatch0130 ProofBatch0105 ProofBatch0141 ProofBatch0142 ProofBatch0103 ProofBatch0074 ProofBatch0080 ProofBatch0134 ProofBatch0088 ProofBatch0029 ProofBatch0049 ProofBatch0050 ProofBatch0066 ProofBatch0031 ProofBatch0032 ProofBatch0033 ProofBatch0131 ProofBatch0081 ProofBatch0082 ProofBatch0092 ProofBatch0100 ProofBatch0101 ProofBatch0097 ProofBatch0122 ProofBatch0085 ProofBatch0098 ProofBatch0116 ProofBatch0117 ProofBatch0135 ProofBatch0095 ProofBatch0111 ProofBatch0140 ProofBatch0158 ProofBatch0161 ProofBatch0144.
From Galette Require Base Classical.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Basic Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations SourceAllocation.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.n_bit.words Require lemmas fcp_defs.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.list.src Require list rich_list.
From Galette.cakeml.compiler.backend Require wordLang.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require List Relations ZArith Lia.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Stdlib.Logic Require Classical_Prop FunctionalExtensionality PropExtensionality.
From Stdlib.Sorting Require Permutation.

Module QdVq.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QaYk QAO Qat4 Qac QKU QbX Qdx QQ.
Import QaYl QaXo QaXp QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import Qlk Qax Qc5 QhM QkJ.
Import Qa1 Qbj Q5k Q1c QaYm Qa6e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgg Qa7N.
Import QbsS QbsT QaXr Qbmr Qbd0 Qcl.
Local Abbreviation prologue:=(Yh guestFn_frame_prologue).
Import QaBO QcAz.
Lemma child_price(start s:S):mapped start ->outside_body start driver ->
reached QG.entry_call start YVf s ->
outside_price start YVf s.
Proof.
intros M Driver R e At.
destruct(Yw1 _ _ _(proj1 child_paths)_ _ _ _(proj1 M) (proj2 child_paths)R ltac:(vm_compute;reflexivity))
as(f & q & x & args & b & ls & rt & N & Ac & Here & En & Inside).
unfold named in N;cbn[existsb]in N;rewrite Bool.orb_false_r in N;apply bool_decide_spec in N;subst f.
pose proof(Qaud.Y1v x _ args b ls rt driver(path_mapped _ _ _ _ M Ac)En ltac:(vm_compute;do 2 eexists;reflexivity))as B;subst b.
exact(Driver _(Qc5.YbQ _ _ _ _ _ _ _ _ _ Ac Here En)e(Yn _ _ _ _ _ _ Inside At)).
Qed.
Definition root_move(start:S):=forall x en,
reached QG.entry_call start Ycq x ->
reached QG.entry_call start prologue en ->
Yl en=Yl x ->clock en+2<=clock x ->
route_price start prologue en(strlit "move_ether").
Theorem move_of_root start:mapped start ->outside_body start driver ->root_move start ->outside_writer start prologue(strlit "move_ether").
Proof.
intros M Driver Root en Visit q u args b ls rt L H E e R.
destruct(YgHm start en(proj1 M)Visit)as(st & At & Eq & T & From).
destruct(Yf0z start st(proj1 M)At)as(x & Ex & Tx & [Launch|(Child & Into)]).
- exact(Root x en Launch Visit(eq_trans Eq Ex)ltac:(lia)q u args b ls rt L H E e R).
- pose proof(Qc5.YbQ _ _ _ _ _ _ _ _ _(Yac _ _ _ _ L)H E)as Call.
exact(child_price start x M Driver Child e(Yn _ _ _ _ _ _ Into(Yn _ _ _ _ _ _ From(Yn _ _ _ _ _ _ Call R)))).
Qed.
End QdVq.

Module QdVr.
 
Import QcH Qf3.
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
Import Qadd QbL QhC QaJT Qas QY QT QU QMa QdI QMJ QaFI Qarq Qiu Qan Qaj QaD QaM QQ QcQ Qdy Qbt Qab Qai QajW QjK QJ QaX7 Qa5T Qof QP7 QaMr Qayk Qiv Qw4 QCk QhK Qaa QN QdY QG Qaz QcC.
Import QRz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation after_mark:=(Seq(YsS(strlit "increment_nonce")[Var Local(strlit "target")])YeY).

Import QoC.
Import Qbn4 QtM.
Import QbQL QnK QaXn Qlk QbcK Qa3.
Import Qb0w QaXr QbLU QbVi Qau5 Qgi Qgl QhM QkJ QD0 QdC Qwr QcB Qai Qcx Qau QaZ QbH Qba Qao.
Import Qb0x Qcd6 Qczg QbBi Qa1r Qai3 QbEy Ql0 QOH QcR Qac Qah Qcn Qlj Qdj QcS QiO Qjv ProtectedGlobal QY Qap Qc5 QaE Qig Qaud.
Import QcnQ QU2 QTC QaU Qzu Qbk Qs2 QaHb QJu Qaq Qmv Qdc6 Qczi Qbd0 QaYm Qbmr.
Local Abbreviation move:=(Yh guestFn_move_ether).
Import QaBO QbiY.
Theorem prepared_priced:
covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)move en ->
forall msg src dst,YaJs en msg ->
Yj en msg 16=panSem.Word src ->Yj en msg 32=panSem.Word dst ->
Ya en(strlit "sender")src ->Ya en(strlit "recipient")dst ->cheap_destroys move en).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1 Ydh)).
intros input ctxt s0 k(D & M & Sites & _)en Pro msg src dst
(bs & pl & rows & n & bo & arr & tx & log & buf & fence & first & sender & recipient &
(ws & kb & X & Old) & BL & LT & Live & J & From & To & SR & RR)A B Snd Rcp.
unfold start_setup in D.
rewrite A in From;injection From as <-.
rewrite B in To;injection To as <-.
destruct(YhG(set_clock k s0)M(Yad _ _ _ D)(YhK _(proj1 M)Sites))as(U & P).
destruct ProofBatch0086.Qs2.journal_entry_checks as(_ & _ & _ & Closed & Good).
destruct(Yft _ _ _ Closed _ _ _ _(proj1 M)Good move_initialized Pro)as(q & d & Q & Init & Route).
pose proof(Yc9 Yd6 _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof Old as(_ & ? & ? & L0 & (_ & (hp & _ & _ & _ & _ & (Ws & _)) & _) & _).
pose proof(proj1(path_mapped _ _ _ _ M Init))as C.
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)_ d _ en C(proj2 ws_pointer_after_init)Route))in Ws.
destruct(Y3A input ctxt s0 k d D Init)
as(h & other & block & row & _ & _ & _ & _ & _ & Work & (Other & _) & _).
rewrite Ws in Other;injection Other as <-.
destruct Old as(_ & item & address & inner & Placed & _ & JGap & _ & Rows & Sep).
assert(Gap:YuH log inner item).
{ intros b0 len c0 size[(-> & ->)|(q0 & In0 & Seg)]Cell.
- exact(JGap c0 size Cell).
- pose proof(Sep q0 In0 c0 size b0 len(or_intror(or_intror Cell))Seg)as Away.
unfold YS in *;tauto. }
destruct(Yap2 input ctxt s0 k d move en bs pl rows n bo arr tx log _ msg fence first D Init Route(proj1 Live)J)as(High & Order & Buf & _ & _ & Cap).
pose proof(proj1 Live)as(? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & BG & _).
destruct(YIw input ctxt s0 k d D Init)as(sk & _ & block' & table & B' & _ & Sponge & _).
rewrite(proj2(Yam _ _(proj1 block_pointer_after_init)_ d _ en C(proj2 block_pointer_after_init)Route)),B' in BG;injection BG as ->.
exact(MarkBuilderWalkTransfer.transfer_destroys_any input ctxt s0 k ws item inner en 0 buf address(w2n tx)kb bs pl rows n bo arr tx log msg fence first src dst
D Pro Work Gap High(conj Rows Placed)Live U P(fun _ _ _=>N.le_0_l _)Sponge Snd Rcp SR RR Order Buf BL LT J Cap).
Qed.
End QdVr.

Module QdfP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QaYk QAO Qat4 Qac QKU QbX Qdx QQ.
Import QaYl QaXo QaXp QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import Qlk Qax Qc5 QhM QkJ.
Import Qa1 Qbj Q5k Q1c QaYm Qa6e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Local Abbreviation driver:=(Yh guestFn_run_frames).
Import words.
Local Abbreviation stop:=(panLang.Return(Const(n2w 0))).
Import Qgg Qa7N.
Import QbsS QbsT QaXr Qbmr Qbd0 Qcl.
Local Abbreviation prologue:=(Yh guestFn_frame_prologue).
Import QcnQ Qdc4 Qdc5 Qczi Qa7i QmW QjQ Qbq QbPv Q3B Qbg Qac Qau QbLT QkJ QhM Qcze QY Qcx QdC QcB QU.
Import finite_map.
Local Abbreviation move:=(Yh guestFn_move_ether).
Definition prepared_move(en:S):=exists msg src dst,YaJs en msg /\
Yj en msg 16=panSem.Word src /\Yj en msg 32=panSem.Word dst /\
Ya en(strlit "sender")src /\Ya en(strlit "recipient")dst.
Import QdVq QaBO Qb7t QdVr QcAz.
Theorem move_of_prepared:
covered_starts(fun _ _ s0 k=>forall en,reached QG.entry_call(set_clock k s0)move en ->prepared_move en ->cheap_destroys move en) ->
covered_starts(fun _ _ s0 k=>root_move(set_clock k s0)).
Proof.
intro Cheap.
refine(Yb9 _ _ _(YaI _ _(YaI _ _(YaI _ _ Yh1 Ydh)Yf7)Cheap)).
intros input ctxt s0 k(((D & Facts) & Meter & _) & Pay)x en Rx Ren Eq Time q u args b ls rt L H E e R.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
destruct(proj2 Meter 0 U1 P1)as((_ & Inside) & _).

destruct(Inside(N.le_0_l _))as((_ & (Sys & Tx & Res & _) & _) & Setters & Auth & _).
destruct(YaQp input ctxt s0 k x 0 D U P Setters(proj1 Auth) (N.le_0_l _)Rx)as(ev & rec & Root & Gap & _ & Fr & Floor).
pose proof(YaH _ _ _ _(Yac _ _ _ _ L))as T.
pose proof E as(? & _ & _ & Ne).
destruct(YcH _ _ _ U1 P1)as(U2 & P2).
destruct(YggT input ctxt s0 k 1 x en ev rec D U2 P2 Sys Tx Res(YiU _ _(YiU _ _ Setters))
(Yn2 _ 0 2 ltac:(lia)Auth)ltac:(lia)Rx Ren Eq Root Fr Floor Gap)as(msg & Link & Msg).
pose proof(path_mapped _ _ _ _ M Ren)as Men.
assert(Active:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal(@globals 64 _)Eq:globals en=globals x);exact(proj1 Root)).
pose proof(Yca en ev 112 Men Fr ltac:(lia)eq_refl)as Dom.
destruct Msg as[Zero|Prep];[exfalso;exact(Ygqj en u ev msg q args Active Dom Link Zero L H)|].
pose proof Prep as(? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & src & dst & _ & _ & _ & _ & _ & From & To & _).
pose proof(Yac _ _ _ _ L)as Visit.
destruct(YczD en u q args b ls rt ev msg src dst Men Visit H Active Dom Link From To E)as(-> & Sender & Recipient).
pose proof(Qc5.YbQ _ _ _ _ _ _ _ _ _ Visit H E)as At.
pose proof(YbiG en u q args(proj1 Men)Visit H)as Data.
set(st:=set_locals ls(dec_clock u)).
assert(Mem:memory st=memory en)by exact(f_equal fst Data).
refine(Pay st(Yn _ _ _ _ _ _ Ren At)_ e R).
exists msg,src,dst;refine(conj(Yffb en st msg(f_equal snd Data) (eq_trans(proj2(path_mapped _ _ _ _ Men At))(eq_sym(proj2 Men)))
(reached_byte_order _ _ _ _ At) (fun a _=>f_equal(fun m=>m a)Mem)Prep)_).
unfold Yj in From,To|-*;rewrite Mem;auto.
Qed.


Theorem Ygnu:Ycsl(Yh guestFn_frame_prologue)(strlit "move_ether").
Proof.
assert(V:covered_starts(fun _ _ s0 k=>root_move(set_clock k s0))).
{ refine(move_of_prepared _). refine(Yb9 _ _ _ prepared_priced).
intros input ctxt s0 k Paid en Visit(msg & src & dst & Prep & From & To & A & B).
exact(Paid en Visit msg src dst Prep From To A B). }
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YeIA V))).
intros input ctxt s0 k((M & _) & Driver & R);exact(move_of_root _ M Driver R).
Qed.
End QdfP.

Module QdVs.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QaYk QAO Qat4 Qac QKU QbX Qdx QQ.
Import QaYl QaXo QaXp QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import Qlk Qax Qc5 QhM QkJ.
Import Qa1 Qbj Q5k Q1c QaYm Qa6e.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation clear_storage:=(Yh guestFn_destroy_storage).
Import finite_map.
Import Qafy Qcr Qa7N.
Import QT9 QU QaXr QbQK QaQ QdH QrW Qbu2 QaXb.
Import QbLT QcPU QcPV.
Import Qb7t QdfL QdfM QdfN QdfO QdfP QcAy QbL1 QcAz.
Local Abbreviation tx:=(Yh guestFn_process_transaction).
Theorem YjDg:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_unchecked_system_transaction)).
Proof.
assert(Depth:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_depth0_prepare))).
{ refine(Yb9 _ _ _(YaI _ _ Ydh YbP7)).
intros input ctxt s0 k((M & _) & A).
apply route_depth0_prepare;[exact M|].
intros s Root e Way r t n Ev NT W.
exact(A s Root e r t n Way(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Way)Ev NT W). }
assert(Call:covered_starts(fun _ _ s0 k=>outside_body(set_clock k s0)(Yh guestFn_process_message_call))).
{ refine(Yb9 _ _ _(YaI _ _(YaI _ _ Ydh YeIA)
(YaI _ _ Ygnu(YaI _ _ covered_creation_finish(YaI _ _ Depth
(YaI _ _ covered_creation_nonce direct_creation_destroy)))))).
intros input ctxt s0 k(((M & _) & Driver) & V & F & D & N & C).
pose proof(route_process_message _ M Driver(route_frame_start _ M(route_frame_prologue _ M V))D)as P.
exact(route_process_message_call _ M(route_process_create_message _ M F P N C)P). }
refine(Yb9 _ _ _(YaI _ _ Ydh Call)).
intros input ctxt s0 k((M & _) & P);exact(route_process_unchecked_system_transaction _ M P).
Qed.
End QdVs.

Module QdVt.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.
Import QE5 QaVI QDB QaOT.
Import QJ9 QLz.
Import Qbqn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QczE.
Definition YdEC(vs:list(panSem.v 64)) (_:panSem.v 64):Prop:=match vs with[panSem.Val(Word p)]=>ordinaryDomain(p+n2w 40)%w|_=>False end.
Lemma YhE4 F:@spec_ok F(strlit "auth_payload_len") (returns YdEC).
Proof.
eapply(body_ok F[(strlit "tx_u256_encoded_len",Ygt 483);(strlit "rlp_word_encoded_len",Ygt 126)]10).
- repeat(apply specs_cons;[eapply row_spec;[found|vm_compute;reflexivity]|]);apply specs_nil.
- found.
- reflexivity.
- intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|? ?]];try discriminate Sh;clear Sh.
unfold guestFn_auth_payload_len;walk;try apply Hx.
match goal with |-match ?e with _=>_ end=>destruct e;[apply Hr;exact H1|exact I]end.
Qed.
End QdVt.

Module QcRm.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.
Import QE5 QaVI QDB QaOT.
Import QJ9 QLz.
Import Qbqn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QczE.
Import QdVt.
Definition Ydip:specs:=[(strlit "auth_payload_len",priced(fun _=>2000) (fun vs v=>True /\YdEC vs v));(strlit "rlp_list_header_len",Ygt 200)].
Lemma YhE9 F:@specs_ok F Ydip.
Proof.
destruct YdfC as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
unfold Ydip.
apply specs_cons;[apply both_ok;[change(@spec_ok F(strlit "auth_payload_len")(Ygt 2000));refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|apply YhE4]|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|apply specs_nil].
Qed.
Definition Yebj:N:=2000000000000.
Theorem Yebk F:@Ycm F YI(Yh guestFn_auth_list_payload_len)Yebj.
Proof.
refine(YaeZ Ydip 30 _[strlit "recs";strlit "n"]_(YhE9 F)_).
intros vs w kx L Hx;destruct vs as[|b[|n[|? ?]]];try discriminate L;clear L.
unfold Yebj in Hx.
destruct b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_auth_list_payload_len,Ydip;walk;try solve[apply Hx;nums].
1:apply(YfE(fun l _ a=>exists i p,l=[(strlit "i",ValWord(n2w i));(strlit "total",ValWord p);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 40)%w 120 i /\a<=100+5000*i)).
1:{ exists 0;eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i & p & -> & Ch & Co);pose proof(Yamo(b+n2w 40)%w 120 i eq_refl Ch)as Top;unfold YjN in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:True /\ YdEC _ _ |- _=>destruct D as(_ & D);cbn[YdEC]in D;exact(YaJk _ 120 i _ eq_refl eq_refl Ch(YbBj _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QcRm.

Module QcRn.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.
Import QE5 QaVI QDB QaOT.
Import QJ9 QLz.
Import Qbqn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QczE.
Lemma word_assoc(a b c:word 64):(a+(b+c))%w=((a+b)+c)%w.
Proof. rewrite <-(n2w_w2n a),<-(n2w_w2n b),<-(n2w_w2n c),!word_add_n2w;f_equal;lia. Qed.
Definition Yd6T:N:=2000000000000.
Theorem Yd6U F:@Ycm F YI(Yh guestFn_access_list_payload_len)Yd6T.
Proof.
refine(YaeZ list_specs 30 _[strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|b[|n[|? ?]]];try discriminate L;clear L.
unfold Yd6T in Hx.
destruct b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_access_list_payload_len,list_specs;walk;try solve[apply Hx;nums].
1:apply(YfE(fun l _ a=>exists i p,l=[(strlit "i",ValWord(n2w i));(strlit "total",ValWord p);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 16)%w 24 i /\a<=100+1000*i)).
1:{ exists 0;eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i & p & -> & Ch & Co);pose proof(Yamo(b+n2w 16)%w 24 i eq_refl Ch)as Top;unfold YjN in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
rewrite word_assoc in H;exact(YaJk _ 24 i _ eq_refl eq_refl Ch(YbBj _ _ _) (cell_place _ H)). }
all:stuck Hx.
Qed.
End QcRn.

Module QcoG.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.
Import QE5 QaVI QDB QaOT.
Import QJ9 QLz.
Import Qbqn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QcRm QcRn.
Definition list_specs:specs:=[(strlit "access_list_payload_len",Ygt 2000000000000);(strlit "auth_list_payload_len",Ygt 2000000000000);(strlit "auth_payload_len",Ygt 2000);
(strlit "tx_put_u256",Ygt 13100);(strlit "rlp_encode_word",Ygt 390);(strlit "rlp_list_header_len",Ygt 200);(strlit "rlp_encode_list_header",Ygt 390);
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yr3(w2n n)|_=>0 end) (fun vs v=>YNy vs v /\Yat2 vs v))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
destruct YdfC as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
unfold list_specs.
apply specs_cons;[exact(YyI F _ _ _ _ _ D1(Yd6U F))|].
apply specs_cons;[exact(YyI F _ _ _ _ _ D2(Yebk F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YyI F _ _ _ _ _ D4(YdOi F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D7 _);vm_compute;reflexivity|].
apply specs_cons;[exact(Yd0s F)|apply specs_nil].
Qed.
Definition grants_price:N:=18000000000000.
Theorem grants_work F:@Ycm F YI(Yh guestFn_tx_put_authorizations)grants_price.
Proof.
refine(YaeZ list_specs 30 _[strlit "dst";strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold grants_price in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_authorizations,list_specs;walk;try solve[apply Hx;nums].
1:match goal with |- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>
apply(YfE(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "total",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 32)%w 120 i /\a<=2000000010000+60000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i & p & q & -> & Ch & Co);pose proof(Yamo(b+n2w 32)%w 120 i eq_refl Ch)as Top;unfold YjN in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 32)%w |- _=>exact(YaJk _ 120 i _ eq_refl eq_refl Ch(YbBj _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
Definition access_price:N:=5300000000000000000000.
Theorem access_work F:@Ycm F YI(Yh guestFn_tx_put_access_list)access_price.
Proof.
refine(YaeZ list_specs 60 _[strlit "dst";strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold access_price in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,list_specs;walk;try solve[apply Hx;nums].
1:match goal with |- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>
apply(YfE(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 16)%w 24 i /\a<=2000000010000+4000000000000*i))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]. }
1:{ intros l u a(i & p & q & -> & Ch & Co);pose proof(Yamo(b+n2w 16)%w 24 i eq_refl Ch)as Top;unfold YjN in Top.
reduce;split;[apply Hx;nums|split;intro G;walk].
all:try solve[apply Hx;nums].
match goal with |- goes _ _(While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_)_ ?t _ _ _ _=>
assert(Start:t<=a+3000)by nums;revert Start;generalize t;intros t0 Start;
apply(YfE(fun l _ e=>exists j p q,l=[(strlit "j",ValWord(n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4);
(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j /\e<=t0+2000*j));
[exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|nums]]|];
intros l u' e(j & p' & q' & -> & Ch' & Co');pose proof(Yamo keys 32 j eq_refl Ch')as Top';unfold YjN in Top' end.
reduce;split;[apply Hx;nums|split;intro G';walk].
all:try solve[apply Hx;nums].
- match goal with S:_ /\Yat2[_;_;panSem.Val(Word(n2w 32))]_ |- _=>destruct S as[_ S];unfold Yat2 in S;specialize(S ltac:(vm_compute;discriminate))end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|nums]].
refine(YaJk _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _ |- _=>refine(YcpN _ _ S _)end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|nums]].
match goal with D:ordinaryDomain(_+_+n2w 16)%w |- _=>exact(YaJk _ 24 i _ eq_refl eq_refl Ch(YbBj _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QcoG.

Module QcoH.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1 QUx QavZ QaBN QaNb.
Import QAL Qas3 IRBackCapDecoderItems Qa7F QbcJ.
Import QE5 QaVI QDB QaOT.
Import QJ9 QLz.
Import Qbqn.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QcRm QcRn.
Definition list_specs:specs:=[(strlit "access_list_payload_len",Ygt 2000000000000);(strlit "auth_list_payload_len",Ygt 2000000000000);(strlit "auth_payload_len",Ygt 2000);
(strlit "tx_put_u256",Ygt 13100);(strlit "rlp_encode_word",Ygt 390);(strlit "rlp_list_header_len",Ygt 200);(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YHE vs)v));
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yr3(w2n n)|_=>0 end) (fun vs v=>YNy vs v /\Yat2 vs v))].
Lemma list_specs_ok F:@specs_ok F list_specs.
Proof.
destruct YdfC as(D1 & D2 & D3 & D4 & D5 & D6 & D7).
unfold list_specs.
apply specs_cons;[exact(YyI F _ _ _ _ _ D1(Yd6U F))|].
apply specs_cons;[exact(YyI F _ _ _ _ _ D2(Yebk F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D3 _);vm_compute;reflexivity|].
apply specs_cons;[exact(YyI F _ _ _ _ _ D4(YdOi F))|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D5 _);vm_compute;reflexivity|].
apply specs_cons;[refine(row_spec F _ _ _ _ _ D6 _);vm_compute;reflexivity|].
apply specs_cons;[exact(Ybej F)|].
apply specs_cons;[exact(Yd0s F)|apply specs_nil].
Qed.

Ltac cursor_nums:=
repeat match goal with
| H:written _ _ _ _ |- _=>cbn[written YHE YGV]in H;destruct H as(? & ? & ?)
| H:YNy _ _ /\ _ |- _=>destruct H as(H & _);cbn[YNy]in H;destruct H as(? & ? & ? & ? & ?)
end;
unfold YcQ,wrap in *;
repeat rewrite sum_value in * by(unfold wrap;lia);
nums.
Definition access_price:N:=20000000000000.
Theorem access_work F:@Ycm F YI(Yh guestFn_tx_put_access_list)access_price.
Proof.
refine(YaeZ list_specs 60 _[strlit "dst";strlit "recs";strlit "n"]_(list_specs_ok F)_).
intros vs w kx L Hx;destruct vs as[|d[|b[|n[|? ?]]]];try discriminate L;clear L.
unfold access_price in Hx.
destruct d as[[d]|?|? ?],b as[[b]|?|? ?],n as[[n]|?|? ?].
all:unfold guestFn_tx_put_access_list,list_specs;walk;try solve[apply Hx;cursor_nums].
1:match goal with |- goes _ _(While _ _)_ _ ?a0 _ _ _ _=>
apply(YfE(fun l _ a=>exists i p q,l=[(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain(b+n2w 16)%w 24 i /\a<=2000000010000+400*w2n p /\w2n p<=YcQ+100))end.
1:{ exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|split;cursor_nums]]. }
1:{ intros l u a(i & p & q & -> & Ch & Co & Pc);pose proof(Yamo(b+n2w 16)%w 24 i eq_refl Ch)as Top;unfold YjN in Top.
reduce;split;[apply Hx;cursor_nums|split;intro G;walk].
all:try solve[apply Hx;cursor_nums].
match goal with |- goes _ _(While _ _) ((_,_)::(?kn,panSem.Val(Word ?keys))::(?in1,?iv)::(?in2,?iv2)::(?in3,?iv3)::(?in4,?iv4)::_)_ ?t _ _ _ _=>
assert(Start:t<=a+3000)by cursor_nums;revert Start;generalize t;intros t0 Start;
apply(YfE(fun l _ e=>exists j p q,l=[(strlit "j",ValWord(n2w j));(kn,panSem.Val(Word keys));(in1,iv);(in2,iv2);(in3,iv3);(in4,iv4);
(strlit "i",ValWord(n2w i));(strlit "p",ValWord p);(strlit "w",ValWord q);(strlit "pl",ValWord w0);(strlit "dst",ValWord d);(strlit "recs",ValWord b);(strlit "n",ValWord n)] /\chain keys 32 j /\e<=2000000009000+400*w2n p /\w2n p<=YcQ+100));
[exists 0;do 2 eexists;split;[reflexivity|split;[left;reflexivity|split;cursor_nums]]|];
intros l u' e(j & p' & q' & -> & Ch' & Co' & Pc');pose proof(Yamo keys 32 j eq_refl Ch')as Top';unfold YjN in Top' end.
reduce;split;[apply Hx;cursor_nums|split;intro G';walk].
all:try solve[apply Hx;cursor_nums].
- match goal with S:_ /\Yat2[_;_;panSem.Val(Word(n2w 32))]_ |- _=>pose proof(proj2 S)as Source;unfold Yat2 in Source;specialize(Source ltac:(vm_compute;discriminate))end.
exists(j+1);do 2 eexists;split;[rewrite(plus_one j);reflexivity|split;[|split;cursor_nums]].
refine(YaJk _ 32 j _ eq_refl eq_refl Ch' eq_refl _);match goal with S:inside _ _ |- _=>refine(YcpN _ _ S _)end;vm_compute;discriminate.
- exists(i+1);do 2 eexists;split;[rewrite(plus_one i);reflexivity|split;[|split;cursor_nums]].
match goal with D:ordinaryDomain(_+_+n2w 16)%w |- _=>exact(YaJk _ 24 i _ eq_refl eq_refl Ch(YbBj _ _ _) (cell_place _ D))end. }
all:stuck Hx.
Qed.
End QcoH.

Module QbQ7.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QG Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import Qbc QA2 Qat QZ Qav Qap QaC Qdr Qak QaF QaJ.
Import QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qfi Qnr.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qok.
Import QiT Qaa QbN Qbd.
Import QBO.
Import Qo3.
Import QaH Qtt QdG Qoy Qbp QCW QiU Qor Qdi QaK QgZ Qa5 Qf2 Que.
Import Qb3 Qay QN QT QU QQ.
Import Qa1 QJ QG3 QxP QbP.
Import Qi2 Qnj QTk Qtx QDG Qqg QCR QDC QBd QPT QuR.
Import QI6 QuJ Qgi Qgl QmQ.
Import Qaue QUg QDk QaxC Qau6.
Import QLl Qdn Qb6 QJ9 QaUV QavZ QbVa Qa7I QaOT Qbqn QaJ5 Qb6x QpK Qml Qdt QQE QwZ QCU Qh4 QnC.
Import QcoG QcoH QaPE Q0K.
Open Scope N_scope. Open Scope hol_string_scope.
Definition signing_step(l:list(mlstring*N))f:=match FLOOKUP Yi f with None=>l|Some(_,(p,_))=>
match Yl0(Yh7 l)2 p with Some n=>(f,n)::l|None=>l end end.
Import QcRm QcRn.
Definition signing_plan:=List.map strlit["tx_encode_bound";"tx_encode_generic";"encode_transaction";"tx_signing_hash_mode";"signing_hash_pre155";"signing_hash_155";"signing_hash_2930";"signing_hash_1559";"signing_hash_4844";"signing_hash_7702";"signature_recovery_parameters";"recover_transaction_public_key";"recover_sender";"recover_sender_with_chain_id"].
Definition signing_seed:=(strlit "tx_put_access_list",access_price)::(strlit "tx_put_authorizations",grants_price)::(strlit "auth_list_payload_len",Yebj)::(strlit "access_list_payload_len",Yd6T)::YoU.
Definition signed_list:=Eval vm_compute in List.fold_left signing_step signing_plan signing_seed.
Lemma signed_list_checked:List.fold_left signing_step signing_plan signing_seed=signed_list.
Proof. vm_cast_no_check(eq_refl signed_list). Qed.
Section Over.
Context {F:Type} (root:prog 64) (start:state 64 F).
Local Opaque Yi Ybr0 Yl0 Yh7.
Lemma signing_step_ok l f:List.Forall(Ycg root start)l ->List.Forall(Ycg root start) (signing_step l f).
Proof.
intro G;unfold signing_step;destruct(FLOOKUP Yi f)as[[ps[p sh]]|]eqn:D;[|exact G].
destruct(Yl0 _ 2 p)as[n|]eqn:Q;[|exact G].
apply List.Forall_cons;[|exact G];intros ps0 p0 sh0 D0;cbn[fst snd]in *;rewrite D in D0;injection D0 as <- <- <-.
exact(YQU root start _ 2(YIu _ _ l G)p n Q).
Qed.
Theorem signed_list_ok:List.Forall(Ycg root start)YoU ->List.Forall(Ycg root start)signed_list.
Proof.
intros G;rewrite <-signed_list_checked.
apply(YoB signing_step(List.Forall(Ycg root start))signing_step_ok signing_plan signing_seed).
constructor;[|constructor;[|constructor;[|constructor;[|exact G]]]].
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(Yfu root start _ _(access_work F)).
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(Yfu root start _ _(grants_work F)).
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(Yfu root start _ _(Yebk F)).
- intros ps p sh D;vm_compute in D;injection D as _ <- _;exact(Yfu root start _ _(Yd6U F)).
Qed.
End Over.
Eval vm_compute in List.map snd(List.firstn 15 signed_list).
End QbQ7.

Module Qb7u.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QG Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import Qbc QA2 Qat QZ Qav Qap QaC Qdr Qak QaF QaJ.
Import QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qfi Qnr.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qok.
Import QiT Qaa QbN Qbd.
Import QBO.
Import Qo3.
Import QaH Qtt QdG Qoy Qbp QCW QiU Qor Qdi QaK QgZ Qa5 Qf2 Que.
Import Qb3 Qay QN QT QU QQ.
Import Qa1 QJ QG3 QxP QbP.
Import Qi2 Qnj QTk Qtx QDG Qqg QCR QDC QBd QPT QuR.
Import QI6 QuJ Qgi Qgl QmQ.
Import Qaue QUg QDk QaxC Qau6.
Import QLl Qdn Qb6 QJ9 QaUV QavZ QbVa Qa7I QaOT Qbqn QaJ5 Qb6x QpK Qml Qdt QQE QwZ QCU Qh4 QnC.
Import QcoG QcoH QaPE Q0K.
Open Scope N_scope. Open Scope hol_string_scope.
Import QbQ7 Q0Z QaBO.
Definition YeIE:= (strlit "destroy_storage",Yqd)::signed_list.
Definition YeIC:=List.map strlit["destroy_account";"modify_state_commit";"clear_account_preserving_balance";"create_ether";"increment_nonce";"move_ether";"set_account_balance";"set_code";"create_finish";"frame_prologue";"frame_start"].
Definition Yb3u:=Eval vm_compute in List.fold_left signing_step YeIC YeIE.
Lemma marked_checked:List.fold_left signing_step YeIC YeIE=Yb3u.
Proof. vm_cast_no_check(eq_refl Yb3u). Qed.
Theorem YjC1 {F:Type} (root:prog 64)(start:state 64 F):
cheap_destroys root start -> List.Forall(Ycg root start)YoU ->
List.Forall(Ycg root start)Yb3u.
Proof.
intros A G;rewrite <-marked_checked.
apply(YoB signing_step(List.Forall(Ycg root start)) (signing_step_ok root start)YeIC YeIE).
constructor;[|exact(signed_list_ok root start G)].
intros ps p sh D;vm_compute in D;injection D as _ <- _.
intros u o v h R _;exact(A u R o v h).
Qed.
Eval vm_compute in List.map snd(List.firstn 12 Yb3u).
End Qb7u.

Module QbQ8.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QG Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import Qbc QA2 Qat QZ Qav Qap QaC Qdr Qak QaF QaJ.
Import QhF QaX QaI QY Qa7 Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qfi Qnr.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qok.
Import QiT Qaa QbN Qbd.
Import QBO.
Import Qo3.
Import QaH Qtt QdG Qoy Qbp QCW QiU Qor Qdi QaK QgZ Qa5 Qf2 Que.
Import Qb3 Qay QN QT QU QQ.
Import Qa1 QJ QG3 QxP QbP.
Import Qi2 Qnj QTk Qtx QDG Qqg QCR QDC QBd QPT QuR.
Import QI6 QuJ Qgi Qgl QmQ.
Import Qaue QUg QDk QaxC Qau6.
Import QLl Qdn Qb6 QJ9 QaUV QavZ QbVa Qa7I QaOT Qbqn QaJ5 Qb6x QpK Qml Qdt QQE QwZ QCU Qh4 QnC.
Import QcoG QcoH QaPE Q0K.
Open Scope N_scope. Open Scope hol_string_scope.
Import QbQ7 Q0Z QaBO.
Import Qb7u QUz.
Definition Ye0g:=List.map strlit["refill_frame_state_gas";"frame_halt";"frame_exception";"frame_start"].
Definition Yb9u:=Eval vm_compute in List.fold_left signing_step Ye0g Yb3u.
Lemma YkJB:List.fold_left signing_step Ye0g Yb3u=Yb9u.
Proof. vm_cast_no_check(eq_refl Yb9u). Qed.
Definition YkG:=Yh guestFn_frame_start.
Eval vm_compute in List.map(fun x=>Yh7 Yb9u(strlit x)) ["frame_prologue";"frame_start";"frame_exception";"frame_halt";"refill_frame_state_gas"].
Theorem YdTh {F:Type} (root:prog 64)(start:state 64 F):
cheap_destroys root start -> List.Forall(Ycg root start)YoU ->
List.Forall(Ycg root start)Yb9u.
Proof.
intros A G;pose proof(YjC1 root start A G)as L.
rewrite <-YkJB.
exact(YoB signing_step(List.Forall(Ycg root start)) (signing_step_ok root start)Ye0g Yb3u L).
Qed.
End QbQ8.

Module QdVu.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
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
Import QN QT Qdt QG Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QLl Qml Qb6 Qay QQ QJ Qh4 QnC.

Import QaPE QaT8 Qt9 QuR QJ9 Q6k Q5y QbVd Qgi QmQ Qqf QbP QJ QQE Qdn QwZ.
Import QaxC Qau6 QDk QhM Qgl Qa1 QB9 QDV QJv QKE Q1c Q5k.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst source_work.
 
Import Q0K QUg QuR QdT7 QNZ QbL1 QKF Qt9 Q6k.
Import Qbvn QbVs Q5l.
Import Qb0M QbcM.
 
Theorem delegation_paid_lower:Ya9G ->
covered_starts(fun _ _ s0 k=>Ych lean_rate QG.entry_call(set_clock k s0) (Yh guestFn_set_delegation)QbcM.signer_flat).
Proof.
intro G;refine(Yb9 _ _ _(QbcM.signer_delegation G)).
intros input ctxt s0 k D y At My Hy.
refine(YPG QbcM.YbT1 lean_rate y _ _ _ _ My Hy(D y At My Hy));vm_compute;[discriminate|reflexivity].
Qed.
Import QdVk.

Definition Yc6l:=(strlit "state_restore",Qbvw.capped_restore_price)::QbQ8.Yb9u.
Definition low_seed:list(mlstring*N):=[(strlit "run_frames",open_frames_total);(strlit "set_delegation",QbcM.signer_flat)].
Definition low_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yh7 Yc6l)low_seed chain_names with Some l=>l|None=>[]end.
Lemma low_rows_are:row_table[] (Yh7 Yc6l)low_seed chain_names=Some low_rows.
Proof. vm_cast_no_check(eq_refl(Some low_rows)). Qed.
Section Low.
Context {F:Type} (root:prog 64) (start:state 64 F).
Theorem low_rows_ok:List.Forall(Ycg root start)Yc6l ->Ych lean_rate root start(Yh guestFn_run_frames)open_frames_total ->
Ych lean_rate root start(Yh guestFn_set_delegation)QbcM.signer_flat ->Yfq lean_rate root start(Ydb low_rows).
Proof.
intros G R D;refine(Ybkn lean_rate root start[] (Yh7 Yc6l)chain_names(YIu root start Yc6l G) (List.Forall_nil _)low_seed low_rows _ low_rows_are).
refine(YLy lean_rate root start[(strlit "set_delegation",QbcM.signer_flat)]_ _ _ _);[refine(YLy lean_rate root start[]_ _ _ _);[intros f ps body rt n _ Q;discriminate Q|]|].
- intros ps body rt L;pose proof Ybqk as E;rewrite L in E;injection E as ->;exact D.
- intros ps body rt L;pose proof run_decl as E;rewrite L in E;injection E as ->;exact R.
Qed.
End Low.
Theorem low_lists:Yjj YDV YDg ->YJF ->covered_starts(fun _ _ s0 k=>let start:=set_clock k s0 in
List.Forall(Ycg QG.entry_call start)YoU /\forall sys,reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->Yfq lean_rate(Yh guestFn_process_unchecked_system_transaction)sys(Ydb low_rows)).
Proof.
intros A C;pose proof(YjRt A C)as R.
pose proof(delegation_paid_lower(Yby9(Y9T(Yh guestFn_set_delegation)_ _ A)C))as D.
refine(Yb9 _ _ _(YaI _ _(Ydi1 A C)(YaI _ _ R(YaI _ _ D(YaI _ _ Qbvw.state_restore_covered QdVs.YjDg))))).
intros input ctxt s0 k(G & Hr & Hd & Undo & Cheap);cbv zeta;pose proof(YdGF _ _ G)as L;split;[exact L|].
intros sys Rx;refine(low_rows_ok _ _ _(Qws.YoE _ _ _ _ _ _ _ Rx Hr) (Qws.YoE _ _ _ _ _ _ _ Rx Hd)).
apply List.Forall_cons;[refine(QaSb.put_given _ _ _ _ _ _(QaSb.YaMC _ _ _ _ Rx _ _ Undo));vm_compute;reflexivity|].
apply QbQ8.YdTh;[exact(Cheap sys Rx)|].
refine(List.Forall_impl _ _ L);intros a;exact(QaSb.YaHA _ _ _ _ Rx a).
Qed.


Print QbcM.signer_flat.
End QdVu.

Module Qbbw.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Import Qws.
Import QbEW QQJ QOT.
Import Q8C QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Local Opaque evaluate Yi guestAst source_work.
 
Definition YaG6:N:=10000000000000000.
Definition stride_quote(p:prog 64):option N:=if floor_ok p then option_map rc(Yah5 trial_text changed 300 p[])else None.
Definition rate_part(p:prog 64):option N:=paid_quote witness_rate(YNm YwN)(YaZ YwN)(full_rate witness_rate)no_mark 60 p.
Definition row_quote(p:prog 64):option N:=smaller(rate_part p)(stride_quote p).
Definition row_open:list mlstring:=[strlit "idx_start_storage";strlit "add_storage_write";strlit "remove_storage_write";strlit "bal_ensure_account"].
Definition row_rows(f:mlstring):option N:=match full_rate witness_rate f with Some n=>Some n|None=>YaZ YwN f end.
Definition Ya9u:N:=Eval vm_compute in match squote YaG6 row_quote row_open row_rows 60 Yi1 with Some n=>n|None=>0 end.
Print Ya9u.
Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed squote Yi1.
Lemma Yk9x:match squote YaG6 row_quote row_open row_rows 60 Yi1 with Some n=>n=?Ya9u|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Section Row.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Dec:Ycg root start Y25.
Hypothesis Env:QnC.Yfq witness_rate root start(QnC.Ydb ws_layers).
Lemma stride_quote_ok p n:stride_quote p=Some n ->Ych witness_rate root start p n.
Proof.
unfold stride_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(Yah5 _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(YFS _ _ _ _ _ Fl),Yfu;intros s r t k M E Nt W;destruct(Yeg4 F)as(Nm & All).
exact(proj1(cost_sound(known(fst changed)(snd changed))_ 300 p s[]o(known_ok F(fst changed)(snd changed)Nm All)(YbQ7 F trial_text 300(fst changed)(snd changed)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.
Lemma row_quote_ok p n:row_quote p=Some n ->Ych witness_rate root start p n.
Proof.
assert(A:forall m,rate_part p=Some m ->Ych witness_rate root start p m)
by(intros m Q;exact(quoted root start witness_rate Dec _ p m(full_valid root start witness_rate(N.le_refl _)Env Dec)Q)).
pose proof(stride_quote_ok p)as B;unfold row_quote;destruct(rate_part p)as[x|],(stride_quote p)as[y|];cbn[smaller];intros[= <-];[|exact(A _ eq_refl)|exact(B _ eq_refl)].
destruct(N.min_spec x y)as[[_ ->]|[_ ->]];[exact(A _ eq_refl)|exact(B _ eq_refl)].
Qed.
Lemma row_rows_ok f ps body rt n:FLOOKUP Yi f=Some(ps,(body,rt)) ->floor_ok body=true ->row_rows f=Some n ->Ych witness_rate root start body n.
Proof.
intros D Fl Q;unfold row_rows in Q;destruct(full_rate witness_rate f)as[m|]eqn:R;[injection Q as <-;exact(full_valid root start witness_rate(N.le_refl _)Env Dec f ps body rt m D R)|].
exact(YFS _ _ _ _ _ Fl(entry_env root start Dec f ps body rt n D Q)).
Qed.
Theorem YkWg:settled root start witness_rate YaG6 Yi1 Ya9u.
Proof.
pose proof Yk9x as X;destruct(squote _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
exact(Ye9F root start witness_rate YaG6 row_quote row_open row_quote_ok row_rows row_rows_ok 60 Yi1 _ Q).
Qed.
End Row.
 
Theorem YicO:covered_starts(fun _ _ s0 k=>settled QG.entry_call(set_clock k s0)witness_rate YaG6 Yi1 Ya9u).
Proof.
refine(Yb9 _ _ _(YaI _ _ decoder_capped ws_environment));intros input ctxt s0 k(D & Env).
refine(YkWg QG.entry_call(set_clock k s0)_ Env).
intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D.
Qed.
End Qbbw.

Module QbkJ.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Open Scope N_scope.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Import QaT9 QaGn QaRt.

Local Opaque evaluate Yi guestAst.
 
Definition YaLu R m:N:=YI YbX+(1+(YI Ya9q+(1+(YI YaZh+(1+((YI outer_loop+(YI outer_loop+R)*m)+YI Yame)))))).
Section Loops.
Context {F:Type}(C terminal:N).
Definition normal_paid root(start:state 64 F)body price:=forall s r t k,reached root start body s ->mapped s ->has_heap s ->
evaluate(body,s)=(r,t) ->(r=None \/ r=Some panSem.Continue) ->source_work YI body s=Some k ->k+C*room t<=price+C*room s.
Lemma Yeka root(start s:state 64 F)i upper body price bound:nested_stride i body=Some 1 ->nested_stride upper body=Some 0 ->
Ych C root start body terminal ->normal_paid root start body price ->reached root start(While(YalA i upper)body)s ->mapped s ->has_heap s ->
Ya s i(n2w 0) ->Ya s upper bound ->
Yga C s(While(YalA i upper)body)(terminal+YI(While(YalA i upper)body)+(YI(While(YalA i upper)body)+price)*w2n bound).
Proof.
intros Adv Pres Pay Back Re M H Zero Up.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i v /\Ya st upper bound /\n=YfG bound-YfG v).
eapply Yacf;[|apply N.add_le_mono_l,N.mul_le_mono_l,(YbQa bound)].
refine(QbiX.paid_early_exit C root start(YalA i upper)body inv price terminal Pay Back _ _ s Re M H(ex_intro _(n2w 0)(conj Zero(conj Up eq_refl)))).
intros st n v r u Here Map(idx & Idx & Held0 & ->)Test NZ Fuel Run OK.
pose proof(Yfdn _ _ _ _ _ _ Idx Held0 Test NZ)as Lt.
pose proof(YhS _ _ _ Adv(dec_clock st)idx Idx)as Next.
pose proof(YhS _ _ _ Pres(dec_clock st)bound Held0)as Held.
rewrite Run in Next,Held;rewrite(proj1 WORD_ADD_0)in Held.
assert(Step:YfG(idx+n2w 1)%w=YfG idx+1).
{ apply(YTR _ 1(YfG bound));[exact Lt|].
assert(YfG bound<dimword 64)by(apply N.mod_lt;discriminate);lia. }
destruct r as[r|];[destruct r|];try solve[lia|contradiction].
all:exists(YfG bound-YfG(idx+n2w 1)%w);split;[rewrite Step;lia|exists(idx+n2w 1)%w;exact(conj Next(conj Held eq_refl))].
Qed.
Lemma YjeV root(start s:state 64 F)e tab c:Ych C root start Yi1 terminal ->normal_paid root start Yi1 e ->reached root start YgD s ->mapped s ->has_heap s ->
Ya s(strlit "inner")tab ->Yaj s tab 24 c ->Yga C s YgD(terminal+YaOI e(w2n c)).
Proof.
intros Pay Back Re M H Tab Cell;apply(Yacf C s _(YI YgD+(YI(Dec(strlit "j")One(panLang.Const(n2w 0))YatY)+(terminal+YI YatY+(YI YatY+e)*w2n c)))_);[|unfold YaOI;lia];rewrite storage_scan_shape in Re|-*.
apply at_dec;[exact M|];intros v V Sv;pose proof(YYq _ _ _ _ _ Tab Cell V)as ->.
pose proof(reached_child _ _ _ _ _ _ Re(dec_run _ _ _ _ _ _ V Sv))as R1.
apply at_dec;[exact M|];intros z Z Sz.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ Z Sz))as R2.
cbn[eval]in Z;injection Z as <-.
refine(Yeka root start _(strlit "j")(strlit "icap")Yi1 e c(f_equal(fun x=>fst(fst x))storage_scan_checks)(f_equal(fun x=>snd(fst x))storage_scan_checks)Pay Back R2 M H _ _).
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
Qed.
Lemma Yb9Q root(z:state 64 F)e c:Ych C root z Yi1 terminal ->normal_paid root z Yi1 e ->
(forall st,reached root z YgD st ->exists ptr d,Ya st(strlit "inner")ptr /\Yaj st ptr 24 d /\w2n d<=c) ->
Ych C root z YB6(terminal+row_cost e c).
Proof.
intros Pay Back Counts.
assert(Scan:Ych C root z YgD(terminal+YaOI e c)).
{ intros st At M H;destruct(Counts st At)as(ptr & d & P & Slot & Le).
refine(Yacf C st _ _ _(YjeV root z st e ptr d Pay Back At M H P Slot)_);apply N.add_le_mono_l,YeA4;exact Le. }
refine(Y8r C root z _ _ _(_:Ych C root z YB6(YI YB6+(item_price+(1+(YI YcbW+N.max(YI YbzH+(terminal+YaOI e c))(YI(@panLang.Skip 64))+YI YdZJ)))))_);[|unfold row_cost;lia].
rewrite YdZK;apply YaPT;[intros ps body rt D;exact(Ygdn C root z ps body rt D)|].
rewrite Yfbb;apply paid_seq;[|apply leaf_paid;vm_compute;reflexivity].
rewrite Yfba;apply Yb5J;[|apply leaf_paid;reflexivity].
rewrite YdZM;apply paid_dec;exact Scan.
Qed.
Theorem Yd1H(z:state 64 F)R tx out m:mapped z ->has_heap z ->Ych C YbX z YB6 R ->
FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yaj z tx 32 out ->Yaj z out 24 m ->
Yga C z YbX(YaLu R(w2n m)).
Proof.
intros M H Row Ts Slot Cell.
assert(R0:reached YbX z(Dec(strlit "outer")One Yaof YsH)z)by(rewrite<-storage_tail_shape;apply reached_root).
unfold YaLu;rewrite storage_tail_shape.
apply at_dec;[exact M|];intros v V Sv.
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1.
assert(Ev:v=ValWord out).
{ unfold Yaof in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
destruct Slot as(Ds & Gs);cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Gs.
change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Gs in V;injection V as <-;reflexivity. }
subst v;set(y:=set_var(strlit "outer")(ValWord out)z)in *.
assert(Oy:Ya y(strlit "outer")out)by(unfold Ya;cbn[y set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(My:mapped y)by exact M.
assert(Hy:has_heap y)by exact H.
assert(Cy:Yaj y out 24(m))by exact Cell.
rewrite prep_shape in R1|-*.
apply at_seq;[apply YbtP;[reflexivity|exact My|exact Hy]|];intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Eu))as R2.
destruct(assigned y u _ _ _ Eu eq_refl)as(w & Ew & ->).
pose proof(YYq y _ out m w Oy Cy Ew)as ->.
apply at_seq;[apply YbtP;[reflexivity|exact My|exact Hu]|];intros q Eq Hq.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Eq))as R3.
destruct(assigned _ q _ _ _ Eq eq_refl)as(x & Ex & ->).
cbn[eval]in Ex;injection Ex as <-.
unfold Yct8 in R3|-*;change(While outer_guard YB6)with outer_loop in *.
apply at_seq;[|intros p Ep Hp;apply YbtP;[reflexivity| |exact Hp]].
- refine(count_rounds C YbX z _(strlit "i")(strlit "cap")YB6 _ m
(f_equal(fun a=>fst(fst(snd a)))builder_outer_controls)(f_equal(fun a=>snd(fst(snd a)))builder_outer_controls)Row(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _))My Hq _ _).
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- refine(path_mapped _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq outer_loop Yame)_)(seq_right_run _ _ _ _ Ep)));exact My.
Qed.
Definition Yd1I e:N:=terminal*2097152+Ybz1 e.
Theorem Ylwk(z:state 64 F)e:mapped z ->has_heap z ->YaOW z ->Ych C YbX z Yi1 terminal ->normal_paid YbX z Yi1 e ->
Yga C z YbX(Yd1I e).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)Pay Back.
set(c:=(251658240-120*w2n m)/144).
assert(J:120*w2n m+144*c<=251658240)by(pose proof(N.Div0.mul_div_le(251658240-120*w2n m)144);unfold c;lia).
refine(Yacf C z _ _ _(Yd1H z(terminal+row_cost e c)tx out m M H(Yb9Q YbX z e c Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & d & P & Sd & Sum);exists ptr,d;split;[exact P|split;[exact Sd|]].
unfold c;apply N.div_le_lower_bound;lia.
- pose proof(YfdD e(w2n m)c Le J)as T;unfold Yd1I.
assert(X:YaLu(terminal+row_cost e c)(w2n m)=terminal*w2n m+tail_cost e(w2n m)c)by(unfold YaLu,tail_cost;ring).
rewrite X;pose proof(N.mul_le_mono_l _ _ terminal Le);lia.
Qed.
End Loops.
End QbkJ.

Module QbQ9.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Open Scope N_scope.
Import QbEN Qb0H QaGn.
Import Qb0I Qa0F QQJ QRx QOT.
Import Qbvo Qbbw QaOU QbkJ.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Definition Ydk7:N:=witness_rate+YaG6.
Definition system_tail:N:=Yd1I economical_price Ya9u.
Definition Yk9w:N:=Eval vm_compute in YL3 system_tail.


Lemma scan_floor:floor_ok Yi1=true.
Proof. vm_compute;reflexivity. Qed.


 


Print Yk9w.
End QbQ9.

Module Qbap.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QaE0 QpJ Qc9 QaI QaGU QU Qbi QJ Qaa.
Import finite_map alist.
Import Ast.
Import QN QT QJ Qaf Qax Qao.
Import Qch.
Import asm.
Import QhO QpJ Qcg Qag8 QaZ Qaad QbW5 Qazi QmM Qac Qax QN QT Qaf QJ Qaa QG QQ.
Import Base.
Import panSem panProps.
Import QfI Qag Qcv.




Import Qcg QmM QdF Qfo QT.

Import QiW QhO QamW QaLf QagD Qaf Qac QN.
Import Qa0c Qa0d QG.
Import QaU QpJ Qac1 QT3 Qaa QJ Qax Qei QcdW QcPI.
Import List.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
 
Definition YaTO(p:prog 64):bool:=match p with
|Dec k _ _(Seq _(Seq _(Seq _ _)))=>bool_decide(k=strlit "kb")
|DecCall k _ f _(Dec _ _ _(DecCall _ _ g _ _))=>(bool_decide(k=strlit "ad") && bool_decide(f=strlit "bal_ensure_account") && bool_decide(g=strlit "htab_get"))%bool
|DecCall k _ f(Var Global g::_)(Seq _(Dec _ _ _ _))=>(bool_decide(k=strlit "m") && bool_decide(f=strlit "htab_get") && bool_decide(g=strlit "bal_accounts"))%bool
|_=>false end.
Definition YGf:=[Yh guestFn_idx_start_storage;Yh guestFn_add_storage_write;Yh guestFn_remove_storage_write].
Definition Ylzb:=List.map strlit["main";"verify_stateless_new_payload";"attempt_l7";"attempt_l6";"attempt_l5";"attempt_l4";
"attempt_l3";"attempt_l2";"attempt_l1";"run_attempt";"execute_block";"process_general_purpose_requests";"process_withdrawals";
"process_transaction";"process_checked_system_transaction";"process_unchecked_system_transaction";"incorporate_tx_into_block";"update_builder_from_tx";
"idx_start_storage";"add_storage_write";"remove_storage_write"].
Definition quiet f:=negb(List.existsb(fun k=>bool_decide(f=k))Ylzb).
Definition Ybs0(mark:prog 64->bool)closure(p:prog 64):bool:=match p with Dec _ _ _ b=>excludes_site mark closure b|DecCall _ _ f _ b=>(closure f && excludes_site mark closure b)%bool|_=>false end.
Definition item_mark(p:prog 64):bool:=match p with DecCall _ _ _ _(Seq(If _(DecCall _ _ g _ _)_)_)=>bool_decide(g=strlit "idx_start_storage")|_=>false end.
Definition nothing(f:mlstring):=false.
Example entry_marks:
(forallb(YaE YaTO quiet)(functions guestAst)=true /\forallb(Ybs0 YaTO quiet)YGf=true) /\
(item_mark Yi1=true /\Ybs0 item_mark YOU Yi1=true /\forallb(YaE item_mark YOU)(functions guestAst)=true /\
forallb(YaE item_mark nothing)(functions guestAst)=true) /\
(checked_frame_control Yah0(Yvy YauL)YbX=true /\checked_frame_control item_mark nothing YgD=true /\
forallb(fun q=>(YaTO q && negb(checked_frame_control Yah0(Yvy YauL)q) && negb(checked_frame_control item_mark nothing q))%bool)YGf=true /\
checked_frame_control(fun _=>false)Yaz1 Yi1=true).
Proof. vm_compute;repeat split;reflexivity. Qed.
Example scan_items:YeS item_mark YgD=[Yi1;Yi1].
Proof. vm_compute;reflexivity. Qed.
 
Lemma YfEJ {F}mark closure p(s:state 64 F)q u:forallb(YaE mark closure)(functions guestAst)=true ->code s=Yi ->Ybs0 mark closure p=true ->child_run p s q u ->excludes_site mark closure q=true.
Proof.
intros T C In Step;destruct p;try discriminate In;cbn[Ybs0]in In;inversion Step;subst;try exact In.
all:apply andb_true_iff in In as(Cf & Cb);try exact Cb.
all:eapply Yeh;[exact T|exact C|eassumption|exact Cf].
Qed.
 
Section Routed.
Context {F:Type}(mark bad:prog 64->bool)(allow closure:mlstring->bool)(root:prog 64)(start:state 64 F).
Hypothesis Table:forallb(YaE bad closure)(functions guestAst)=true.
Hypothesis Subs:forall f,allow f=true ->closure f=true.
Hypothesis Code:code start=Yi.
Lemma routed target s:checked_frame_control mark allow root=true ->reached root start target s ->bad target=true ->checked_frame_control mark allow target=false ->
exists p u,mark p=true /\reached root start p u /\reached p u target s.
Proof.
intros Checked Reach Bad Out.
assert(Path:(exists p u,mark p=true /\reached root start p u /\reached p u target s) \/excludes_site bad closure target=true \/checked_frame_control mark allow target=true).
{ clear Bad Out;induction Reach as[|p x q y Visit IH Step];[right;right;exact Checked|].
pose proof(YN _ _ Code _ _ Visit)as C.
destruct IH as[(m & u & Mk & Rm & In)|[Closed|Check]];[left;exists m,u;split;[exact Mk|split;[exact Rm|exact(reached_child _ _ _ _ _ _ In Step)]]|right;left;exact(YDk _ _ Table _ _ _ _ C Step Closed)|].
destruct(mark p)eqn:Mk;[left;exists p,x;split;[exact Mk|split;[exact Visit|exact(reached_child _ _ _ _ _ _(reached_root _ _)Step)]]|].
right;destruct Step;cbn[checked_frame_control]in Check;rewrite Mk in Check;repeat rewrite andb_true_iff in Check.
all:try solve[right;tauto].
all:try solve[right;destruct(negb _);tauto].
all:try solve[right;cbn[checked_frame_control];rewrite Mk;exact Check].
all:try solve[left;eapply Yeh;[exact Table|exact C|eassumption|apply Subs;
first[tauto|destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check]]].
all:destruct dst as[[kind k]|];try destruct kind;discriminate Check. }
destruct Path as[X|[Ex|Ck]];[exact X| |congruence].
pose proof(YaT _ _ Table target s target s(YN _ _ Code _ _ Reach)Ex(reached_root _ _));congruence.
Qed.
End Routed.
 
Section Entered.
Context {F:Type}(lower:N)(bad:prog 64->bool)(allow closure:mlstring->bool)(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis Table:forallb(YaE bad closure)(functions guestAst)=true.
Hypothesis Code:code start=Yi.
Hypothesis Calls:Ybas lower root start P allow.
Hypothesis Bodies:forall f(s:state 64 F)args b ls rt,code s=Yi ->allow f=true ->QJ.entry_call s f args b ls rt ->excludes_site bad closure b=true \/Ybs0 bad closure b=true.
Lemma Yjms target s:checked_frame_control(fun _=>false)allow root=true ->P(Yl start) ->reached root start target s ->bad target=true ->checked_frame_control(fun _=>false)allow target=false ->lower<=clock s ->P(Yl s).
Proof.
intros Checked Initial Reach Bad Out.
pose proof(checked_timed_frame lower root start P Code(fun _=>false)allow Calls ltac:(intros p X;discriminate X))as Normal.
assert(Path:excludes_site bad closure target=true \/(Ybs0 bad closure target=true /\(lower<=clock s ->P(Yl s))) \/(checked_frame_control(fun _=>false)allow target=true /\(lower<=clock s ->P(Yl s)))).
{ clear Bad Out;induction Reach as[|p x q y Visit IH Step];[right;right;auto|].
pose proof(YN _ _ Code _ _ Visit)as C.
destruct IH as[Closed|[(In & _)|(Check & Bound)]];[left;exact(YDk _ _ Table _ _ _ _ C Step Closed)|left;exact(YfEJ _ _ _ _ _ _ Table C In Step)|].
assert(Enter:forall f args ls rt,allow f=true ->QJ.entry_call x f args q ls rt ->y=set_locals ls(dec_clock x) ->
excludes_site bad closure q=true \/(Ybs0 bad closure q=true /\(lower<=clock y ->P(Yl y)))).
{ intros f args ls rt Al En ->;destruct(Bodies f x args q ls rt C Al En)as[E|E];[left;exact E|right;split;[exact E|]].
intro Cut;exact(Bound(N.le_trans _ _ _ Cut(Yeih _ _))). }
destruct Step;cbn[checked_frame_control]in Check;repeat rewrite andb_true_iff in Check.
- right;right;split;assumption.
- right;right;tauto.
- right;right;split;[tauto|]. intro Cut;eapply Normal;[exact(proj1 Check)|eapply reached_child;[exact Visit|apply seq_left_run]|exact H|exact I|exact Cut|apply Bound;pose proof(evaluate_clock _ _ _ _ H);lia].
- destruct(negb _);right;right;tauto.
- assert(Al:allow f=true)by(destruct kind as[[[[kind k]|][handler|]]|];try destruct kind;try discriminate Check;exact Check).
destruct(Enter _ _ _ _ Al ltac:(eassumption)eq_refl)as[E|E];auto.
- destruct(Enter _ _ _ _(proj1 Check)ltac:(eassumption)eq_refl)as[E|E];auto.
- right;right;split;[assumption|]. intro Cut;exact(Bound(N.le_trans _ _ _ Cut(Ydnx _))).
- right;right;split;[exact Check|]. intro Cut.
eapply Normal;[exact Check|eapply reached_child;[exact Visit|eapply while_body_run;eassumption]|exact H2|destruct H3 as[->| ->];exact I|exact Cut|exact(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H2)(Ydnx _))))].
- destruct dst as[[kind k]|];try destruct kind;discriminate Check.
- right;right;split;[tauto|]. intro Cut. pose proof H as Entry;destruct H as(vs & Args & Look & Clock);rewrite C in Look.
exact(Calls _ _ _ _ _(proj1 Check)Look _ _ _(reached_child _ _ _ _ _ _ Visit
(bound_run _ _ _ _ _ _ _ _ _ Entry))H0 Cut(Bound(N.le_trans _ _ _ Cut(N.le_trans _ _ _(evaluate_clock _ _ _ _ H0)(Yeih _ _))))). }
intro Cut;destruct Path as[Ex|[(_ & Safe)|(Ck & _)]];[|exact(Safe Cut)|congruence].
pose proof(YaT _ _ Table target s target s(YN _ _ Code _ _ Reach)Ex(reached_root _ _));congruence.
Qed.
End Entered.
Lemma YhYC f:Yaz1 f=true ->List.In f(YauL++YaiU).
Proof.
unfold Yaz1,Yvy;intro H;apply List.in_or_app;apply orb_true_iff in H as[H|H];[left|right];
apply existsb_exists in H as(n & In & E);apply bool_decide_spec in E;subst;exact In.
Qed.
Lemma YhYD {F}f(s:state 64 F)args b ls rt:code s=Yi ->Yaz1 f=true ->QJ.entry_call s f args b ls rt ->
excludes_site YaTO quiet b=true \/Ybs0 YaTO quiet b=true.
Proof.
intros C Al(vs & _ & L & _);apply YhYC in Al;unfold lookup_code in L;rewrite C in L.
assert(T:forallb(fun f=>match FLOOKUP Yi f with Some(_,(b,_))=>(excludes_site YaTO quiet b||Ybs0 YaTO quiet b)%bool|None=>true end)(YauL++YaiU)=true)by(vm_compute;reflexivity).
pose proof(proj1(List.forallb_forall _ _)T f Al)as X;cbv beta in X.
destruct(FLOOKUP Yi f)as[[ps[b0 r0]]|];[|discriminate L];destruct(_ && _)%bool in L;[injection L as <- _ _|discriminate L].
apply orb_true_iff in X;exact X.
Qed.
 
Lemma YeCj {F}(s x:state 64 F)p:code s=Yi ->reached YgD s p x ->item_mark p=true ->p=Yi1.
Proof.
intros C R Mk;pose proof(Yc9 item_mark YgD s x p C R Mk)as In;rewrite scan_items in In.
destruct In as[<-|[<-|[]]];reflexivity.
Qed.
Lemma Ylyq {F}lower(s x:state 64 F)P:code s=Yi ->timed_frame lower YgD s P Yi1 ->
P(Yl s) ->reached YgD s Yi1 x ->lower<=clock x ->P(Yl x).
Proof.
intros C Body Start At Cut;destruct entry_marks as(_ & (Mk & In & T & _) & (_ & Ck & _)).
refine(YhhU lower item_mark nothing YOU YgD s P T _ C _ _ _ Yi1 x Ck Start At Mk Cut).
- intros f Bad;discriminate Bad.
- intros f vs p ls rt Bad;discriminate Bad.
- intros p Mp y t r Ay;pose proof(YeCj s y p C Ay Mp);subst p;exact(Body y t r Ay).
- intros p y q u Mp Ay Step;pose proof(YeCj s y p C Ay Mp);subst p.
exact(YfEJ _ _ _ _ _ _ T(YN _ _ C _ _ Ay)In Step).
Qed.
Lemma YhYE q:List.In q YGf ->YaTO q=true /\checked_frame_control Yah0(Yvy YauL)q=false /\
checked_frame_control item_mark nothing q=false /\checked_frame_control(fun _=>false)Yaz1 q=false.
Proof.
assert(T:forallb(fun q=>(YaTO q && negb(checked_frame_control Yah0(Yvy YauL)q) && negb(checked_frame_control item_mark nothing q) && negb(checked_frame_control(fun _=>false)Yaz1 q))%bool)YGf=true)by(vm_compute;reflexivity).
intro In;pose proof(proj1(List.forallb_forall _ _)T q In)as X;cbv beta in X;rewrite !andb_true_iff,!negb_true_iff in X;tauto.
Qed.
Lemma Ykw2 f:Yvy YauL f=true ->quiet f=true.
Proof.
intro H;apply existsb_exists in H as(n & In & E);apply bool_decide_spec in E;subst;cbn[YauL List.In]in In.
destruct In as[<-|[<-|[]]];vm_compute;reflexivity.
Qed.
Theorem Yhh3 {F}lower(initial s:state 64 F)P:code initial=Yi ->reached QG.entry_call initial YbX s ->
(forall inner,reached YbX s YgD inner ->P(Yl inner) ->
forall x,reached YgD inner Yi1 x ->P(Yl x) ->Ybas lower Yi1 x P(Yvy YaiU)) ->
P(Yl s) ->forall q y,List.In q YGf ->reached YbX s q y ->lower<=clock y ->P(Yl y).
Proof.
intros Code Root Writes Start q y Q At Cut;pose proof(YN _ _ Code _ _ Root)as C.
destruct(YhYE q Q)as(Bad & O1 & O2 & O3).
destruct entry_marks as((T & _) & _ & (K1 & K2 & _ & K3)).
destruct(routed Yah0 YaTO _ quiet YbX s T Ykw2 C q y K1 At Bad O1)as(m & inner & Mm & Ai & In).
pose proof(YdAW initial inner m Code(Yn _ _ _ _ _ _ Root Ai)Mm);subst m.
pose proof(YN _ _ C _ _ Ai)as Ci.
destruct(routed item_mark YaTO nothing quiet YgD inner T ltac:(intros f X;discriminate X)Ci q y K2 In Bad O2)as(m & x & Mm' & Ax & Iy).
pose proof(YeCj inner x m Ci Ax Mm');subst m.
pose proof(QaN.YaH _ _ _ _ Iy)as L1.
pose proof(QaN.YaH _ _ _ _ Ax)as L2.
assert(Pi:P(Yl inner)).
{ refine(YhhX lower initial s P Code Root _ Start inner Ai ltac:(lia)).
intros i Ri Pi;exact(Yhh4 lower i P(YN _ _ C _ _ Ri)(Writes i Ri Pi)). }
assert(Px:P(Yl x)).
{ refine(Ylyq lower inner x P Ci _ Pi Ax ltac:(lia)).
intros z t r Rz Run Good Cz Pz.
refine(checked_timed_frame lower Yi1 z P(YN _ _ Ci _ _ Rz)(fun _=>false)Yaz1
(Yfei lower Yi1 z P(YN _ _ Ci _ _ Rz)(Writes inner Ai Pi z Rz Pz))_ Yi1 K3 z t r(reached_root _ _)Run Good Cz Pz).
intros p X;discriminate X. }
pose proof(YN _ _ Ci _ _ Ax)as Cx.
exact(Yjms lower YaTO Yaz1 quiet Yi1 x P T Cx(Yfei lower Yi1 x P Cx(Writes inner Ai Pi x Ax Px))YhYD q y K3 Px Iy Bad O3 Cut).
Qed.
Print Assumptions Yhh3.
End Qbap.

Module QbcO.
Import QaQK QQT.
Import Qy0.
 
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.

Import QaA QRO QE4 Qa4v Qbb QbM Qew QalG Qas QiW Qac1 Qyv QhO QY QT Qah Q6F QU Qau QbC Qan QZ QGa Qaj Qg6 Qfn Qvv Q9f QAH QaIW QaQz QaQA Qagz QavT QaQB QwY QapK QQ QlT Qa9 QaWd Qai Qdp Qbn Qaf QJ QaW Qac QbW QaQK QEO QgA Qix QmF Q9o Qei Qafv Qaa QaG QN Qaq Qar QG Qx6 Qaz QsV QaQD Qalt Qaqr Qi4 QwS Qare QajU QaQC QaWb Qa1Z QtB QrX Qa0c Qvu Qa0d Qa5N QpJ Qa4w QaVs Qrk QqW Qad Qcb.
Import QSl QaVD QaZi Qa0r Qa2f QaZh Qa4M Qa0s Qa8Q Qa99.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.


Import Qa2g QcdW QcPI.
Import Qbap.
 
Definition Yayl {F}(y:state 64 F):Prop:=exists bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X,
Ykf y bs pl rows n bo arr tx log buf cell dir floor packet bytes msg fence first owns X /\YjJ y bs tx buf arr /\
FLOOKUP(globals y)Ybz=Some(ValWord buf) /\w2n buf+64<=dimword 64.
Theorem site_cut_tail_at_items {F}(lower:N)(cut:word 64)(initial scan baseline:state 64 F)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo(Carry:(word 64->N->Prop)->state 64 F->Prop):
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\Carry X u) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
(forall X u v,Yl v=Yl u ->Carry X u ->Carry X v) ->
(forall X u v,memaddrs v=memaddrs u ->be v=be u ->Yb0 X u v ->Tables X u ->Tables X v ->Ydc u bs tx buf arr msg owns X ->
FLOOKUP(globals v)(Yae true)=FLOOKUP(globals u)(Yae true) ->YaPC cut u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X ->Carry X u ->Carry X v) ->
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbX scan ->Inv scan ->
w2n bs<=w2n arr+128 ->(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
(forall inner x s X key slot,reached YbX scan YgD inner ->Inv inner ->
reached YgD inner Yi1 x ->Inv x ->reached Yi1 x(Yh guestFn_add_storage_write)s ->
Inv s ->Tables X s ->Carry X s ->Ydc s bs tx buf arr msg owns X ->
Ya s(strlit "addr")key ->Ya s(strlit "slot")slot ->
Yb5 32 X slot) ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached YbX scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->YmU s tx a) ->Inv t) ->
forall q inner,List.In q YGf ->reached YbX scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros owns Tables Inv CarryFrame CarryKept M Base Root AtStart Order Selected Keys Index q0 y Q0 Ay Cy.
assert(Frames:forall u v,Yl v=Yl u ->Inv u ->Inv v).
{ intros u v E(((X & Ts & Work & Extra) & Sep) & Obs & Snap);split;[split|].
- exists X;split;[exact(Y3y u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X E Ts)|exact(conj(YyA u v bs tx buf arr msg owns X E Work)(CarryFrame X u v E Extra))].
- exact(Ynm u v msg E Sep).
- exact(conj(YuP baseline u v tx wanted Obs(YF3 u v tx wanted E))(YCo scan u v tx E Snap)). }
assert(Id:forall u:state 64 F,Yl(Yl u)=Yl u)by(intros[];reflexivity).
pose proof AtStart as(((X0 & T0 & _) & _) & _).
pose proof(proj1(proj1 T0))as Runtime.
assert(Writes:forall inner,reached YbX scan YgD inner ->Inv(Yl inner) ->
forall x,reached YgD inner Yi1 x ->Inv(Yl x) ->Ybas lower Yi1 x Inv(Yvy YaiU)).
{ intros inner Inner StartInner.
destruct(Frames(Yl inner)inner(eq_sym(Id inner))StartInner)as(_ & _ & SInner).
destruct(Ya0t initial scan inner bs tx msg fence first owns(proj1 M)Root Inner Runtime SInner)as(selected & Field & SelectedKey).
pose proof(Yn _ _ _ _ _ _ Root Inner)as InnerRoot.
intros x Item InvX.
intros f vs p ls rt Allow Look s t v InItem E Cu Pin;pose proof(Yn _ _ _ _ _ _ Item InItem)as InInner;apply(Frames t _(Id t)).
pose proof(Yn _ _ _ _ _ _ Inner InInner)as R.
pose proof(Frames(Yl s)s(eq_sym(Id s))Pin)as Live.
unfold Yvy,YaiU in Allow;cbn[existsb]in Allow.
pose proof Live as(((X & Ts & Work & Extra) & Sep) & Obs & Snap).
pose proof(Yblr scan inner s bs tx msg fence first owns selected Runtime SInner Snap SelectedKey)as CurrentKey.
destruct(bool_decide(f=strlit "idx_start_storage"))eqn:E1.
{ apply bool_decide_spec in E1;subst f;apply(Index vs p ls rt Look s t v R E Cu Live).
intros a Arg;unfold lookup_code in Look;destruct Qaqr.storage_index_caller_checked as(_ & _ & _ & _ & _ & Decl).
rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof(Ybf7 initial inner s a(proj1 M)InnerRoot InInner Arg)as AtKey;rewrite Field in AtKey;now injection AtKey as <-. }
destruct(bool_decide(f=strlit "add_storage_write"))eqn:E2.
- apply bool_decide_spec in E2;subst f;destruct Qalt.add_decl as(ps & sh & Decl).
unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(YaS4 initial scan s(proj1 M)Root R)as(caller & key & slot & idx & nv & _ & _ & _ & A & K & I & V & Shape & _).
pose proof(Keys inner x s X key slot Inner(Frames _ inner(eq_sym(Id inner))StartInner)Item(Frames _ x(eq_sym(Id x))InvX)InItem Live Ts Extra Work A K)as Qs.
pose proof(Ybf6 initial inner s key(proj1 M)InnerRoot InInner A)as AtKey;rewrite Field in AtKey;injection AtKey as <-.
rename selected into key;destruct CurrentKey as(outer & SlotField & Indexed).
pose proof(Ybf1 s bs tx buf arr msg fence first owns X key outer(proj1(proj1 Ts))Work SlotField Indexed)as Q.
assert(O:exists outer,Yj s tx 32=Word outer /\YhJ s outer key)by(exists outer;auto).
destruct(Ybf0 initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X lo M Base(Yn _ _ _ _ _ _ Root R)Ts Sep Work Order A K I V Shape Q Qs O E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct ProofBatch0112.QaIW.storage_add_keeps_true_index as(Checked & AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YaPC cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YbKs cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_ & _ & _ & Ic & Cover).
destruct(Ybwr initial s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop key slot idx nv v X more(fun _=>False)M Base(Yn _ _ _ _ _ _ Root R)
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction)A K I V Shape Q Qs O E)as(Grow & Names & (End & _) & _).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(YuP baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YHo scan s t _ _ tx Snap E Outer))].
- destruct(bool_decide(f=strlit "remove_storage_write"))eqn:E3;[|discriminate Allow];apply bool_decide_spec in E3;subst f.
destruct remove_decl_full as(ps & sh & Decl);unfold lookup_code in Look;rewrite Decl in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
destruct(Ybf2 initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X lo M Root R Ts Sep Work Order E)as((Post & Stable) & Wt & (Desc & Words) & Outer & Kept).
destruct(evaluate_invariants _ _ _ _ E)as(D & _ & Byte & _).
destruct ProofBatch0112.QaQA.storage_remove_keeps_true_index as(Checked & AtTrue).
pose proof(Yao _ _ Checked(_,s)(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root R))AtTrue _ _ E)as Name.
assert(Effect:YaPC cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X).
{ refine(YbKs cut s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X Ts Work Order D Byte Kept _).
intros more Bound Reg;pose proof Work as(_ & _ & _ & Ic & Cover).
destruct(Ybws initial scan s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop v X more(fun _=>False)M Root R
Bound Reg(proj1(proj2 Ts))Sep Cover(fun h ix H N R0=>Ic h ix H R0(or_intror N))
ltac:(intros a Bad;contradiction)E)as(Grow & Names & (End & _) & _).
exact(conj Grow(conj Names End)). }
split;[split;[exists X;exact(conj Post(conj Wt(CarryKept X s t D Byte Kept Ts Post Work Name Effect Extra)))|exact Stable]|exact(conj(YuP baseline s t tx wanted Obs(conj Desc(fun a W=>Words a(Selected a W))))(YHo scan s t _ _ tx Snap E Outer))]. }
apply(Frames(Yl y)y(eq_sym(Id y))).
exact(Yhh3 lower initial scan Inv(proj1 M)Root Writes(Frames scan _(Id scan)AtStart)q0 y Q0 Ay Cy).
Qed.

Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.

Theorem site_cut_stable_tail(lower:N)(cut:word 64)(initial scan baseline bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo hp outer sources(wlo:N)(watched:word 64->N->Prop):
let Carry:=fun X u=>YhU u hp sources X /\Ylr u bs bo buf(Ydu sources) /\(Yqs scan u bs tx sources /\mark_step scan u bs tx) /\(Ybx scan msg ->Yl6 u msg) /\YUP cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\Carry X u) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
mapped initial ->base_addr initial=n2w sourceBase ->reached QG.entry_call initial YbX scan ->Inv scan ->
w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->88<=w2n bs ->w2n bs+80<=w2n bo ->w2n bo+72<=dimword 64 ->(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp outer sources ->88<=w2n(YE bs) ->w2n bo+88<=w2n arr ->
(forall(vs:list(panSem.v 64))p ls rt,lookup_code Yi(strlit "idx_start_storage")vs=Some(p,(ls,rt)) ->
forall s t v,reached YbX scan p s ->evaluate(p,s)=(Some(panSem.Return v),t) ->lower<=clock t ->Inv s ->(forall a,Ya s(strlit "addr")a ->YmU s tx a) ->Inv t) ->
forall q inner,List.In q YGf ->reached YbX scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros Carry owns Tables Inv M Base Root Start Order Floor Low Before Fit Selected Dir K88 BoArr88 Index.
refine(site_cut_tail_at_items lower cut initial scan baseline bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo Carry _ _ M Base Root Start Order Selected _ Index).
- intros X u v E(R & P & (St & Mark) & Hdr & (Payload & Includes & Past) & Link & (Q & Rw & Wy & W24) & Tx);split;[exact(YRe u v hp sources X E R)|split;[exact(YUe u v bs bo buf _ E P)|split;[exact(conj(Yaaw scan u v bs tx sources E St)(YD3 scan u v bs tx Mark(YKJ u v bs tx E)))|]]].
split;[intro Seed;exact(YaD0 u v msg E(Hdr Seed))|split;[exact(conj(YdHj cut scan u v bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched E Payload)
(conj Includes(fun p k a J C=>eq_trans(f_equal(fun z=>memory z a)E)(Past p k a J C))))|split;[intro I;exact(YmT u v bs E(Link I))|split]]].
2:{ intros a Ca;rewrite<-(Tx a Ca);exact(f_equal(fun z=>memory z a)E). }
split;[exact(YKV u v bs tx buf arr E Q)|split;[exact(Ypa u v bs _ E Rw)|split]].
+ intros y G Ly Ky;rewrite<-(Wy y G Ly Ky);exact(f_equal(fun z=>memory z y)E).
+ intros off FitOff;rewrite<-(W24 off FitOff);exact(f_equal(fun z=>memory z(bo+n2w off)%w)E).
- intros X u v D B W Tu Tv Work Name Effect(R & P & (St & Mark) & Hdr & (Payload & Includes & Past) & Link & (Q & Rw & Wy & W24) & Tx);split;[exact(Yalw u v hp sources X R D B W)|split].
+ refine(Ya49 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X _(proj1 Tu)(proj1 Tv)Work Order Floor Low Before Fit(proj1(proj2 Tu))_ P W Name).
intros b len(row & Member & Width & Seg);exact(proj2(R row Member Width)b len Seg).
+ assert(MarkV:mark_step scan v bs tx).
{ refine(YD3 scan u v bs tx Mark _).
exact(Ybuv u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))
(proj2(proj2(proj2(proj2 Work))))W). }
split;[exact(conj(Ybsx scan u v bs tx msg fence first owns X sources(proj1(proj1 Tu)) (proj2(proj2(proj2(proj2 Work))))D B W St)MarkV)|].
split;[intro Seed;exact(Ya9a u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X W Tu Work Name(Hdr Seed))|split;[exact(conj(Effect scan sources watched Payload)
(conj Includes(fun p k a J C=>eq_trans(W p k a(Includes p k J)C)(Past p k a J C))))|]].
split;[intro I;exact(Ybgr u v bs tx msg fence first owns X(proj1(proj1 Tu))(proj1(proj1 Tv))(proj2(proj2(proj2(proj2 Work))))W D B(Link I))|].
split;[|intros a Ca;rewrite(Ya61 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work W a Ca);exact(Tx a Ca)].
split;[exact(Ya91 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X D B W Tu Work Name Q)|].
pose proof Work as(_ & _ & Prefix & _ & _).
split;[exact(Ya60 u v bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X
(Yd7 u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 Tu))Work D B W Rw)|split].
* intros y G Ly Ky;unfold YA in G.
rewrite(W _ _ y Prefix ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia));exact(Wy y ltac:(unfold YA;lia)Ly Ky).
* intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(W _ _(bo+n2w off)%w Prefix ltac:(unfold YA;change(w2n(n2w 88:word 64))with 88;lia));exact(W24 off FitOff).
- intros inner x en X key slot Inner Ii Item Ix At Live Ts RX Work Ad Sl.
destruct Start as(((X0 & T0 & _) & _) & _).
destruct Ii as(_ & _ & Snapshot).
destruct Ix as(((Xi & Ti & Wi & RowsI & _) & _) & _).
apply(Ya3O initial scan inner x en bs tx msg fence first owns hp outer sources X slot(proj1 M)Root Inner Item At Sl(proj1(proj1 T0))Dir Snapshot).
+ intros row In Width Local;exact(proj1(RowsI row In Width)).
+ intros row In Width b len a Part W;exists b,len;exact(conj(proj2(proj1 RX row In Width)b len Part)W).
Qed.

Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.

Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.

Import panLang.
Local Example directory_tail_index_entry:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])).
Proof. vm_compute;reflexivity. Qed.

 

 

Import QbiI Qbmc Qbmd Qcn QY Qn8 QbR QsQ QQA.
Import QaQK QQT.
Import Qy0.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaA QRO QE4 Qa4v Qbb QbM Qew QalG Qas QiW Qac1 Qyv QhO QY QT Qah Q6F QU Qau QbC Qan QZ QGa Qaj Qg6 Qfn Qvv Q9f QAH QaIW QaQz QaQA Qagz QavT QaQB QwY QapK QQ QlT Qa9 QaWd Qai Qdp Qbn Qaf QJ QaW Qac QbW QaQK QEO QgA Qix QmF Q9o Qei Qafv Qaa QaG QN Qaq Qar QG Qx6 Qaz QsV QaQD Qalt Qaqr Qi4 QwS Qare QajU QaQC QaWb Qa1Z QtB QrX Qa0c Qvu Qa0d Qa5N QpJ Qa4w QaVs Qrk QqW Qad Qcb.
Import QSl QaVD QaZi Qa0r Qa2f QaZh Qa4M Qa0s Qa8Q Qa99.
Open Scope N_scope.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import panLang.
Import Qazv.
 
Theorem site_initialized_cut_tail(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(wanted:word 64->Prop)lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yaq)sys ->
reached(Yaq)sys YbX scan ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\(Yqs scan u bs tx sources /\mark_step scan u bs tx) /\(Ybx scan msg ->Yl6 u msg) /\YUP cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
FLOOKUP(globals scan)Ybz=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YF<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
(forall s X,reached YbX scan(Yh guestFn_idx_start_storage)s ->lower<=clock(snd(evaluate(Yh guestFn_idx_start_storage,s))) ->Inv s ->Tables X s ->Ydc s bs tx buf arr msg owns X ->YUP cut scan s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched ->
FLOOKUP(globals s)Ybz=Some(ValWord buf) ->
(forall addr,Ya s(strlit "addr")addr ->YmU s tx addr) ->
YTO start s bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X(YuO s sources) /\
forall t v,evaluate(Yh guestFn_idx_start_storage,s)=(Some(panSem.Return v),t) ->
Tables(Ygy s t X)t ->Ydc t bs tx buf arr msg owns(Ygy s t X) ->
YhU t hp0 sources(Ygy s t X) ->
YUP cut scan t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop(Ygy s t X)sources watched) ->
forall q inner,List.In q YGf ->reached YbX scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey Sites.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
refine(site_cut_stable_tail lower cut start scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo hp0 outer sources wlo watched M(Yad _ _ _ D)(Yn _ _ _ _ _ _ Sys At)Entry Order Floor ltac:(unfold sourceBase in Low;lia)Before Fit Selected Directory K88 BoArr88 _).
intros vs p ls rt Look s t v Here E Time Live KeyAt.
unfold lookup_code in Look;rewrite directory_tail_index_entry in Look;destruct(_ && _)%bool in Look;[injection Look as <- _ _|discriminate Look].
pose proof Live as(((X & Ts & Work & Rows & G & (St & Mark) & Hdr & Cache & Link & ((Prot & Rws & Wy & W24) & TxS)) & Stable) & Obs & Snap).
assert(KB:FLOOKUP(globals s)Ybz=Some(ValWord buf))by(rewrite(proj2(Yam _ _(proj1 builder_key_checks)YbX scan _ _(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Sys At))ltac:(vm_compute;reflexivity)Here));exact Key).
pose proof(Sites s X Here(eq_ind_r(fun q=>lower<=clock(snd q)) (Time:lower<=clock(snd(Some(panSem.Return v),t)))E)Live Ts Work Cache KB KeyAt)as(S & NextData).
destruct Ts as(Reg & Cov & Sep & Header).
assert(Room:forall h,Yo s h ->w2n bo+72<=w2n h).
{ intros h Ptr;destruct Reg as(_ & h0 & parts & records & zones & old & fresh & ix & P & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bound & _).
unfold Yo in Ptr,P;rewrite P in Ptr;injection Ptr as <-;lia. }
pose proof(proj1(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as Runtime.
assert(BsLow:88<=w2n bs)by(unfold sourceBase in Low;lia).
assert(Pre:owns(n2w 88)(w2n bs+80-88)).
{ left;left;left;unfold Ybp;right;right;right;right;right;split;reflexivity. }
assert(Scratch:owns buf 64).
{ left;left;left;unfold Ybp;cbn[YoM Ypo];right;right;right;right;left;split;[reflexivity|rewrite Yq by(pose proof(w2n_lt tx);lia);lia]. }
assert(TxRec:owns tx 72)by(left;left;right;split;reflexivity).
destruct(Ya0s s bs tx buf arr msg fence first owns bo Runtime Pre Scratch TxRec BsLow BsBuf BufTx Prot)
as(hu & os0 & r72 & fs & Hu & B0 & B72 & Tr & Rd & TxHu & Geometry).
set(GR:=fun(b:word 64)(len:N)=>b=YE bs /\len=Yc5(YE bs)arr).
set(extra:=fun b len=>(Ydu sources b len \/YOG bs tx(os0++fs)b len) \/GR b len).
assert(BlS:List.Forall2(YaP s bs)(block_rows++[YaC])(os0++[r72]))
by(apply List.Forall2_app;[exact B0|constructor;[exact B72|constructor]]).
assert(RdS:forall r,List.In r(os0++[r72]) ->Ybb s hu r)by(intros r I;apply Rd;apply List.in_app_iff;now left).
assert(StrongS:forall r,List.In r(os0++[r72]) ->Yay s hu r).
{ pose proof(proj2(Yd7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Reg))as(hq & parts0 & records0 & zones0 & old0 & fresh0 & ix0 & Hq & _ & Bp & _ & Gp & StrongP & _).
assert(Ehq:hq=hu)by(unfold Yo in Hq,Hu;rewrite Hu in Hq;injection Hq as ->;reflexivity).
subst hq.
assert(EO:old0=os0++[r72]).
{ apply(Yg8 s hu hu bs _ _ _ Bp BlS);[intros r I;exact(proj1(proj1 Gp r(in_or_app _ _ _(or_introl I))))|exact RdS]. }
subst old0;intros r I;exact(StrongP r(in_or_app _ _ _(or_introl I))(or_introl I)). }
pose proof(Rws hu(os0++[r72])BlS StrongS)as SepS.
assert(Both:forall hp r ix,Yo s hp ->YnP s hp bo bo bs r ->
FLOOKUP(globals s)(Yae true)=Some(ValWord(Yv ix)) ->Yas ix=60 ->Yay s hp ix ->
(forall b len,extra b len ->88<=w2n b /\24<=len /\w2n b+len<=w2n hp /\w2n bs<=w2n b) /\
(forall b len,extra b len ->YS b len buf 64) /\Yat extra r /\Yat extra ix).
{ intros hp r ix H Ret Name Size Ready.
destruct(G hp r ix H Ret Name Size Ready)as(B1 & A1 & R1 & I1).
destruct(Geometry hp r ix H Ret Name Size Ready)as(B2 & A2 & R2 & I2).
assert(Ehp:hp=hu)by(unfold Yo in H,Hu;rewrite Hu in H;injection H as ->;reflexivity).
subst hp.
assert(Er:r=r72).
{ apply(Ya6 s hu hu r r72(proj1(proj2(proj2(proj2(proj2(proj2 Ret))))))(RdS r72 ltac:(apply in_or_app;right;left;reflexivity))).
destruct Ret as(_ & (_ & S1) & _);destruct B72 as((_ & S2) & _);change(Yj s bs 72=Word(Yv r72))in S2;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r.
split;[intros b len[[C|C]|(-> & ->)];[exact(B1 b len C)|exact(B2 b len C)|unfold Yc5;lia]|split;[intros b len[[C|C]|(-> & ->)];[exact(A1 b len C)|exact(A2 b len C)|left;unfold Yc5;lia]|split]].
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(R1 b len c w C Sg)|exact(R2 b len c w C Sg)|].
exact(SepS r72 ltac:(apply in_or_app;right;left;reflexivity)c w Sg).
- intros b len c w[[C|C]|(-> & ->)]Sg;[exact(I1 b len c w C Sg)|exact(I2 b len c w C Sg)|].
destruct(Prot hu(os0++[r72])fs ix Hu BlS Tr(fun q I=>Rd q ltac:(apply List.in_app_iff in I as[I|I];apply List.in_app_iff;[left;exact I|right;exact I]))Name Ready)as(S1 & _).
pose proof(YQV s hu ix Ready c w Sg)as Up;left;unfold Yc5;lia. }
destruct(Ybvl input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X extra(YuO s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt Both
(ltac:(intros b0 len0 C0;destruct C0 as[[C0|C0]|C0];[
left;left;exact C0|
right;right;exists hu,os0,r72,fs;exact(conj Hu(conj B0(conj B72(conj Tr(conj Rd C0)))))|
right;left;exact C0]))S E ltac:(lia))as((Wt & Post) & StableT & Observed & Outer & Kept & NewGeometry & Moved & Row72 & MsgPeer).
destruct(evaluate_invariants _ _ _ _ E)as(Dom & _ & Byte & _).
pose proof(YayM s t hp0 sources X(Ygy s t X)Rows Dom Byte(fun b len K=>or_introl K) (fun b len a C W=>Kept b len a(or_introl(or_introl C))W))as NextRows.
pose proof(YaFX t bs bo buf extra(Ydu sources)NewGeometry(fun _ _ C=>or_introl(or_introl C)))as NextPeers.
pose proof(Ya0z s t bs tx buf arr hu os0 r72 fs Dom Byte Hu B0 B72 Tr Rd BsBuf BufTx TxHu(fun b len a C W=>Kept b len a(or_introl(or_intror C))W)Moved Row72 Prot)as ProtT.
assert(GCell:forall y:word 64,w2n(YE bs)<=w2n y ->w2n y+8<=w2n arr+128 ->memory t y=memory s y).
{ intros y L1 L2;apply(Kept _ _ y(or_intror(conj eq_refl eq_refl)));unfold YA,Yc5;lia. }
assert(WyT:forall y:word 64,YA(YE bs)(w2n bo-w2n(YE bs))y ->wlo<=w2n y ->w2n(YE bs)+52<=w2n y ->memory t y=memory bentry y).
{ intros y Gy Ly Ky;unfold YA in Gy;rewrite(GCell y ltac:(lia)ltac:(lia));exact(Wy y ltac:(unfold YA;lia)Ly Ky). }
assert(W24T:forall off,16<=off /\off+8<=72 ->memory t(bo+n2w off)%w=memory bentry(bo+n2w off)%w).
{ intros off FitOff;assert(Boff:w2n(bo+n2w off)%w=w2n bo+off)by(rewrite Yq by(pose proof(w2n_lt arr);lia);lia).
rewrite(GCell(bo+n2w off)%w ltac:(lia)ltac:(lia));exact(W24 off FitOff). }
assert(TxT:forall a,YA tx 72 a ->memory t a=memory bentry a).
{ intros a C;rewrite(Kept tx 72 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C);exact(TxS a C). }
destruct Moved as(Grow & MovedIx).
assert(KeepStart:Yb0(YOG bs tx(os0++fs))s t)by(intros b len a C W;exact(Kept b len a(or_introl(or_intror C))W)).
destruct(YTm t bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns(Ygy s t X)(proj1 Post)Wt Order Floor BsLow Before Fit)
as(origin & registry & Rr & ks & ns & ord & half & parts1 & records1 & zones1 & hpt & row & st & NameT & SizeT & (LiveT & _) & Ht & _ & _ & _ & _ & _ & SlotRow & ReadyRow & _ & _ & _ & _ & _ & RetRow & _ & _).
destruct(NewGeometry hpt row st Ht RetRow NameT SizeT LiveT)as(_ & _ & ApRow & _).
assert(Bt:List.Forall2(YaP t bs)block_rows os0).
{ apply(Y1W s t bs block_rows os0 72 Dom ltac:(pose proof(w2n_lt hu);lia)Yacj);[|exact B0].
intros a C;exact(KeepStart bs 72 a(or_introl(conj eq_refl eq_refl))C). }
assert(KeptR:forall r,List.In r os0 ->Ybb t hpt r).
{ intros r I;apply(YaDV s t hu hpt bs tx(os0++fs)Dom Byte(Grow hu hpt Hu Ht)KeepStart);[|apply in_or_app;left;exact I].
intros q J;apply Rd;apply List.in_app_iff in J as[J|J];apply List.in_app_iff;[left;apply List.in_app_iff;left;exact J|right;exact J]. }
assert(RowsT:YeL t bs arr).
{ intros hp' items BindT ReadyT q Inq c kl Seg.
destruct(List.Forall2_app_inv_l _ _ BindT)as(o1 & o2 & B1' & B2' & ->).
inversion B2' as[|spec r' sl ol Br Bnil];subst.
inversion Bnil;subst.
assert(E1:o1=os0).
{ apply(Yr0 t hp' hpt bs block_rows o1 os0 B1' Bt);[|exact KeptR].
intros r I;exact(YaO t hp' r(ReadyT r ltac:(apply in_or_app;left;exact I))). }
subst o1.
assert(Er:r'=row).
{ apply(Ya6 t hp' hpt r' row(YaO t hp' r'(ReadyT r' ltac:(apply in_or_app;right;left;reflexivity)))(YaO t hpt row ReadyRow)).
destruct Br as((_ & S1) & _);destruct SlotRow as(_ & S2);change(Yj t bs 72=Word(Yv r'))in S1;rewrite S1 in S2;injection S2 as EqAddr;exact EqAddr. }
subst r'.
apply in_app_or in Inq as[Iq|[<-|[]]].
- exact(SepS q ltac:(apply in_or_app;left;exact Iq)c kl Seg).
- exact(ApRow _ _ c kl(or_intror(conj eq_refl eq_refl))Seg). }
assert(MarkT:mark_step scan t bs tx).
{ refine(YD3 scan s t bs tx Mark _).
exact(YbK6 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X
(YuO s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room KeyAt S E ltac:(lia)). }
assert(StT:Yqs scan t bs tx sources).
{ refine(Ya41 scan s t bs tx sources hu os0 fs St B0 Tr _ _ _ Dom Byte KeepStart).
- intros r I;apply Rd;apply in_app_or in I as[J|J];apply in_or_app;[left;apply in_or_app;now left|now right].
- pose proof(w2n_lt hu);lia.
- pose proof(w2n_lt hu);lia. }
assert(HdrT:Ybx scan msg ->Yl6 t msg).
{ intro Seed.
refine(YaZS s t bs tx msg fence first owns buf Runtime(Hdr Seed) (conj Grow MovedIx)MsgPeer _).
pose proof Runtime as(hh0 & oss & fss & wss & PtrR & _ & _ & _ & _ & _ & MFR & FHR & _).
apply(YaKH s t msg ltac:(pose proof(w2n_lt hh0);lia)).
intros a C;exact(MsgPeer msg 176 a(or_introl(or_intror(or_intror(or_introl(conj eq_refl eq_refl)))))C). }
assert(LinkT:YcB bentry bs ->YcB t bs).
{ intro InitialIndex.
pose proof(YbK7 input ctxt s0 k sys s t bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lower v wanted X(YuO s sources)D Sys(Yn _ _ _ _ _ _ At Here)U Pair Reg Work Order Floor Low Front Before Fit BsBuf BufTx Al KB Stable
(fun a W=>proj1(proj2(proj2(proj2(Selected a W))))) (fun a W=>proj2(proj2(proj2(proj2(Selected a W)))))Room Header Sep Cov KeyAt S E ltac:(lia)(proj1(proj1 Post))(Link InitialIndex))as FinishIndex. exact FinishIndex. }
exact(conj(conj(ex_intro _(Ygy s t X)(conj Post(conj Wt(conj NextRows(conj NextPeers(conj(conj StT MarkT)(conj HdrT(conj(NextData t v E Post Wt NextRows)(conj LinkT(conj(conj ProtT(conj RowsT(conj WyT W24T)))TxT))))))))))StableT)(conj(YuP baseline s t tx wanted Obs Observed)(YHo scan s t _ _ tx Snap E Outer))).
Qed.
End QbcO.

Module QdVv.
Import QQD QfR Qi4 Qar.
Import Qy0.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.

Import QaA QE4 QaW3 Qew Qas Qyv QhO QT Qah QbC Qan QGa Qaj Qg6 Qfn Qvv QwY QQ Qa6 QlT Qai Qaf QJ Qa5Y QQT QSl QEO Qaa QN Qaq QG Qx6 Qmd Qaz QsV Qaqr QtB QrX Qvu QfG QdZ.
Import QTY QaVD QaZi Qa0r Qa2f QaZh Qa4M Qa0s Qa8Q Qa99 Qa2g.
Import Q5q Qa98.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.

Import QaW Qbke Qa2g Qa0s Qcn QY Qn8 QbR QsQ QQA.
Import QQD QfR Qi4 Qar.
Import Qy0.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaA QE4 QaW3 Qew Qas Qyv QhO QT Qah QbC Qan QGa Qaj Qg6 Qfn Qvv QwY QQ Qa6 QlT Qai Qaf QJ Qa5Y QQT QSl QEO Qaa QN Qaq QG Qx6 Qmd Qaz QsV Qaqr QtB QrX Qvu QfG QdZ.
Import QTY QaVD QaZi Qa0r Qa2f QaZh Qa4M Qa0s Qa8Q Qa99 Qa2g.
Import Q5q Qa98.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qazv.
 
Import QpJ Qa2g.
Import Qbap.
Import QbcO.
Theorem site_storage_loop(cut:word 64)input ctxt s0 k sys scan baseline(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yaq)sys ->
reached(Yaq)sys YbX scan ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let wanted:=scan_words start pl bo in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\(Yqs scan u bs tx sources /\mark_step scan u bs tx) /\(Ybx scan msg ->Yl6 u msg) /\YUP cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymn baseline u tx wanted /\Ykj scan u tx in
FLOOKUP(globals scan)Ybz=Some(ValWord buf) ->Inv scan ->w2n bs<=w2n arr+128 ->w2n arr+128<=floor ->sourceBase<=w2n bs ->w2n YF<=w2n bs ->
w2n bs+80<=w2n bo ->w2n bo+72<=floor ->w2n bo+72<=dimword 64 ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp0 outer sources ->
88<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n bs+80<=w2n(YE bs) ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs<=w2n cut ->w2n cut+176<=w2n tx ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Yah bs tx ->w2n(YE bs)+64<=w2n arr+128 ->
Ybx scan msg ->
(forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Yba start w) ->
forall q inner,List.In q YGf ->reached YbX scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys At U Pair wanted owns Tables Inv Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey
Nib SP PL Above Below Room Size Ord KeyBound Warm Space.
refine(site_initialized_cut_tail cut input ctxt s0 k sys scan baseline bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted lo lower hp0 outer sources wlo watched D Sys At U Pair Key Entry Order Floor Low Front Before Bo Fit BsBuf BufTx Al Selected Directory K88 KBo52 BoArr88 ArrBuf BsKey _).
intros u X Hit Time Live Ts Work((L & ws & item & W & Data & (Band & FromMid) & High & Watch) & Inc & Past)KB ScanIx.
destruct Live as(((Y & _ & _ & _ & Peers & _ & Hdr & _ & _ & ((Prot & _) & _)) & _) & _).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yn _ _ _ _ _ _ Sys At)as ToMid.
pose proof(Yn _ _ _ _ _ _ At Hit)as Site.
destruct(YaEu start scan u(proj1 M)ToMid Hit)as(call0 & addr & slot & _ & _ & _ & Addr & _).
assert(World:FLOOKUP(globals u)(strlit "ws")=Some(ValWord ws)).
{ rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)YbX scan _ _
(YN _ _(proj1 M)_ _ ToMid)ltac:(vm_compute;reflexivity)Hit));exact W. }
split.
- refine(YaFB start scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop wanted X sources
(proj1 M)ToMid Hit ltac:(lia)Ts Prot _).
exact(YbK5 cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item
D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band Ord KeyBound High).
- intros t v RunIdx Post _ _.
destruct(YdHk cut input ctxt s0 k sys u lower bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ws item v t watched
D Sys Site(Space ws W)Time U Pair Nib SP PL Before ltac:(lia)ArrBuf BufTx Floor Above Below Room Size Al Work KB
(ex_intro _ addr(conj Addr(ScanIx addr Addr)))Prot Peers Ts(Hdr Warm)Data World Band RunIdx High Post scan W FromMid Watch)as(Kept & New).
split;[exact New|split].
+ intros p k0 J;left;exact(Inc p k0 J).
+ intros p k0 a J C0;exact(eq_trans(Kept p k0 a J C0)(Past p k0 a J C0)).
Qed.
End QdVv.

Module QdVw.
Import QQD QQT QUE QSl QTY Qi4.
Import Qy0.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.

Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QT QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QJ Qac QD3 Qx6 QWf QEO QaR QN Qaq QG Qaz QsV QtB QrX Qvu QfG QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QY QaO QaG QU Qad.
Import QT0 QaVD QaZi Qa0r Qa2f QaZh Qa4M Qa0s Qa8Q Qa99 Qa2g QbAS.
Import Q5q.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque Yi guestAst evaluate.

Import QbAS Qcn QY Qn8 QbR QsQ QQA.
Import QQD QQT QUE QSl QTY Qi4.
Import Qy0.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QT QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QJ Qac QD3 Qx6 QWf QEO QaR QN Qaq QG Qaz QsV QtB QrX Qvu QfG QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QY QaO QaG QU Qad.
Import QT0 QaVD QaZi Qa0r Qa2f QaZh Qa4M Qa0s Qa8Q Qa99 Qa2g QbAS.
Import Q5q.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Import Qazv.
 
Import QpJ Qa2g QdVv.
Import Qbap.
Import QbcO.
Theorem site_storage_from_accounts input ctxt s0 k sys scan ws(bentry:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources(wlo:N)(watched:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yaq)sys ->
reached(Yaq)sys YbX scan ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
let cut:=Ydr arr in
let wanted:=scan_words start pl bo in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Tables:=fun X u=>Ykf u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Inv:=fun u=>((exists X,Tables X u /\Ydc u bs tx buf arr msg owns X /\YhU u hp0 sources X /\Ylr u bs bo buf(Ydu sources) /\(Yqs scan u bs tx sources /\mark_step scan u bs tx) /\(Ybx scan msg ->Yl6 u msg) /\YUP cut scan u bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched /\(YcB bentry bs ->YcB u bs) /\(YnL bentry bs bo arr tx buf wlo u /\(forall a,YA tx 72 a ->memory u a=memory bentry a))) /\YbA u msg) /\Ymn scan u tx wanted /\Ykj scan u tx in
FLOOKUP(globals scan)Ybz=Some(ValWord buf) ->
forall reserve X,
Yr4 reserve scan bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X ->
Ydc scan bs tx buf arr msg owns X ->
YhU scan hp0 sources X ->
YZ scan bs tx msg fence first(fun b n=>owns b n \/Ydu sources b n) ->
(forall p k,Ydu sources p k ->w2n fence<=w2n p) ->
Y2a cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources ->
(YcB bentry bs ->YcB scan bs) ->
YnL bentry bs bo arr tx buf wlo scan ->
(forall a,YA tx 72 a ->memory scan a=memory bentry a) ->
YbA scan msg ->w2n bs<=w2n dir ->w2n bs+80<=w2n buf ->
w2n arr+128<=floor ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->
w2n buf+64<=w2n tx ->aligned 3 buf ->
(forall a,wanted a ->Yfx owns lo bs arr buf a) ->
Yia scan tx hp0 outer sources ->
Yah bs tx ->w2n(YE bs)+52<=w2n bo ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
Ybx scan msg ->
(forall w,FLOOKUP(globals scan)(strlit "ws")=Some(ValWord w) ->Yba start w) ->
FLOOKUP(globals scan)(strlit "ws")=Some(ValWord ws) ->
(forall p k,watched p k ->X p k) ->
(forall item,YgI scan ws bs pl cut X item ->
Ybht scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop item watched) ->
forall q inner,List.In q YGf ->reached YbX scan q inner ->lower<=clock inner ->Inv inner.
Proof.
intros D start Sys Path U P cut wanted owns Tables Inv Key reserve X(Reg & Window & Sep & Read & Cover)Work Rows Rt Above Payload Link Carry Tx Stable DirFloor Before
Floor Bo Arr Hi Align Words Directory Order BO Input Sponge PL Room Size Warm Space Name Inc Context.
pose proof(YaR3 scan dir buf tx reserve Window)as Span.
assert(HeadFloor:Y2n scan bs).
{ intros hp ix Pt Named Rd;pose proof(proj1(Span hp ix Pt Named Rd(Yv ix)88(or_introl(conj eq_refl eq_refl))));lia. }
pose proof(YaOw scan bs tx msg fence first bo buf dir owns(Ydu sources)Rt Span Before Hi Above)as Peers.
pose proof(YaOx scan bs tx msg fence first owns sources Rt)as St.
assert(Hdr:Ybx scan msg ->Yl6 scan msg).
{ destruct Rt as(h & os & fs & ws0 & _ & _ & _ & _ & Bound & FM & _).
exact(YaDZ scan msg dir tx Span ltac:(lia)). }
assert(PayloadW:YUP cut scan scan bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop X sources watched).
{ split;[|split;[exact Inc|intros p len a J C;reflexivity]].
destruct Payload as(L & w & item & W & Data & Band & High).
rewrite Name in W;injection W as <-.
split;[exact L|exists ws,item;exact(conj Name(conj Data(conj Band(conj High(Context item Data)))))]. }
assert(Initial:Inv scan).
{ split;[split;[exists X|exact Stable]|].
- exact(conj(conj Reg(conj Cover(conj Sep HeadFloor)))(conj Work(conj Rows(conj Peers(conj(conj St(YKJ scan scan bs tx eq_refl))(conj Hdr(conj PayloadW(conj Link(conj Carry Tx))))))))).
- exact(conj(YF3 scan scan tx wanted eq_refl)(YSI scan tx)). }
pose proof Order as(BsKey & _).
assert(Min:sourceBase<=w2n bs)by(unfold sourceBase;change(w2n YF)with 2701132496 in Sponge;lia).
assert(End:w2n cut+176=w2n arr+128)by(apply Yaau;lia).
pose proof(site_storage_loop cut input ctxt s0 k sys scan scan bentry bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower hp0 outer sources wlo watched D Sys Path U P Key Initial
ltac:(lia)Floor Min ltac:(lia)ltac:(lia)ltac:(lia)ltac:(pose proof(w2n_lt arr);lia)
ltac:(lia)Hi Align Words Directory ltac:(lia)BO Bo Arr BsKey Input Sponge PL ltac:(lia)ltac:(lia)Room Size Order ltac:(lia)Warm Space)as Done.
exact Done.
Qed.
End QdVw.

Module QdfQ.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.










Import QVY.






Import Qig Qah Qaf Qaa QF9.
Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qbx Qn2 Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.
Import QM8 QqJ.
Import QBG.
Import QdM.

Import QBr.

Import QZ.
Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW Qcg QbJ.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import Quz QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.
Import QKM Qlq.
Import QKL QSF QTL.
Import Qyn Qgp QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY Qi4.
Import Qy0.
Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QT QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QJ Qac QD3 Qx6 QWf QEO QaR QN Qaq QG Qaz QsV QtB QrX Qvu QfG QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QY QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q QQA Qdj.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.

 
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import QWs QavE Qazv Qb5K Qcdi QaVD QaZi Qa0r Qa2f QaZh Qa4M Qa0s Qa8Q Qa99 Qa2g QbAS QcmM.
Import Qag2 QaXh.

 
Import QpJ Qbaa QcPH QdVw.
Import Qbap.
Import QbcO.
Theorem site_storage_finished input ctxt s0 fuel out en b first_head mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin(seed:word 64->N->Prop) (Q:word 64->N->Prop):
let retained:=fun p k=>seed p k \/Q p k in
let reserve:=fun p k=>Ydz(Ydr arr)item p k \/Q p k in
let owns:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop in
let Reg:=fun u X=>Yr4 reserve u bs pl rows n bo arr tx log buf cell dir floor packet(w2n stop-w2n packet)msg fence first owns X in
let Tables:=fun u=>exists X,(forall p k,retained p k ->X p k) /\Reg u X /\Ydc u bs tx buf arr msg owns X in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
reached Ybk en YbG b ->
w2n(YE bs)+52<=w2n dir ->w2n dir<=w2n buf ->Yah bs tx ->w2n(YE bs)+52<=w2n arr+128 ->
w2n pl+64<=w2n bs ->w2n(YE bs)+52<=w2n bo ->w2n bo+72<=dimword 64 ->
sourceBase<=w2n msg ->Tables b ->
FLOOKUP(globals b)Ybz=Some(ValWord buf) ->FLOOKUP(globals b)YaD=Some(ValWord nib) ->
let lo:=N.max(w2n nib+64)(w2n YF)in lo<=w2n bs ->lo<=floor ->lo<=w2n arr+128 ->
w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->aligned 3 buf ->YbA b msg ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock mid ->
YjJ b bs tx buf arr ->YeL b bs arr ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n buf ->w2n arr+128<=floor ->
w2n bs<=w2n arr ->Yba start ws ->Ybx b msg ->
Yl b=Yl en ->
Ykh en bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
(forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q) ->
Ylq en dir ->YaA en ws item ->
YlU tailfin en bs pl rows n bo arr tx log buf msg fence first packet stop ->
Yo1 en dir tx ->96<=w2n stop-w2n packet ->
Yq5 tailfin en tx packet ->
YFj item seed(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first ->
Ya out(strlit "pl")pl ->w2n msg+176<=w2n packet ->
reached YbG b(While outer_guard Ydw)first_head ->Yl first_head=Yl b ->evaluate(While outer_guard Ydw,first_head)=(None,mid) ->
reached YbG b YbX mid ->
let High:=Ydz(Ydr arr)item in

Ya9 start pl ->w2n YF<=w2n pl ->w2n bs<=w2n dir ->
(forall a,YgB pl bo a ->Yfx owns lo bs arr buf a) ->
(forall c len,Q c len ->24<=len /\YRq arr buf tx packet msg c len) ->Yat Q item ->
(forall p k,seed p k ->forall c len,Q c len ->YS c len p k) ->
(forall c len,Q c len ->Yj1 b b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)) ->
exists h0 outer sources,Yia mid tx h0 outer sources /\
YZ mid bs tx msg fence first(fun b n=>owns b n \/Ydu sources b n) /\
forall q y,List.In q YGf ->reached YbX mid q y ->lower<=clock y ->Yayl y.
Proof.
intros retained reserve owns Reg Tables D start Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib lo L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site High.
intros Input Sponge DirFloor Words Each ItemQ SeedGap Seed.
assert(HighSeed:forall p k,High p k ->retained p k).
{ destruct Iterator as(_ & _ & chosen & _ & _ & _ & _ & Parts & _).
intros p k H;left;exact(proj2(Parts p k)(or_introl H)). }
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Root(Yn _ _ _ _ _ _ Sys Build)))as CodeB.
destruct(Ye8k input ctxt s0 fuel out en b first_head bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item mid tailfin retained reserve seed(fun _ _ J=>or_introl J) (fun _ _ J=>or_introl J)
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init KB Nib L F I Before Hi Align Stable U P Cut Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Iterator PLName FitPacket AV AE AL Site)
as(Transport & StableB & _ & SepMid & _ & Link & Carry & Tx & KeepBlock & _ & _ & _ &
X & Ext & RegX & WorkX & h0 & outer & sources & hp & old & fresh & warm & Ptr & Dir & Rows & Peer & Floor & Pair & Look & Sep & Directory & Use & MidData & _ & _ & Payload).
destruct Use as(Above & SeedOf & Use);
pose proof(proj1 Use)as SrcUse;destruct Use as((_ & Rt & _) & WarmMid & _ & RowX).
assert(InFence:forall p k,Ydu sources p k ->w2n fence<=w2n p).
{ pose proof Rt as(_ & _ & _ & _ & _ & _ & _ & _ & _ & FM & _).
intros p k(r & J & W & Part);pose proof(YqX tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);lia. }
assert(Name:FLOOKUP(globals mid)(strlit "ws")=Some(ValWord ws)).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & Bind & _).
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _(Yn _ _ _ _ _ _ Root Sys))as C.
rewrite(proj2(Yam _ _(proj1 ws_pointer_after_init)YbG b _ _(YN _ _ C _ _ Build)eq_refl Site)).
change(FLOOKUP(globals(Yl b))(strlit "ws")=Some(ValWord ws));rewrite Frame;exact Bind. }
assert(PlLow:88<=w2n pl)by(change(w2n YF)with 2701132496 in Sponge;lia).
pose proof(Yd7 mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(proj1 RegX))as Tabs.
assert(CarryQ:forall c len,Q c len ->Yj1 b mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first c len(fun p k=>p=c /\k=len)).
{ intros c len J;exact(Transport c len(YcIh bs _ _ _ _ _ _ _(proj2(Each c len J))ltac:(lia)ltac:(lia)) (Seed c len J)). }
set(Src:=Ydu sources)in *.
set(Both:=fun p k=>Q p k \/Src p k).
assert(SrcSpan:forall p k,Src p k ->w2n packet+96<=w2n p /\w2n p+k<=w2n h0).
{ intros p k(r & J & W & Part);destruct(Rows r J W)as((Base0 & Key0 & Wide0 & Cont) & _).
pose proof(YqX tailfin h0 r p k(proj1(Rows r J W))Part).
pose proof(Above r J W);split;[lia|].
exact(proj2(proj2(Ycu tailfin h0(Yv r) (Yas r) (table_stride r)_ Cont Base0 Wide0 p k Part))). }
assert(RtBoth:YZ mid bs tx msg fence first(fun p k=>owns p k \/Both p k)).
{ refine(YQ4 mid bs tx msg fence first owns Q Src _ _).
- exact(Ya80 mid bs tx msg fence first owns Q(proj1 Tabs)(fun p k J=>proj1(proj2(CarryQ p k J)))).
- exact(Yd8 mid bs tx msg fence first _ _ Rt(fun _ _ J=>or_intror J)). }
assert(ReadsBoth:YdE mid dir(YpO Both)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
apply(YDw mid hp1 dir parts records zones Both Cat);intros p k[J|J].
- exact(YaTL b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(CarryQ p k J)).
- destruct(SrcSpan p k J)as(Lo1 & Hi1).
exact(Ya2N b mid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Src p k SrcUse J(InFence p k J)ltac:(lia)). }
exists h0,outer,sources.
split;[exact Directory|split;[exact Rt|]].
assert(NibOrigin:FLOOKUP(globals(YcA start))YaD=Some(ValWord nib)).
{ refine(eq_trans(eq_sym(YkW input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build)))_);exact Nib. }
assert(Down:forall a,scan_words start pl bo a ->YEF pl bo lo a).
{ intros a[E|(Top & Sp & Ni)];[now left|right;split;[exact Top|specialize(Ni nib NibOrigin);unfold lo;lia]]. }
assert(Up:forall a,YEF pl bo lo a ->scan_words start pl bo a).
{ intros a[E|(Top & Low0)];[now left|right;unfold lo in Low0;split;[exact Top|split;[lia|]]].
intros other Fetch;rewrite NibOrigin in Fetch;injection Fetch as <-;lia. }
assert(WordsAll:forall a,scan_words start pl bo a ->Yfx owns lo bs arr buf a).
{ intros a J;refine(Ya57 bs pl rows n bo arr tx log buf fence first packet stop lo _ PL _ Words a(Down a J));
[unfold lo;change(w2n YF)with 2701132496;lia|lia]. }
assert(KeyMid:FLOOKUP(globals mid)Ybz=Some(ValWord buf)).
{ rewrite(proj2(Yam _ _(proj1 builder_key_checks)YbG b _ _ CodeB ltac:(vm_compute;reflexivity)Site));exact KB. }
assert(Space:forall w,FLOOKUP(globals mid)(strlit "ws")=Some(ValWord w) ->Yba start w).
{ intros w Now;rewrite Name in Now;injection Now as <-;exact Work. }
unshelve epose proof(site_storage_from_accounts input ctxt s0 fuel out mid ws b bs pl rows n bo arr tx log buf cell dir floor msg fence first packet stop lo lower h0 outer sources lo Both
D Root(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Build Site))U P KeyMid reserve X RegX WorkX RowX Rt InFence
(Payload PlLow HighSeed)Link Carry Tx SepMid DirFloor Before ArrFloor BoArr88 ArrBuf Hi Align WordsAll Directory Ord BO Input Sponge PL FitPacket ltac:(lia)
WarmMid Space Name _ _)as Loop.
{ intros p k[J|(r & Ir & Wd & Part)];[exact(Ext p k(or_intror J))|exact(proj2(RowX r Ir Wd)p k Part)]. }
{ intros actual Now.
assert(actual=item).
{ pose proof MidData as(_ & _ & (_ & Slot) & _ & _ & (top & Rd) & _).
pose proof Now as(_ & _ & (_ & Slot') & _ & _ & (top' & Rd') & _).
apply(Ya6 mid top' top actual item(YaO mid top' actual Rd')
(YaO mid top item Rd));rewrite Slot in Slot';now injection Slot'. }
subst actual.
pose proof(proj1 Tabs)as(_ & _ & _ & _ & _ & _ & _ & _ & TxF & FenceM & _).
refine(YcYF mid bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first item Both Tabs RtBoth ReadsBoth _ _ _).
- intros h ix Pt Nm Good p k c l J Z.
destruct(proj1(proj2 RegX)h ix Pt Nm Good c l Z)as(Low0 & Hi0 & Buf0 & Gap).
destruct J as[J|J].
+ pose proof(Gap p k(or_intror J))as G;unfold YS in *;tauto.
+ pose proof(InFence p k J);right;lia.
- intros p k z l[J|J]Z;[|exact(Peer ws item LiveEntry p k z l J Z)].
exact(ItemQ p k z l J Z).
- intros p k[J|J].
+ exact(proj2(Each p k J)).
+ pose proof(proj1(SrcSpan p k J));apply YcIf;lia. }
intros q y Q0 Ay Cy;destruct(Loop q y Q0 Ay Cy)as(((X1 & Tb & _ & _ & _ & _ & _ & _ & _ & ((Pr & _) & _)) & _) & _).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,(w2n stop-w2n packet),msg,fence,first,owns,X1.
split;[exact Tb|split;[exact Pr|split]].
- rewrite(proj2(Yam _ _(proj1 builder_key_checks)YbX mid _ _(YN _ _ CodeB _ _ Site)ltac:(vm_compute;reflexivity)Ay));exact KeyMid.
- pose proof(w2n_lt tx);lia.
Qed.
End QdfQ.

Module QbRa.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT.
Import QWs Qapg.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.









Import QVY.






Import Qig Qah.
Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qbx Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.







Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.

Import QKL QSF QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QD3 Qx6 QWf QEO QaR QG Qaz QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q Qdj.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.
Import Qac QdF.
Import Qc0.
Import QzP QeW.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW.
Import QNX Qrh QTK QU0 QdU Qd2 QcX.

Import QDz Qbx Qva QeU QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QZm.
Import Q5q Qdj.
Import QXx Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa.
Import Qac.
Import Qavv QhX Qv9 QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QzP QeW QUG QQa QajM Qad9 QaDF.
Import QbdJ QJ4 QXs QKY QLL QaR Qajl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import QtB QrX Qvu QpJ QhO QdfQ.
Import Qbap.
Import QbcO.
Theorem builder_directory packet input ctxt s0 fuel(sys en b first_head z:S)bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yar sys ->reached Yar sys Ybk en ->
reached Ybk en YbG b ->Yl b=Yl en ->
reached YbG b(While outer_guard Ydw)first_head ->Yl first_head=Yl b ->
evaluate(While outer_guard Ydw,first_head)=(None,z) ->lower<=clock z ->
Ya9 start pl ->w2n YF<=w2n pl ->w2n pl+64<=w2n bs ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+52<=w2n bo ->w2n bs+80<=w2n bo ->w2n bo+88<=w2n arr ->
(exists cell,YbO sys bo arr pl rows n bs cell) ->
(forall out,reached QG.entry_call start Yaq out ->reached Yaq out Ybk en ->
YbvE packet sys out en b bs pl rows n bo arr) ->
YdZ start en bs arr ->
reached YbG b YbX z ->
exists tx msg fence first h0 outer sources,Yia z tx h0 outer sources /\
(exists owns,YZ z bs tx msg fence first owns) /\
forall q y,List.In q YGf ->reached YbX z q y ->lower<=clock y ->Yayl y.
Proof.
intros D start M Base U P TxPath ToEn Build Frame Visit Entry1 Loop Time NibOrder Sponge PL Key BO Bound BA Prior Sites Cached Site.
pose proof(w2n_lt arr);pose proof Sponge as Sp;change(w2n YF)with 2701132496 in Sp.
pose proof(Yn _ _ _ _ _ _ TxPath ToEn)as R.
destruct(YR1 start en(proj1 M)R)as(out & Root & Sys).
pose proof Cached as(_ & ws & _ & _ & Work & (W & _) & _).
assert(Span:w2n arr+128<=dimword 64).
{ pose proof Prior as(cell & _ & _ & _ & top & dir & parts & records & zones & buf & floor & _ & _ & _ & Span & _).
pose proof(w2n_lt top);lia. }
destruct(YaA0 start en ws bs arr ltac:(lia)ltac:(lia)ltac:(lia)Cached W)as(hp & item & PtE & WC0 & Seed0).
assert(Ptr:Yo b hp)by(change(Yo(Yl b)hp);rewrite Frame;exact PtE).
assert(WC:YbR b hp ws item)by(change(YbR(Yl b)hp ws item);rewrite Frame;exact WC0).
destruct(Sites out Root Sys)
as(tx & log & buf & cell & dir & floor & stop & msg & fence & first & tailfin & prev & v & initialX & heap0 & savedRows & savedRegions & Private & Inner &
ArrFloor & Warm &
Entry & Positions & Buffer & PrevReads & DirKeep & SourcePub & Size & Iterator &
Archive & PrivateKeep & Move & Header & Limit & Name & Index & Workspace & RawInput & PLName & FitPacket &
Watch & Snap & Keep & CellName & LogName).
destruct Archive as(Ksys & StRow & Saved & OldCache & Registry & Installed & Pair0 & Archived & IndexGap).
pose proof(Yn _ _ _ _ _ _ ToEn Build)as ToB.
pose proof(reached_byte_order _ _ _ _ ToB)as Byte.
pose proof(path_mapped _ _ _ _ M TxPath)as Ms.
pose proof(eq_trans(proj2(path_mapped _ _ _ _ Ms ToB))(eq_sym(proj2 Ms)))as Dom.
assert(Tsys:lower<=clock sys).
{ pose proof(YaH _ _ _ _ ToEn);pose proof(YaH _ _ _ _ Build);pose proof(YaH _ _ _ _ Visit);pose proof(evaluate_clock _ _ _ _ Loop);lia. }
destruct(YaEL start sys lower M Base U P TxPath Tsys)as(setup & baseFloor & _ & Route & Code).
assert(Names:forall key,List.In key Yayu ->FLOOKUP(globals en)key=FLOOKUP(globals sys)key).
{ intros key J;rewrite(YVd _ _ _ Code Route key J).
exact(YVd _ _ _ Code(Yn _ _ _ _ _ _ Route ToEn)key J). }
assert(DirName:FLOOKUP(globals sys)(strlit "bal_accounts")=Some(ValWord dir)).
{ pose proof RawInput as(_ & h1 & p1 & r1 & z1 & o1 & f1 & i1 & _ & (_ & Tab & _) & _).
rewrite <-(Names _(or_introl eq_refl)).
change(FLOOKUP(globals(Yl en))(strlit "bal_accounts")=Some(ValWord dir)).
rewrite <-Frame;exact Tab. }
pose proof Prior as(catalogCell0 & Cat0).
destruct(YaC8 sys en bo arr pl rows n bs catalogCell0 dir Cat0 DirName
(Names _(or_introl eq_refl)) (Names _(or_intror(or_intror(or_intror(or_introl eq_refl)))))DirKeep)
as(KeyDir & DirFrame).
destruct(YaLC start sys lower _ b dir buf M Base U P TxPath
Tsys ToB DirName Ksys)as(DirBuf & IXLow & Keys).
assert(KB:FLOOKUP(globals b)Ybz=Some(ValWord buf)).
{ rewrite(Keys _(or_intror(or_introl eq_refl)));exact Ksys. }
destruct Prior as(catalogCell & _ & _ & (hcat & jcat & kcat & members & acct & Hcat & _ & Kcat & Align & ArrBuf & EndBuf & _) & _).
change(FLOOKUP(globals sys)Ybz=Some(ValWord kcat))in Kcat.
rewrite Ksys in Kcat;injection Kcat as <-.
assert(Hi:w2n buf+64<=w2n tx)by exact(N.le_trans _ _ _ EndBuf(Limit hcat Hcat)).
pose proof(YaKI sys b hcat Hcat(StRow hcat Hcat)
(Keys _(or_intror(or_intror(or_introl eq_refl))))Header)as Origin.
assert(IndexLow:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->w2n dir<=w2n(Yv ix)).
{ intros h ix _ K _;pose proof(IXLow _ K);lia. }
set(Q:=fun(_:word 64)(_:N)=>False).
assert(GapPrivate:forall c l,Q c l ->forall p k,Private p k ->YS c l p k)by(intros c l[]).
pose proof(YaRe sys b bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first
v prev heap0 savedRows savedRegions Private initialX Q
Saved OldCache Limit GapPrivate DirName Dom Byte PrivateKeep FitPacket Size RawInput)as Input.
assert(Before:w2n bs+80<=w2n buf)by lia.
assert(Ord:Yah bs tx)by(unfold Yah;split;lia).
assert(Msg:sourceBase<=w2n msg).
{ pose proof Input as((h0 & os & fs & ws0 & _ & _ & _ & _ & EndTx & StartMsg & _) & _).
unfold sourceBase;lia. }
assert(Published:Yq5 tailfin en tx packet).
{ destruct SourcePub as(RunTabs & SameD & SameB & Words0 & Keys0).
pose proof(w2n_lt stop).
exact(YakM tailfin en bs tx msg fence first _ packet(w2n stop-w2n packet)
RunTabs(or_intror(conj eq_refl eq_refl))Size FitPacket ltac:(lia)SameD SameB Words0 Keys0). }
assert(Bands:forall w q,YaA en w q ->YmG bs arr tx packet q /\YiD bs buf q).
{ intros w q Live;split;[exact(Positions w q Live)|].
intros p k Seg.
assert(Gap:YS bs(w2n buf+64-w2n bs)p k).
{ refine(Move v prev w q OldCache Live bs(w2n buf+64-w2n bs)ltac:(lia)ltac:(lia)ltac:(lia)_ p k Seg).
intros a l J;destruct(Buffer a l J);unfold YS;lia. }
unfold YS in Gap;lia. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
pose proof(YaKJ sys b bs pl rows n bo arr tx log buf cell dir floor packet
(w2n stop-w2n packet)msg fence first _ Tabs Name Archived Origin Limit Snap)as Cb.
pose proof Tabs as(_ & top & ps & rs & zs & old & fresh & accIndex & Htop & _ & _ & _ & _ & _ & _ & IName & _ & _ & IReady & _).
assert(TopTx:w2n tx<=w2n top).
{ pose proof Input as((h1 & os & fs & ws1 & Pt & _ & _ & _ & TxEnd & StartMsg & MsgEnd & EndTop & _) & _).
pose proof Htop as TopHeap;unfold Yo in Pt,TopHeap;rewrite TopHeap in Pt;injection Pt as <-;lia. }
assert(HeadPtr:Yo en top).
{ change(Yo(Yl en)top);rewrite <-Frame;exact Htop. }
destruct(YatC sys en dir tx top DirFrame Ms HeadPtr Limit TopTx
(eq_trans(proj2(path_mapped _ _ _ _ Ms ToEn))(eq_sym(proj2 Ms)))(reached_byte_order _ _ _ _ ToEn))
as(AcOrigin & Transfer).
pose proof(Yack sys b
(YBD sys en b AcOrigin(YFa en b Frame))Origin Pair0)as Pair.
destruct(YaDY sys en b dir tx top accIndex v prev Frame Htop IName IReady(Transfer _ PrevReads)OldCache(fun w q=>Move v prev w q OldCache))as(Cache & Limits).
assert(ReadsB:forall c l,Q c l ->YdE b dir(Yin c l))by(intros c l[]).
assert(Limit0:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat ReadsB). }
assert(End0:forall h ix,Yo sys h ->FLOOKUP(globals sys)(Yae true)=Some(ValWord(Yv ix)) ->
Yay sys h ix ->forall c k,YV ix c k ->(forall p0 k0,Q p0 k0 ->YS p0 k0 c k)).
{ intros h ix Hix Nm Rd c k Piece p0 k0[]. }
pose(Old:=fun h ix Hix Nm Rd=>conj(IndexLow h ix Hix Nm Rd)(IndexGap h ix Hix Nm Rd)).
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (HeadP & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hIndex index PtrI Nm Ri a len Seg.
unfold Yo in PtrI,HeadP;rewrite HeadP in PtrI;injection PtrI as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In Rsite Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k Rsite Piece);lia. }
pose proof Work as(_ & _ & _ & nib & N & _).
assert(Nib:FLOOKUP(globals b)YaD=Some(ValWord nib)).
{ rewrite(YkW input ctxt s0 fuel out b _ D Root(Yn _ _ _ _ _ _ Sys Build));exact N. }
pose proof(NibOrder nib N)as N0.
set(lo:=N.max(w2n nib+64)(w2n YF)).
assert(L:lo<=w2n bs)by(unfold lo;lia).
assert(LiveEntry:YaA en ws item).
{ pose proof Entry as(w0 & i0 & _ & _ & Live & _).
pose proof(Yqb en b w0 i0 Live(f_equal(@Yx _)Frame)
(f_equal(@memaddrs 64 _)Frame)(f_equal(@be 64 _)Frame))as LiveB.
pose proof LiveB as(h & HeapB & Al & Cap & Low & Name0 & _).
unfold Yo in HeapB,Ptr;rewrite Ptr in HeapB;injection HeapB as <-.
pose proof(proj1 WC)as Name1;rewrite Name0 in Name1;injection Name1 as <-.
assert(Same:YaA b w0 item)by(exists hp;exact(conj Ptr(conj Al(conj Cap(conj Low WC))))).
destruct(live_cache_unique b w0 i0 w0 item LiveB Same)as(_ & ->);exact Live. }

assert(TxPacket:w2n tx<=w2n packet).
{ pose proof(proj1 Input)as(_ & _ & _ & _ & _ & _ & _ & _ & T & FM & _);lia. }
destruct(Yac6 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
assert(Span0:forall p k,Q p k ->88<=w2n p /\24<=k /\w2n p+k<=w2n tx)by(intros p k[]).
pose proof(YatH sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q Span0 Limit0 End0
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Name Index Workspace Input)as Init.
set(region:=Yag(YR bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first)packet stop).
assert(Words:forall a,YgB pl bo a ->Yfx region lo bs arr buf a).
{ assert(PLFit:w2n pl+64<=dimword 64)by(pose proof(w2n_lt bs);lia).
assert(BEFit:w2n bo+72<=dimword 64)by(pose proof(w2n_lt arr);lia).
intros a Field;destruct(YAc bs pl rows n log bo arr(BuilderKeyBuffer buf)tx a PLFit BEFit Field)as(p & len & Rsite & Wsite).
assert(Cover:exists p len,region p len /\YA p len a)by(exists p,len;split;[left;left;left;exact Rsite|exact Wsite]).
unfold lo;change(w2n YF)with 2701132496 in *.
destruct Field as[<-|[<-|[<-|[<-|[]]]]];unfold Yfx;rewrite Yq by lia;
repeat split;try lia;try(left;lia);try(right;lia);exact Cover. }
pose proof(YYv sys b bs tx arr _ Inner Registry ltac:(lia)Snap)as Rb.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord ltac:(lia)PL BO ltac:(lia)Msg Init KB Nib L ltac:(lia)ltac:(lia)Before Hi Align Stable U P Time Cb Rb BA ArrBuf ArrFloor
ltac:(lia)Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits Size Published Seed PLName FitPacket Visit Entry1 Loop Site
NibOrder Sponge ltac:(lia)Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(h0 & outer & sources & Dir0 & Rt & All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End QbRa.

Module QbVI.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Import Qbap QbcO QbRa QwY QwS.
 
Lemma YfT6 {F}c(y:state 64 F):Yayl(YhN c y) ->Yayl y.
Proof.
intros(bs & pl & rows & n & bo & arr & tx & log & buf & cell & dir & floor & packet & bytes & msg & fence & first & owns & X & T & Pr & K & Fit).
exists bs,pl,rows,n,bo,arr,tx,log,buf,cell,dir,floor,packet,bytes,msg,fence,first,owns,X.
split;[exact(Y3y(YhN c y)y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl T)|split;[exact(YKV(YhN c y)y bs tx buf arr eq_refl Pr)|split;[exact K|exact Fit]]].
Qed.
Theorem YiBV input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->
YaPs start lower ->
forall sys(z:S),reached QG.entry_call start Yar sys ->reached Yar sys YbX z ->forall q y,List.In q YGf ->reached YbX z q y ->lower+1<=clock y ->Yayl y.
Proof.
intros D start U P Scans sys z Root At q y Q Ry Ty.
assert(Tz:lower+1<=clock z)by(pose proof(YaH _ _ _ _ Ry);lia).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as Base.
destruct(Yd1E sys z(YN _ _(proj1 M)_ _ Root)At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaH _ _ _ _ Visit)as T2;pose proof(YaH _ _ _ _ Build)as T3;pose proof(YaH _ _ _ _ Route)as T4.
destruct(Scans sys inc Root Route ltac:(lia))as(out & bo & arr & pl & rows & n & bs & cell & Origins & State & Selected & Work).
pose proof(proj1 Origins)as Places.
destruct(YIq input ctxt s0 k(lower+1)sys bo arr pl rows n bs cell D U P Places Root ltac:(lia)State)as(((_ & Nib & _) & _) & BO & _).
assert(Before:YdZ start inc bs arr).
{ pose proof State as(((Cat & Cache & _) & _) & _).
destruct(YR1 start inc(proj1 M) (Yn _ _ _ _ _ _ Root Route))as(o & Init & To).
refine(YaAq start sys o inc inc bs pl rows n bo arr M Root Route(ex_intro _ cell Cat)Cache _).
destruct(YadI out start sys o inc inc bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected Work)
as(tx0 & log0 & buf0 & cell0 & dir0 & floor0 & stop0 & msg0 & fence0 & first0 & tailfin0 & prev0 & v0 & initialX0 & hp0 & registry0 & oldRegions0 & private0 & Inner0 & All).
exists tx0,log0,buf0,cell0,dir0,floor0,out,stop0,msg0,fence0,first0,tailfin0,prev0,v0,initialX0,hp0,registry0,oldRegions0,private0,Inner0.
exact All. }
pose proof Places as(b0 & _ & _ & _ & _ & _ & _ & Sponge & Key & Bound).
pose proof State as(((Cat & _) & _) & _).
pose proof Cat as((_ & Low & PL & _) & (idx & h & key & log & bs0 & tab & _ & _ & _ & _ & _ & _ & _ & BA & _) & _).
destruct(QbRa.builder_directory out input ctxt s0 k sys inc b fh z1 bs pl rows n bo arr(lower+1)D M Base U P Root Route Build Frame Visit Entry Loop Tz
Nib Sponge PL Key BO Bound BA(ex_intro _ cell Cat))as(tx & msg & fence & first & h0 & outer & sources & Dir & (owns & Tabs) & All);[|exact Before|exact Tail|].
{ intros o Init To;exact(YadI out start sys o inc b bo arr pl rows n bs cell M(Yad _ _ _ D)Root State Places Init Route Selected
(YaXK out sys inc b bs pl rows n bo arr Frame Work)). }
exact(All q y Q Ry Ty).
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem YfeS:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys YbX z ->
forall q y,List.In q YGf ->reached YbX z q y ->Yayl y).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 1 _ Ydh)(YqP 1 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys z Root At q y Q Ry.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+1)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
pose proof(Ya6n input ctxt s0(k+1)0 D Meter Runs(N.le_0_l _)U1 P1)as Scans.
exact(YfT6 1 y(YiBV input ctxt s0(k+1)0 D U1 P1 Scans(YhN 1 sys) (YhN 1 z)
(You 1 _ _ _ _ Root) (You 1 _ _ _ _ At)q(YhN 1 y)Q(You 1 _ _ _ _ Ry) (N.le_add_l _ _))).
Qed.
End Facts.
End QbVI.

Module QdVx.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav Qbc QbN.
Import Q5e QcE Qf2 QaY.
Import QcJ QPi QdB.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbo9 Qpi.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Base.
Import QaH QdG Qa5 Qay.
Import QhB QQ.
Import Qb3 Q3T Q5e QrJ QaOU Qbbt QbQ0.
Import Qdn QbbJ QbbK Q94 Qbo9 Q23 QaP.
Import QFk QiJ Qh4 Q8C.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QbVA.
Lemma YhYZ {F}(inv:state 64 F ->N ->Prop)(g:exp 64)(b:prog 64)(p q:N):floor_ok b=true ->
(forall s m w,inv s m ->mapped s ->eval s g=Some(ValWord w) ->w<>n2w 0 ->calm(dec_clock s)b p /\
(forall u r j,evaluate(b,dec_clock s)=(r,u) ->YmW r=true ->source_work YI b(dec_clock s)=Some j ->j<=q) /\
forall u r,evaluate(b,dec_clock s)=(r,u) ->YmW r=true ->exists m',m'<m /\inv u m') ->
forall m s,inv s m ->calm s(While g b)(p+YI(While g b)+(YI(While g b)+q)*(m+1)).
Proof.
intros Fb Step;induction m as[m IH]using(well_founded_induction N.lt_wf_0).
intros s I M H t r k E S R W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as <-;lia|].
destruct(clock s=?0)eqn:C;[injection W as <-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W;destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
destruct(Step s m v I M G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence))as(Pay & Cheap & Next).
destruct(YaQ YI b(dec_clock s))as[j J].
rewrite <-Ybn,J in W.
pose proof(YP _ _ _ _ B M)as Mu.
set(c:=YI(While g b))in *.
assert(Close:settles res=true ->room s<=room u ->j<=p)by(intros A Rb;exact(Pay M H u res j B A Rb J)).
assert(Floor:settles res=true ->room u<=room s /\has_heap u)by(intro A;exact(Yip b(dec_clock s)u res Fb M H B(Yaeo res A))).
assert(Go:YmW res=true ->evaluate(While g b,u)=(r,t) ->match source_work YI(While g b)u with Some h=>Some(c+(j+h))|None=>None end=Some k ->k<=p+c+(c+q)*(m+1)).
{ intros Rep E2 W2;destruct(Next u res B Rep)as(m' & Lt & Iu).
assert(Sr:settles res=true)by(destruct res as[[]|];try discriminate Rep;reflexivity).
destruct(Floor Sr)as(Ru & Hu);destruct(YaQ YI(While g b)u)as[h Hh];rewrite Hh in W2;injection W2 as <-.
assert(Fw:floor_ok(While g b)=true)by exact Fb.
destruct(Yip _ u t r Fw Mu Hu E2(Yaeo r S))as(Rt & _).
pose proof(Cheap u res j B Rep J);pose proof(IH m' Lt u Iu Mu Hu t r h E2 S ltac:(lia)Hh).
assert((c+q)*(m'+1)<=(c+q)*m)by(apply N.mul_le_mono_l;lia);lia. }
destruct res as[res|];[destruct res|];cbn[YmW]in W;try(injection E as <- <-;try discriminate S;injection W as <-;pose proof(Close eq_refl R);nia).
all:refine(Go eq_refl E _);destruct(source_work YI(While g b)u);exact W.
Qed.
Lemma Yldn {F}(s t:state 64 F)r j:evaluate(Yad6,s)=(r,t) ->YmW r=true ->source_work YI Yad6 s=Some j ->j<=20.
Proof.
intros E Rep W;unfold Yad6 in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
rewrite Ybn in W;cbn[work_layer]in W.
rewrite(evaluate_eqn(If _ _ _))in W;cbn[evaluate_body]in W.
destruct(eval s Yc7j)as[[[w]| | ]|]eqn:G in E,W;try solve[injection E as <- <-;discriminate Rep].
destruct(negb _)eqn:D in E.
- destruct(evaluate(Ybxy,s))as[[res|]u]eqn:R in E;[|contradiction(YdRv _ _ _ R)].
injection E as <- <-;pose proof(YdRv _ _ _ R)as X;destruct res;try discriminate Rep;contradiction.
- rewrite D in W;rewrite(evaluate_eqn Skip)in W;cbn[evaluate_body]in W.
injection W as <-;vm_compute;discriminate.
Qed.
Definition remove_fee(n:N):N:=YayH+60+(20+20)*(n+1).
Lemma remove_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_bal_list_remove_idx)(remove_fee YHd).
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(YkL(strlit "l")8)(Dec(strlit "p")One(YkL(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0))
(Seq(While remove_guard Yad6)(panLang.Return(Const(n2w 0)))))))(remove_fee YHd)).
by_dec(YayH+50+(20+20)*(YHd+1));[unfold remove_fee;fee|].
intros v V _;pose proof(Ycrr s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data & cap & (_ & Nn & _) & _).
pose proof(Yaeb s l 8 _ v L Nn V)as ->.
by_dec(YayH+40+(20+20)*(YHd+1));[fee|intros v2 _ _].
by_dec(YayH+30+(20+20)*(YHd+1));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as <-.
by_seq(YayH+20+(20+20)*(YHd+1))5;[lia| |intros;by_quote].
lazymatch goal with |-calm ?w _ _=>set(y:=w)end.
assert(I:walk_inv n l y n).
{ exists 0;split;[apply N.add_0_r|unfold y,Ya in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[reflexivity|exact E]]]. }
clearbody y.
refine(YaMK _ _ _ _ _(YhYZ(walk_inv n l)remove_guard Yad6 YayH 20 eq_refl _ n y I)).
{ transitivity(YayH+20+(20+20)*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r,N.add_le_mono_r;vm_compute;discriminate]. }
intros u m w(i & Eq & Ih & Nh & Eh)Mu G Nz;split;[exact(YgSr(dec_clock u)Mu Eh)|].
split;[exact(Yldn(dec_clock u))|].
intros z r Run Rep;pose proof(YdRw(dec_clock u)z i r Ih Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as -> by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
- exfalso;assert(i=n)as -> by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
- exists(m-1);split;[lia|exists(i+1);split;[lia|]].
unfold Ya in *;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;split;[reflexivity|split;[exact Nh|exact Eh]].
Qed.
End QdVx.

Module Qb7v.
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
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QY.
Import QaJy QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QuL QsO QkN Qfi Qme.
Import QbmF Qdl Qea QnG QfZ.
Import QaY QcE Qap.
Import Qnr Qbc Qgk QZ QcZ Qa7.
Import QhY QaZz.
Import Qbtb QmG QgP QaWz.
Import words alignment.
Import extra.
Import alignment.
Import QMH QeW.
Import Q67 QG Qaby QpX Qrw Qba Qah QQ Qaf QJ QN QT QU.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import list.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qmp Qku Ql7 QvS QwD Qkq QuC QvU QanD QCK QQn QeP Qk4 QcB QkF Qkx Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP QnM Qu4 Qju Q7Y QFJ QqT.
Import Qam5 QP6 QCk.
Import QN6.



Import QaqA QaqV Qarg QalK.
Import QAD.


Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qcj Qh8 QdI QiR QaK Qa1 Qbj Qqr Qa5 Qcy QcO Qe6 Qfg Qeo Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr Qlr QcY QaR QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qacv Qvw QZ6 QeX QlI Qcz Qjy Qoq.
Import Qy4.
Import QmO Qul QoQ Qi0 Qum.
Import BBCopy.
Import Qgj.
Import QuQ.
Import QnE Qxc Quh Qk6 QhR QiF QbE.
Import QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import QEd QazF Q6h Q7Z Qje QkL Qlv QcU Qih QMI QadT QgF Qag1.


Import QTu.
Import QLS.
Import Qax3 Qaw9 Qaws Qafj QahM QJO QpB Qtp Qb4 Qaxa Q2j QpZ Qqh QZ3 Qaz Qagm QadW QSO Qlz.
Import Q9I Q9R Qalw.
Import Q5Y QGI Qan6 Qms Qaok QiK QNW.
Import Qzg Qap8 Qarh.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw.

Import QaAW QsT Q7r QaGE.
Import QaPz.

Import Qps QXr Qasb Q7f Q8j.
Import QaFs QaB5 QaBr.
Import Qlo.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qgh.

Import Qcs.

Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QQ Qaf QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.

Import QtG Qab7.
Import QafC.
Import Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq QakK.

Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.


Import QjX QG6 Qwp QtO QL8.
Import Q1K Qaie.
Import Qd8 QeM QeZ QcG Qde Qdv.
Import Qba Qfz QbG Qfj Qa0.
Import QbH QfA Qdb QeA Qbz Qa8.
Import QdR Qda QcT.
Import Qat Qak Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QfK Qbi QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm.
Import Qdh QaaL QPr Qc1.
Import QaCd QasI QaFz QmI.

Import Qase.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaMn QaJa QgY QagF Qbd.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import QaGy Qapu.
Import QaLn QaIV.
Import Qty QaN5 QVh.


Import Qfa QgF Qbk QaU.

Import Qk2 Qcd QY.
Import Qbf Qjc QeE Qa4.

Import QaRS.
Import QbX.
Import Qc5.
Import Qd2 Qaz QjG QaL.
Import QU QaW Qc0 Qav QbR Qaj.
Import QRt.
Import QTb QeC QCp QiW.
Import QW0 Qbpw.
Import Qbpx.
Import QfE Qf9 Qrv Qbt.
Import QbU Qbw.
Import QcA.
Import Qcu Qpw Qn3 Qp3.
Import Qao QkR Qk0 Qax.
Import Qaa QvB QMi QiE QzE Qq3.
Import Qpq Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QaSy QaEZ QtE QwD Qcm QfC Qf1 QbO Qbjz Qbli Q0k.
Import Qc4 QbM QiI QdJ QdU QlC Qrg Qck QM2 QGl Qmb QJ QaN Qac Qd4 QaJ QQ QG QN QT Qaf Qab Qae Qdc Qby QdT QaS Qp5 QjW QLh.
Import Qa9 Qbb QbI QaO QaG QjO Qg6.
Import QaM7 QaOh QaGk Qapv QaeJ QOa QafC.
Import Q9R.
Import Qb7.
Import Qmu QhW Qar Qad QaQv Qbg6 QbiR.
Import QaIU Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo Qap3 Qapi QRL QaFt Qec QET Qbu7 Qbu8.
Import QaQb QbgY.
Import Qajy QbdV Qbfd QaSO Qbfe QbiQ.
Import QiK QbgX QvY Qatp Qb2 Qej QhO Qcg QbJ Qaq QZ Qan Qdj Qcs Qlj ProtectedGlobal Q5D QiO QhV.
Import Qavn QatM QaFj QajY QaIT.
Import Qa3 QakK QtG Q3X QrZ.
Import QX6 QWj QEm Qvq Qk1 Qwq QUZ Qlz Qbkt QazT.
Import QbsK.
Import Qaw QcL Qai QjC Qau QeP QaM Qtr QNy QaKb Qbda Qei Qblh Qa5k Qbc9 Qbra QkF QaGu QaD6 QtX Qagh QaI.
Import Qbah Qbai Qa2l Qbg7 Qbqk QbiS QbdW.
Import Qah Qa2o Qa0A Qaud Qa4R Qbqm.


Import QbcI Qbx4 QbBu Qav0 QvI QbEM.
Import Qag5 Qaig QbtQ QtE Qar QaG QpJ Qay3 Qk2 QaS QKS Qaz2 Qby3 Qbwe Qg6 QaD6 QapX Qbm5.

Import Qdx Qa5 QhQ QU Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QQe QQj Qav0 QbiV.
Import Qay QaH QJ QdG QaO Qag5 Qe0 Qk2 Qa9 QaI Qar QaG QMQ QaD QhU Qat QY.
Import QauO QaAu Qaud Qa7L Qbfi.
Import Qb7 QaBd Qbku Qcb QWV Qad Qau Qbb.

Import Qa3 QJ Qax QQ Qaa QaKb Qa2o QazT Qtr QbcI.
Import Qbms.
Import QaFc QoY QaVI Qa0E QbER QbLX Qbx5.
Import QbLY Qa7K QbBy QbQT Qcd Qd0 Qyy Qav0 Qag5 QbL4.
Import QbBz QbEX QnD QVm Qja QgP Qbd QcD QFL.
Import Qbmv Qbvp Qbbt QbFk QaZz QiJ QzT.
Import Parameters.


Import QcJ QPi QdB.

Import Qak Qkr Qqq.

Import Qu6 Qdt QA7 QAi Qmq QkY QHs Qdz Qoy.
Import QVB QSI QS9 QGy QVA Qsx Qrp.

Import QTR QfX QpK Qp0 QTQ.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9.
Import QvI QeS QfC QhQ QbP Qaw QiZ Qhp QG3 Qio QzC.
Import QqG Qcm QcA Qcu QbO Qax Qf1.
Import QzL.


Import Q65.
Import Q6l.
Import QdG Qa5.
Import QhB.
Import Qb3 QaOU.
Import Qdn QbbJ QbbK Q94 Qbo9.
Import QFk.
Import Qc2 QfZ Qav Qbc QbN.
Import Q5e Qf2 QaY Q3T.
Import Qah QakP.

Import QUC Qals.
Import Qar Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.
Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QakA.


Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qfe QJ QaL Qaq QbT QcD.
Import QWF Qo0 QTJ QakQ QTU QT4.
Import Qim QcE Qpi QUh.
Import Qe2.

Import Qmy QhU QdK QaS Qoi QrC.

Import Q6e.
Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.
Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T.
Import QYj QnP QbJT QBT Qcr Qa3 QNM QakB Qs5 QFe QgM Qat QaB QXE Qcd.
Import Qb0Q QiJ Qh4 Q8C Qbbt QbQ0 QbVA QdVx.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
 
Lemma table_get_decl:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])).
Proof. vm_compute;reflexivity. Qed.
Section Get.
Context {F:Type}.
Implicit Types s z x:state 64 F.
Lemma get_entry s args tab key body ls rt:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->
body=Yh guestFn_htab_get /\Ya(set_locals ls(dec_clock s))(strlit "t")tab /\FLOOKUP ls(strlit "key")=Some key.
Proof.
intros M A En;destruct(YbGe s _ _ body ls rt[ValWord tab;key]_ _ _ M En A table_get_decl)as(-> & ->).
split;[reflexivity|split;reflexivity].
Qed.
Lemma get_calm s args tab key size price:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;key] ->ripe s tab size ->
(forall x,Ya x(strlit "t")tab ->ripe x tab size ->calm x(Yh guestFn_htab_get)price) ->Ybch s(strlit "htab_get")args price.
Proof.
intros M A R Q body ls rt En;destruct(get_entry s args tab key body ls rt M A En)as(-> & T & _).
split;[apply YatU;vm_compute;reflexivity|exact(Q _ T(YaDS s _ tab size eq_refl eq_refl R))].
Qed.
Lemma get_result s args tab key owns body ls rt v z:mapped s ->extra.OPT_MMAP(eval s)args=Some[ValWord tab;ValWord key] ->QJ.entry_call s(strlit "htab_get")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->Ywi s tab owns ->
Yl z=Yl s /\(v=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)] \/exists w,v=panSem.RStruct[ValWord(n2w 1);w] /\forall p,w=ValWord p ->owns p).
Proof.
intros M A En B O;destruct(get_entry s args tab _ body ls rt M A En)as(-> & T & K).
split;[exact(YAJ(set_locals ls(dec_clock s))z v(proj1 M)B)|].
destruct(YOj _ _ _ B)as[Miss|(st & w & _ & _ & Hit)];[left;exact Miss|right;exists w;split;[exact Hit|intros p ->]].
rewrite Hit in B;exact(YQM(set_locals ls(dec_clock s))z tab key p owns(proj1 M)T K O B).
Qed.
End Get.
Lemma formed_listed {F}(s:state 64 F)out l data used slots:Y86 s out l data used slots 40 ->listed s l used.
Proof. intros(V & Le & _ & _ & Lo & _ & (_ & Hi));exists data,slots;split;[exact V|split;[exact Le|split;[exact Lo|exact Hi]]]. Qed.




Section Remove.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Definition remove_body_fee:N:=300+(get20+(get32+(remove_fee YHd+del32))).
Theorem remove_quick(s:state 64 F)rows heap R out acc addr key idx:
Yfd X s0 s heap rows R out ->mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->
Ywi s acc(fun rec=>exists r,rows rec r) ->
Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
calm s(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros Inv M Acc Ra Outer A K I;rewrite remove_body_exact;unfold remove_body_fee.
assert(Args:extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]=Some[ValWord acc;ValWord addr])by(cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity).
by_bind get20(270+(get32+(remove_fee YHd+del32)));[fee|exact(get_calm s _ acc _ 20 get20 M Args Ra(fun x=>quick20 x acc))|].
intros body ls rt v z En B Mz _.
destruct(get_result s _ acc addr _ body ls rt v z M Args En B Outer)as(Fr & Val);clear En B.
lazymatch goal with |-calm ?w _ _=>set(s1:=w)end.
assert(F1:Yl s1=Yl s)by exact Fr.
assert(M1:mapped s1)by exact Mz.
assert(Ms:FLOOKUP(locals s1)(strlit "m")=Some v)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "m" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
clearbody s1.
by_seq 20(240+(get32+(remove_fee YHd+del32)));[lia|by_quote|].
intros u Eu _ _;destruct(YcR8 _ _ _ _ Eu)as(-> & G);clear Eu.
destruct Val as[->|(w & -> & Own)];[cbn[eval]in G;rewrite Ms in G;vm_compute in G;discriminate G|clear G].
by_dec(220+(get32+(remove_fee YHd+del32)));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct w as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt;destruct(Own rec eq_refl)as(r & Hr).
assert(I1:Yfd X s0 s1 heap rows R out)by(apply(YrS X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows & _) & _) & (_ & _ & _ & Formed & _)).
destruct(Rows rec r Hr)as(Gr & Mr & (B32 & Row & _ & Owned) & _).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as <-.
change(Val(Word(Yv r)))with(ValWord(Yv r)).
set(s2:=set_var(strlit "t")(ValWord(Yv r))s1).
assert(M2:mapped s2)by exact M1.
assert(I2:Yfd X s0 s2 heap rows R out)by(apply(YrS X s0 s1);[reflexivity|exact I1]).
assert(R2:ripe s2(Yv r)32)by exact(YaDS s1 s2 _ _ eq_refl eq_refl(YczI s1 heap r 32 M1 Row B32)).
assert(O2:Ywi s2(Yv r)(fun l=>R l 24))by(change(Ywi s1(Yv r)(fun l=>R l 24));refine(YaCd s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:Ycrs s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yv r))by(unfold Ya,s2;apply YD1).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yrf,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yrf,Os1 by discriminate;exact I).
clearbody s2;unfold YcyK.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yv r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(202+(remove_fee YHd+del32));[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2 & Val2);clear En2 Bd2.
lazymatch goal with |-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "sl")=Some v2)by(unfold s3;apply YD1).
assert(Os3:forall k,k<>strlit "sl" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yrf by exact Nk;reflexivity).
assert(I3:Yfd X s0 s3 heap rows R out)by(apply(YrS X s0 s2);[exact F3|exact I2]).
clearbody s3;unfold remove_guard.
by_seq 20(180+(remove_fee YHd+del32));[lia|by_quote|].
intros u Eu _ _;destruct(YcR8 _ _ _ _ Eu)as(-> & G);clear Eu.
destruct Val2 as[->|(w & -> & Own2)];[cbn[eval]in G;rewrite Ss in G;vm_compute in G;discriminate G|clear G].
by_seq(40+remove_fee YHd)(130+del32);[lia| |].
- unfold Yb8R;by_drop(remove_fee YHd);[fee|].
intros body3 ls3 rt3 En3;pose proof(YVC s3 "bal_list_remove_idx" _ body3 ls3 rt3 _ M3 En3 ltac:(vm_compute;reflexivity))as ->.
split;[apply YatU;vm_compute;reflexivity|].
destruct En3 as(vs & Args3 & Look & _).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as <-.
unfold lookup_code in Look;rewrite(proj1 M3),remove_decl in Look.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look;
[injection Look as <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
destruct(L2 lw(Own2 lw eq_refl))as(data & used & slots & Form).
refine(remove_calm _ lw used _ _ _ _);[exact M3|reflexivity|reflexivity|].
refine(YbgM s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)F3).
- intros u Cl Mu _;unfold Yb8R in Cl.
destruct(call_none _ _ _ _ Cl)as(b2 & ls3 & rt3 & v3 & z3 & Entry & Body & ->);clear Cl.
pose proof Entry as(vs2 & Args3 & Look2 & _).
cbn[extra.OPT_MMAP eval]in Args3;rewrite Ss,Os3,I2' in Args3 by discriminate;cbn in Args3;injection Args3 as <-.
unfold lookup_code in Look2;rewrite(proj1 M3),remove_decl in Look2.
destruct w as[[lw]|vs''|nm fs];(lazymatch type of Look2 with context[if ?c then _ else _]=>destruct c eqn:Sh end);try discriminate Look2;
[injection Look2 as <- <- _|exfalso;apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Hs _];cbn in Hs;discriminate Hs..].
pose proof(Own2 lw eq_refl)as Rx.
lazymatch type of Body with evaluate(_,?y)=_=>set(en3:=y)in * end.
assert(Ie3:Yfd X s0 en3 heap rows R out)by(apply(YrS X s0 s3);[reflexivity|exact I3]).
pose proof(Yd6z X s0 en3 z3 heap rows R out lw v3 Ie3 Rx(proj1 M3)eq_refl eq_refl Body)as(((Rows4 & _) & _) & _).
destruct(Rows4 rec r Hr)as(_ & _ & (_ & Row4 & _) & _).
set(w2:=set_locals(locals s3)z3)in *.
assert(R4:ripe w2(Yv r)32)by exact(YaDS z3 w2 _ _ eq_refl eq_refl(YczI z3 heap r 32 Mu Row4 B32)).
assert(Tw:Ya w2(strlit "t")(Yv r))by(change(FLOOKUP(locals s3)(strlit "t")=Some(ValWord(Yv r)));rewrite Os3 by discriminate;exact T2).
assert(Kw:Ya w2(strlit "slot")key)by(change(FLOOKUP(locals s3)(strlit "slot")=Some(ValWord key));rewrite Os3 by discriminate;exact K2).
clearbody w2;unfold Yb8S.
by_seq(110+del32)10;[lia| |intros;by_quote].
by_if(80+del32)5;[fee|intros _ _ _|intros _;by_quote].
by_drop del32;[fee|].
intros b5 ls5 rt5 En5;pose proof(YVC w2 "htab_del" _ b5 ls5 rt5 _ Mu En5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YatU;vm_compute;reflexivity|].
refine(drop32(set_locals ls5(dec_clock w2))(Yv r)_(YaDS w2(set_locals ls5(dec_clock w2))_ _ eq_refl eq_refl R4)Mu).
destruct En5 as(vs & A5 & Lk & _);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Tw,Kw;rewrite Tw,Kw in A5;injection A5 as <-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "htab_del"))=Some[(strlit "t",One);(strlit "key",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "htab_del"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_ && _)%bool in Lk;[|discriminate Lk];injection Lk as _ <- _;reflexivity.
Qed.
End Remove.
Eval vm_compute in remove_body_fee.
End Qb7v.

Module QdVy.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav Qbc QbN.
Import Q5e QcE Qf2 QaY.
Import QcJ QPi QdB.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbs Qaa Qad QaF Qat.
Import Qbo9 Qpi.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Base.
Import QaH QdG Qa5 Qay.
Import QhB QQ.
Import Qb3 Q3T Q5e QrJ QaOU Qbbt QbQ0.
Import Qdn QbbJ QbbK Q94 Qbo9 Q23 QaP.
Import QFk QiJ Qh4 Q8C.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
Import QbVA.
Lemma YlM5 {F}(s:state 64 F)p b:(has_heap s->calm s p b)->calm s p b.
Proof. intros A M H;exact(A H M H). Qed.
Definition grow_fee:N:=Ybc2 0.
Definition push_fee:N:=39300+grow_fee.
Lemma push_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_push)push_fee.
Proof.
intros M L E Li;unfold Yh,guestFn_lst_push;cbn[panLang.body];unfold push_fee.
by_dec(39290+grow_fee);[fee|].
intros v V _;pose proof(Ycrr s l n 8 v M L Li ltac:(lia)V)as Short.
destruct Li as(data & cap & (_ & Nn & Cp) & NC & Lo & Hi).
pose proof(Yaeb s l 8 _ v L Nn V)as ->.
by_dec(39280+grow_fee);[fee|intros v2 V2 _].
pose proof(Yaeb(set_var(strlit "n")(ValWord(n2w n))s)l 16 _ v2 ltac:(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence)Cp V2)as ->.
lazymatch goal with |-calm ?w _ _=>set(y:=w)end.
assert(Cy:Ya y(strlit "cap")(n2w cap))by reflexivity.
assert(I:Ya y(strlit "n")(n2w n) /\Ya y(strlit "esz")(n2w 40)).
{ unfold y,Ya in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[reflexivity|exact E]. }
assert(My:mapped y)by exact M;clearbody y;destruct I as(Ny & Ey).
by_seq(39240+grow_fee)30;[lia| |intros;by_quote].
by_if(39220+grow_fee)5;[fee|intros _ _ _|intros _;by_quote].
apply YlM5;intro Hy.
by_bind Yc62(220+grow_fee);[unfold Yc62,Ycov;fee|exact(YgYi y _ My)|].
intros body ls rt v3 z En Run Mz Same.
assert(Z:n=0).
{ destruct En as(vs & A & Lk & _);rewrite(proj1 My)in Lk.
destruct(YdY _ _ _ _ _ _ _ _ Yet Lk)as(w & -> & Hw & ->).
destruct(YbB5(set_locals ls(dec_clock y))z w v3 My Hy Hw Run)as(Drop & _).
change(room(set_locals ls(dec_clock y)))with(room y)in Drop.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in Cy,Ey;rewrite Cy,Ey in A;cbn in A.
rewrite !word_mul_n2w in A;injection A as <-.
change(room z+w2n(n2w(40*cap*2):word 64)<=room y)in Drop.
rewrite w2n_n2w in Drop;change(w2n Yy)with 2952790016 in Hi;change(dimword 64)with 18446744073709551616 in Drop.
rewrite N.mod_small in Drop by nia;nia. }
by_seq(160+grow_fee)30;[lia| |intros;by_quote].
by_drop grow_fee;[fee|].
lazymatch goal with |-Ybch ?x _[?d;?q;?e]_=>assert(G:eval x e=Some(ValWord(n2w(40*n))))end.
{ cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;unfold Ya in Ny,Ey.
repeat(destruct(decide _);try congruence);rewrite Ny,Ey;cbn;rewrite word_mul_n2w;reflexivity. }
intros body2 ls2 rt2 En2.
lazymatch type of En2 with QJ.entry_call ?w _ _ _ _ _=>destruct(YcMf w _ _ _(40*n)Mz G ltac:(unfold YHd in Short;change(dimword 64)with 18446744073709551616;lia)body2 ls2 rt2 En2)as(Fl & Ca)end.
split;[exact Fl|refine(YaMK _ _ _ _ _ Ca);rewrite Z;apply N.le_refl].
Qed.
Definition upsert_fee:N:=100+(60*(YHd+1)+push_fee).
Lemma upsert_calm {F}(s:state 64 F)l n:mapped s ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w 40) ->listed s l n ->calm s(Yh guestFn_lst_upsert_idx)upsert_fee.
Proof.
intros M L E Li.
change(calm s(Dec(strlit "n")One(YkL(strlit "l")8)(Dec(strlit "p")One(YkL(strlit "l")0)(Dec(strlit "i")One(Const(n2w 0))
(Seq YRo Ybmn))))upsert_fee);unfold upsert_fee.
by_dec(90+(60*(YHd+1)+push_fee));[fee|].
intros v V _;pose proof(Ycrr s l n 8 v M L Li ltac:(lia)V)as Short.
pose proof Li as(data & cap & (D0 & Nn & _) & _).
pose proof(Yaeb s l 8 _ v L Nn V)as ->.
by_dec(80+(60*(YHd+1)+push_fee));[fee|intros v2 V2 _].
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(Yaeb _ l 0 data v2 L1 D0 V2)as ->.
by_dec(70+(60*(YHd+1)+push_fee));[fee|intros v3 V3 _].
cbn[eval]in V3;injection V3 as <-.
lazymatch goal with |-calm ?w _ _=>set(y:=w)end.
assert(I:Ya y(strlit "l")l /\Ya y(strlit "p")data /\walk_inv n l y n).
{ unfold y,Ya in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[exact L|split;[reflexivity|]].
exists 0;unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;split;[apply N.add_0_r|split;[reflexivity|split;[reflexivity|exact E]]]. }
assert(My:mapped y)by exact M;pose proof(YbgM s y l n eq_refl Li)as Ly;clearbody y;destruct I as(Lw & Py & I).
by_seq(10+60*(YHd+1))(40+push_fee);[lia| |].
- unfold YRo;refine(YaMK _ _ _ _ _(Yef5(fun u m=>walk_inv n l u m /\Ya u(strlit "p")data)remove_guard YcER 50 eq_refl _ n y(conj I Py))).
{ transitivity(10+60*(n+1));[|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
apply N.add_le_mono;[vm_compute;discriminate|apply N.mul_le_mono_r;vm_compute;discriminate]. }
intros u m w((i & Eq & Ih & Nh & Eh) & Ph)Mu G Nz;split;[by_quote|].
intros z r Run Rep;pose proof(YfgZ(dec_clock u)z data i 40 r Ih Ph Eh Run)as Case.
assert(z=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock u))as -> by(destruct r as[[]|];try discriminate Rep;[contradiction Case|exact Case]).
destruct(N.eq_dec m 0)as[->|Pm].
+ exfalso;assert(i=n)as -> by lia;exact(Nz(less_self u _ _ _ w Ih Nh G)).
+ exists(m-1);split;[lia|split;[exists(i+1);split;[lia|]|]];
unfold Ya in *;cbn[set_var set_locals locals dec_clock set_clock];rewrite !FLOOKUP_UPDATE;[split;[reflexivity|split;[exact Nh|exact Eh]]|exact Ph].
- intros q R Mq _;destruct I as(i & _ & _ & _ & Ey).
pose proof(YIJ YRo eq_refl y q _(proj1 My)R)as Fr.
assert(Mem:memory q=memory y)by exact(f_equal(@memory 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybl(strlit "l")YRo eq_refl _ _ _ R Logic.I);exact Lw).
assert(Wq:Ya q(strlit "esz")(n2w 40))by(unfold Ya;rewrite(Ybl(strlit "esz")YRo eq_refl _ _ _ R Logic.I);exact Ey).
pose proof(YbgM y q l n Mem Ly)as Lq2;clear - Mq Lq Wq Lq2.
unfold Ybmn;by_bind push_fee 25;[fee| |intros;by_quote].
intros body ls rt En;pose proof(YVC q "lst_push" _ body ls rt _ Mq En ltac:(vm_compute;reflexivity))as ->.
split;[apply YatU;vm_compute;reflexivity|].
assert(Two:Ya(set_locals ls(dec_clock q))(strlit "l")l /\Ya(set_locals ls(dec_clock q))(strlit "esz")(n2w 40)).
{ destruct En as(vs & A & Lk & _);cbn[extra.OPT_MMAP eval loc]in A;unfold Ya in Lq,Wq;rewrite Lq,Wq in A;injection A as <-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_push"))=Some[(strlit "l",One);(strlit "esz",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mq)in Lk;destruct(FLOOKUP Yi(strlit "lst_push"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_ && _)%bool in Lk;[|discriminate Lk];injection Lk as _ <- _;split;reflexivity. }
exact(push_calm(set_locals ls(dec_clock q))l n Mq(proj1 Two)(proj2 Two)(YbgM q _ l n eq_refl Lq2)).
Qed.
End QdVy.

Module QceO.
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
Import QN QT QU QaX QaJ Qkr Qa7 QiG.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM.
Import QWF QcD Qjb.
Import Qs5 QFe.

Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbd Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import Qbs Qaa QcQ QadL.
Import QS5 QdF Qo2 Qbw.
Import panSem.
Import QhO Qcg QcR Qdy QaU Qch Qax Qao QbD QG Qaf QJ Qaa.
Import Qaqr QaE0 QaZT Qag8 QaZ QpJ.
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QY.
Import QaJy QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QuL QsO QkN Qfi Qme.
Import QbmF Qdl Qea QnG QfZ.
Import QaY QcE Qap.
Import Qnr Qbc Qgk QZ QcZ Qa7.
Import QhY QaZz.
Import Qbtb QmG QgP QaWz.
Import words alignment.
Import QMH QeW.
Import Q67 QG Qaby QpX Qrw Qba Qah QQ Qaf QJ QN QT QU.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qmp Qku Ql7 QvS QwD Qkq QuC QvU QanD QCK QQn QeP Qk4 QcB QkF Qkx Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP QnM Qu4 Qju Q7Y QFJ QqT.
Import Qam5 QP6 QCk.
Import QN6.



Import QaqA QaqV Qarg QalK.
Import QAD.


Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qcj Qh8 QdI QiR QaK Qa1 Qbj Qqr Qa5 Qcy QcO Qe6 Qfg Qeo Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr Qlr QcY QaR QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qacv Qvw QZ6 QeX QlI Qcz Qjy Qoq.
Import Qy4.
Import QmO Qul QoQ Qi0 Qum.
Import BBCopy.
Import Qgj.
Import QuQ.
Import QnE Qxc Quh Qk6 QhR QiF QbE.
Import QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import QEd QazF Q6h Q7Z Qje QkL Qlv QcU Qih QMI QadT QgF Qag1.


Import QTu.
Import QLS.
Import Qax3 Qaw9 Qaws Qafj QahM QJO QpB Qtp Qb4 Qaxa Q2j QpZ Qqh QZ3 Qaz Qagm QadW QSO Qlz.
Import Q9I Q9R Qalw.
Import Q5Y QGI Qan6 Qms Qaok QiK QNW.
Import Qzg Qap8 Qarh.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw.

Import QaAW QsT Q7r QaGE.
Import QaPz.

Import Qps QXr Qasb Q7f Q8j.
Import QaFs QaB5 QaBr.
Import Qlo.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qgh.

Import Qcs.

Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QQ Qaf QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.

Import QtG Qab7.
Import QafC.
Import Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq QakK.

Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.


Import QjX QG6 Qwp QtO QL8.
Import Q1K Qaie.
Import Qd8 QeM QeZ QcG Qde Qdv.
Import Qba Qfz QbG Qfj Qa0.
Import QbH QfA Qdb QeA Qbz Qa8.
Import QdR Qda QcT.
Import Qat Qak Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QfK Qbi QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm.
Import Qdh QaaL QPr Qc1.
Import QaCd QasI QaFz QmI.

Import Qase.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaMn QaJa QgY QagF Qbd.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import QaGy Qapu.
Import QaLn QaIV.
Import Qty QaN5 QVh.


Import Qfa QgF Qbk QaU.

Import Qk2 Qcd QY.
Import Qbf Qjc QeE Qa4.

Import QaRS.
Import QbX.
Import Qc5.
Import Qd2 Qaz QjG QaL.
Import QU QaW Qc0 Qav QbR Qaj.
Import QRt.
Import QTb QeC QCp QiW.
Import QW0 Qbpw.
Import Qbpx.
Import QfE Qf9 Qrv Qbt.
Import QbU Qbw.
Import QcA.
Import Qcu Qpw Qn3 Qp3.
Import Qao QkR Qk0 Qax.
Import Qaa QvB QMi QiE QzE Qq3.
Import Qpq Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QaSy QaEZ QtE QwD Qcm QfC Qf1 QbO Qbjz Qbli Q0k.
Import Qc4 QbM QiI QdJ QdU QlC Qrg Qck QM2 QGl Qmb QJ QaN Qac Qd4 QaJ QQ QG QN QT Qaf Qab Qae Qdc Qby QdT QaS Qp5 QjW QLh.
Import Qa9 Qbb QbI QaO QaG QjO Qg6.
Import QaM7 QaOh QaGk Qapv QaeJ QOa QafC.
Import Q9R.
Import Qb7.
Import Qmu QhW Qar Qad QaQv Qbg6 QbiR.
Import QaIU Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo Qap3 Qapi QRL QaFt Qec QET Qbu7 Qbu8.
Import QaQb QbgY.
Import Qajy QbdV Qbfd QaSO Qbfe QbiQ.
Import QiK QbgX QvY Qatp Qb2 Qej QhO Qcg QbJ Qaq QZ Qan Qdj Qcs Qlj ProtectedGlobal Q5D QiO QhV.
Import Qavn QatM QaFj QajY QaIT.
Import Qa3 QakK QtG Q3X QrZ.
Import QX6 QWj QEm Qvq Qk1 Qwq QUZ Qlz Qbkt QazT.
Import QbsK.
Import Qaw QcL Qai QjC Qau QeP QaM Qtr QNy QaKb Qbda Qei Qblh Qa5k Qbc9 Qbra QkF QaGu QaD6 QtX Qagh QaI.
Import Qbah Qbai Qa2l Qbg7 Qbqk QbiS QbdW.
Import Qah Qa2o Qa0A Qaud Qa4R Qbqm.


Import QbcI Qbx4 QbBu Qav0 QvI QbEM.
Import Qag5 Qaig QbtQ QtE Qar QaG QpJ Qay3 Qk2 QaS QKS Qaz2 Qby3 Qbwe Qg6 QaD6 QapX Qbm5.

Import Qdx Qa5 QhQ QU Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QQe QQj Qav0 QbiV.
Import Qay QaH QJ QdG QaO Qag5 Qe0 Qk2 Qa9 QaI Qar QaG QMQ QaD QhU Qat QY.
Import QauO QaAu Qaud Qa7L Qbfi.
Import Qb7 QaBd Qbku Qcb QWV Qad Qau Qbb.

Import QaKb Qa2o QazT Qtr QbcI.
Import Qbms.
Import QaFc QoY QaVI Qa0E QbER QbLX Qbx5.
Import QbLY Qa7K QbBy QbQT Qyy Qav0 Qag5 QbL4.
Import QbBz QbEX.
Import Qbmv Qbvp QbFk QaZz QzT.
Import QcJ QPi QdB.
Import Qak Qkr Qqq.

Import Qu6 Qdt QA7 QAi Qmq QkY QHs Qdz Qoy.
Import QVB QSI QS9 QGy QVA Qsx Qrp.

Import QTR QfX QpK Qp0 QTQ.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9.
Import QvI QeS QfC QhQ QbP Qaw QiZ Qhp QG3 Qio QzC.
Import QqG Qcm QcA Qcu QbO Qax Qf1.
Import QzL.


Import Q65.
Import Q6l.
Import QdG Qa5.
Import QhB.
Import Qb3 QaOU.
Import Qdn QbbJ QbbK Q94 Qbo9.
Import QFk.
Import Qc2 QfZ Qav Qbc QbN.
Import Q5e Qf2 QaY Q3T.
Import QakP.

Import QUC Qals.
Import Q4D QF6 QXu Qjo QkQ Qe0 QFL QgP Qja.
Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qala QaiQ QbI.
Import QfL Qh6 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QajT QbJ QG.
Import Qg0 QiA Qzl QakA.


Import QN QaF QaJ QaX.
Import Qfe QbT QcD.
Import QWF Qo0 QTJ QakQ QTU QT4.
Import Qim QcE Qpi QUh.
Import Qe2.

Import QdK QaS QrC.

Import Q6e.
Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QQo Qgr QaA QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Q7F QamJ.
Import QaaM Qco.
Import Qag Qcv QbL Qfw Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qlm QtH Qq8.
Import Qgt.
Import Q7T.
Import QYj QnP QbJT QBT Qcr Qa3 QNM QakB QFe QgM Qat QaB.

Import Qbd Q23 Qe4 Qam QJ Qaf.
Import QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Import QaDm Qvd.
Import QaNS QaC2 Qs5 QKy Qac QaM.
Import Q9o QaDK Qmy Qsz QhU Qah QaCc Qjc Qoi Qcd QT QU Qae.
Import QV0.
Import QaL ProtectedGlobal QasJ Qc7 QeE.
Import Qcb.
Import Qi4.
Import Qaq.
Import QaO.



Import QwY QOr QTr QbW Qk2 QdL QDZ QsV QPS Qzi Qix QhX QjS QaT Qbb QZ.
Import Qbf QaR Qv9 QaG Qa9 QaI QY Qa4 Qar Qbx Qad QiI QlH Qd2 QbM QQ.
Import QXE Q3n QKs QwS QbSH.
Import QaZW Qafv Qb0Q QiJ Qh4 Q8C Qbbt QbQ0 QbVA QdVy Qb7v Qbs2.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
 
Definition add_hit:prog 64:=panLang.Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))).
Definition add_miss:prog 64:=Seq(panLang.Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)])
(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]).
Definition add_test:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))add_miss add_hit.
Definition add_store:prog 64:=Seq(panLang.Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))).
Definition add_list:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]add_store.
Definition add_slot:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")](Dec(strlit "l")One(Const(n2w 0))(Seq add_test add_list)).
Example add_body_exact:Yh guestFn_add_storage_write=
DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]
(Dec(strlit "t")One(panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w 0)]))add_slot).
Proof. vm_compute;reflexivity. Qed.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YUw(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YUw in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Ycfr k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply YfdR;[reflexivity|apply(YfdO 12);vm_compute;reflexivity|apply YccG;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->
calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]
(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YUw))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(YcKI _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee:N:=ensure_fee+(get32+(500+upsert_fee)).
Theorem add_quick s rows heap R out acc addr key idx:
Yfd X s0 s heap rows R out ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->
Ywi s acc(fun rec=>exists r,rows rec r) ->
Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
calm s(Yh guestFn_add_storage_write)add_fee.
Proof.
intros Inv M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+upsert_fee));[fee| |].
{ intros body ls rt En.
destruct(YbGe s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply YatU;vm_compute;reflexivity|].
lazymatch goal with |-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YaDS s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(YbGe s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with |-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
assert(Fz:Yl s1=Yl z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+upsert_fee));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yl z=Yl en).
{ destruct(YcGw en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry & fin & _ & Run & Fe & _ & Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yl entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less & _).
assert(R1:room fin=room z)by(change(room(Yl fin)=room(Yl z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yl entry)=room(Yl en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r & Hr) & Fr);clear B Rm.
assert(F1:Yl s1=Yl s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yl s1));rewrite F1;exact Hh).
assert(I1:Yfd X s0 s1 heap rows R out)by(apply(YrS X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows & _) & _) & (_ & _ & _ & Formed & _)).
destruct(Rows rec r Hr)as(Gr & Mr & (B32 & Row & _ & Owned) & _).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as <-.
change(Val(Word(Yv r)))with(ValWord(Yv r)).
set(s2:=set_var(strlit "t")(ValWord(Yv r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yv r)32)by exact(YaDS s1 s2 _ _ eq_refl eq_refl(YczI s1 heap r 32 M1 Row B32)).
assert(O2:Ywi s2(Yv r)(fun l=>R l 24))by(change(Ywi s1(Yv r)(fun l=>R l 24));refine(YaCd s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:Ycrs s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yv r))by(unfold Ya,s2;apply YD1).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yrf,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yrf,Os1 by discriminate;exact I).
clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yv r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+upsert_fee);[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2 & Val2);clear En2 Bd2.
lazymatch goal with |-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YD1).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yrf by exact Nk;reflexivity).
clearbody s3;by_dec(230+upsert_fee);[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as <-.
lazymatch goal with |-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yl s4=Yl s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yl s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite Yrf by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YD1).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+upsert_fee);[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(YcKI _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24 /\Yl u=Yl s4 /\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w & -> & Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less & _);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_ : bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as <-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YD1]]. }
destruct Got as(lw & Rl & Fu & Lu);clear Eu Ru.
unfold add_list;by_bind upsert_fee 100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(YVC u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YatU;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data & used & slots & Form).
pose proof E5 as(vs & A5 & Lk & _);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as <-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_ && _)%bool in Lk;[|discriminate Lk];injection Lk as _ <- _.
lazymatch goal with |-calm ?w _ _=>refine(upsert_calm w lw used Mu eq_refl eq_refl _)end.
refine(YbgM s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
Eval vm_compute in add_fee.
End QceO.

Module QcoI.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.
Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.
Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.
Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.

Import Q6e.
Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.
Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.
Import Qb0Q QnP QpL QnS QbJT Qa3 QwY Qzi Qix QyA Qg0.
Import QBT QQ Qac QJ QN QT.
Import Qax Qafv QpJ QhO Qao Qcr Qab.
Import list.
Import alist.
Import panSem.
Import QhO Qcg QcR Qdy QaU Qch Qax Qao QbD QG Qaf QJ Qaa.
Import Qaqr QaE0 QaZT Qag8 QaZ QpJ.
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QY.
Import QaJy QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QuL QsO QkN Qfi Qme.
Import QbmF Qdl Qea QnG QfZ.
Import QaY QcE Qap.
Import Qnr Qbc Qgk QZ QcZ Qa7.
Import QhY QaZz.
Import Qbtb QmG QgP QaWz.
Import words alignment.
Import QMH QeW.
Import Q67 QG Qaby QpX Qrw Qba Qah QQ Qaf QJ QN QT QU.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qmp Qku Ql7 QvS QwD Qkq QuC QvU QanD QCK QQn QeP Qk4 QcB QkF Qkx Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP QnM Qu4 Qju Q7Y QFJ QqT.
Import Qam5 QP6 QCk.
Import QN6.



Import QaqA QaqV Qarg QalK.
Import QAD.


Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qcj Qh8 QdI QiR QaK Qa1 Qbj Qqr Qa5 Qcy QcO Qe6 Qfg Qeo Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr Qlr QcY QaR QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qacv Qvw QZ6 QeX QlI Qcz Qjy Qoq.
Import Qy4.
Import QmO Qul QoQ Qi0 Qum.
Import BBCopy.
Import Qgj.
Import QuQ.
Import QnE Qxc Quh Qk6 QhR QiF QbE.
Import QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import QEd QazF Q6h Q7Z Qje QkL Qlv QcU Qih QMI QadT QgF Qag1.


Import QTu.
Import QLS.
Import Qax3 Qaw9 Qaws Qafj QahM QJO QpB Qtp Qb4 Qaxa Q2j QpZ Qqh QZ3 Qaz Qagm QadW QSO Qlz.
Import Q9I Q9R Qalw.
Import Q5Y QGI Qan6 Qms Qaok QiK QNW.
Import Qzg Qap8 Qarh.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw.

Import QaAW QsT Q7r QaGE.
Import QaPz.

Import Qps QXr Qasb Q7f Q8j.
Import QaFs QaB5 QaBr.
Import Qlo.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qgh.

Import Qcs.

Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QQ Qaf QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.

Import QtG Qab7.
Import QafC.
Import Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq QakK.

Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.


Import QjX QG6 Qwp QtO QL8.
Import Q1K Qaie.
Import Qd8 QeM QeZ QcG Qde Qdv.
Import Qba Qfz QbG Qfj Qa0.
Import QbH QfA Qdb QeA Qbz Qa8.
Import QdR Qda QcT.
Import Qat Qak Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QfK Qbi QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm.
Import Qdh QaaL QPr Qc1.
Import QaCd QasI QaFz QmI.

Import Qase.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaMn QaJa QgY QagF Qbd.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import QaGy Qapu.
Import QaLn QaIV.
Import Qty QaN5 QVh.


Import Qfa QgF Qbk QaU.

Import Qk2 Qcd QY.
Import Qbf Qjc QeE Qa4.

Import QaRS.
Import QbX.
Import Qc5.
Import Qd2 Qaz QjG QaL.
Import QU QaW Qc0 Qav QbR Qaj.
Import QRt.
Import QTb QeC QCp QiW.
Import QW0 Qbpw.
Import Qbpx.
Import QfE Qf9 Qrv Qbt.
Import QbU Qbw.
Import QcA.
Import Qcu Qpw Qn3 Qp3.
Import Qao QkR Qk0 Qax.
Import Qaa QvB QMi QiE QzE Qq3.
Import Qpq Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QaSy QaEZ QtE QwD Qcm QfC Qf1 QbO Qbjz Qbli Q0k.
Import Qc4 QbM QiI QdJ QdU QlC Qrg Qck QM2 QGl Qmb QJ QaN Qac Qd4 QaJ QQ QG QN QT Qaf Qab Qae Qdc Qby QdT QaS Qp5 QjW QLh.
Import Qa9 Qbb QbI QaO QaG QjO Qg6.
Import QaM7 QaOh QaGk Qapv QaeJ QOa QafC.
Import Q9R.
Import Qb7.
Import Qmu QhW Qar Qad QaQv Qbg6 QbiR.
Import QaIU Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo Qap3 Qapi QRL QaFt Qec QET Qbu7 Qbu8.
Import QaQb QbgY.
Import Qajy QbdV Qbfd QaSO Qbfe QbiQ.
Import QiK QbgX QvY Qatp Qb2 Qej QhO Qcg QbJ Qaq QZ Qan Qdj Qcs Qlj ProtectedGlobal Q5D QiO QhV.
Import Qavn QatM QaFj QajY QaIT.
Import Qa3 QakK QtG Q3X QrZ.
Import QX6 QWj QEm Qvq Qk1 Qwq QUZ Qlz Qbkt QazT.
Import QbsK.
Import Qaw QcL Qai QjC Qau QeP QaM Qtr QNy QaKb Qbda Qei Qblh Qa5k Qbc9 Qbra QkF QaGu QaD6 QtX Qagh QaI.
Import Qbah Qbai Qa2l Qbg7 Qbqk QbiS QbdW.
Import Qah Qa2o Qa0A Qaud Qa4R Qbqm.


Import QbcI Qbx4 QbBu Qav0 QvI QbEM.
Import Qag5 Qaig QbtQ QtE Qar QaG QpJ Qay3 Qk2 QaS QKS Qaz2 Qby3 Qbwe Qg6 QaD6 QapX Qbm5.

Import Qdx Qa5 QhQ QU Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QQe QQj Qav0 QbiV.
Import Qay QaH QJ QdG QaO Qag5 Qe0 Qk2 Qa9 QaI Qar QaG QMQ QaD QhU Qat QY.
Import QauO QaAu Qaud Qa7L Qbfi.
Import Qb7 QaBd Qbku Qcb QWV Qad Qau Qbb.

Import QaKb Qa2o QazT Qtr QbcI.
Import Qbms.
Import QaFc QoY QaVI Qa0E QbER QbLX Qbx5.
Import QbLY Qa7K QbBy QbQT Qd0 Qyy Qav0 Qag5 QbL4.
Import QbBz QbEX QnD QVm Qja QgP QFL.
Import Qbmv Qbvp QbFk QaZz QzT.
Import QbN.
Import QcE Qf2 QaY.
Import QmM.

Import Qpi.
Import Qa0 Qb6 Qu6 Qdt QmE QA7 QAi Qmq QkY QHs Qdz Qoy.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.

Import QTR QfX QpK Qp0 QTQ.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QhQ QbP Qaw QiZ Qhp QG3 Qio QzC.
Import QqG Qcm QcA Qcu QbO Qax Qf1.
Import QzL.

Import QbL.
Import Q65.
Import Q6l QxH.
Import QaH QdG Qa5 Qay.
Import QhB.
Import Qb3 Q3T Q5e QaOU.
Import Qdn QbbJ QbbK Qbo9.
Import QFk.
Import QYj QnP QbJT QBT Qcr Qa3 QNM QakB QgM.


Import QaP Qdr QapV.
Import Qazj QM0.
Import QaHT Q21.
Import QaDm Qvd.
Import QaNS QaC2 QKy QaM.
Import Q9o QaDK Qmy Qsz QhU QaCc Qjc Qoi Qcd.
Import QV0.
Import ProtectedGlobal QasJ Qc7 QeE.
Import Qcb.
Import Qi4.





Import QwY QOr QTr QbW Qk2 QdL QDZ QsV QPS Qzi Qix QhX QjS QaT Qbb.
Import Qbf QaR Qv9 QaG Qa9 Qa4 Qar Qbx QiI QlH Qd2 QbM.
Import QXE Q3n QKs QbSH.
Import QN QT QU QaX QaJ Qa7 QiG.
Import QIJ Qbc QnG Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB.
Import QwR.
Import QQq QrA Qg0.
Import QDS.
Import Qti QO7 Qac.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ.
Import Qab QUT QPj Qr1 QXW Qew Qah.
Import QxM.
Import QWF QcD Qjb.
Import Qs5 QFe.
Import Qc2.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbd Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import Qbs Qaa QcQ QadL.
Import QS5 QdF Qo2 Qbw.
Import QaZW Qb0Q QiJ Qh4 Q8C QbVA.
Import Qafv QwS Qbap QbcO Qbs2 Qb7v QceO Qbbt QbQ0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate source_work.
 
Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Lemma index_at_entry y:mapped y ->Yayl y ->calm y(Yh guestFn_idx_start_storage)Ya46.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & buf & cell & dir & floor & packet & bytes & msg & fence & first & owns & X & Ts & Pr & K & Fit).
destruct Ts as(RS & _).
pose proof RS as((h1 & old & fresh & warm & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Old & Fresh & _ & (Rdy & _) & _) &
hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & (_ & ix & Name & Size & (Ready & _))) & _).
assert(h1=hp)as ->by(unfold Yo in H,H1;rewrite H in H1;injection H1 as ->;reflexivity).
refine(YezI y hp ix buf M K Fit Name Ready Size _).
destruct(Pr hp old fresh ix H Old Fresh(fun r I=>proj1(Rdy r(List.in_or_app _ _ _(or_introl I))))Name Ready)as(_ & _ & Ap).
intros b k Seg;pose proof(Ap buf 64 b k(conj eq_refl eq_refl)Seg)as Q;unfold YS in *;tauto.
Qed.
Lemma remove_at_entry start z y:mapped start ->reached QG.entry_call start YbX z ->reached YbX z(Yh guestFn_remove_storage_write)y ->
Yayl y ->calm y(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros M0 Rz Ry(bs & pl & rows & n & bo & arr & tx & log & buf & cell & dir & floor & packet & bytes & msg & fence & first & owns & X & Ts & Pr & K & Fit).
destruct(YcyJ start z y(proj1 M0)Rz Ry)as(_ & addr & slot & idx & _ & _ & _ & A & S & I & _).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS & _).
pose proof RS as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & src & R & Before & AI & _) & _)) & _).
destruct AI as(Acc & _ & AS).
exact(remove_quick X origin y src hp R packet dir addr slot idx Before M Acc(YdTi y hp dir _ _ M AS)(YaSZ y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry start z y:mapped start ->reached QG.entry_call start YbX z ->reached YbX z(Yh guestFn_add_storage_write)y ->
Yayl y ->calm y(Yh guestFn_add_storage_write)add_fee.
Proof.
intros M0 Rz Ry(bs & pl & rows & n & bo & arr & tx & log & buf & cell & dir & floor & packet & bytes & msg & fence & first & owns & X & Ts & Pr & K & Fit).
destruct(YaS4 start z y(proj1 M0)Rz Ry)as(_ & addr & slot & idx & nv & _ & _ & _ & A & S & I & _).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS & _).
pose proof RS as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & src & R & Before & AI & _) & _)) & _).
destruct AI as(Acc & _ & AS).
intros M' Hh;exact(add_quick X origin y src hp R packet dir addr slot idx Before M Hh Acc(YdTi y hp dir _ _ M AS)(YaSZ y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End QcoI.

Module Qbov.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Import Qbyb QiJ Qws QaRt.

Import Qa0F QaOU Qbbw QbkJ.
Local Opaque evaluate Yi guestAst.
 
Definition scan_byte:N:=120000000000000000.
Definition scan_base:N:=Eval vm_compute in YaLu 0 0.
Lemma scan_unit:YI outer_loop+(economical_price+row_cost Ya9u 1747626)<=scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma scan_affine n:YaLu(economical_price+row_cost Ya9u 1747626)n<=scan_base+scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n scan_unit)as H.
change scan_base with(YaLu 0 0).
rewrite N.mul_assoc;unfold YaLu;rewrite N.mul_0_r.
revert H;generalize((YI outer_loop+(economical_price+row_cost Ya9u 1747626))*n).
generalize(scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_delta {F} C(sys z:state 64 F)d:
mapped z ->has_heap z ->YaOW z ->outer_delta sys z ->
room sys<=room z+d ->
Ych C YbX z Yi1 economical_price ->
normal_paid C YbX z Yi1 Ya9u ->
Yga C z YbX(scan_base+scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite(proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite(proj2 Cell)in Y;injection Y as <-.
refine(Yacf C z _ _ _(Yd1H C z(economical_price+row_cost Ya9u 1747626)tx out m M H(Yb9Q C economical_price YbX z Ya9u 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply scan_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qbov.

Module QcAA.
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
Import QN QT QU QaX QaJ Qkr Qa7 QiG.
Import Qqq QIJ Qat QQ Qad Qae QfZ Qbc QnG QZ Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB QaL QfB.
Import QrJ QwR.
Import QQq QrA Qg0.
Import QDS QaF Qak QY.
Import Qti QO7 QJ Qbs Qac.
Import alignment.
Import Parameters.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ QQ.
Import Qab Qaa Qaf QUT QPj Qr1 QXW QS5 Qew Qah.
Import list.
Import QxM.
Import QWF QcD Qjb.
Import Qs5 QFe.

Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY.
Import Q3T QaP Qac QmM Qd3.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbd Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import Qbs Qaa QcQ QadL.
Import QS5 QdF Qo2 Qbw.
Import panSem.
Import QhO Qcg QcR Qdy QaU Qch Qax Qao QbD QG Qaf QJ Qaa.
Import Qaqr QaE0 QaZT Qag8 QaZ QpJ.
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QY.
Import QaJy QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QuL QsO QkN Qfi Qme.
Import QbmF Qdl Qea QnG QfZ.
Import QaY QcE Qap.
Import Qnr Qbc Qgk QZ QcZ Qa7.
Import QhY QaZz.
Import Qbtb QmG QgP QaWz.
Import words alignment.
Import QMH QeW.
Import Q67 QG Qaby QpX Qrw Qba Qah QQ Qaf QJ QN QT QU.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import alist.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import SourceSemantics.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qmp Qku Ql7 QvS QwD Qkq QuC QvU QanD QCK QQn QeP Qk4 QcB QkF Qkx Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP QnM Qu4 Qju Q7Y QFJ QqT.
Import Qam5 QP6 QCk.
Import QN6.



Import QaqA QaqV Qarg QalK.
Import QAD.


Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qcj Qh8 QdI QiR QaK Qa1 Qbj Qqr Qa5 Qcy QcO Qe6 Qfg Qeo Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr Qlr QcY QaR QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qacv Qvw QZ6 QeX QlI Qcz Qjy Qoq.
Import Qy4.
Import QmO Qul QoQ Qi0 Qum.
Import BBCopy.
Import Qgj.
Import QuQ.
Import QnE Qxc Quh Qk6 QhR QiF QbE.
Import QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import QEd QazF Q6h Q7Z Qje QkL Qlv QcU Qih QMI QadT QgF Qag1.


Import QTu.
Import QLS.
Import Qax3 Qaw9 Qaws Qafj QahM QJO QpB Qtp Qb4 Qaxa Q2j QpZ Qqh QZ3 Qaz Qagm QadW QSO Qlz.
Import Q9I Q9R Qalw.
Import Q5Y QGI Qan6 Qms Qaok QiK QNW.
Import Qzg Qap8 Qarh.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw.

Import QaAW QsT Q7r QaGE.
Import QaPz.

Import Qps QXr Qasb Q7f Q8j.
Import QaFs QaB5 QaBr.
Import Qlo.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qgh.

Import Qcs.

Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QQ Qaf QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.

Import QtG Qab7.
Import QafC.
Import Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq QakK.

Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.


Import QjX QG6 Qwp QtO QL8.
Import Q1K Qaie.
Import Qd8 QeM QeZ QcG Qde Qdv.
Import Qba Qfz QbG Qfj Qa0.
Import QbH QfA Qdb QeA Qbz Qa8.
Import QdR Qda QcT.
Import Qat Qak Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QfK Qbi QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm.
Import Qdh QaaL QPr Qc1.
Import QaCd QasI QaFz QmI.

Import Qase.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaMn QaJa QgY QagF Qbd.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import QaGy Qapu.
Import QaLn QaIV.
Import Qty QaN5 QVh.


Import Qfa QgF Qbk QaU.

Import Qk2 Qcd QY.
Import Qbf Qjc QeE Qa4.

Import QaRS.
Import QbX.
Import Qc5.
Import Qd2 Qaz QjG QaL.
Import QU QaW Qc0 Qav QbR Qaj.
Import QRt.
Import QTb QeC QCp QiW.
Import QW0 Qbpw.
Import Qbpx.
Import QfE Qf9 Qrv Qbt.
Import QbU Qbw.
Import QcA.
Import Qcu Qpw Qn3 Qp3.
Import Qao QkR Qk0 Qax.
Import Qaa QvB QMi QiE QzE Qq3.
Import Qpq Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QaSy QaEZ QtE QwD Qcm QfC Qf1 QbO Qbjz Qbli Q0k.
Import Qc4 QbM QiI QdJ QdU QlC Qrg Qck QM2 QGl Qmb QJ QaN Qac Qd4 QaJ QQ QG QN QT Qaf Qab Qae Qdc Qby QdT QaS Qp5 QjW QLh.
Import Qa9 Qbb QbI QaO QaG QjO Qg6.
Import QaM7 QaOh QaGk Qapv QaeJ QOa QafC.
Import Q9R.
Import Qb7.
Import Qmu QhW Qar Qad QaQv Qbg6 QbiR.
Import QaIU Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo Qap3 Qapi QRL QaFt Qec QET Qbu7 Qbu8.
Import QaQb QbgY.
Import Qajy QbdV Qbfd QaSO Qbfe QbiQ.
Import QiK QbgX QvY Qatp Qb2 Qej QhO Qcg QbJ Qaq QZ Qan Qdj Qcs Qlj ProtectedGlobal Q5D QiO QhV.
Import Qavn QatM QaFj QajY QaIT.
Import Qa3 QakK QtG Q3X QrZ.
Import QX6 QWj QEm Qvq Qk1 Qwq QUZ Qlz Qbkt QazT.
Import QbsK.
Import Qaw QcL Qai QjC Qau QeP QaM Qtr QNy QaKb Qbda Qei Qblh Qa5k Qbc9 Qbra QkF QaGu QaD6 QtX Qagh QaI.
Import Qbah Qbai Qa2l Qbg7 Qbqk QbiS QbdW.
Import Qah Qa2o Qa0A Qaud Qa4R Qbqm.


Import QbcI Qbx4 QbBu Qav0 QvI QbEM.
Import Qag5 Qaig QbtQ QtE Qar QaG QpJ Qay3 Qk2 QaS QKS Qaz2 Qby3 Qbwe Qg6 QaD6 QapX Qbm5.

Import Qdx Qa5 QhQ QU Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QQe QQj Qav0 QbiV.
Import Qay QaH QJ QdG QaO Qag5 Qe0 Qk2 Qa9 QaI Qar QaG QMQ QaD QhU Qat QY.
Import QauO QaAu Qaud Qa7L Qbfi.
Import Qb7 QaBd Qbku Qcb QWV Qad Qau Qbb.

Import QaKb Qa2o QazT Qtr QbcI.
Import Qbms.
Import QaFc QoY QaVI Qa0E QbER QbLX Qbx5.
Import QbLY Qa7K QbBy QbQT Qyy Qav0 Qag5 QbL4.
Import QbBz QbEX.
Import Qbmv Qbvp QbFk QaZz QzT.
Import QcJ QPi QdB.
Import Qak Qkr Qqq.

Import Qu6 Qdt QA7 QAi Qmq QkY QHs Qdz Qoy.
Import QVB QSI QS9 QGy QVA Qsx Qrp.

Import QTR QfX QpK Qp0 QTQ.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9.
Import QvI QeS QfC QhQ QbP Qaw QiZ Qhp QG3 Qio QzC.
Import QqG Qcm QcA Qcu QbO Qax Qf1.
Import QzL.


Import Q65.
Import Q6l.
Import QdG Qa5.
Import QhB.
Import Qb3 QaOU.
Import Qdn QbbJ QbbK Q94 Qbo9.
Import QFk.
Import Qc2 QfZ Qav Qbc QbN.
Import Q5e Qf2 QaY Q3T.
Import QakP.

Import QUC Qals.
Import Q4D QF6 QXu Qjo QkQ Qe0 QFL QgP Qja.
Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qala QaiQ QbI.
Import QfL Qh6 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QajT QbJ QG.
Import Qg0 QiA Qzl QakA.


Import QN QaF QaJ QaX.
Import Qfe QbT QcD.
Import QWF Qo0 QTJ QakQ QTU QT4.
Import Qim QcE Qpi QUh.
Import Qe2.

Import QdK QaS QrC.

Import Q6e.
Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QQo Qgr QaA QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Q7F QamJ.
Import QaaM Qco.
Import Qag Qcv QbL Qfw Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qlm QtH Qq8.
Import Qgt.
Import Q7T.
Import QYj QnP QbJT QBT Qcr Qa3 QNM QakB QFe QgM Qat QaB.

Import Qbd Q23 Qe4 Qam QJ Qaf.
Import QaP Qdr Qbw QapV.
Import Qazj QM0 Qbs Qab.
Import QaHT Qew QdF Q21.
Import QaDm Qvd.
Import QaNS QaC2 Qs5 QKy Qac QaM.
Import Q9o QaDK Qmy Qsz QhU Qah QaCc Qjc Qoi Qcd QT QU Qae.
Import QV0.
Import QaL ProtectedGlobal QasJ Qc7 QeE.
Import Qcb.
Import Qi4.
Import Qaq.
Import QaO.



Import QwY QOr QTr QbW Qk2 QdL QDZ QsV QPS Qzi Qix QhX QjS QaT Qbb QZ.
Import Qbf QaR Qv9 QaG Qa9 QaI QY Qa4 Qar Qbx Qad QiI QlH Qd2 QbM QQ.
Import QXE Q3n QKs QwS QbSH.
Import QaZW Qafv Qb0Q QiJ Qh4 Q8C Qbbt QbQ0 QbVA Qces Qbs2.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate source_work.
 
Definition add_hit:prog 64:=panLang.Assign Local(strlit "l")(RField 1(Var Local(strlit "m"))).
Definition add_miss:prog 64:=Seq(panLang.Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")[Const(n2w 40);Const(n2w 2)])
(panLang.Call(Some(None,None))(strlit "htab_set")[Var Local(strlit "t");Var Local(strlit "slot");Var Local(strlit "l")]).
Definition add_test:prog 64:=If(Cmp Equal(RField 0(Var Local(strlit "m")))(Const(n2w 0)))add_miss add_hit.
Definition add_store:prog 64:=Seq(panLang.Store(Op asm.Add[Var Local(strlit "e");Const(n2w 8)])(Var Local(strlit "new_value")))(panLang.Return(Const(n2w 0))).
Definition add_list:prog 64:=DecCall(strlit "e")One(strlit "lst_upsert_idx")[Var Local(strlit "l");Const(n2w 40);Var Local(strlit "idx")]add_store.
Definition add_slot:prog 64:=DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Local(strlit "t");Var Local(strlit "slot")](Dec(strlit "l")One(Const(n2w 0))(Seq add_test add_list)).
Example add_body_exact:Yh guestFn_add_storage_write=
DecCall(strlit "ad")One(strlit "bal_ensure_account")[Var Local(strlit "addr")]
(Dec(strlit "t")One(panLang.Load One(Op asm.Add[Var Local(strlit "ad");Const(n2w 0)]))add_slot).
Proof. vm_compute;reflexivity. Qed.
Section Add.
Context {F:Type}(X:word 64->N->Prop)(s0:state 64 F).
Implicit Type s:state 64 F.
Lemma ensure_takes:@takes F YUw(40+0).
Proof.
change 40 with(w2n(n2w 40:word 64))at 1.
let q:=eval vm_compute in YUw in lazymatch q with DecCall ?k ?h _[panLang.Const _]?b=>exact(Ycfr k h(n2w 40)b ltac:(vm_compute;reflexivity))end.
Qed.
Lemma miss_takes:@takes F add_miss(24+0).
Proof.
unfold add_miss;apply YfdR;[reflexivity|apply(YfdO 12);vm_compute;reflexivity|apply YccG;vm_compute;reflexivity].
Qed.
Definition ensure_fee:N:=get20+200.
Lemma ensure_calm s acc addr:mapped s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->Ya s(strlit "addr")addr ->ripe s acc 20 ->
calm s(Yh guestFn_bal_ensure_account)ensure_fee.
Proof.
intros M Acc A Ra.
change(calm s(DecCall(strlit "m")(Comb[One;One])(strlit "htab_get")[Var Global(strlit "bal_accounts");Var Local(strlit "addr")]
(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "m")))(Const(n2w 0)))(panLang.Return(RField 1(Var Local(strlit "m"))))panLang.Skip)YUw))ensure_fee).
unfold ensure_fee;by_bind get20 100;[fee| |].
- refine(get_calm s _ acc(ValWord addr)20 get20 M _ Ra(fun x=>quick20 x acc)).
cbn[extra.OPT_MMAP eval];rewrite Acc,A;reflexivity.
- intros b2 ls2 rt2 v2 z _ _ _ _.
by_seq 50 0;[lia|by_quote|intros;exact(YcKI _ _ _ _ ensure_takes eq_refl)].
Qed.
Definition add_fee:N:=ensure_fee+(get32+(500+upsert_fee)).
Theorem add_quick s rows heap R out acc addr key idx:
Yfd X s0 s heap rows R out ->mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord acc) ->ripe s acc 20 ->
Ywi s acc(fun rec=>exists r,rows rec r) ->
Ya s(strlit "addr")addr ->Ya s(strlit "slot")key ->FLOOKUP(locals s)(strlit "idx")=Some(ValWord idx) ->
calm s(Yh guestFn_add_storage_write)add_fee.
Proof.
intros Inv M Hh Acc Ra Outer A K I;rewrite add_body_exact;unfold add_fee.
by_bind ensure_fee(400+(get32+upsert_fee));[fee| |].
{ intros body ls rt En.
destruct(YbGe s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
split;[apply YatU;vm_compute;reflexivity|].
lazymatch goal with |-calm ?w _ _=>exact(ensure_calm w acc addr M Acc eq_refl(YaDS s w acc 20 eq_refl eq_refl Ra))end. }
intros body ls rt v z En B Mz Rm.
destruct(YbGe s _ _ body ls rt[ValWord addr][(strlit "addr",One)](Yh guestFn_bal_ensure_account)One M En)as(-> & ->).
{ cbn[extra.OPT_MMAP eval];rewrite A;reflexivity. }
{ vm_compute;reflexivity. }
clear En;lazymatch goal with |-calm ?w _ _=>set(s1:=w)end.
assert(Ms:FLOOKUP(locals s1)(strlit "ad")=Some v)by(unfold s1;apply YD1).
assert(Os1:forall k,k<>strlit "ad" ->FLOOKUP(locals s1)k=FLOOKUP(locals s)k)by(intros k Nk;unfold s1;rewrite Yrf by exact Nk;reflexivity).
assert(Fz:Yl s1=Yl z)by reflexivity.
assert(M1:mapped s1)by exact Mz.
clearbody s1.
by_dec(300+(get32+upsert_fee));[fee|].
intros vt Vt _;cbn[eval extra.OPT_MMAP]in Vt;rewrite Ms in Vt;destruct v as[[rec]|vs'|nm fs];cbn in Vt;try discriminate Vt.
rewrite !(proj1 WORD_ADD_0)in Vt.
lazymatch type of B with evaluate(_,?y)=_=>set(en:=y)in B end.
assert(Hit:(exists r,rows rec r) /\Yl z=Yl en).
{ destruct(YcGw en z acc addr rec(fun rec=>exists r,rows rec r)M Acc eq_refl Outer B)as[Hit|(entry & fin & _ & Run & Fe & _ & Ft)];[exact Hit|exfalso].
assert(Me:mapped entry)by(change(mapped(Yl entry));rewrite Fe;exact M).
assert(He:has_heap entry)by(change(has_heap(Yl entry));rewrite Fe;exact Hh).
destruct(ensure_takes entry fin _ Me He Run eq_refl)as(Less & _).
assert(R1:room fin=room z)by(change(room(Yl fin)=room(Yl z));rewrite Ft;reflexivity).
assert(R2:room entry=room s)by(change(room(Yl entry)=room(Yl en));rewrite Fe;reflexivity).
lia. }
destruct Hit as((r & Hr) & Fr);clear B Rm.
assert(F1:Yl s1=Yl s)by(rewrite Fz,Fr;reflexivity);clear Fz Fr Mz;clearbody en;clear en z.
assert(H1:has_heap s1)by(change(has_heap(Yl s1));rewrite F1;exact Hh).
assert(I1:Yfd X s0 s1 heap rows R out)by(apply(YrS X s0 s);[exact F1|exact Inv]).
pose proof I1 as(((Rows & _) & _) & (_ & _ & _ & Formed & _)).
destruct(Rows rec r Hr)as(Gr & Mr & (B32 & Row & _ & Owned) & _).
destruct(classical_dec _)in Vt;[|discriminate Vt].
rewrite Gr in Vt;injection Vt as <-.
change(Val(Word(Yv r)))with(ValWord(Yv r)).
set(s2:=set_var(strlit "t")(ValWord(Yv r))s1).
assert(M2:mapped s2)by exact M1.
assert(H2:has_heap s2)by exact H1.
assert(R2:ripe s2(Yv r)32)by exact(YaDS s1 s2 _ _ eq_refl eq_refl(YczI s1 heap r 32 M1 Row B32)).
assert(O2:Ywi s2(Yv r)(fun l=>R l 24))by(change(Ywi s1(Yv r)(fun l=>R l 24));refine(YaCd s1 heap r(n2w 32*n2w 8)%w _ _ Row Owned);rewrite B32;reflexivity).
assert(L2:Ycrs s2 out R)by exact Formed.
assert(T2:Ya s2(strlit "t")(Yv r))by(unfold Ya,s2;apply YD1).
assert(K2:Ya s2(strlit "slot")key)by(unfold Ya,s2;rewrite Yrf,Os1 by discriminate;exact K).
assert(I2':FLOOKUP(locals s2)(strlit "idx")=Some(ValWord idx))by(unfold s2;rewrite Yrf,Os1 by discriminate;exact I).
clearbody s2;unfold add_slot.
assert(Args2:extra.OPT_MMAP(eval s2)[Var Local(strlit "t");Var Local(strlit "slot")]=Some[ValWord(Yv r);ValWord key])by(cbn[extra.OPT_MMAP eval];rewrite T2,K2;reflexivity).
by_bind get32(250+upsert_fee);[fee|exact(get_calm s2 _ _ _ 32 get32 M2 Args2 R2(fun x=>quick32 x _))|].
intros body2 ls2 rt2 v2 z2 En2 Bd2 Mz2 _.
destruct(get_result s2 _ _ key _ body2 ls2 rt2 v2 z2 M2 Args2 En2 Bd2 O2)as(Fr2 & Val2);clear En2 Bd2.
lazymatch goal with |-calm ?w _ _=>set(s3:=w)end.
assert(F3:Yl s3=Yl s2)by exact Fr2.
assert(M3:mapped s3)by exact Mz2.
assert(Ss:FLOOKUP(locals s3)(strlit "m")=Some v2)by(unfold s3;apply YD1).
assert(Os3:forall k,k<>strlit "m" ->FLOOKUP(locals s3)k=FLOOKUP(locals s2)k)by(intros k Nk;unfold s3;rewrite Yrf by exact Nk;reflexivity).
clearbody s3;by_dec(230+upsert_fee);[fee|].
intros v0 V0 _;cbn[eval]in V0;injection V0 as <-.
lazymatch goal with |-calm ?w _ _=>set(s4:=w)end.
assert(F4:Yl s4=Yl s2)by exact F3.
assert(M4:mapped s4)by exact M3.
assert(H4:has_heap s4)by(change(has_heap(Yl s4));rewrite F4;exact H2).
assert(S4:FLOOKUP(locals s4)(strlit "m")=Some v2)by(unfold s4;rewrite Yrf by discriminate;exact Ss).
assert(W4:FLOOKUP(locals s4)(strlit "l")=Some(ValWord(n2w 0)))by(unfold s4;apply YD1).
clearbody s4;clear s3 F3 M3 Ss Os3.
by_seq 30(190+upsert_fee);[lia| |].
{ unfold add_test;by_if 0 10;[fee|intros _ _ _;exact(YcKI _ _ _ _ miss_takes eq_refl)|intros _;unfold add_hit;by_quote]. }
intros u Eu Mu Ru.
assert(Got:exists lw,R lw 24 /\Yl u=Yl s4 /\Ya u(strlit "l")lw).
{ unfold add_test in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body]in Eu.
destruct Val2 as[->|(w & -> & Own2)].
- exfalso;cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
lazymatch type of Eu with evaluate _=_=>idtac|_=>vm_compute(bool_decide _)in Eu end.
destruct(miss_takes s4 u None M4 H4 Eu eq_refl)as(Less & _);lia.
- cbn[eval]in Eu;rewrite S4 in Eu;cbn in Eu.
unfold add_hit in Eu;rewrite evaluate_eqn in Eu;cbn[evaluate_body eval]in Eu;rewrite S4 in Eu;cbn in Eu.
destruct(_ : bool)eqn:Vd in Eu;[|discriminate Eu];injection Eu as <-.
unfold is_valid_value in Vd;cbn in Vd;rewrite W4 in Vd;apply bool_decide_spec in Vd.
destruct w as[[lw]|vs''|nm fs];try discriminate Vd.
exists lw;split;[exact(Own2 lw eq_refl)|split;[reflexivity|unfold Ya;apply YD1]]. }
destruct Got as(lw & Rl & Fu & Lu);clear Eu Ru.
unfold add_list;by_bind upsert_fee 100;[fee| |intros;unfold add_store;by_quote].
intros b5 l5 r5 E5;pose proof(YVC u "lst_upsert_idx" _ b5 l5 r5 _ Mu E5 ltac:(vm_compute;reflexivity))as ->.
split;[apply YatU;vm_compute;reflexivity|].
destruct(L2 lw Rl)as(data & used & slots & Form).
pose proof E5 as(vs & A5 & Lk & _);cbn[extra.OPT_MMAP eval]in A5;unfold Ya in Lu;rewrite Lu in A5.
destruct(FLOOKUP(locals u)(strlit "idx"))as[iv|];[|discriminate A5];injection A5 as <-.
assert(Dp:option_map(fun d=>fst d)(FLOOKUP Yi(strlit "lst_upsert_idx"))=Some[(strlit "l",One);(strlit "esz",One);(strlit "idx",One)])by(vm_compute;reflexivity).
unfold lookup_code in Lk;rewrite(proj1 Mu)in Lk;destruct(FLOOKUP Yi(strlit "lst_upsert_idx"))as[[ps[b0 r0]]|];[|discriminate Dp];cbn in Dp;injection Dp as ->.
destruct(_ && _)%bool in Lk;[|discriminate Lk];injection Lk as _ <- _.
lazymatch goal with |-calm ?w _ _=>refine(upsert_calm w lw used Mu eq_refl eq_refl _)end.
refine(YbgM s2 _ lw used _(formed_listed s2 out lw data used slots Form)).
exact(f_equal(@memory 64 F)(eq_trans Fu F4)).
Qed.
End Add.
Eval vm_compute in add_fee.
End QcAA.

Module QcRo.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.
Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.
Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.
Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.

Import Q6e.
Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.
Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.
Import Qb0Q QnP QpL QnS QbJT Qa3 QwY Qzi Qix QyA Qg0.
Import QBT QQ Qac QJ QN QT.
Import Qax Qafv QpJ QhO Qao Qcr Qab.
Import list.
Import alist.
Import panSem.
Import QhO Qcg QcR Qdy QaU Qch Qax Qao QbD QG Qaf QJ Qaa.
Import Qaqr QaE0 QaZT Qag8 QaZ QpJ.
Import Qa0 QZn Qb3 Qdn QQ QfX Qay QaH QT QU Qrp Qu6 QaC QN QXz QaJ Qdx.
Import Qex QGK QtJ Qa5 QaX Qdz.
Import QaGq QDq Qbd.
Import QvE QsR QayG Qc9 Qds Qad QaI Qat QaF QaP Qac.
Import QX4 QnO Qae Qak Qgn QY.
Import QaJy QmM QaoU Qb6 QmE QhQ QdG.
Import QKv Qd0 Qid QuL QsO QkN Qfi Qme.
Import QbmF Qdl Qea QnG QfZ.
Import QaY QcE Qap.
Import Qnr Qbc Qgk QZ QcZ Qa7.
Import QhY QaZz.
Import Qbtb QmG QgP QaWz.
Import words alignment.
Import QMH QeW.
Import Q67 QG Qaby QpX Qrw Qba Qah QQ Qaf QJ QN QT QU.
Import Qlz Qaqn Qagh QtX.
Import QCy.
Import Qbo QaA.
Import QdE.
Import Qbd.
Import QaQ QcQ.
Import Qaz.
Import QaW.
Import QfV.
Import Qai Qfh QZ QgL Qgu.
Import Qaa QbH QaU Qc0 Qfa QfA Qdb QeA Qbz QaZ Qa8 Qad Qae Qao QbO.
Import Qab Qaj QcS Qef Qbb QbI QdR QaO QaI Qda Qbi QcT.
Import QdD Qev Qco.
Import Qd4.
Import Qau QY Qat Qdo Qan Qc8.
Import QcF Qfl Qez Qe8 QfH QdB QfK QcN.
Import Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs.
Import QgQ Qgo.
Import QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr.
Import Qg2 Qg4.
Import QaN QgX Qg5 Qcm.
Import Qaw Qhc Qha Qhb QfP QaB QeY.
Import Qhe Qg8 QcM QgN Qdq.
Import Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5.
Import Qhh Qb0.
Import Qg3 Qf5 QbR Qhv Qb2.
Import Qhl QdT QgY Qhr QgG Qhu.
Import Qhx Qhm QeC Qe9.
Import Qck Qhi Qdm Qdh Qej Qac.
Import Qfd.
Import Qb7 Qe3 Qa9 Qar Qb4 QeB Qeb Qfy QaD.
Import Qbx QaT QcV Qdk Qa4.
Import Qfp Qhy QbT Qaq.
Import Qb5 Qbn Qfv QdV.
Import Qbm QbX QfS Qcq.
Import Qii.
Import Qgh QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import QuF Qui Qwx Qcp.
Import Q6o Q6c QgJ Qxw.
Import Q6T QRY QMu QQg QRl QA0 Qdy.
Import QmN QLi Qaf0 Q9m Qwf Qo8 QyS.
Import Qahb Q7R Qft Qfc Qre QOk.
Import Qwd Q57 QFs Qjn QdH QMt QfU Qbq.
Import QW8.
Import QagG Qkj Qyu Qb1 QiN Qa6.
Import QFx QsJ QhJ Qbg Qa2 QaE.
Import Qadv.
Import Qapb QapE Qet QbQ.
Import QaeK Qahn Qah8 QdX QVl Qdd.
Import Qapp.
Import QaoM.
Import QagH.
Import QaqO.
Import QM3 Qcf.
Import Qapq QoH.
Import QapF.
Import Qap QVs.
Import QakO.

Import QKy Q9N.

Import QjD QaoW QY3 Qcl QjN Q9k QeG Q2l.
Import Qaqm.
Import Qv8 Qapd QmC QbF QbK.
Import Qaqs QHo.
Import Qaqt Qga.
Import Qakd.
Import option.
Import Qay QaH QdG Ql4 Qc2.
Import QaL QbU Qbw.
Import QaeL QcP QbC Qabs QZp Qb7 Qem Qas Qi9 Qe4 Qsw.
Import Qrk.
Import Q7u QadP Qajb.
Import QakD QCt QcD.
Import Qake.
Import Qa3 QaJ QhL Qit Qaff QaF.
Import QcX Qcr Qc5 QAA QhH QeO Qm3 Qel QwQ QfF Qwg QKj.
Import Qahg Qe0.
Import Qcd QeE Qjc Qim QmD Q8I.
Import Qadg Qakf Q7v.

Import Qaci.
Import Qanb.
Import QvR Qvm.
Import QapW.
Import Q7E.
Import Qch Qeh.
Import QcR.
Import QhG QfD.
Import QmU.
Import QaP Qbh Qa7 Qf0 QhD Qne QpF Qbc QpQ.
Import Qnc Qdr Qi3 QdQ.
Import Qc7 Qm6 QkP Qfw.
Import Qq2.
Import QdS.
Import QapA.
Import Qao7 Qq8 Qg7.
Import QT8.

Import QkD QcB QdC.
Import Qad4.

Import QaC QbN QaX Qf2 QcJ Qgk.
Import QqR.
Import Ql8 Qjm.
Import Qhj QZx.
Import QZJ Qcv.
Import Qe7 Qfe.
Import QBH QcE.
Import QajC.
Import QAf Q2J QA5 QZK QiX QDD QdW.
Import QgB.
Import QbA QiP QcK.
Import QapU.
Import Qgn.
Import Qbl Qs4.
Import Q8o Qafu.

Import QAz.
Import Qadh.
Import QtI.
Import Qfb QG9.
Import QHs Qb6 Qdn.
Import QrY.
Import QzS QpX.
Import Qanv Qapz Qwl.
Import QaqL Qapm QUP QUX.
Import QTv Q4U.
Import Qsi.
Import Qcj QaeH.

Import Qalp.
Import QGp Q16.
Import QKr Qaj9.
Import QiH.
Import QaoJ Qrw.
Import Qaqu QPd Qao9 QaqQ QaqR QaqS QLH.
Import Qw0 QiM.
Import Qwb QvF QpR Qmv.
Import QPq Qcs QiO QhV.
Import Qzu.
Import Q36.
Import Qaep.
Import Qalr.
Import QJX QaY QpH.
Import QOW QanP Qanu.
Import Qg0 QMi QfO.
Import Qrv.
Import ffi.
Import QjZ.
Import QEM Qakx.
Import Qapn.
Import QafZ Qc1 QQk Qahl.
Import QfL.
Import QaiA.
Import QahR.
Import QajQ.
Import Qx0 Qtl.
Import QanR Qaa1.
Import QaoV QakN QOb.
Import QCd QagT QnH QamH.
Import Qjb Qlm.
Import Qao8.
Import Qaql Q3m.
Import QaqK.
Import Q28.
Import QeS QmZ QhP QbL QdK QbP.

Import Qhp Qll Qio Qjs.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QoA Qo1.
Import QfI Qd3 Qnm Qlt Qjl.
Import Qoo Qog.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz QlP Qe5.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh Qlu QnX.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qjr QbY Qjv Ql9.
Import QkR Qk0.
Import QiB QcA Qcu.
Import QfE Qf9.
Import Qpw Qn3 Qp3.
Import QvB QiE QfC QzE Qq3.
Import Qpq.
Import Qty Qvl.

Import QlM Qdw Qfk.
Import QJ6 QDr QiZ QsL.
Import QLM QG1 QBh.
Import QLm QKQ Qmj.
Import QLB.

Import QjX.
Import QBs.
Import Q4H.
Import QgV QdF.
Import QkH.

Import Qlf QlQ QlR QiA QfJ Qc9 Qds.
Import Qlh Qh3 Qi5.
Import Qf4.
Import QhT Qfu.
Import QlS QhU.
Import Qlx.
Import QlU QeQ Qhg.
Import QjT Qls.
Import QlW QlX.
Import Qlw Qe2.
Import Qdp Qd0.
Import QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 QXM QXj.
Import Qli QI7.
Import Q3S.

Import QkA.


Import QoG.
Import QFq.
Import QI9.
Import Qjx QfN QfW Qjk.
Import QapB Qaqj.
Import Qaqk.

Import QaN QQZ QKt.
Import QaA QjB Qos Qh0 Qas QY QNj QMu Qb7 QbH Qax Qbg QaD QN9 QHU Qcn QgK Qatn QeW Qate QRY Qaq Qar Qmd Qaz QQg QRl Qbo Qcb QCt QcX.
Import QcH.
Import Qai.
Import QN QT QJ Qah QU.
Import QG QQ.
Import Qaa Qbz QaZ Qad.
Import Qab Qaj QaO.
Import Qau Qan Qc8.
Import Qac.
Import Qb4.
Import QaT.
Import Qbn.
Import QbX.
Import QbD QNJ Qn4 Qir Qpo Qpr QI8 Qbs.
Import Qui Qwx Qcp.
Import QgJ Qxw.
Import QA0 Qdy.
Import finite_map alist.
Import QN QT QJ.
Import panProps.
Import QG.
Import QbD QU.
Import QaZ.

Import Qbz.
Import QjX Qaz.
Import Qdy.
Import Qir Qc1.
Import QbX Qb4 QaW QBs Qui.
Import Qcp.
Import QgJ.
Import Qrx.
Import Qbs.
Import Qn4.
Import QDX Qip.
Import QaN QQZ Qato Qap7.
Import Qaho Q3j Qarp Qat0.
Import QaA QlV QjB Qh0 QCy QY Qkj Qwd Qbg QFx QaI QQ QaQ QdH Qfc QmN Qab Qbq Qjn QfU QJ Qac Qag Q3v Q98 QcP Qft Qaa QN Qad Qbo QcX.
Import Base.
Import Qau Q98 QawT QiN.
Import QjB Qci QCy Qas QjN QY Qkj Qan Qbg QFx QaM QAf Qa6 QVs Qfc QmN Qaf Qcn Qft Qar Qaz Qbl Qae.
Import QU QaF Qak QaJ QaH Qay QhJ Qyu Qb1 Qbq QaW Q3v Qbo QhG QdH Qwd Qjn QhL QY3 Qaxz Qaxb Qaxc QayD.
Import QaA QlV Qh0 QT QZ QbF QaE Qaj QjD QbK Q2l QQ QaQ QzA Qab Qai Qaxw QeG Q4B QJ Qac Qavg QcP Qau3 Qcl Qaa QN QG QhH Qad QcX.
Import HostMemory.
Import pan_commonProps.
Import QlV Qh0 Qr2 Qax9 QcP.
Import Qbs Qe4 Qax8 QaxA.
Import Qch.
Import Q2E Qazs QVx.
Import Q36 QQZ.
Import Q7E.
Import Qc4 QbM Qjj QjG.
Import Qeb QlC QMH QNe Qe3 Qlz Qdh QanZ Qc8 QMI.
Import Qn8 QPc QOK QdU Qbx.
Import QNX Qrh QiI.


Import Qaoi.
Import Qaoj.
Import QsC Qlc.
Import Qxz.
Import QuQ.
Import Qw2.
Import QuI.
Import QbW.
Import QafE.
Import Q7N.
Import Qeu.
Import QVX QqJ Qf3 Qcb QLg.
Import Q4F.
Import QafF.
Import Qafl QanL Qafa QaeB.
Import QdM.
Import QuY.
Import Qo7 Qaj2.
Import Qan7 QtQ.
Import QanM.
Import Qam2.
Import Qzw QaS.
Import Qanr.
Import Qzt.
Import Qanq.
Import Qzs Qanp.
Import QyK.
Import Qai1 Qan8 QaaO.
Import Qyo.
Import Qye.
Import QAt.
Import Qta.
Import Q7r Qew.
Import QqZ.
Import Qnw.
Import QaA Qb9 QfR Q8w QbR Qas QdI Qb7 QgK QeW Quh Q4P QaiL Quc QnF QiS Qnh Qec QkL Qlr Qlv QcU Qcx Qft Qih QbJ QcC.
Import Q5X Qu5 Q4x QvD QtU QbC QdZ.
Import Qp8 QaG.
Import Qi0.
Import QX1.
Import QalI Qus Qgp.
Import Qalf Qaly Qamz Qale.
Import QdJ QmO QlT Qdp.
Import Qajx Qam3.
Import QoQ.

Import QaaV.
Import QMf.
Import QafG Q5v Qje.
Import Qah3 QaaF Qaq.
Import QagA.
Import Qan9 Qahw.
Import Qak0.
Import Qalg.
Import Qam4.
Import QLR Qais Qum Qul.
Import Qah2 QcX.
Import Q8z.
Import Qmr Qlq QalJ.
Import QuK Qtw QjU QnE Qmk Qaoa.
Import Qaj3.
Import Qr6 QcH.
Import QaAF QZs Qn2 QZC Qaj1 QHk QXr Qag1.
Import Qxm QGv Qarw QPy Qya QoJ QlI Qky.

Import QoE.

Import QM3 QlO QMG Qu9 QAf QhJ QhL QQ8.
Import Qs9 QKw.
Import Qbe QiU.
Import Qabt.
Import Qmh QLw Qs6.
Import QxG.
Import QhG.

Import QPe.
Import Q9X.
Import QaaS Q5T QiN QZc.
Import QlK Qqp.

Import QOm QBZ Q6Q Q9W Qnl QaD Qa6 Q4K QdY Qaz Qby Q1m.
Import Qn5 Q97 QB0 QC6 Qcp.
Import QO6 Q3B.




Import QXt QtK.
Import Qd7 QadB Qaai QacF QkO QeV Qacl Qcl QrV.

Import Qj7 Qa3.
Import QZ4 QXv Qv5.
Import QmS Qcw.
Import Qd1 QVj.
Import QkT Q8t.
Import QadE.
Import QKo.
Import Q7H QhN Qhn Qyq Qua QY0 Q7o Qaaj Qaak Qaal Q9U QaaP Qwc QtL Qnp Qh7 Qcr QaL QaV Ql1 SiteEm.
Import QQs QrU Qacq QacL Qac9 Qado QadD.
Import Qo6.
Import Qsu QsB QtT Qtu QkG QkD Qko.
Import QLP.
Import Q41 QjD Qtz.

Import QBE.
Import Q1F.
Import Q1O.
Import QUB.

Import QbZ.
Import QaeM QVa.


Import QE6.
Import Qqe Qv8.
Import Qvk Qel Qm3 QAB.
Import QFU.
Import QLO QAj.
Import QsG QhH QJR.

Import QFV QNL.
Import Q33 Qkc QKR Q4C QDH Q8Z QEv Qlg QSU QgS QEA.
Import Qadk QjL Qq7 Qjp.
Import QHL Q3D Qadl QacJ Qac7 QPL Qac8 Qadm.

Import Q0Q.

Import QagO Qzy.
Import QL9.
Import Qux.
Import QaaB Q7b Qaeu.

Import Qx5 QwD Qp2 QA3 Qph Qfg Q2O Qahq Qahj Qahk Qxd Qk7 QagP Qi1 Qkq Qkx QkF QtE QeP QcB.
Import Qahr.
Import Qe6 Qq5 QvS.

Import QYb Qfc QW2 QZg QWv Qc5 Qeo QdW Qns QfU QJh QAV Qtg QrW Qss QXa Q9V QHN Qy7 QHM QO2 Qmn Qn1 Qxx QpM QMk QMC.
Import Q8x Qqr Qeq.
Import Qfm.

Import Qob QdC QsD Qek Q2q Qcy QpU Qun.
Import QwP.
Import Qji QzD.
Import QLr QuE QxF Qmc Qpf.
Import QHv.
Import QkY QpN QG0 QD7 Qmq QoM Qex.
Import QJZ QmR QfX Qxv Qp0 QqF QtV.
Import Qut QqD QpK.



Import QoZ.


Import QhD.


Import Qow Qce.
Import QB2 Qjq QbU QpY.
Import Qcz.
Import QOg QNK QdX Ql3 Qgf QaE QdO.
Import QKc QUS QzF Q9w QTx Qoq Qh8 Qdi.
Import QuS Qep Qer Qd6 Qbr Qm4 QCx.
Import QQ9.
Import QT7 Qyl QwA Qqk Qaag Qoj.
Import QOU Qm5 Q6d.
Import Qab0 QRe QabA QWy QR5 QBk QTh QabK QAo QyE.
Import Qet QYk.
Import Qpb QV2 QabL QgR Q6q.

Import QJ8.
Import QoH.
Import Qpu Qgb.
Import Qhz Qvf QzR.
Import Qmj Qid.
Import Qn9 Qqs Ql4 Qv6.
Import Qj3 Qri Qci Qcv QAe Qkw Qbq Qa8 Qbl QcQ Qe7 QkI.
Import Qsy.
Import QtN QAX QBi Qgn QgB QiX QbF QnL QbK.
Import QAx Qqi.
Import QsY QCu QBP QAR Qb1.
Import QoL Qj4 Qbf Qbg QtZ QAM QBJ QdN QgW Qcj QiP QBD Qar Qa4 Qe0 Qcd.
Import QD4 Qeg Qzh QEV Qgg.
Import QFn QeG.
Import Qma QFg Qkl.
Import Qwg.

Import QFh QjR Qgx.
Import QzG QoB QkZ Qbu Qlo.
Import QCS QbV Qpd QCe Qbv.
Import Qy8 QEI.
Import QK6 QH1.
Import QLI QhS.
Import Q29.

Import QNx.
Import QyZ.
Import QdA QbE.

Import QDb.
Import Qeh Qq1.
Import Qab.
Import QnM Q0M Qtk QuJ QqE QDs.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qs4 QvX Qb6 Qa5 Qf2.
Import Qyd.
Import QiV Qbh.
Import QfD QkS QFm QQK.
Import Qcc Qdx Qu6 QA7 Qrp.
Import QDt Q6b.
Import QcY.


Import QaeG Qjb Qn3 Qdd QmT.
Import Qbw QU4 Qdc Q77.

Import QeS QmZ QdK QbP.

Import Qhp Qll Qio.
Import Qmf Qil QmH QhB QmY Qlp Qkn QkC QeI Qb3.
Import Qh2 QeK.
Import Qhj Ql6.
Import Qkk QnR Qmg Qfx Qdz.
Import Qm0.
Import QfI Qjs Qd3 QcJ Qlt Qag Qjl.

Import Qfe Qoo Qog Qnm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX.
Import Qbi Qan Qjr QbY Qjv Ql9 QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import QfE QqC QjC Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qbj.
Import Qw7 Qwa QbG.
Import QxK QyF Qzx.
Import QhI QbD QdQ.
Import Qrm.
Import QnN QaP QcW.
Import Qks QiG Qr7 Qfb Qi3.
Import QAz QeT Qvj.
Import MessageFields QhP.
Import QL6 Qkr.
Import QEU Qt1.

Import QVC.
Import Qaf.
Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QA2 QT Qat QU QZ Qav Qap QaC QN QQ Qdr QaF QaJ.
Import Qay QaH QhF QaX QaI QY Qrq QeN QJg QJo Qzz QcZ.
Import Qh1 Qbp Qfi Qnr QdG.
Import QlF Qae3 QZd Qiq.
Import Qyf QcE.
Import Qdu Qac.
Import Qca QAI QaY.
Import Qa1 Qok.
Import QJ Qaa QbN Qbd.
Import QBO.
Import Qai QaW Qaw.
Import Qqu Q37 QcL Qc6 QiT.
Import QHo.
Import Qku QRg.
Import QQQ QI4 QGu QuN Qor.
Import QSC QMz QbQ.
Import QmK QEB QBq.
Import QOG Qga QbA QcK.
Import QMD QyP Qj6 Qpp QHr.
Import Qafh Qyh QK7 QBw QTM QCr Qy9 QUc.

Import Qafi Qox Qo3.
Import Qcf Q9q Q9r Qae Qad QeL.
Import QLs Qsg Q9x.
Import QQl Qak QUY Que Qac3 QacE.
Import Qkf.
Import QaR QcO QeX QsS Qbo Qni QaK.
Import Qjf QBL Qr9 Qagj QQt QeJ QpG Qia Qgw Qf7 QnQ QbS Qt3 Qfq Qb8 QjA.
Import QmC.
Import QHg QHm QGN QJx Qpl Qdw Qbc QIS Qa7 QlM.
Import Qa0 QgZ QXb QZL QZY.
Import Qaf1 QPC Qx9.

Import BBPc Qzr Qx9 Qr9 Qjf.
Import QVa QBw QcL Qc6.

Import QuP Qahs.
Import BBJump QahY QBL.
Import BBSwap Qaib.
Import Qu0 QaiI Qkf.
Import Qu2 Qajt.
Import Qu3.
Import Qajg QjI.
Import QsN Qaju Qajv Qajw QTW QmK QCr QEB QR0.
Import Qqd.
Import Q2P.

Import QKR.
Import Qabg.
Import Qajp Qs6.
Import Qakb Qagf QaiM.
Import QagB.



Import QyW QVD.
Import QUN QGC QGr QAC Qpu QN4 QHe.
Import Qu8 QvO.

Import QIK.
Import QLN QcA QiB Qjv Qf9 QcS.
Import QmL QYc QakW.
Import QGv QakX.
Import QcB.
Import QFR QA3 Qji Qjy QoX QmV Qdy QbH QaZ QaN QCC QEy.
Import Qah7 QJq QZz QfO Qu9 QjD QoE QkD.
Import QzZ Qku.

Import QXi Qkw QO4 QEU.
Import QgB.

Import Q0x Qmc.

Import Q2M.
Import QZI QOX Q2k.
Import QNq Q3c Q1i QbP QXC QXk.


Import QBa QvX.
Import Qrd QwK.
Import QH6 Qun QfD.
Import Qs4.
Import QBM.
Import QBN.
Import QFP QHl QkS Qyd QiV.
Import Qdu.

Import QHG.
Import QJ5 QAA QwQ.
Import Qq1.
Import Qeh.


Import QcY Qv5 QrV QcR QDt Qok.
Import QkO QZo QLG.
Import Q15.
Import QIe QJm Q2X QRS Qmo.
Import Q3s QaS QlZ.
Import QXZ Q3i QwF QZf.
Import Q3C QXO QLw QSA QBm QKd QfB.
Import Q1k.

Import QdN QO3 QQX.
Import Qma.
Import QT2 QUi.
Import QQ4 QUr QQY QzD QAj.
Import QsG Qjp Qq7.
Import QAB.
Import QnQ Qgw QpG.
Import QDF QuE.
Import Q7Q.


Import Qya QoJ QlI Qky Qc6.
Import Qp2.
Import QWo QXP QyZ Qia Qkc Qpf.
Import QOf Qt7 QBc.
Import QtF.
Import Qaij Qaqi QUq QYk.
Import QT7 QahF QR5.
Import QOn QwM QRb QQv QCz QDK.
Import QS7 Q9y QTh Qjo.
Import Qr1 QuB.

Import QYE QxF Qamb.
Import Qam0 Qtj QabO.
Import QapL QabQ QapJ QWy QV2 QRe.
Import QA6.
Import QapM Qyl QBk Q8r.
Import QaqT.

Import Q7s Q8A.
Import QCq Qanj Qaor Qxo Qyr Q82 QQd Q1j QP2 QxN QqM Qjz Q9B Q3t QyE QaoF QKb Qbl.
Import Qgj QK7 Qkh Qj2 QdA QuC QvU Qdi Qk4 QbE Qlc QPM Qy9 Qsq QkB.
Import QiS.
Import Qnr QE7 QxQ.
Import Q2a Qxu Qke Qp1.
Import QYm Q5E QrT Qwh.
Import QuN QLx QVS QFj QgZ Qjf Qga Qsg QbS Que.
Import QVG QuH.
Import Q2Q BBCopy.
Import QSV QxX QyH QWY QQy Qrq Qj6.

Import QoH Qm7 QcK Qhk Q5u Qsb QpV QsK QeR QfY QaG QnA QkW Qar.
Import QVO QhE Qi7 Qfq.
Import QiD QjY Qb8 Qj9 Qeg QZO QEZ.
Import QJt QUJ QLW Q2D.
Import Qho QpE.
Import Qo3 BBPc Q5F Q5H Qsp Qor Qzy QPf QZP Qzr QcO Qu4 Qsc Qju Qgd QqP Qkm QRc QMB QVb Q5Z.
Import QaoQ.
Import Qyi Qmm.
Import Q8c QUt Quv QaoP Qajm Qaru Qwe Q1C.
Import QCJ QarS Qeq Qcc QjL.
Import Qyf QHd QGL.

Import QbJ Qbt Qai QbG QlA QYs Qg0 Qjm QdC QMl Qg7 QYW Qcg.
Import QiW QfT QcT Qda Qi5 QZb Qc0.
Import QA5 Qt2 Ql8 QcQ QyS Qaj Qau.
Import Q0d Qo8 Qi9 Qft.
Import QtD.
Import QeG QmN QOk QLi Qyc Qns QZ0 Q4i QdW QdH Qqv.
Import QT8 QbI QQk Qsi.
Import QUP.
Import QUX QFs QfU QEM Q0v Qfe.
Import Qaau QjZ QbD Qbi.
Import QMt Qn4 Qir.
Import Qgh.
Import QOO.
Import QYN QsF QAg Qbs QnG Qdl.
Import Qabx QcD.
Import QeQ QU9 Qco QpO QkX Qhz.
Import Qgr Qdk Qa4 QaT QbT Qaq.
Import QzA Q7j.
Import Qcd QgW Qamm QeE Qbf Qld QC3 Qel QFK QAU.
Import QaJ Qoj Q7q QOw QTF QdF QRN QaF.

Import Qary QaoO Qar8 QOE QalS Qaqx Ql4 Q7W.
Import Q58 QIP Q2p Qan.
Import Qab5 Qaip QafQ QafR Qs9.

Import QoZ QJ8 QcE.

Import Qap2 Qaps Qada Q8i QadU QTz Q9E QbM Qf7 QbQ Qm4 QKc QalU QOg Qams QTV QarV QarW QeX Qbh QgS Qet.
Import Qarx Qacw.
Import Qm5 QuS.
Import Qqk QwA QQ9 Qpb Qcf Qvk QTm Qai0 QaqU Qapt.
Import QarX QapI QalV QbZ.
Import Qafz Q6g Q45 Qb9 QGm Qpa Qcj QcW QaqC QafS QjA.
Import Q6i QakJ QaeU Q8N QalH Q2r.
Import Qaz QcC Qgf QP7 QlB QaO.
Import Q42 Qjb.
Import QPx Q7K Q0R.
Import Qd7 QeP Qei Qfo QtW QRa Qce QvJ.
Import Qh7 QmX.
Import QOL Q69 Qd1.
Import Qis Qqw.
Import Qv2 QR7 QQm QG7 QIp Qni QaD Qj8 Qas QaI.
Import QP1 Qaay Q9z QNA Qgn QWX Q4V QbA Q9e Qaaz QaaA QAo QOv.
Import QcJ QaM QaaQ Qcr.
Import Q44 Q79 Qow Qjq QaP Q43 QyI.
Import Qit Qiy.
Import QcP ProtectedGlobal.
Import QdO QfF.
Import Qjt QjE QdS.
Import QeL Qa6.
Import QeO Qkt.
Import Qi6 QdX.
Import QsM Qgb QiY QjP QjF Qa2 Qjg QoK Qdd QsI RunInvCont Qnv QsP QhS QrS.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qax Qdc QrM PlacedSites Qmw QnV HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat QbL Qcw Qbz Qa3 QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QcZ QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee Qa0 QaL QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QpD Qbw QdP Qq9.
Import QG QT QN QQ QbF QY Qfc QdE Qre QaE Qcl QaQ QJ Qaf QiH Qbj Qcy Qay QaH Qa5 Qb1 Qbq Qm3 QEw Qac QaB Qav Qam QU.
Import QaA.
Import QmC QaK Qh9 Qer Qap QZ Qox Qca Qa1 QiT QaC QGF Qag Qbp Qd6.
Import QIh Qep Qup Qoq Qaa Qh8 Qoc QaY QiR Qek QLA QqQ Qv8 Qak.
Import Q68 Qqe Qah.
Import Qe7 QaX Qcz QaV QBO Qo9.
Import QcU Qic QaR Qbo Qad Qae QaW.
Import QbK Q9Q Q6u QZe QPa QbV QbU QgR Ql5 Qln Qc5 QMn Q4M Q8U QOC Qov Qab Qao Qbv Qbr QlO Qbg.

Import QOv Q9S Qaa2 Q63 Q6E QAo.
Import Q9T Q7a.
Import Q8J QMn Qis.
Import QRa.

Import QaaT QQv QPa.


Import QS7 QDK QBk Qet.
Import QoF.
Import QRb.
Import QDh Qlb QiB Qf1 Qcm QaS QGj.

Import QjF.
Import QcP QdO Qkt.
Import QfF QiY.
Import Qer.
Import Qjg Qi6 QjP QdX Qh9.
Import QsM QoK QsI RunInvCont.
Import Qnv QsP QhS.
Import QrS.




Import QCY QzX QbJ QDI Qdg Qct QcI.
Import Qcu QfC QFX QB8 QFw QFH Qwf QFM QGi Qxf.
Import QvL Qxk QfT QcT Qzq QfI QgF QbR QiW QCb.
Import QA8 QBp QBK Qww Qtg Qbd Qt2 QtD QeM.
Import QaN Qs1 Qbi Qss Qda.
Import Qh3 Qdv Qrv QeZ QxU Ql8 Qcs QBt Qd8.
Import QCG QpR QfO Qde Qfj QCl.
Import QBU QbB QhG Qg0 Qvc Qt4 QBB QcG Qlh.
Import QFz QDg QFE Qse Qw3 QBn QhV QCi.
Import QCV QFi Qdr QgZ Qrm QnN Qoe.
Import Qks Qb1 Qmn Qeq Qyg Quv Qwn Qs6 Qwt.
Import QB5 Qmc QqC QqB QyU QCO QB6 QCZ QgB QCh Qt1.
Import QyN QAF QCP QEs QEN LowCells QER QES QEt QEx QiP.
Import QDY QE8 QD1 Qi9 QzB QFu Qdb.
Import QeA QF8 QFY QE3 QFt Qo8 Qnc QzH QGh QGg Qc1.
Import QeB QbX Qaz Qht Qe4 Qkb Qgh.
Import QE9 QC0 Qcp Qtn Qd2 QgC Qb4 Qbk Qrw QqA Qym.
Import QAp QrB QoD QBX QC5 Qem Qrc QqY QdU QdJ Qc4 QhA.
Import QeU Qx8 QdV QBj Qip QsQ QAn Qnn Qii.
Import QAY QuB QBv QbT QF4 QfV Qfh.
Import QgL Qgu QaM Qcg Qfz Qc0 Qfa QfA Qa8 QcS.
Import QbI QdD Qev Qd4 Qdo Qc8 QcF Qfl.
Import Qez Qe8 QfH QdB QfK QcN Qey QgE QfQ Qgy Qgm QfM.
Import QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF.
Import Qfr Qg2 Qg4 QgX Qg5 Qhc Qha Qhb QfP QeY Qhe Qg8.
Import QgN Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qd5 Qhh.
Import Qb0 Qg3 Qf5 Qhv Qb2 Qhl QdT QgY Qhr QgG Qhu Qhx.
Import Qhm QeC Qe9 Qck Qhi Qdm Qdh Qej Qfd Qe3 Qeb Qfy.
Import Qbx QcV Qdk Qa4 Qfp Qhy Qfv QfS Qcq Qjx QfE.
Import QfN QfW Qjk QgJ Qlj Qdj QtX QF5 Qm8.
Import QFA QuF.
Import Qij.
Import QF2 QGD QGR QGA QHI QIl.
Import QHb QHQ QHS QIm QHT QID.
Import Qmv QIN QHR QIk QIw.
Import Qmh QHE QHD QIj QiX QiZ QbP Qj4 QcL QGz.
Import QeS QmZ QhP QdK Qhp Qll Qio Qjs Qmf Qil.
Import QmH QhB QmY Qlp Qkn QkC QeI Qb3 Qh2 QeK Qhj.
Import Ql6 Qkk QnR Qmg Qfx Qdz Qm0 QoA Qo1.
Import Qd3 Qnm Qlt Qjl Qfe Qoo Qog Qna QoO.
Import QoN QpC QoP QoV QoR QiQ Qpm Qoz QlP Qe5 QoS Qn6.
Import QiC Qm1 QnI Qpe Qoh Qlu QnX Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2 Qjr Qjv Ql9 QkR Qk0 QxI.
Import Qjm Qwj Qwu Qf9 Qw7 Qwa QxK QyF Qzx.
Import QGE QGM QGY QkI QGQ QHn QIx QiH QH2 QIL.
Import Qcl QhL QfD Qc2 QcQ QmU Qf0.
Import QhD Qne QpF QpQ Qi3 Qc7 Qm6 QkP Qfw QrY Qq2 QzS.
Import Qpr Qpo QpX Qir Qvm QvR Qe7 QtI Qsi.
Import QJb QI2.
Import QId Qx4 QxL QIE QIM QHp QGS QoM QIF.
Import QhZ Qwm QtR.
Import QJc.
Import QH3 QHh QGq QGd QFD QEL QFS QrR QnH.
Import QDR QzV Qzp QGc Qcv Qwi QH0 QhQ QmR QxH Qoy.
Import QAq QEG QHC QH9 Qu8 QvO.
Import Qvn QC9 QHc Qef Qdq QiM QJd.
Import QiO QgV QkH Qg7 Qlf QlQ QlR QiA QfJ QcD.
Import Qi5 Qf4 QiE QhT Qfu QlS QhU Qlx QlU QeQ.
Import Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp.
Import QmB Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL.
Import Qh6 Qnd Qo0 Qmx QlE Qud Qlm QtH QkA Qq8.
Import QyO QBI QBV QBW QB4 QBC QBu QJi.

Import Qw0 Qwb QvF QsU.
Import QEg QJr.
Import QI3 Qpw Qn3 Qp3 QIO.
Import QDe QED QIG.
Import QJG Qwc QGt Qnp.
Import QAP QEh QFa QFI QlG QtL QCg.
Import Qd7 Qpl Qvl Qzm QHJ QGH RmdEffect ShaEffect.
Import QJH.
Import QJs QHO Qny QpA Quq QcM Qso.
Import QAm QDx QDa Qoa QHH QIU Qpq QBb Qtm QD9 Qqz.
Import Qsf QDT QDJ QIo QGe QIb QDu QIV QIa QIW QEa.
Import QJk QGX QtW QFF QJj Qyq QI1 QIt QJI.
Import QyI QJA QJJ QH5 QJT QDo QJU QJK.
Import QkK.
Import Qc9 QnO Qra QlN Qds QkN Qea Qd0.
Import Qo2.

Import QyX Qik Qdl QjK.

Import QbY QnW Qan.
Import Qqa.
Import QCL QJL Qbb.
Import QFB QEK Qy3 Qcj Qbt QGT Qa6 Qby QaD.
Import QHK QA6 QD8 QIX QDy QzQ Qsz QrC QxD QsA.
Import Qt5 QAK Qpg FirstDirectRows Qtd QlZ Qas Qgr.
Import QLV QG5 QLn QFG Qdf QIv QIc QIT Qim QGZ Qu7.
Import QCQ.
Import Qar QaA QbC Qb5 Qbn Qbf.
Import QaR QbW Qcd.
Import QKl.
Import QH4 Qbs Qgt.
Import Qie QD5 QGf QCw QeH Qba QzJ QLc QuG QBY.
Import QLk.
Import QxW QFy QwO Ql2 Qaq.
Import QLJ QEF.
Import QMV.
Import Qa9 QaI QeE Qjc.
Import QEb.
Import QJB QDl QFW Qoi.


Import QLb QMO Qbm.
Import QNh.
Import QNz QJ7 QHP.
Import QGG Qx2 QF7.
Import QMm QNU.
Import QFN QNc Qli.
Import QLt Qge QnS.
Import QNd QNV QG4 QrK.
Import QNl QkQ QnD Qjo.
Import QOB QN2 QNN QNE Qr3.
Import QdR QaO Qco QaT Qsj.
Import QOD QzN QJl QqH QdL.
Import QOQ QBf QCH QBQ QOZ Qi8 QL3 Qj8.
Import Qv2 QR7 Q6D QQO QQm Qbv.
Import Qc5 Qd1 QeL QOL.
Import Qbo.
Import QgR QGr QAC QjE.
Import Q4s.
Import Qjt Qgb Qd6 QG7.
Import QdS.
Import QbV Qbp QdE Qit Qiy.


Import QfZ Qkr Qa2 QaJ.
Import QdG Q9c Qn9 Qk9 QG9 QsO.
Import Q7k Qfi Qzz QacY Qnr.
Import Qabd QcE QcJ.
Import QCz.
Import Q6X.
Import QUq QacK QabP Qom.
Import SiteEm Qqo Qrf Qiq QjC Qj5 QlF Qdc QrM PlacedSites Qmw HandlerFam3 QpI Qrt Qqc CoreSites2 Qrb QrI Ql5 Qpy Qnx Qh1 Qrl Qrj QeV Qaw Qat Qbz QrP Qob QmJ QqL QhY QeN Qhw Qbe QrD Qrz QgM QqO Qp4 QhI QeT Qql QrH QkV Qa7 Qd9 Qmt Qnf Qj0 Qr8 Qrn Qff Qee QnU Qr0 Qla QhF Qbc QrQ Qrr QrL Ql1 CoreSites3 QaX QaB QpD QdP Qq9 Qln Qw6 Qw9 Qcw QnV QmX Qh7 QvK QAN Qpj Qhn.
Import Qua QDm Qr5 QzU QB1 QC1 LinDom LinRel QCj Qfk Qx7 QDn.
Import Qacs Qzo.
Import QOn QP1 QuS QoZ Qa3 QadS QcK QcZ ProtectedGlobal.
Import QaL.
Import QYc QIK QbQ.
Import QadG Qae5 Qaev Qaew.
Import QadF QaeN Qaex QBT QwM.
Import QacM QaeO QFK Qqk.
Import QbL Qabj Qabk Qm5 QxN QP2.
Import Qae6 QBc Qacr QmL.
Import QGO QdN Qeg QGs Qqe Qup Qr9 QaG.
Import Qkl.
Import Qch QaU QcR QbG.
Import QsD.
Import Qax QOI Qeh.
Import QO5 QgW QyG.

Import QC3 Qei Qfo QdF.

Import QdC QcB Qqj Qau.



Import Q7L Qbg Qbr QOE.
Import QIP Qad Q4O Q5R Qae4 QabN QafA.
Import QZz QafB QaW.
Import Qaey QaeP Q1S.
Import Qxa QoX Qab QaK Qdy QbH Qaj QrO Qsd Qah Qce Qld.
Import QQK QA3 Qadt.
Import QmV.
Import QU.
Import Qs8.

Import QbO.
Import Qoj Qdw.
Import QJM QcA.
Import QJD.
Import Qou QvJ QKk.
Import QlA Qao QnT.
Import QjZ QbD QKa.
Import QdQ QxT Qam.
Import QvP Qgg Qag.
Import QEy QML QbF.

Import Qow Qbw QbU QpY.
Import QCC.
Import Qkc QQ2 QB2.
Import QagI QaV Qky QbK.
Import Qav Qdu Qac QaC QbN QeO Qep Qok QiT Qek Qox QyE Qca Qay QaH.
Import Qoq.
Import QLA QaY QaZ Qjy QM0 Qoc QiR Qh8 QIh.
Import QT QX9 Qkp.
Import Qpp.
Import QtS Qj6 QAU.
Import Qaf Qags QwA.
Import QagY QOw QYE QQ Qbl QaP Qak QaF QpN Qyl Qjq.
Import Qcr QxC Qcz QLE Qvf Qro Qa0.
Import QPt Qu9 Qdd QPg QbA QlI Q2P Qc6 Qcy QiV QDF.
Import Qya Q2N.
Import QakU Qjb QRN.
Import Q8A Qarz Qasm.
Import Qbq.
Import Qia QZ QbS Qq7 QjL QgS Qjp.
Import Qar7 QoW QhR QcW QzZ.
Import Qasi Qpa Qap Qae Qb8 QpG Qcf.
Import Qhq QdA QY Qgw Qdi Qa1 Qbj Qcc QaE QbE Qa5 QaQ QJ Qbh.
Import QarR QuZ.
Import Q7s QNG Qyi Q6I.
Import Qfm QvS QCK QZr Qai Qe6 Qfg Qeo Qaa QN QYT Qxj QFr Qk8 QG Qju Qms.

Import Qux Qah Qb1 Qdd Qcr Qeh Qeq Qce Qj7 QmT Qko Qph Qtu QjD Qqp QtT QbK QaV QbZ Qo6 QdH QlO Qbq QhN QrU Qe6 QkG QdW Qsu Qfg Qtz QeG QkT Qaf Qeo QoE QiU Qcl Qn1 QcY Qet QlK QsB QmS QhH QkD QtK Qam Qav QkO.
Import Qgj Qmp Qkm QvT QuX Qwo Qk8 Qys Qxs Qsc Qju Qwz QxO QxA Qv4 Qyw Qyx Qyz.
Import QtC.
Import QaN Qaz Qto.
Import Qvp.
Import Quy Qve QaD.
Import Qvo Qvt QuW Qug Qvi QT QqP Qvh.

Import Qvs.

Import QU.
Import Qas.
Import QG QN QaQ QJ.
Import Qa1.
Import Qbp.
Import Qbj.
Import QoI QbQ Qaw QcL Qc6 Qaa.
Import QnJ Qqx QiD Ql3 QdN QaE Qb8 Qk5 Qel QY QaK QZ Qac Qab.
Import QjM QjI QoT QmK QdS QhE Qcf QdO.
Import Qon Qru Qad Qnq Qtv Qbf.
Import Qqd Qrs Qan QtP.
Import Qj2 QjJ Qho Qbh Qsr Qgf Quf QcO Qpx QbE Qcy Qdi Qay QaH Qa5 Qca Qak Qkf Qlg.
Import Qpz QcX Qcn.
Import QcF Qbk Qba QaB Qnz QcM Qdo QaU QlJ Qgt Qvb Qaj Qau QQ Qai QdA.
Import Qk6 QpE QoW QhR QiF.
Import QuD Qgd QvQ Qq5 QpU Qjw Qqu BBPc QuP BBJump BBSwap Qu0 Qu2 Qu3 Qt7 QsN BBCopy QtF Qhq Qga Qcx Qji Qk7 Qmm QyQ QyR.
Import QkB.
Import QFr Q3w.
Import Ast GasLimit.
Import Submission.
Import Relations.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ZArith.
Import Classical.
Import SourceAllocation.
Import Ast HostMemory.
Import Challenge NatE Observations SourceSemantics SubmissionModel.


Import Classical_Prop FunctionalExtensionality PropExtensionality.
Import list rich_list.
Import FunctionalExtensionality PropExtensionality.
Import List.
Import Qmp Qku Ql7 QvS QwD Qkq QuC QvU QanD QCK QQn QeP Qk4 QcB QkF Qkx Qw8 Qxd Qi1 Qxj Qk8 Qx5 Qsq QwP QnM Qu4 Qju Q7Y QFJ QqT.
Import Qam5 QP6 QCk.
Import QN6.



Import QaqA QaqV Qarg QalK.
Import QAD.


Import QkB QNB Q3w QuD Qjw.
Import Qyi Q4Q QalW Qaol Qaph Qasa Qzj QalX QamA Qmm.
Import QapO Q6I QasF QPn QPF.

Import Qam1 QbQ QqV QPM.
Import QfR.
Import QaA Qfm Qho QjJ Qcj Qh8 QdI QiR QaK Qa1 Qbj Qqr Qa5 Qcy QcO Qe6 Qfg Qeo Qv0 QwT Qp8 QjU Quk Qs3 Qw5 Qxr Qlr QcY QaR QcC.
Import QvV Qgd Qur.
Import QtQ.
Import QtY.
Import QuI Qhq Qaa5 Q59 Qxg QGU QuO QiD QadH Q4w QiS QiV QjL QdA QjA QaH Qmz QnQ QbS Qbh Qo3 Qay Qdi.
Import QPZ Qsa QO0.
Import QvD.
Import QyL Qec Q4P QnF QtU Qaoh QX1 Q4x QsC Qu5 QdZ Qnh QMf QbC Qep Qano Qcc.
Import Qacv Qvw QZ6 QeX QlI Qcz Qjy Qoq.
Import Qy4.
Import QmO Qul QoQ Qi0 Qum.
Import BBCopy.
Import Qgj.
Import QuQ.
Import QnE Qxc Quh Qk6 QhR QiF QbE.
Import QaG Quc Qtw QxV Qw1 QxR Qsp QwU QuK.
Import QuZ QxY Qc6.
Import Qlc.
Import Qmk Qy6 QyM.
Import Qzk.
Import QwV QwJ QwE QwG.
Import QEd QazF Q6h Q7Z Qje QkL Qlv QcU Qih QMI QadT QgF Qag1.


Import QTu.
Import QLS.
Import Qax3 Qaw9 Qaws Qafj QahM QJO QpB Qtp Qb4 Qaxa Q2j QpZ Qqh QZ3 Qaz Qagm QadW QSO Qlz.
Import Q9I Q9R Qalw.
Import Q5Y QGI Qan6 Qms Qaok QiK QNW.
Import Qzg Qap8 Qarh.
Import QZE Qcx.
Import QaeJ Q7x Qaxy QUw.

Import QaAW QsT Q7r QaGE.
Import QaPz.

Import Qps QXr Qasb Q7f Q8j.
Import QaFs QaB5 QaBr.
Import Qlo.
Import QbJ Qcg QiW QC4 QhO Q0z QT3 Qei Q0p QAO QzP QKU Qtn QZA Q0A QSj Q0B QNs QgC QWS Q0E QdF Qy2 Qfv Qcq QuA QoG QRt QbT Qii QdV QIu Qrx QlY QYa Qnn QUa QYh Qip Qcp QfN QfW QXm QYF QYi Qvd QKs Q0q Qth Qag QTc QJS QZ2 QWZ QjG QCf QUs QV1 QfV Qfh QgL Qgu QaM Qd8 Qct QeM QeZ QcG Qde Qbt Qdv Qdg QcI ProtectedGlobal Qfz QbB QbG Qfj Qak QbH Qfa QfA Qdb QeA Qbz QaZ Qa8 Qao QbO QcS Qef QdR Qda QcT Qev Qco Qd4 Qat Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qaw Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qdq Qhf Qg9 Qgz Qgq Qgs Qbu Qci Qhh Qg3 Qf5 Qhv Qb2 Qhl QgY Qhr QgG Qhu Qhx Qhm Qe9 Qhi Qfd Qe3 QeB Qeb Qfy Qdk Qfp Qhy Qjx QfE QcA Qdw Qjk QjW Qbc Qf8 QjO QmA Q0I Q1p Q1W Q2Y QFv Qn8 QPc QOK Qmr QDz Qxe Qsw Qjj QbM QfB Q2S QaC Qcv QaP QbL QaF QgV Qfw Qc7 QaJ Qbl QkH Qg0 Qg7 QfO Qlf QlQ QlR QiA QfJ QcD Qc9 Qds Qlh Qh3 Qi5 Qf4 QiE QhT Qfu QlS QhU QdK Qlx QlU QeQ Qhg QjT Qls QlW QlX Qlw Qe2 QfL Qdp Qd0 QmB Qea Qki QgP Qja QlD Qmi Qk3 Qjd QkU QiL Qh6 Qnd Qo0 Qmx QlE QzI QkA Qx1 QrJ Quo Q25 Qim.

Import Qby.
Import Qa0.
Import QaU.
Import Qaj.
Import Qau.
Import QaB.


Import Qgh.

Import Qcs.

Import QeH.
Import QF3.



Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.

Import QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV Q1Q.
Import QW0 QeC Qwp Qam Qcw Qab QaN QaW Qey QdT Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh.
Import Qly QgA Qbm QaL.
Import QtO QT Qah QU Qb7 Qan QQ Qaf QJ QN QdD QjX Qav.
Import QCp Qar Qaq QcV QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe Qn7 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx Qos Qb5 Qbn QiO Qae Qmd QvC QqG QaS Qcu QAS Qt6 Q1R Q2f Qlj Qbk.
Import Q0V.
Import Qem Qrk QOJ.
Import QYL Q0W QeE Qjc Qbf.
Import Qdc QX3 QtA Qcb Qgp QlH Qlq QdJ QeU QhA QdU QbW Qeu Q17 QfS QPu QP9 Q1J QVy.
Import Qg6 QOj QPA QFd QYA Q3x Q3W Q4l.
Import QEm QsX Q4y Qrh QiI Qva QeW QcH Qmu QjS Qd2 Qa4 Qrg QhW.
Import QVh.
Import QaDW Qn2 QqZ QLR Qnw Qew QZN QaQ QaE.

Import QtG Qab7.
Import QafC.
Import Qk1 QVe QQM QNF Qxb Qej QLf Qdm QJe QL8 Qo4 QMw Qc1 Qb0 QrZ QmI Qd5 QUZ.
Import QvY Qavn QatM QET QfG QOo Qaqa Q3X QRL Qapi Qvq QakK.

Import QVh Qaz8 Qaxe QaD Qck.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qam Qdh Qb0 QrZ QmI Qc1 Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import QvY QiK Qatp Qaz7 QKz.


Import QjX QG6 Qwp QtO QL8.
Import Q1K Qaie.
Import Qd8 QeM QeZ QcG Qde Qdv.
Import Qba Qfz QbG Qfj Qa0.
Import QbH QfA Qdb QeA Qbz Qa8.
Import QdR Qda QcT.
Import Qat Qak Qdo Qc8.
Import QcF Qfl Qez QbB Qe8 QfH QfK Qbi QcN Qag.
Import QfP QaZ Q6N.
Import Qf5 Qey.
Import Qdm.
Import Qdh QaaL QPr Qc1.
Import QaCd QasI QaFz QmI.

Import Qase.
Import QaLW.

Import QaN3.

Import QaN4.
Import Qaob.
Import QaMn QaJa QgY QagF Qbd.
Import QaNw QaNv.

Import Qasf.
Import QcE QaC Q28 QaG3.
Import QnZ QKz QaJX QaKJ QaH4.
Import QaGy Qapu.
Import QaLn QaIV.
Import Qty QaN5 QVh.


Import Qfa QgF Qbk QaU.

Import Qk2 Qcd QY.
Import Qbf Qjc QeE Qa4.

Import QaRS.
Import QbX.
Import Qc5.
Import Qd2 Qaz QjG QaL.
Import QU QaW Qc0 Qav QbR Qaj.
Import QRt.
Import QTb QeC QCp QiW.
Import QW0 Qbpw.
Import Qbpx.
Import QfE Qf9 Qrv Qbt.
Import QbU Qbw.
Import QcA.
Import Qcu Qpw Qn3 Qp3.
Import Qao QkR Qk0 Qax.
Import Qaa QvB QMi QiE QzE Qq3.
Import Qpq Qjr QcS.
Import QFQ Qam QbY Qlb QcI.
Import Qef.
Import QfM QdB QnH.
Import Qct Qdg QiB QfQ.
Import QaSy QaEZ QtE QwD Qcm QfC Qf1 QbO Qbjz Qbli Q0k.
Import Qc4 QbM QiI QdJ QdU QlC Qrg Qck QM2 QGl Qmb QJ QaN Qac Qd4 QaJ QQ QG QN QT Qaf Qab Qae Qdc Qby QdT QaS Qp5 QjW QLh.
Import Qa9 Qbb QbI QaO QaG QjO Qg6.
Import QaM7 QaOh QaGk Qapv QaeJ QOa QafC.
Import Q9R.
Import Qb7.
Import Qmu QhW Qar Qad QaQv Qbg6 QbiR.
Import QaIU Qdf Qe4 Qau9 QaB QM4 QadT Qm8 QaD QOo Qap3 Qapi QRL QaFt Qec QET Qbu7 Qbu8.
Import QaQb QbgY.
Import Qajy QbdV Qbfd QaSO Qbfe QbiQ.
Import QiK QbgX QvY Qatp Qb2 Qej QhO Qcg QbJ Qaq QZ Qan Qdj Qcs Qlj ProtectedGlobal Q5D QiO QhV.
Import Qavn QatM QaFj QajY QaIT.
Import Qa3 QakK QtG Q3X QrZ.
Import QX6 QWj QEm Qvq Qk1 Qwq QUZ Qlz Qbkt QazT.
Import QbsK.
Import Qaw QcL Qai QjC Qau QeP QaM Qtr QNy QaKb Qbda Qei Qblh Qa5k Qbc9 Qbra QkF QaGu QaD6 QtX Qagh QaI.
Import Qbah Qbai Qa2l Qbg7 Qbqk QbiS QbdW.
Import Qah Qa2o Qa0A Qaud Qa4R Qbqm.


Import QbcI Qbx4 QbBu Qav0 QvI QbEM.
Import Qag5 Qaig QbtQ QtE Qar QaG QpJ Qay3 Qk2 QaS QKS Qaz2 Qby3 Qbwe Qg6 QaD6 QapX Qbm5.

Import Qdx Qa5 QhQ QU Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QQe QQj Qav0 QbiV.
Import Qay QaH QJ QdG QaO Qag5 Qe0 Qk2 Qa9 QaI Qar QaG QMQ QaD QhU Qat QY.
Import QauO QaAu Qaud Qa7L Qbfi.
Import Qb7 QaBd Qbku Qcb QWV Qad Qau Qbb.

Import QaKb Qa2o QazT Qtr QbcI.
Import Qbms.
Import QaFc QoY QaVI Qa0E QbER QbLX Qbx5.
Import QbLY Qa7K QbBy QbQT Qd0 Qyy Qav0 Qag5 QbL4.
Import QbBz QbEX QnD QVm Qja QgP QFL.
Import Qbmv Qbvp QbFk QaZz QzT.
Import QbN.
Import QcE Qf2 QaY.
Import QmM.

Import Qpi.
Import Qa0 Qb6 Qu6 Qdt QmE QA7 QAi Qmq QkY QHs Qdz Qoy.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.

Import QTR QfX QpK Qp0 QTQ.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QhQ QbP Qaw QiZ Qhp QG3 Qio QzC.
Import QqG Qcm QcA Qcu QbO Qax Qf1.
Import QzL.

Import QbL.
Import Q65.
Import Q6l QxH.
Import QaH QdG Qa5 Qay.
Import QhB.
Import Qb3 Q3T Q5e QaOU.
Import Qdn QbbJ QbbK Qbo9.
Import QFk.
Import QYj QnP QbJT QBT Qcr Qa3 QNM QakB QgM.


Import QaP Qdr QapV.
Import Qazj QM0.
Import QaHT Q21.
Import QaDm Qvd.
Import QaNS QaC2 QKy QaM.
Import Q9o QaDK Qmy Qsz QhU QaCc Qjc Qoi Qcd.
Import QV0.
Import ProtectedGlobal QasJ Qc7 QeE.
Import Qcb.
Import Qi4.





Import QwY QOr QTr QbW Qk2 QdL QDZ QsV QPS Qzi Qix QhX QjS QaT Qbb.
Import Qbf QaR Qv9 QaG Qa9 Qa4 Qar Qbx QiI QlH Qd2 QbM.
Import QXE Q3n QKs QbSH.
Import QN QT QU QaX QaJ Qa7 QiG.
Import QIJ Qbc QnG Qav QaC.
Import QNn QaB.
Import QSp.
Import QSB.
Import QwR.
Import QQq QrA Qg0.
Import QDS.
Import Qti QO7 Qac.
Import Qg7 QaO QbI QaI QfZ QZ.
Import QRU Qde.
Import QRf.

Import Qdk Qco QfL QkA Qh6 Qaq QfJ.
Import Qab QUT QPj Qr1 QXW Qew Qah.
Import QxM.
Import QWF QcD Qjb.
Import Qs5 QFe.
Import Qc2.
Import QrJ Q94 Qak QY Qkr Qqq QaL QfB QQ Qae Qbd Qad QaF Qat.
Import Q23 Qe4 Qam QJ Qaf.
Import Qbs Qaa QcQ QadL.
Import QS5 QdF Qo2 Qbw.
Import QaZW Qb0Q QiJ Qh4 Q8C QbVA.
Import Qafv QwS Qbap QbcO Qbs2 Qces QcAA Qbbt QbQ0.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate source_work.
 
Section Entry.
Context {F:Type}.
Implicit Types y z start:state 64 F.
Lemma index_at_entry y:mapped y ->Yayl y ->calm y(Yh guestFn_idx_start_storage)Ya46.
Proof.
intros M(bs & pl & rows & n & bo & arr & tx & log & buf & cell & dir & floor & packet & bytes & msg & fence & first & owns & X & Ts & Pr & K & Fit).
destruct Ts as(RS & _).
pose proof RS as((h1 & old & fresh & warm & H1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & Old & Fresh & _ & (Rdy & _) & _) &
hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & (_ & ix & Name & Size & (Ready & _))) & _).
assert(h1=hp)as ->by(unfold Yo in H,H1;rewrite H in H1;injection H1 as ->;reflexivity).
refine(YezI y hp ix buf M K Fit Name Ready Size _).
destruct(Pr hp old fresh ix H Old Fresh(fun r I=>proj1(Rdy r(List.in_or_app _ _ _(or_introl I))))Name Ready)as(_ & _ & Ap).
intros b k Seg;pose proof(Ap buf 64 b k(conj eq_refl eq_refl)Seg)as Q;unfold YS in *;tauto.
Qed.
Lemma remove_at_entry start z y:mapped start ->reached QG.entry_call start YbX z ->reached YbX z(Yh guestFn_remove_storage_write)y ->
Yayl y ->calm y(Yh guestFn_remove_storage_write)remove_body_fee.
Proof.
intros M0 Rz Ry(bs & pl & rows & n & bo & arr & tx & log & buf & cell & dir & floor & packet & bytes & msg & fence & first & owns & X & Ts & Pr & K & Fit).
destruct(YcyJ start z y(proj1 M0)Rz Ry)as(_ & addr & slot & idx & _ & _ & _ & A & S & I & _).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS & _).
pose proof RS as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & src & R & Before & AI & _) & _)) & _).
destruct AI as(Acc & _ & AS).
exact(remove_quick X origin y src hp R packet dir addr slot idx Before M Acc(YdTi y hp dir _ _ M AS)(YaSZ y hp dir src R X AS)A S I).
Qed.
Lemma add_at_entry start z y:mapped start ->reached QG.entry_call start YbX z ->reached YbX z(Yh guestFn_add_storage_write)y ->
Yayl y ->calm y(Yh guestFn_add_storage_write)add_fee.
Proof.
intros M0 Rz Ry(bs & pl & rows & n & bo & arr & tx & log & buf & cell & dir & floor & packet & bytes & msg & fence & first & owns & X & Ts & Pr & K & Fit).
destruct(YaS4 start z y(proj1 M0)Rz Ry)as(_ & addr & slot & idx & nv & _ & _ & _ & A & S & I & _).
intros M Hh;revert M Hh.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M0 Rz)Ry)as M.
destruct Ts as(RS & _).
pose proof RS as(_ & hp & parts0 & records0 & zones0 & old0 & fresh0 & index0 & H & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & ((origin & src & R & Before & AI & _) & _)) & _).
destruct AI as(Acc & _ & AS).
intros M' Hh;exact(add_quick X origin y src hp R packet dir addr slot idx Before M Hh Acc(YdTi y hp dir _ _ M AS)(YaSZ y hp dir src R X AS)A S I M' Hh).
Qed.
End Entry.
End QcRo.

Module Qb7w.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qdt QcB QsZ QsE Qod Qkz QkE Qcx Qwr QCB QvA.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QMc QKm QJV.
Import Qaca Q91.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qbap QbcO QbRa QwY QwS.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import Qbyb QiJ Qws QaRt.

Import Qa0F QaOU Qbbw QbkJ.
Import words alignment.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Import option.
Import Qak QN QT.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import QUg Qt9 QiJ Qh4 QRM.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Import Qws.
Import QbEW QQJ QOT.
Import QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Qdn.
Import Qbap QbcO QbVI Qbs2 Qces QcAA QcRo Qbbt Qbbw QaOU Qbov.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Definition quick_call(f:mlstring):option N:=if bool_decide(f=strlit "idx_start_storage")then Some Ya46 else if bool_decide(f=strlit "add_storage_write")then Some add_fee
else if bool_decide(f=strlit "remove_storage_write")then Some remove_body_fee else None.
Definition Ybg3:N:=Eval vm_compute in match cquote YaG6 row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n|None=>0 end.
Print Ybg3.
Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed squote cquote Yi1.
Lemma low_checked:match cquote YaG6 row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n=?Ybg3|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Definition YcKz:N:=1948857181402522.
Lemma Ychy:forallb(fun p=>match row_quote p with Some n=>n<=?YcKz|None=>false end)YGf=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma YhTN:YcKz<=YaG6.
Proof. vm_compute;discriminate. Qed.
Lemma quick_cases f n:quick_call f=Some n ->(f=strlit "idx_start_storage" /\n=Ya46) \/(f=strlit "add_storage_write" /\n=add_fee) \/(f=strlit "remove_storage_write" /\n=remove_body_fee).
Proof.
unfold quick_call;destruct(bool_decide(f=strlit "idx_start_storage"))eqn:A;[apply bool_decide_spec in A;intros[= <-];auto|].
destruct(bool_decide(f=strlit "add_storage_write"))eqn:B;[apply bool_decide_spec in B;intros[= <-];auto|].
destruct(bool_decide(f=strlit "remove_storage_write"))eqn:C;[apply bool_decide_spec in C;intros[= <-];auto|discriminate].
Qed.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem covered_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys YbX z ->
settled YbX z witness_rate YaG6 Yi1 Ybg3).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _(YfeS Ydh Yf7)(YaI _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts & Entries & D & Env)sys z Root At.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ycg QG.entry_call(set_clock k s0)Y25).
{ intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof low_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YcjL YbX z witness_rate YaG6 row_quote row_open _ row_rows _ quick_call _ 60 Yi1 _ Q).
- intros p n Qp;exact(YoE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YoE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q YGf ->floor_ok q=true ->(forall y,reached YbX z q y ->calm y q b) ->settled YbX z witness_rate YaG6 q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)Ychy q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
refine(YdlS YbX z witness_rate YaG6 q n b(YoE _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl _ Calm).
exact(N.le_trans n YcKz YaG6 Y YhTN). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+ assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YGf)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YGf)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
+ assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YGf)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys z Root At _ y I Ry)).
Qed.
End Facts.
 
Definition low_scan_byte:N:=Eval vm_compute in(YI outer_loop+(economical_price+row_cost Ybg3 1747626))/120+1.
Print low_scan_byte.
Lemma low_unit:YI outer_loop+(economical_price+row_cost Ybg3 1747626)<=low_scan_byte*120.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:YaLu(economical_price+row_cost Ybg3 1747626)n<=scan_base+low_scan_byte*(120*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
change scan_base with(YaLu 0 0).
rewrite N.mul_assoc;unfold YaLu;rewrite N.mul_0_r.
revert H;generalize((YI outer_loop+(economical_price+row_cost Ybg3 1747626))*n).
generalize(low_scan_byte*120*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:
mapped z ->has_heap z ->YaOW z ->outer_delta sys z ->
room sys<=room z+d ->
Ych C YbX z Yi1 economical_price ->
normal_paid C YbX z Yi1 Ybg3 ->
Yga C z YbX(scan_base+low_scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite(proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite(proj2 Cell)in Y;injection Y as <-.
refine(Yacf C z _ _ _(Yd1H C z(economical_price+row_cost Ybg3 1747626)tx out m M H(Yb9Q C economical_price YbX z Ybg3 1747626 Pay Back _)Ts Slot Cell)_).
- intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum).
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qb7w.

Module QdfR.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT.
Import QWs Qapg.
Import QM8 QKM QqJ Qgp Qi4 Qyn.
Import QBG.
Import QdM.
Import Qy0.
Import QBr.
Import Quz.
Import QY QZ Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.









Import QVY.






Import Qig Qah.
Import QAO.











Import QUF QW5.
Import QjG.
Import QNX QTK QU0 QdU QqU Qes QcX.






Import QDz Qbx Qc4 QeU QgC QjO Qd2 Qva Qrh QFd.







Import QbR QqH QdL Qcs Qcn QqZ QgK QOy QOs Qta QAt QqW.
Import QWD QNu.
Import QnP.
Import QuV.
Import QKY Qnw Qye QcH Qo7 Quo Qjj QdJ QnS QMy QAQ QpL QzT.
Import QU8 QT5 Qyo Qr6 Qzi Qix QCI QvM QbM QMP QbA.
Import QUv Qeu.
Import QWq QWr QwS Qxh Qa4 QCo Qcb.

Import QKL QSF QTL.
Import QHk QUW QlH QVL QUj.
Import QQD QQT QUE QSl QTY.

Import QaA Qn8 QRO QE4 Qew Qas QVV Qyv QhO QbC Qan QGa Qg6 Qfn Qvv QAk QwY Qa6 QlT Qai QD3 Qx6 QWf QEO QaR QG Qaz QsV QtB QrX Qvu QdZ.
Import QP8 QJ4 QK0 Qbb Qbm QbW Qar QaO QaG QU Qad.
Import QT0.
Import QXs Qbf QfR QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz QZm.
Import Q5q Qdj.
Import QN QT Qaf QJ Qbw QbU QaL QaU Qo2 Qcg QbJ Qav Qap Qaa.
Import Qac QdF.
Import Qc0.
Import QzP QeW.
Import QasP QPS Qb7 QhW QaN.
Import QasD Q85 QIg.
Import QaqE.
Import Qaid QYY.
Import Qlq.
Import QarZ Qn2 Qmr Qbg Qam Qab.
Import QI5 QRj.
Import Qus QF9 QZ QfG QQA.
Import Qaaa Qf3 Qag.
Import QQ QT6 QTP QSf QaW QpB Qht.
Import QuY Qag2 Qar0 QSx QsT QdM QqJ.
Import QWs Qapg.
Import QM8 QKM Qgp Qi4 Qyn.
Import QBG.
Import Qy0.
Import QBr.
Import Quz.
Import QY Qaq.
Import HostMemory.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import alignment.
Import panLang.
Import lemmas.
Import QaA QcH Qn8 QbR QbM Qew Qas Qyv QhO QT QU QpL QbC QqH Qan QGa Qg6 Qfn Qvv QAk QwY QdL Qa6 QlT Qcs Qai QnP QJ Qcn Qac QqZ QgK Qr6 QOy QNu Qye QD3 QOs Qta QKY Qyo Qx6 QAt QEO Qo7 QJ4 Qix QN Qar QG Qaz QsV QvM Qxh QwS QtB QrX Qvu QqW Qcg QbJ QCo Qad Qeu QdZ QCI.
Import QOd QJp QJY QaU Qax QEd QaZ Qahh.
Import extra.
Import QWD.
Import QuV.
Import Qnw Quo Qjj QdJ QnS QMy QAQ QzT.
Import QU8 QT5 Qzi QMP QbA.
Import QP8 QUv.
Import QWq QWr Qa4 Qcb.
Import QKL.
Import QT0 QVY.
Import Qig QUE.
Import QAO.
Import Qc4 QbW.
Import QNX Qrh QTK QU0 QdU Qd2 QcX.

Import QDz Qbx Qva QeU QjO QFd.
Import QHk QUW QVL QUj.
Import QUF QSF QW5 QTL.
Import QQD QfR.
Import QQT QSl QTY.
Import QRO QE4 QVV QWf.
Import QK0 Qbb Qbm QaO.
Import QWh QWi QUM QWQ QVz QXg QVQ QXI QXS QVR QYz.
Import QZm.
Import Q5q Qdj.
Import QXx Qvq Qk1 Qf3 Qr6.
Import QAD Qal9 Qn0 Qah Qbi QbG Qaf Qaa.
Import Qac.
Import Qavv QhX Qv9 QlH Qad.
Import Qbf QjG Q4L QaG Qar QahH QbM.
Import Qes QqU QgC Qic.
Import QyA Qix QnP QpL.
Import QHF.
Import QzP QeW QUG QQa QajM Qad9 QaDF.
Import QbdJ QJ4 QXs QKY QLL QaR Qajl.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Definition sourceBase:N:=2701131776.
 
Import QtB QrX Qvu QpJ QhO QdfQ.
Import Qmd.
Import QaDa Qa7H Qcg.
Local Abbreviation body:=(Yh guestFn_process_unchecked_system_transaction).
 
Import Qbap.
Import QbcO.
Theorem system_directory input ctxt s0 fuel(sys out en b first_head z:S)packet bs pl rows n bo arr lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock fuel s0 in
base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->
reached QG.entry_call start Yaq out ->reached Yaq out body sys ->reached body sys Ybk en ->
reached Ybk en YbG b ->Yl b=Yl en ->
reached YbG b(While outer_guard Ydw)first_head ->Yl first_head=Yl b ->
evaluate(While outer_guard Ydw,first_head)=(None,z) ->lower<=clock z ->
reached YbG b YbX z ->YbhM start sys out en packet bs pl rows n bo arr ->
exists tx msg fence first h0 outer sources,Yia z tx h0 outer sources /\
(exists owns,YZ z bs tx msg fence first owns) /\
forall q y,List.In q YGf ->reached YbX z q y ->lower<=clock y ->Yayl y.
Proof.
intros D start Base U P Root To ToEn Build Frame Visit Entry1 Loop Time Site
(tx & log & buf & cell & dir & floor & stop & msg & fence & first & nib & tailfin & prev & v & Facts).
cbv zeta in Facts.
destruct Facts as(Cache0 & KeyDir & DirBuf & Ord & Low & PL & BO & BOend & Msg & KB & NB & L & F & I & Before & Hi & Align & BoArr88 & ArrBuf & ArrFloor &
Order & TxPacket & PacketStop & Entry & Bands & Cache & SourcePub & Limits & Published & Iterator & OldCache & Move & Limit & Old & PLName & FitPacket & Key & InputOrder & Sponge & DirFloor & Words & Builder).
destruct(Builder b Build Frame)as(Rb & Fields & initialX & Cb & Warm & Pair & Origin & Index & Workspace & Input).
pose proof(Yn _ _ _ _ _ _ Root To)as RootSys.
pose proof(Yn _ _ _ _ _ _ To ToEn)as Sys.
pose proof(YN _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ RootSys)as Code.
assert(Small:88<=w2n bs)by(change(w2n YF)with 2701132496 in Sponge;lia).
pose proof Cache0 as(hpS & world & q0 & _ & WorkS & (NameS & _) & _).
pose proof Entry as(ws & item & _ & Place & LiveEntry & _).
assert(Work:Yba start ws).
{ pose proof LiveEntry as(_ & _ & _ & _ & _ & KeyW & _).
rewrite(proj2(Yam _ _(proj1 decoder_keeps_ws)body sys _ _ Code ltac:(vm_compute;reflexivity)ToEn)),NameS in KeyW.
injection KeyW as <-;exact WorkS. }
assert(G:globals b=globals en)by exact(f_equal(@globals 64 HostMemory.HostMemory)Frame).
assert(Stable:YbA b msg).
{ pose proof(Yzy en b dir(w2n tx)Frame(proj1 Limits))
as(h & parts & records & zones & (H & _) & _ & Reads).
pose proof Input as((h1 & os & fs & ws1 & _ & _ & _ & _ & TxEnd & Fence & _) & _).
intros hp index Ptr Nm Ri a len Seg.
unfold Yo in Ptr,H;rewrite H in Ptr;injection Ptr as <-.
pose proof(Reads index Nm Ri a len Seg)as End;split;[left;lia|].
intros warm r p k WarmRows In R Piece;left.
pose proof(YH9 b msg warm WarmRows(proj1 Warm)(proj2 Warm)r In).
pose proof(YqX b _ r p k R Piece);lia. }
pose proof(Yd7 b _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Input)as Tabs.
set(Q:=fun(_:word 64)(_:N)=>False).
assert(Limit0:YdE b dir(YpO Q)).
{ pose proof Tabs as(_ & hp1 & parts & records & zones & _ & _ & _ & _ & Cat & _).
exact(YDw b hp1 dir parts records zones Q Cat(fun c l(J:Q c l)=>match J with end)). }
destruct(Yac6 item(w2n packet+96)tailfin en bs pl rows n bo arr tx log buf msg fence first Iterator)as(seed & Seed).
pose proof(YatH sys tailfin en b prev v bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first _ initialX seed item ws Q
(fun p k(J:Q p k)=>match J with end)Limit0(fun _ _ _ _ _ _ _ _ p0 k0(J:Q p0 k0)=>match J with end)
Seed Frame LiveEntry SourcePub(proj1(Bands ws item LiveEntry))ltac:(lia)ltac:(lia)ltac:(lia)TxPacket
(proj1 Cache)Limits OldCache Move Cb Pair Origin Limit Old Fields Index Workspace Input)as Init.
destruct(site_storage_finished input ctxt s0 fuel out en b first_head z bs pl rows n bo arr tx log buf cell dir floor packet stop msg fence first lower nib ws item tailfin seed Q
D Base Root Sys Build KeyDir DirBuf Ord Low PL BO BOend Msg Init ltac:(now rewrite G)ltac:(now rewrite G)L F I Before Hi Align Stable U P Time Cb Rb BoArr88 ArrBuf ArrFloor
Order Work Warm Frame Entry Bands Cache LiveEntry SourcePub Limits ltac:(lia)Published Seed PLName FitPacket Visit Entry1 Loop Site
InputOrder Sponge DirFloor Words(fun _ _ J=>match J with end) (fun _ _ _ _ J _=>match J with end) (fun _ _ _ _ _ J=>match J with end) (fun _ _ J=>match J with end))
as(h0 & outer & sources & Dir0 & Rt & All).
exists tx,msg,fence,first,h0,outer,sources;split;[exact Dir0|split;[eexists;exact Rt|exact All]].
Qed.
End QdfR.

Module QcAB.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Import QbEN Qb0H QaGn.
Import Qb0I Qbap QbcO QdfR QbVI.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Section At.
Variables(input:InputBlob)(ctxt:list(stcname*struct_info))(s0:S)(k lower:N).
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis U:YC QG.entry_call start(lower+1).
Hypothesis P:YB QG.entry_call start(lower+1).
Hypothesis Seeds:Yb3 start(lower+1).
Hypothesis Txs:Ygd start(lower+1+1).
Let M:mapped start:=conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D).
Theorem outer_entries sys0(z:S):reached QG.entry_call start sys_body sys0 ->reached sys_body sys0 YbX z ->
forall q y,List.In q YGf ->reached YbX z q y ->lower+1+1<=clock y ->Yayl y.
Proof.
intros Root0 At q y Q Ry Ty.
assert(Time:lower+1+1<=clock z)by(pose proof(YaH _ _ _ _ Ry);lia).
pose proof(Yad _ _ _ D)as Base.
destruct(Yfcv sys0 z(YN _ _(proj1 M)_ _ Root0)At)as(inc & b & fh & z1 & Route & Build & Frame & Visit & Entry & Loop & Tail & ->).
pose proof(evaluate_clock _ _ _ _ Loop)as T1;pose proof(YaH _ _ _ _ Visit)as T2;pose proof(YaH _ _ _ _ Build)as T3.
destruct(Ydca input ctxt s0 k lower inc D U P Seeds Txs(Yn _ _ _ _ _ _ Root0 Route)ltac:(lia))
as(sys & out & packet & bs & pl & rows & n & bo & arr & Root & To & Seen & Facts).
assert(ToEn:reached sys_body sys Ybk inc).
{ rewrite system_incorporate_shape in Seen;eapply reached_child;[exact Seen|apply seq_left_run]. }
destruct(QdfR.system_directory input ctxt s0 k sys out inc b fh z1 packet bs pl rows n bo arr(lower+1)D Base U P Root To ToEn Build Frame Visit Entry Loop ltac:(lia)Tail Facts)
as(tx & msg & fence & first & h0 & outer & sources & Dir & (owns & Tabs) & All).
exact(All q y Q Ry ltac:(lia)).
Qed.
End At.
Theorem YfcL:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
forall z,reached sys_body sys YbX z ->forall q y,List.In q YGf ->reached YbX z q y ->Yayl y).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
intros z At q y Q Ry.
exact(YfT6 2 y(outer_entries input ctxt s0(k+2)0 D U1 P1 Seeds Txs(YhN 2 sys)(YhN 2 z)
(You 2 _ _ _ _ Root)(You 2 _ _ _ _ At)q(YhN 2 y)Q(You 2 _ _ _ _ Ry)(N.le_add_l _ _))).
Qed.
Check Ydh. Check Yf7.
End QcAB.

Module QcAC.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import Qh4 QzL.
Open Scope N_scope.
Import Qae.
Import QbL.
Import Q65.
Import Q6l.
Import List.
Import ListNotations.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q8C ProtectedGlobal QeS Qbs2 QKs Qbbt.
Section Gaps.
Context {F:Type}.
Definition gap(p:prog 64):=forall(s t:state 64 F)r,mapped s->has_heap s->evaluate(p,s)=(r,t)->settles r=true->room t=room s \/ room t+32<=room s.
Lemma YiUZ key sh e q:gap q->gap(Dec key sh e q).
Proof.
intros Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection E as <- <-;discriminate S].
destruct(bool_decide _);[|injection E as <- <-;discriminate S].
destruct(evaluate(q,_))as[o z]eqn:B;injection E as <- <-;match type of B with evaluate(_,?en)=_=>exact(Q en z o M H B S)end.
Qed.

Local Abbreviation key:=(strlit "heap_ptr").
Lemma same {s t:state 64 F}:FLOOKUP(globals t)key=FLOOKUP(globals s)key -> room t=room s /\(has_heap s->has_heap t).
Proof.
intros A;split;[unfold room,YwO;rewrite A;reflexivity|].
intros(low & hp & E & H);exists low,hp;rewrite A;auto.
Qed.
Lemma Yf2P p q:globals_check key(routine_keeps_global key 8)p=true ->gap q ->gap(Seq p q).
Proof.
intros O Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[a u]eqn:L.
destruct(@same s u(globals_check_sound key _(Yvk key 8)p O s u _(proj1 M)L))as[A B].
destruct a;[injection E as <- <-;auto|].
rewrite <-A;exact(Q u t r(YP _ _ _ _ L M)(B H)E S).
Qed.
Lemma YiUX x sh f args q:routine_keeps_global key 8 f=true->gap q->gap(DecCall x sh f args q).
Proof.
intros P Q s t r M H E S;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection E as <- <-;discriminate S].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection E as <- <-;discriminate S].
destruct(clock s=?0)eqn:Z;[injection E as <- <-;discriminate S|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try(injection E as <- <-;discriminate S).
destruct(andb _ _);[|injection E as <- <-;discriminate S].
rewrite(proj1 M)in L.
destruct(@same s z(Yvk key 8 f P vs body ls rt L(set_locals ls(dec_clock s))z _(proj1 M)B))as[A Y].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Qe;injection E as <- <-;
pose proof(Q en y o(YP _ _ _ _ B M)(Y H)Qe S)as X;change(room en)with(room z)in X;rewrite <-A;exact X end.
Qed.
Theorem YezD:gap(Yh guestFn_idx_start_storage).
Proof.
apply YiUZ;do 3(apply Yf2P;[vm_compute;reflexivity|]).
apply YiUX;[vm_compute;reflexivity|].
apply Yf2P;[vm_compute;reflexivity|].
change(gap(Yq2 true));intros s t r M H E S;right;exact(proj1(YgPm s t r M H E S)).
Qed.
End Gaps.
End QcAC.

Module QceP.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qdt QcB QsZ QsE Qod Qkz QkE Qcx Qwr QCB QvA.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QMc QKm QJV.
Import Qaca Q91.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qbap QbcO QbRa QwY QwS.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import Qbyb QiJ Qws QaRt.

Import Qa0F QaOU Qbbw QbkJ.
Import words alignment.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Import option.
Import Qak QN QT.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import QUg Qt9 QiJ Qh4 QRM.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Import Qws.
Import QbEW QQJ QOT.
Import QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Qdn.
Import Qbap QbcO QbVI Qbs2 Qces QcAA QcRo Qbbt Qbbw QaOU Qbov.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Import QbEN Qb0H QaGn.
Import Qa0F QQJ QRx QOT.
Import Qbvo Qbbw QaOU QbkJ.
Import Qb0I QbQ9 Qbbt Qb7w QcAB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Import QcAC.
Definition lean_extra:N:=110000000000000.
Lemma short_changes:forallb(fun p=>match row_quote p with Some n=>n<=?lean_extra|None=>false end)(List.tl YGf)=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma changing_settled {F} root(start:state 64 F)q n b:
List.In q YGf ->row_quote q=Some n ->Ych witness_rate root start q n ->floor_ok q=true ->
(forall s,reached root start q s ->calm s q b) ->settled root start witness_rate lean_extra q b.
Proof.
intros In Price P Fl Q.
pose proof(proj1(List.forallb_forall _ _)Ychy q In)as Y;cbv beta in Y;rewrite Price in Y;apply N.leb_le in Y.
destruct In as[Eq|Other].
2:{ pose proof(proj1(List.forallb_forall _ _)short_changes q Other)as Z;cbv beta in Z;rewrite Price in Z;apply N.leb_le in Z.
exact(YdlS root start witness_rate lean_extra q n b P Fl Z Q). }
subst q;intros s t r k Re M H E S W.
destruct(Yip _ s t r Fl M H E(Yaeo r S))as(Rt & Ht);split;[|exact Ht].
destruct(YezD s t r M H E S)as[Eq|Lt].
- pose proof(Q s Re M H t r k E S ltac:(lia)W);rewrite Eq;lia.
- destruct(P s Re M H r t k E ltac:(intros ->;discriminate S)W)as(X & _);unfold owed in X;rewrite(Yaeo r S)in X.
assert(lean_extra*(room t+32)<=lean_extra*room s)by(apply N.mul_le_mono_l;lia).
assert(YcKz<=lean_extra*32)by(vm_compute;discriminate).
rewrite !N.mul_add_distr_r in *;lia.
Qed.
Definition lean_builder_rate:=witness_rate+lean_extra.
Definition lean_price:N:=Eval vm_compute in match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n|None=>0 end.
Lemma lean_checked:match cquote lean_extra row_quote row_open row_rows quick_call 60 Yi1 with Some n=>n=?lean_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.

Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed squote cquote Yi1.
Theorem system_low_row:covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)sys_body sys ->reached sys_body sys YbX z ->
settled YbX z witness_rate lean_extra Yi1 lean_price).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YfcL(YaI _ _ decoder_capped ws_environment)))).
intros input ctxt s0 k(Facts & Entries & D & Env)sys z Root At.
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & _).
pose proof(Yn _ _ _ _ _ _ Root At)as Rz.
assert(Dec:Ycg QG.entry_call(set_clock k s0)Y25).
{ intros ps p sh E;change(fst Y25)with(strlit "decode_witness_to_mpt")in E.
assert(Y:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "decode_witness_to_mpt"))=Some Qqf.decoder_body)by(vm_compute;reflexivity).
rewrite E in Y;cbn in Y;injection Y as ->;exact D. }
pose proof(row_quote_ok QG.entry_call(set_clock k s0)Dec Env)as Quote.
pose proof(row_rows_ok QG.entry_call(set_clock k s0)Dec Env)as Rows.
pose proof lean_checked as X;destruct(cquote _ _ _ _ _ _ _)as[n|]eqn:Q;[|discriminate X];apply N.eqb_eq in X;subst n.
refine(YcjL YbX z witness_rate lean_extra row_quote row_open _ row_rows _ quick_call _ 60 Yi1 _ Q).
- intros p n Qp;exact(YoE _ _ _ _ _ _ _ Rz(Quote p n Qp)).
- intros f ps body rt n L Fl Qf;exact(YoE _ _ _ _ _ _ _ Rz(Rows f ps body rt n L Fl Qf)).
- assert(Body:forall q b,List.In q YGf ->floor_ok q=true ->(forall y,reached YbX z q y ->calm y q b) ->settled YbX z witness_rate lean_extra q b).
{ intros q b In Fl Calm;pose proof(proj1(List.forallb_forall _ _)Ychy q In)as Y;cbv beta in Y;destruct(row_quote q)as[n|]eqn:Qq;[|discriminate Y];apply N.leb_le in Y.
exact(changing_settled YbX z q n b In Qq(YoE _ _ _ _ _ _ _ Rz(Quote q n Qq))Fl Calm). }
pose proof(path_mapped _ _ _ _ M Rz)as Mz.
intros f ps body rt n L Sp;destruct(quick_cases f n Sp)as[(-> & ->)|[(-> & ->)|(-> & ->)]].
+ assert(D1:coded(strlit "idx_start_storage")=Some(Yh guestFn_idx_start_storage))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_idx_start_storage)YGf)by(left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(index_at_entry y(path_mapped _ _ _ _ Mz Ry)(Entries sys Root z At _ y I Ry)).
+ assert(D1:coded(strlit "add_storage_write")=Some(Yh guestFn_add_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_add_storage_write)YGf)by(right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(add_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
+ assert(D1:coded(strlit "remove_storage_write")=Some(Yh guestFn_remove_storage_write))by(vm_compute;reflexivity).
rewrite(Yafv _ _ _ _ L)in D1;injection D1 as ->.
assert(I:List.In(Yh guestFn_remove_storage_write)YGf)by(right;right;left;reflexivity).
refine(Body _ _ I ltac:(vm_compute;reflexivity)_);intros y Ry;exact(remove_at_entry _ z y M Rz Ry(Entries sys Root z At _ y I Ry)).
Qed.
Definition low_system_tail:N:=Yd1I economical_price lean_price.
Definition low_system_literal:N:=Eval vm_compute in YL3 low_system_tail.
Lemma low_system_literal_eq:YL3 low_system_tail=low_system_literal.
Proof. vm_cast_no_check(eq_refl low_system_literal). Qed.
Theorem system_builder_low:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
Ych lean_builder_rate sys_body sys(Yh guestFn_update_builder_from_tx)low_system_literal).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YdBS(YaI _ _ economical_rate system_low_row)))).
intros input ctxt s0 k(Facts & Tables & Rate & Normal)sys Root s At Ms Hs.
change(reached sys_body sys Yro s)in At;change(Yga lean_builder_rate s Yro low_system_literal).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
destruct(Tables sys Root)as(Accounts & Outer).
destruct(Ydb1 sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-low_system_literal_eq;apply builder_paid;[exact Ms|exact(YaSY b s Fs(Accounts inc b Seen Build Fb))|].
intros z Rz Mz Hz.
pose proof(Yn _ _ _ _ _ _ At Rz)as Az.
pose proof(Yn _ _ _ _ _ _ Root Az)as Rs.
refine(Ylwk lean_builder_rate economical_price z lean_price Mz Hz(Outer z Az)_ _).
- intros x Rx Mx Hx;refine(YPG witness_rate lean_builder_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YoE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Az x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 
Theorem system_low_at rate:lean_builder_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
Ych rate sys_body sys(Yh guestFn_update_builder_from_tx)low_system_literal).
Proof.
intro Le;refine(Yb9 _ _ _ system_builder_low);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YPG lean_builder_rate rate s _ _ Le _ Ms Hs(H sys Root s At Ms Hs));exact builder_floor.
Qed.
Print low_system_literal.
End QceP.

Module QcAD.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Import Qws.
Import QbEW QQJ QOT.
Import Q8C QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Local Opaque evaluate Yi guestAst source_work.
Import QceP QhO.

Import Qbyc Qbvw QqD Qdn.
Definition YfFc:=(fst accounted |+ (strlit "htab_set",YbPQ)).
Definition YHB:=YdL(YaZ YfFc) (Yh guestFn_get_code).
Definition YdnI:=Eval vm_compute in match YHB with Some n=>n|None=>0 end.
Print YdnI.
Eval vm_compute in List.map(fun f=>YaZ YfFc(strlit f))["memeq";"htab_get";"sk_make";"ws_get_code";"htab_set"].
Lemma YfET {F}:@Ycm F YI(Yh guestFn_get_code)YdnI.
Proof.
refine(Ye7 _(YmI _ _ _ _ _ _(proj1(accounted_good F))set_declared(YbyW F))_ _ _).
vm_compute;reflexivity.
Qed.
End QcAD.

Module QcRp.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Import Qws.
Import QbEW QQJ QOT.
Import Q8C QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Local Opaque evaluate Yi guestAst source_work.
Import QceP QhO.
 
Definition scan_quote(p:prog 64):option N:=if floor_ok p then option_map rc(Yah5 trial_text accounted 60 p[])else None.

Lemma Yh5z:option_map(fun d=>fst(snd d)) (FLOOKUP Yi(strlit "get_code"))=Some(Yh guestFn_get_code).
Proof. vm_compute;reflexivity. Qed.
Definition YdYo(f:mlstring):option N:=if bool_decide(f=strlit "get_code")then Some QcAD.YdnI else None.
Definition scan_open:=List.map strlit["idx_start_account";"add_balance_change";"add_nonce_change";"add_code_change";"bal_ensure_account"].
Definition account_rate:N:=90000000000000.
Definition scan_cost:=squote account_rate scan_quote scan_open YdYo 60 Ydw.
Definition scan_fee:=Eval vm_compute in match scan_cost with Some n=>n|None=>0 end.
Print scan_fee.
Lemma scan_cost_ok:squote account_rate scan_quote scan_open YdYo 60 Ydw=Some scan_fee.
Proof. vm_cast_no_check(eq_refl(Some scan_fee)). Qed.
Section Account.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma scan_quote_ok p n:scan_quote p=Some n ->Ych 0 root start p n.
Proof.
unfold scan_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(Yah5 _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(YFS _ _ _ _ _ Fl),Yfu;intros s r t k M E Nt W;destruct(accounted_good F)as(Nm & All).
exact(proj1(cost_sound(known(fst accounted)(snd accounted))_ 60 p s[]o(known_ok F(fst accounted)(snd accounted)Nm All)(YbQ7 F trial_text 60(fst accounted)(snd accounted)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.

Local Opaque squote scan_quote account_rate scan_fee Ydw.
Theorem account_settled:settled root start 0 account_rate Ydw scan_fee.
Proof.
refine(Ye9F root start 0 account_rate scan_quote scan_open scan_quote_ok YdYo _ 60 Ydw scan_fee scan_cost_ok).
intros f ps body rt n D Fl;unfold YdYo;destruct(bool_decide _)eqn:Q;[|discriminate].
apply bool_decide_spec in Q;subst f;pose proof Yh5z as J;rewrite D in J;injection J as ->. intros[= <-].
apply YFS;[vm_compute;reflexivity|exact(Yfu _ _ _ _ QcAD.YfET)].
Qed.
End Account.

Print scan_fee.
End QcRp.

Module QcAE.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbi Qaf Qai Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ QY Qad Qae Qey Qax.
Import Qmb Qac QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 Qbt QaB QaW QbJ.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import finite_map.
Import panLang.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import SourceSemantics.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi QbkC Qayc Q7g.
Open Scope N_scope.
Import QMQ Qh6 Qa4 Qad Qc9 QaI Qdk Qra Qe0 QcnJ QD0 Q91.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
 
Import QaGn QiJ QeS.
Lemma outer_space {F}(s:state 64 F)hp r c:table_stride r=24 ->Ybb s hp r ->
Yj s(Yv r)24=panSem.Word c ->
w2n(Yv r)+88+128*w2n c<=w2n hp.
Proof.
intros Width R C;destruct(Yc4f s hp r R)as(_ & _ & d & D & _ & H & W & K).
rewrite C in D;injection D as <-.
destruct R as(_ & _ & _ & _ & _ & _ & _ & End & pos & next & live & slots & Layout & _).
destruct Layout as((_ & A2 & _) & K1 & K2 & _).
set(cap:=YcT(table_arrays_at r))in *.
rewrite Width in *;
lia.
Qed.
Definition outer_delta {F}(sys z:state 64 F):Prop:=
exists tx out c,FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) /\Yaj z tx 32 out /\Yaj z out 24 c /\
room z+160+128*w2n c<=room sys.
Lemma delta_from_directory(sys z:S)bs tx msg fence first owns h0 outer sources:
(forall h,Yo sys h ->w2n h<=w2n tx) ->
w2n tx+72<=w2n(Yv outer) ->
YZ z bs tx msg fence first owns ->Yia z tx h0 outer sources ->
outer_delta sys z.
Proof.
intros Limit Floor Tabs Dir.
pose proof Dir as(Ts & Slot & _).
pose proof Tabs as(hp & old & fresh & warm & Hp & _ & Cap & _ & _ & _ & _ & _ & _ & _ & _ & Fresh & _ & (Rdy & _) & _).
destruct(Yz6 _ _ _ Fresh(Build_record_table 32 20 24 8)ltac:(unfold tx_rows;cbn[List.In];tauto))as(r & Ir & Sr & _ & Width).
change(Yaj z tx 32(Yv r))in Sr.
destruct(Rdy r(List.in_or_app _ _ _(or_introl(List.in_or_app _ _ _(or_intror Ir)))))as(Rr & Away).
destruct(YcaY z hp r Rr)as(c & Cc & Dc & Le).
exists tx,(Yv r),c;split;[exact Ts|split;[exact Sr|split;[split;[exact Dc|exact Cc]|]]].
pose proof(proj2 Slot)as So;rewrite(proj2 Sr)in So;injection So as Eq.
rewrite <-Eq in Floor.
pose proof(outer_space z hp r c Width Rr Cc)as End.
unfold room,YwO,Yo in *;rewrite Hp;cbn[ValWord];rewrite(proj2(N.leb_le _ _)Cap).
destruct(FLOOKUP(globals sys)(strlit "heap_ptr"))as[[[h]| |]|]eqn:G;
try specialize(Limit h eq_refl);try destruct(w2n h<=?w2n Yy)eqn:Hi;
lia.
Qed.
End QcAE.

Module QdVz.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import SourceSemantics.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ QWV Qb3 Qay QaH.
Import string.
Import mlstring.
Import Ast.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl QdG.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import list.
Import finite_map.
Import SourceSemantics.
Import QUg Qt9 QiJ Qh4 QRM.
Open Scope N_scope.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Open Scope N_scope.
Import Qws.
Import QbEW QQJ QOT.
Import Q8C QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Local Opaque evaluate Yi guestAst source_work.
Import QceP QhO.
 
Definition scan_quote(p:prog 64):option N:=if floor_ok p then option_map rc(Yah5 trial_text accounted 60 p[])else None.
Definition scan_open:=[strlit "idx_start_account"].
Definition account_rate:N:=90000000000000.
Definition scan_cost:=squote account_rate scan_quote scan_open(fun _=>None)60 Ydw.
Definition scan_fee:=Eval vm_compute in match scan_cost with Some n=>n|None=>0 end.
Print scan_fee.
Lemma scan_cost_ok:squote account_rate scan_quote scan_open(fun _=>None)60 Ydw=Some scan_fee.
Proof. vm_cast_no_check(eq_refl(Some scan_fee)). Qed.
Section Account.
Context {F:Type}(root:prog 64)(start:state 64 F).
Lemma scan_quote_ok p n:scan_quote p=Some n ->Ych 0 root start p n.
Proof.
unfold scan_quote;destruct(floor_ok p)eqn:Fl;[|discriminate];destruct(Yah5 _ _ _ _ _)as[o|]eqn:B;[|discriminate];cbn[option_map];intros[= <-].
apply(YFS _ _ _ _ _ Fl),Yfu;intros s r t k M E Nt W;destruct(accounted_good F)as(Nm & All).
exact(proj1(cost_sound(known(fst accounted)(snd accounted))_ 60 p s[]o(known_ok F(fst accounted)(snd accounted)Nm All)(YbQ7 F trial_text 60(fst accounted)(snd accounted)(trial_text_ok F)Nm All)M(knows_none F s)B r t k E Nt W)).
Qed.

Local Opaque squote scan_quote account_rate scan_fee Ydw.
Theorem account_settled:settled root start 0 account_rate Ydw scan_fee.
Proof.
refine(Ye9F root start 0 account_rate scan_quote scan_open scan_quote_ok(fun _=>None)_ 60 Ydw scan_fee scan_cost_ok).
intros;discriminate.
Qed.
End Account.

Print scan_fee.
End QdVz.

Module QdVA.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ Qaf.

Import Qax QbB.
Import QJp QaU.
Import QJY QG Qdm Qb2 Qbk.
Import QOd.
Import QdH QaQ.
Import QU5 QcR.
Import QZd Qam Qbj Qf2 Qa1 Qb0.
Import panProps.
Import words.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QT3 Qbap QpJ QhO QcE.
Definition catches_driver(p:prog 64):=match p with
|Call(Some(_,Some _))f _=>negb(YOU f)
|_=>false end.
Lemma round_only:item_mark Yi1=true /\
forallb(YaE item_mark YOU)(functions guestAst)=true /\
forallb(YaE catches_driver YOU)(functions guestAst)=true /\
excludes_site catches_driver YOU YB6=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Definition clean(r:option(result 64)):=match r with
|None|Some(panSem.Return _)|Some panSem.Break|Some panSem.Continue=>True
|_=>False end.
Local Ltac resume_entry H :=
destruct H as(vs & Args & Lookup & Nonzero);
rewrite Args,Lookup, (proj2(N.eqb_neq _ _)Nonzero),fix_clock_evaluate.
Lemma clean_edge {F} p(s:state 64 F)q u:code s=Yi ->
child_run p s q u ->catches_driver p=false ->clean(fst(evaluate(p,s))) ->
clean(fst(evaluate(q,u))) \/ excludes_site item_mark YOU q=true.
Proof.
intros C Edge Safe;destruct Edge;
rewrite(evaluate_eqn _)at 1;cbn[evaluate_body];try rewrite fix_clock_evaluate.
- rewrite H,(proj2(bool_decide_spec _)H0).
change(set_var x val s)with(set_locals(locals s |+ (x,val))s).
destruct(evaluate(p,set_locals(locals s |+ (x,val))s));auto.
- destruct(evaluate(p,s))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;auto.
- rewrite H;cbn[ValWord];destruct(negb _);auto.
- destruct kind as[[dst[[tag[k h]]|]]|].
+ intros;right;refine(Yeh _ _(proj1(proj2 round_only))_ _ _ _ _ _ C H _).
exact(proj1(Bool.negb_false_iff _)Safe).
+ resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
+ resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- resume_entry H;destruct(evaluate(body,set_locals ls(dec_clock s)))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false)by(destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb].
destruct(evaluate(p,dec_clock s))as[[[ | | | | | | ]|]next];cbn[fst clean];tauto.
- rewrite H;cbn[ValWord].
assert(Nz:bool_decide(w=n2w 0)=false)by(destruct(bool_decide _)eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Nz,(proj2(N.eqb_neq _ _)H1);cbn[negb];rewrite H2;destruct H3 as[->| ->];auto.
- resume_entry H;rewrite H0,(proj2(bool_decide_spec _)eq_refl),H1,(proj2(bool_decide_spec _)H2),H3;auto.
- resume_entry H;rewrite H0,(proj2(bool_decide_spec _)H1),(proj2(bool_decide_spec _)H2);destruct(evaluate(q,_));auto.
Qed.

Theorem YjvB {F} (s t x:state 64 F)r0:
code s=Yi ->evaluate(YB6,s)=(r0,t) ->(r0=None \/ r0=Some panSem.Continue) ->
reached YB6 s Yi1 x ->exists y,evaluate(Yi1,x)=(None,y).
Proof.
intros C Run Mode Path.
destruct round_only as(Mark & Closed & Tables & Top).
assert(W:forall q u,reached YB6 s q u ->
clean(fst(evaluate(q,u))) \/excludes_site item_mark YOU q=true).
{ intros q u R;induction R.
- left;rewrite Run;destruct Mode as[->| ->];exact I.
- pose proof(YN _ _ C _ _ R)as Cp.
destruct IHR as[Ok|No].
+ exact(clean_edge _ _ _ _ Cp H(YaT _ _ Tables _ _ _ _ C Top R)Ok).
+ right;exact(YDk _ _ Closed _ _ _ _ Cp H No). }
destruct(W _ _ Path)as[Yes|No].
- destruct(evaluate(Yi1,x))as[[r|]y]eqn:E;[|eauto].
pose proof(Yih Yi1 eq_refl _ _ _ E)as Flow;destruct r;contradiction.
- change(excludes_site item_mark YOU Yi1=true)in No;vm_compute in No;discriminate.
Qed.
End QdVA.

Module QdfS.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Open Scope N_scope.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Import QaT9 QaGn QaRt.

Local Opaque evaluate Yi guestAst.
Import QbkJ QdVA.
 
Definition Ybz2 Z R m:N:=YI YbX+(1+(YI Ya9q+(1+(YI YaZh+(1+((Z+YI outer_loop+(YI outer_loop+R)*m)+YI Yame)))))).
Section Shared.
Context {F:Type}(C terminal:N).
Lemma YgRz root(z:state 64 F)e c:
Ych C root z Yi1 terminal ->
normal_paid C root z Yi1 e ->
(forall st,reached root z YgD st ->exists ptr d,Ya st(strlit "inner")ptr /\Yaj st ptr 24 d /\w2n d<=c) ->
normal_paid C root z YB6(e+row_cost e c).
Proof.
intros Pay Back Counts s r t k At M H Run Mode W.
assert(Local:Ych C YB6 s Yi1 e).
{ intros x Rx Mx Hx o y j E Nt Work.
pose proof(Yn _ _ _ _ _ _ At Rx)as A.
destruct(YjvB s t x r(proj1 M)Run Mode Rx)as(u & U).
rewrite E in U;injection U as U1 U2;subst o u.
split;[exact(Back x None y j A Mx Hx E(or_introl eq_refl)Work)|exact(proj2(Pay x A Mx Hx None y j E Nt Work))]. }
assert(B:normal_paid C YB6 s Yi1 e).
{ intros x o y j Rx;exact(Back x o y j(Yn _ _ _ _ _ _ At Rx)). }
pose proof(Yb9Q C e YB6 s e c Local B
(fun st R=>Counts st(Yn _ _ _ _ _ _ At R))s(reached_root _ _)M H)as Bound.
destruct Mode as[->| ->];exact(proj1(Bound _ _ _ Run ltac:(discriminate)W)).
Qed.
Theorem Yhg2(z:state 64 F)Z R tx out m:mapped z ->has_heap z ->Ych C YbX z YB6 Z ->normal_paid C YbX z YB6 R ->
FLOOKUP(globals z)(strlit "ts")=Some(ValWord tx) ->Yaj z tx 32 out ->Yaj z out 24 m ->
Yga C z YbX(Ybz2 Z R(w2n m)).
Proof.
intros M H Row Reg Ts Slot Cell.
assert(R0:reached YbX z(Dec(strlit "outer")One Yaof YsH)z)by(rewrite<-storage_tail_shape;apply reached_root).
unfold Ybz2;rewrite storage_tail_shape.
apply at_dec;[exact M|];intros v V Sv.
pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1.
assert(Ev:v=ValWord out).
{ unfold Yaof in V;cbn[eval extra.OPT_MMAP]in V;rewrite Ts in V.
destruct Slot as(Ds & Gs);cbn in V;destruct(classical_dec _)in V;[|discriminate V];unfold Yj in Gs.
change(n2w 32+n2w 0)%w with(n2w 32:word 64)in V;rewrite Gs in V;injection V as <-;reflexivity. }
subst v;set(y:=set_var(strlit "outer")(ValWord out)z)in *.
assert(Oy:Ya y(strlit "outer")out)by(unfold Ya;cbn[y set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(My:mapped y)by exact M.
assert(Hy:has_heap y)by exact H.
assert(Cy:Yaj y out 24(m))by exact Cell.
rewrite prep_shape in R1|-*.
apply at_seq;[apply YbtP;[reflexivity|exact My|exact Hy]|];intros u Eu Hu.
pose proof(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Eu))as R2.
destruct(assigned y u _ _ _ Eu eq_refl)as(w & Ew & ->).
pose proof(YYq y _ out m w Oy Cy Ew)as ->.
apply at_seq;[apply YbtP;[reflexivity|exact My|exact Hu]|];intros q Eq Hq.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Eq))as R3.
destruct(assigned _ q _ _ _ Eq eq_refl)as(x & Ex & ->).
cbn[eval]in Ex;injection Ex as <-.
unfold Yct8 in R3|-*;change(While outer_guard YB6)with outer_loop in *.
apply at_seq;[|intros p Ep Hp;apply YbtP;[reflexivity| |exact Hp]].
- refine(Yeka C Z YbX z _(strlit "i")(strlit "cap")YB6 _ m
(f_equal(fun a=>fst(fst(snd a)))builder_outer_controls)(f_equal(fun a=>snd(fst(snd a)))builder_outer_controls)Row Reg(reached_child _ _ _ _ _ _ R3(seq_left_run _ _ _))My Hq _ _).
+ unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- refine(path_mapped _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq outer_loop Yame)_)(seq_right_run _ _ _ _ Ep)));exact My.
Qed.
End Shared.
Section Combined.
Context {F:Type}(C terminal:N).
Definition Ye8d e:N:=terminal+row_cost e 1747626+e*2097152+Ybz1 e.
Theorem Ylcz(z:state 64 F)e:mapped z ->has_heap z ->YaOW z ->Ych C YbX z Yi1 terminal ->normal_paid C YbX z Yi1 e ->
Yga C z YbX(Ye8d e).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)Pay Back.
set(c:=(251658240-120*w2n m)/144).
assert(J:120*w2n m+144*c<=251658240)by(pose proof(N.Div0.mul_div_le(251658240-120*w2n m)144);unfold c;lia).
refine(Yacf C z _ _ _(Yhg2 C z(terminal+row_cost e c)(e+row_cost e c)tx out m M H(Yb9Q C terminal YbX z e c Pay Back _)(YgRz C terminal YbX z e c Pay Back _)Ts Slot Cell)_).
1,2: intros st At;destruct(All st At(N.le_0_l _))as(ptr & d & P & Sd & Sum);exists ptr,d;split;[exact P|split;[exact Sd|]].
1,2: unfold c;apply N.div_le_lower_bound;lia.
- pose proof(YfdD e(w2n m)c Le J)as T;unfold Ye8d.
assert(X:Ybz2(terminal+row_cost e c)(e+row_cost e c)(w2n m)=terminal+row_cost e c+e*w2n m+tail_cost e(w2n m)c)by(unfold Ybz2,tail_cost;ring).
rewrite X;pose proof(N.mul_le_mono_l _ _ e Le).
assert(R:row_cost e c<=row_cost e 1747626).
{ unfold row_cost;pose proof(YeA4 e c 1747626 ltac:(lia));lia. }
lia.
Qed.
End Combined.
End QdfS.

Module Qbyl.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qdt QcB QsZ QsE Qod Qkz QkE Qcx Qwr QCB QvA.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QMc QKm QJV.
Import Qaca Q91.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qbap QbcO QbRa QwY QwS.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QcAE QiJ Qws QaRt.

Import Qa0F QaOU Qbbw QbkJ.
Import words alignment.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Import option.
Import Qak QN QT.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import QUg Qt9 QiJ Qh4 QRM.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Import Qws.
Import QbEW QQJ QOT.
Import QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Qdn.
Import Qbap QbcO QbVI Qbs2 Qb7v QceO QcoI Qbbt Qbbw QaOU Qbov.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Import Qb7w QdVz.
Local Opaque YvG sharp_rows Yii paid_quote YaZ YwN full_rate Yah5 changed squote cquote Yi1.
Definition scan_limit:N:=380000000.
Definition YddB:Prop:=covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)Yar sys ->reached Yar sys YbX z ->
settled YbX z 31000000000000 59000000000000 Yi1 scan_limit).
Definition Yd0Q:Prop:=covered_starts(fun _ _ s0 k=>forall sys z,reached QG.entry_call(set_clock k s0)(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YbX z ->
settled YbX z 31000000000000 59000000000000 Yi1 scan_limit).
Import QdfS.
Definition YerS:=economical_price+row_cost scan_limit 1747626.
Definition YcaX:=Ybz2 YerS 0 0.
Definition low_scan_byte:N:=Eval vm_compute in(YI outer_loop+(scan_limit+row_cost scan_limit 1747626))/128+1.
Print low_scan_byte.
Lemma low_unit:YI outer_loop+(scan_limit+row_cost scan_limit 1747626)<=low_scan_byte*128.
Proof. vm_compute;discriminate. Qed.
Lemma low_affine n:Ybz2 YerS(scan_limit+row_cost scan_limit 1747626)n<=YcaX+low_scan_byte*(128*n).
Proof.
pose proof(N.mul_le_mono_r _ _ n low_unit)as H.
unfold YcaX.
rewrite N.mul_assoc;unfold Ybz2;rewrite N.mul_0_r.
revert H;generalize((YI outer_loop+(scan_limit+row_cost scan_limit 1747626))*n).
generalize(low_scan_byte*128*n);intros;lia.
Qed.
Theorem tail_from_low {F} C(sys z:state 64 F)d:
mapped z ->has_heap z ->YaOW z ->outer_delta sys z ->
room sys<=room z+d ->
Ych C YbX z Yi1 economical_price ->
normal_paid C YbX z Yi1 scan_limit ->
Yga C z YbX(YcaX+low_scan_byte*d).
Proof.
intros M H(tx & out & m & Ts & Slot & Cell & Le & All)
(tx' & out' & m' & Ts' & Slot' & Cell' & Bound)D Pay Back.
rewrite Ts in Ts';injection Ts' as <-.
destruct Slot' as(_ & X);rewrite(proj2 Slot)in X;injection X as <-.
destruct Cell' as(_ & Y);rewrite(proj2 Cell)in Y;injection Y as <-.
refine(Yacf C z _ _ _(Yhg2 C z YerS(scan_limit+row_cost scan_limit 1747626)tx out m M H(Yb9Q C economical_price YbX z scan_limit 1747626 Pay Back _)(YgRz C economical_price YbX z scan_limit 1747626 Pay Back _)Ts Slot Cell)_).
1,2: intros st At;destruct(All st At(N.le_0_l _))as(ptr & a & P & Sd & Sum);
exists ptr,a;split;[exact P|split;[exact Sd|lia]].
- eapply N.le_trans;[apply low_affine|apply N.add_le_mono_l,N.mul_le_mono_l;lia].
Qed.
End Qbyl.

Module Qb7x.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.

Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.

Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaRt QaWu Qcg QbJ QaUa.
Import HostMemory.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import Q5l QbkJ QceP QcRp.
Definition counted_price m tail:N:=YI Yro+(YI Yamd+(YI Y2A+(YI YazB+
(1+((account_row_price+YI account_loop+(YI account_loop+scan_fee)*m)+tail))))).
Theorem builder_counted {F}(s:state 64 F)tail tx acc m:mapped s ->has_heap s ->FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) ->Yaj s tx 16 acc ->Yaj s acc 24 m ->
(forall z,reached Yro s YbX z ->mapped z ->has_heap z ->Yga account_rate z YbX tail) ->
Yga account_rate s Yro(counted_price(w2n m)tail).
Proof.
intros M H Ts Slot Cell Tail;unfold counted_price.
pose proof(reached_root Yro s)as R0;rewrite builder_entry_shape in R0 at 2;rewrite builder_entry_shape at 1.
replace(YI Yro)with(YI(Dec(strlit "idx")One(Var Global(strlit "bal_index"))Yamd))by(rewrite <-builder_entry_shape;reflexivity).
apply at_dec;[exact M|];intros v V Sv;pose proof(reached_child _ _ _ _ _ _ R0(dec_run _ _ _ _ _ _ V Sv))as R1;clear R0.
set(y:=set_var(strlit "idx")v s)in *;unfold Yamd in *.
apply at_dec;[exact M|];intros w W Sw;pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ W Sw))as R2;clear R1.
pose proof(Yfdr y tx acc w Ts Slot W)as ->.
set(z:=set_var(strlit "aw")(ValWord acc)y)in *.
assert(Az:Ya z(strlit "aw")acc)by(unfold Ya;cbn[z set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
assert(Cz:Yaj z acc 24 m)by exact Cell.
replace(YI Y2A)with(YI(Dec(strlit "cap")One(Yccx(strlit "aw"))YazB))by(rewrite <-account_scan_shape;reflexivity).
rewrite account_scan_shape in R2|-* at 1.
apply at_dec;[exact M|];intros c Vc Sc;pose proof(reached_child _ _ _ _ _ _ R2(dec_run _ _ _ _ _ _ Vc Sc))as R3;clear R2.
pose proof(YYq z _ acc m c Az Cz Vc)as ->.
rewrite Yd7A in R3|-*.
apply at_dec;[exact M|];intros x Vx Sx;pose proof(reached_child _ _ _ _ _ _ R3(dec_run _ _ _ _ _ _ Vx Sx))as R4;clear R3.
cbn[eval]in Vx;injection Vx as <-.
match type of R4 with reached _ _ _ ?q=>set(u:=q)in * end.
assert(Mu:mapped u)by exact M.
assert(Hu:has_heap u)by exact H.
apply at_seq.
- refine(Yacf account_rate u _ _ _(Yeka account_rate account_row_price Yro s u(strlit "i")(strlit "cap")Ydw scan_fee m
(f_equal(fun a=>fst(fst(fst a)))builder_outer_controls)(f_equal(fun a=>snd(fst(fst a)))builder_outer_controls)
(YFS account_rate _ _ _ _ Yd69(Yfu _ _ _ _(account_row_work F)))(fun x r y w Rx Mx Hx E Nm W=>proj1(account_settled Yro s x y r w Rx Mx Hx E ltac:(destruct Nm as[->| ->];reflexivity)W))(reached_child _ _ _ _ _ _ R4(seq_left_run _ _ _))Mu Hu _ _)_).
+ unfold Ya;cbn[u set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
+ unfold Ya;cbn[u set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
+ apply N.le_refl.
- intros q Eq Hq.
refine(Tail q(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Eq))_ Hq).
exact(path_mapped _ _ _ _ Mu(reached_child _ _ _ _ _ _(reached_root(Seq account_loop YbX)u)(seq_right_run _ _ _ _ Eq))).
Qed.
End Qb7x.

Module QdVB.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import Qdt QcB QsZ QsE Qod Qkz QkE Qcx Qwr QCB QvA.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QMc QKm QJV.
Import Qaca Q91.
Import QGl QaH Qay Qag QgF Qaw QcL Qct.
Import QalR QZZ Q2j Qa5.
Import QL1 QYt QaZ QbB.
Import QalD Qadi Qci Qao.
Import Qbi Qcw Qdh Qb0 QrZ Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QSi QbX Qas Qem Qbs Qat Q49 Qc2.
Import QLu Qdb.
Import QbG QlA QjZ QYs Qg0 Qjm QdC QMl Qg7 QdF QYW.
Import QiW QfT QcT Qda Qi5 QZ QZb Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import QDD QZ0.
Import QtO Qos QT QU Qb7 Qan Qt6 QmI Qrg Qai Qc1 QvC QeW QdD QjX Qad Qav.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qcg Qac QbJ QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF.
Import QLL.
Import QhO QJS Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qajl Qa55 Qat4 Qbkz QaQQ Qbmo QtA Qatu QnD QAu QXp.
Import QagJ QpJ QbkC QaUa QaGn.
Import Qbap QbcO QbRa QwY QwS.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import Qbyb QiJ Qws QaRt.

Import Qa0F QaOU Qbbw QbkJ.
Import words alignment.
Import QU Qdz Qdt QQ QfX Qp0 Qxv Qd3 QmR.
Import Qiz QXz QaC.
Import Qg1 QqF.

Import QaP QRB.
Import QZ.
Import QWV Qb3 Qay QaH Q6m QT QtJ.
Import option.
Import Qak QN QT.
Import Q4G QdH QQ Qay QaH Qdn Qb6 Qdt Qb3 Qa1 Qnr Qaa QJ Qbu Qfi QaB Qc2 Qa8 Qam Qbl.
Import QbbB QbbC Qbhb QaM QcJ QU QzL.
Import Qiz Qg1 QRB Qd3 QtJ QG3 Qaue.
Import Qi2 Qnj QQE Qtx Qqg QCR QDC QazU QBd QwZ QCU Q6Y QuR.
Import QuJ Qgi Qgl QmQ.
Import QUg Qt9 QiJ Qh4 QRM.
Import QdG QGy Qbqp QpJ Q6k Q65 Q6l.

Import QDk.
Import Qws.
Import QbEW QQJ QOT.
Import QaOU Qa0F Qbqo QaWu Qnj Qqg QazU.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l QxH Q8C.
Import List.
Import Qdn.
Import Qbap QbcO QbVI Qbs2 Qb7v QceO QcoI Qbbt Qbbw QaOU Qbov.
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
Import QT QN QJ QGl Qb0 QaH Qay Qag QgF Qax Qab QQ Qaw QcL Qai Qct QbR QZ Qbk Qam Qaa QG.
Import alignment.
Import QalR Qo4 QZZ QaW Q2j Qa5 QaN Qah.
Import QL1 QYt QaZ QbB Qmb.
Import Qbu QaU QM7 QalD Qadi Qci Qa8 QeK QaM Qdb Qao.
Import words alignment.
Import SourceSemantics.
Import Qab Qbi Qcw QaN Qdh Qb0 QrZ QmI Qb7 Qwp QG6 QnZ Qey Qax.
Import Qmb QL8 QWl QKz.
Import QiK QSi QbX Qas Qem QeK QjN Qbs Qat Q49 Qc2 QaB QaW.
Import QLu Qn0 Qc1 Qa8 QaM Qdb Qam.
Import QG QT QN QJ QQ QbJ Qbt Qaf QU Qai QbG QlA QjZ QYs QY QaL Qg0 Qjm QdC QMl Qg7 QdF QYW Qcg.
Import QiW QfT QcT Qda Qi5 Qae QZ Qad QZb Qaa Qc0.
Import QiH QA5 Qt2 Ql8 QaQ QcQ QyS Qfo Qac Qaj Qau Qap.
Import Q0d Qo8 QEM Qre Qi9 QdE Qft.
Import Qad9 Q4I QDD QZ0.
Import finite_map alist.
Import QtO QcH Qos QY QT Qah QU Qb7 Qan Qt6 QmI Qrg QQ Qai Qaf Qc1 QJ QvC QeW QN Qar QG QdD QjX Qad Qav.
Import HostMemory.
Import QsX QPD.
Import Qly QaI Qa4 Qaq QaL Q1t QkM QeK Qbu QjN QaW Qac QjH.
Import Qae.
Import Qwk QiK.
Import QVK Qxi.
Import QCA.
Import Qaf.
Import QaB Ql7 QY Qtr QaM QQ QbZ Qbt Qab Q92 QJ Qw8 QvH Qe4 Qa8 QN QG QqT QlL Qam QAc Qaav.
Import Qvq QbM Qaz.
Import Q6j QI5 QSf Qn2 QqZ Qlq Qmr Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qaa Qde.
Import Q9u QT6 QSx QcX QbR.
Import Qxb Qlz QET QbH QaN Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import QfG.
Import QEd QCm Qwq.
Import QgK QmF Qcb QlV QzP Qig Qr6 Qqh.
Import QTP.
Import QaaC QM7 Q4I Qo4 QUG QQa QRA Qad9 Qavo QaDF Qajl.
Import QLL.
Import QpJ QhO QJS QagJ Qasr Qag5 QaR QaT Qa9 Qbm QaO Qar QaG Qaz9.
Import QMQ.
Import QGn QasG QaZq.
Import Qazi QAF QamW Qav0 Qvu QrX QtB QaYi Qayc Q7g.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QKm Q91 Qa7H Qbky QbiT Qbfh.
Import Basic Ast HostMemory.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Import QaIb.
Import panSem.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import QGy QAi Qdn QEW QDr QG1 QvA Qag5 QaGU Qasr QaK3 QaM Qc9 QaI QaF QaJz QhO QJS QW6 QagJ QamW QXA Qh4.
Import Qab QaT9 QaGn.
Import QaRt QaWu Qcg QbJ QaUa.
Import QjV Qgi Qgl QmQ Qqf QJP QC8 QhM QkJ Qws.

Import Qac QJV Qam Qaf QbdZ.
Import QbQI Q5l QbkD Qbhe Qa2v QaRt Qws QaNc QaIb QbiT Qbky Qa7H Qbfh QD0 QKm Qgl Qgi QkJ QhM.
Import QbEN Qb0H QaGn.
Import Qa0F QQJ QRx QOT.
Import Qbvo Qbbw QaOU QbkJ.
Import Qb0I QbQ9 Qbbt Qb7w QcAB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation sys_body:=(Yh guestFn_process_unchecked_system_transaction).
 
Import QcAC.
Import QcRp Qbyl QdfS Qb7x.
Definition low_system_tail:N:=Ye8d economical_price scan_limit.
Definition low_system_literal:N:=Eval vm_compute in Qb7x.counted_price 2097152 low_system_tail.
Lemma low_system_literal_eq:Qb7x.counted_price 2097152 low_system_tail=low_system_literal.
Proof. vm_cast_no_check(eq_refl low_system_literal). Qed.
Section Systems.
Hypothesis system_low_row:Yd0Q.
Theorem system_builder_low:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
Ych account_rate sys_body sys(Yh guestFn_update_builder_from_tx)low_system_literal).
Proof.
refine(Yb9 _ _ _(YaI _ _ Ydh(YaI _ _ YdBS(YaI _ _ economical_rate system_low_row)))).
intros input ctxt s0 k(Facts & Tables & Rate & Normal)sys Root s At Ms Hs.
change(reached sys_body sys Yro s)in At;change(Yga account_rate s Yro low_system_literal).
unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
destruct(Tables sys Root)as(Accounts & Outer).
destruct(Ydb1 sys s(YN _ _(proj1 M)_ _ Root)At)as(inc & b & Seen & Build & Fb & Fs).
rewrite <-low_system_literal_eq.
destruct(YaSY b s Fs(Accounts inc b Seen Build Fb))as(_ & tx & acc & m & Ts & Slot & Cell & Le).
refine(Yacf account_rate s _ _ _(Qb7x.builder_counted s low_system_tail tx acc m Ms Hs Ts Slot Cell _)_).
2:{ unfold Qb7x.counted_price;do 5 apply N.add_le_mono_l;apply N.add_le_mono_r,N.add_le_mono_l,N.mul_le_mono_l;exact Le. }
intros z Rz Mz Hz.
pose proof(Yn _ _ _ _ _ _ At Rz)as Az.
pose proof(Yn _ _ _ _ _ _ Root Az)as Rs.
refine(Ylcz account_rate economical_price z scan_limit Mz Hz(Outer z Az)_ _).
- intros x Rx Mx Hx;refine(YPG QOT.witness_rate account_rate x _ _ _ _ Mx Hx _);[vm_compute;discriminate|exact scan_floor|].
exact(YoE _ _ _ _ _ _ _ Rs Rate x Rx Mx Hx).
- intros x r y w Rx Mx Hx E Nm W.
exact(proj1(Normal sys z Root Az x y r w Rx Mx Hx E ltac:(destruct Nm as[-> | ->];reflexivity)W)).
Qed.
 
Theorem system_low_at rate:account_rate<=rate ->covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)sys_body sys ->
Ych rate sys_body sys(Yh guestFn_update_builder_from_tx)low_system_literal).
Proof.
intro Le;refine(Yb9 _ _ _ system_builder_low);intros input ctxt s0 k H sys Root s At Ms Hs.
refine(YPG account_rate rate s _ _ Le _ Ms Hs(H sys Root s At Ms Hs));exact builder_floor.
Qed.
End Systems.
Print low_system_literal.
End QdVB.

Module QbBP.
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
Import QsX QPD QlL QpZ.
Import Qly Qa9 QaI Qar Qa4 Qaq QY QaL Q1t QkM QeK QaM Qbu QjN QaW Qcg Qaa QJ Qac Qa8 QbJ QjH.
Import QQ Qab Qam Qae Qde.
Import QaB Qwk QiK.
Import QVK Qxi.
Import QCA.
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
Import Qk1 Qvq QbM Qaz.
Import Q6j QI5 QUG QSf Qn2 QqZ Qlq Qmr Qr6 Qo7 QcH QtG QEm QsT Qew QdZ Qck QOa QhW Qn0 Qcn.
Import Qg6 Qht Qau Qaj QuY Qus Qnw QpZ Qde.
Import QQa Q9u QT6 QSx QcX QbR.
Import Qo4 Qxb Qqh Qlz QET QbH Qaax Qbk QaU Qb4 Qba Qmv Qby Qah Qb2.
Import Qig QfG.
Import Qaq0 QRA Q1y QapP QDN QEd QCm Qwq QajL QgF Qdv QZ QpB Qzn QTP.
Import QSa Qaq1 QarA Qaqb QQw Qtp Qdm QVe.
Import QamB.
Import QalA.
Import Qtb.
Import QKP.
Import QMR Qcx QaN.
Import Qaa.
Import Qagb Qms.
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
Import QG QN Qai QQ QY QaM Qb2 Qb7 QpB Qec Qam Qa8 Qbt QJ Qac QjH QbJ QeW QpZ QCA QHq Qzg QTE QIy QagS QG8 Q1A Qafb.
Import QtG Qtp Qau Qaj Qab Qaiu QaoH QNC QRA QQw QXx Qk1 Qvq QfG Q1y Qzn QDN.
Import Qat2 QSa Q0h Qta.
Import Qago Qaiv QabD Qaif Qari Q6J QabR Qawy Qawz Qahy QKB QCn Qtb Qt8 QxB QxS Qako QqW Qc1 QcA QLL Qly QgA QvH QAD QKP Qn7.
Import Qms QRw QaKV QaIx QaKW Qasp Qafo Qab9 Qqb.
Import QaMv QayF QAr QmW Qdv.
Import QaL8 QaOl QWj QX6 Qad9 Qajl Qawf QaL7 QzP Qahz QaBL QiH QaOm.
Import QaL9 QaOo QavF QaM9 Qaz9 Q7Y Qwr QCB Qazw Qeo QjQ.
Import QaBs QGn.
Import QTu.
Import QLS.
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
Import Q9I QUZ Q9R QOo Qalw.
Import Q5Y Qms Qaok.
Import Qzg QUw Qap8 Qarh QeW.
Import QZE.
Import QCA.
Import Q7x QaeD QWj QaaC.
Import Qbo QMq QSY QSw QbC QrE QdI QBS QMJ QCk QaA QjH QaUF QaH6 QCv QGI QaL QD2 QDw QqY Qrc QdU Qc4 Qem QeU Qnn QfW QfN Qcs Qan Qaj QQ QG QN QJ Qaf Qaa Qad Qbx Qa9 Qbm Qcb Qcq Qbn QaT QaO Qb5 Qbb QcV Qar Qaq Qaz Qas QbX QZ QY QaI Qac QU Qae Qab Qcp QHU Q3a Q4Z Qtm QRv Q3o Qa2 ProtectedGlobal Qdq Qau Q3r QbM Q3U QgJ Qbg QbT QT QQL Qag QrB Q3L Qoa Q5o Q4E QaM QlL Qn0 Qaw Qat Qam QA9 Q5P QOu Q5O Q3K QqT QAG QPk QgA Quu QaF Ql7 QEu Qkg Qci QcR Q6r Q6s QLu QiK QpB QdT QnZ Q7w QYv Q5Q Q3b Q7h Qbu Q5p QVq Qe4 Q7U QMX QbL QjN QaW Q9O QaaN Q1u Qbe Q9l QeP Qa3 QsU Qei Qfo Qiw QbD QaB QbR Qabz Qadx Qc2 Q9p QsQ QabJ QgF QZ3 Qb7 Qa8 Qae8 Qaox Q9G QSd Qah QeH Qba Qc1 Qann QaOJ Qm8 Qb4 QaPp Qwk Qbt QeK QEd QET Qe3 Qdh Qb2 Qly QQ0 Qiu QaFB QaJL QaHX QaLK QaAj QaN6 Qamq Qasj QpZ Qae9 QasB QL1 Qmb Qb0 QarT QJe QaSE QaRg QaR1 QNo QuT QP6 QRh Qqh QBR QaVt QaWe QJO Qtp QvY Qapv QPD QhK QQ5 QbK Qcg QaEa QaR0 QaQG QaWf QaW5 QbJ QPm Q7b QN6 QiN QaJk QaRh QyY QaRW QaFA Qdv QQR QNW QP3 QSO Qfd QaTS QaTl Qau4 QaPY QadV QamY Qf8 Qqz QaUB Qao QaE QaD QaUC QaLp Qn7 QasN QagR QSi QjX Qafk QagZ QNF QWl Qdm Q67 Qt6 QG6 QmI Qd5 Qc0 Qav Qbs Qey QaLb Qsw QcP QdV QlY QaFf Qip QoG QdR QuA Qfv QfS Qii Qa4 QBv QaG Qe0 QfT QcT Qfy Qck Qmy Qak QfV Qfh QgL Qgu Qd8 Qct QeM QeZ QcG Qde QaS Qdg QcI Qby Qfz QbB QbG Qfj Qa0 Qfa QfA QeA Qbz QbO QcS Qef QbI Qda Qbi QdD Qev Qco Qd4 Qdo Qc8 QcF Qfl Qez Qe8 QfH QdB QfK QcN QgE QfQ Qgy Qgm QfM QgO Qfs QgQ Qgo QgT QgH Qgv QgU QgI Qf6 Qgc QeF Qfr Qg2 Qg4 QgX Qg5 Qcm Qhc Qha Qhb QfP QeY Qhe Qg8 QcM QgN Qhf Qg9 Qgz Qgq Qgs Qhh Qg3 Qf5 Qhv Qhl QgY Qhr QgG Qhu Qhx Qhm QeC Qe9 Qhi Qej QeB Qeb QFq Qe2 Qhy QaJd QaUE Qalc Qanm QdZ Qih QaeQ Qcw QrZ Qwp QL8 QKz Q49 QMv QbN Qame QakZ QasC QaWg Qarf QasX QamM QatC QasY QasZ QBb QaHR QaKf Qg1 Q38 Q53 Q52 Q0w QaTR QaTO QaTe QaTd QOb QFQ QaQx QcL QaTk Qiq Qf9 Qbd QaQE QaPq QnV Qbw QaWh QaQF QGl QaH Qay QalR Q2j Qa5 QM7 QalD.
Import Qan6 QaRZ Qax QQn Qkb QaZ QaU QbH Qo4 Qxb Qlz QYt Qbk Qdb Qadi QAc QEz QaMX QZX Qan4 Q0m QZZ QEY QaGV Qk1.
Import Qgi Qgl QhM QkJ QD0 QSN QOe QZW QaY2 Qa0h Qwr QCB Qazw QayF QdC QcB Qcx QaBs QX6 Qf1 Qai QaN.
Import QaZp.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
 
Import QaU Qaa QvI Qa2s QaVJ Qa1w Qa2t QbdY Qbom Q0K Q4h QzC QaP.
Import Qh4 QnC QaPE QaT8 Qt9 QuR QJ9 QmQ Qqf Qat4 QaQQ Qa83 Qam Qb0 Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.
Import QaSb QcL Qaw QdC Qax.
 

Import QdVu QcQn QbkB Qbmp Qa4S Qws Q5l QbEN Qa2v QaRr Qbmu Qbvo QOT QNZ.
Import Qded Qdef.
 
Import QbQ9.
Import QdVB.
Definition precise_builder:Prop:=covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)Ysy sys ->Ych lean_rate Ysy sys YaiT low_system_literal).
Theorem precise_builder_ok(Scan:Qbyl.Yd0Q):precise_builder.
Proof. refine(system_low_at Scan lean_rate _);vm_compute;discriminate. Qed.
Definition system_list:list(mlstring*N):=((strlit "merge_tx_into_block",YcDe)::YoU).
Definition system_seed:list(mlstring*N):=((strlit "update_builder_from_tx",low_system_literal)::low_rows).
Definition system_rows:list(mlstring*N):=Eval vm_compute in match row_table[] (Yh7 system_list)system_seed[strlit "incorporate_tx_into_block"]with Some l=>l|None=>[]end.
Definition system_flat:N:=Eval vm_compute in match row_price[] (Yh7 system_list)system_rows Ysy with Some n=>n|None=>0 end.
Definition system_price:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma system_rows_are:row_table[] (Yh7 system_list)system_seed[strlit "incorporate_tx_into_block"]=Some system_rows.
Proof. vm_cast_no_check(eq_refl(Some system_rows)). Qed.
Lemma system_computed:YOa(row_price[] (Yh7 system_list)system_rows Ysy)system_flat=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Lemma system_price_is:system_flat+lean_rate*251658241=system_price.
Proof. vm_compute;reflexivity. Qed.
Section System.
Context(start:state 64 HostMemory.HostMemory).
Local Opaque Yh7 YoU low_rows row_table row_price system_rows.
Theorem system_paid_at:List.Forall(Ycg QG.entry_call start)YoU ->(forall sys,reached QG.entry_call start Ysy sys ->Yfq lean_rate Ysy sys(Ydb low_rows)) ->
(forall sys,reached QG.entry_call start Ysy sys ->Ycj Ysy sys merge_program YcDe) ->
(forall sys,reached QG.entry_call start Ysy sys ->Ych lean_rate Ysy sys YaiT low_system_literal) ->
Ych lean_rate QG.entry_call start Ysy system_flat.
Proof.
intros G Rows Merge Builder x Rx Mx Hx.
assert(Gl:List.Forall(Ycg Ysy x)system_list).
{ apply List.Forall_cons;[exact(put_given _ _ _ _ _ YaNq(Merge x Rx))|].
refine(List.Forall_impl _ _ G);intros a;exact(YaHA _ _ _ _ Rx a). }
pose proof(YIu Ysy x system_list Gl)as E.
assert(Seed:Yfq lean_rate Ysy x(Ydb system_seed))by exact(Y38 _ _ _ _ _ _ _ Ybp9(Builder x Rx) (Rows x Rx)).
pose proof(Ybkn lean_rate Ysy x[] (Yh7 system_list)_ E(List.Forall_nil _)system_seed system_rows Seed system_rows_are)as Paid.
exact(Yatu lean_rate Ysy x[] (Yh7 system_list)system_rows Ysy system_flat E(List.Forall_nil _)Paid(some_value _ _ system_computed)x(reached_root _ _)Mx Hx).
Qed.
End System.
Theorem system_paid:Yjj YDV YDg ->YJF ->Yd02 ->precise_builder ->YGj lean_rate Ysy system_flat.
Proof.
intros G Bl M B;refine(Yb9 _ _ _(YaI _ _(low_lists G Bl)(YaI _ _ M B))).
intros input ctxt s0 k((L & Rows) & Mg & Bd);exact(system_paid_at _ L Rows Mg Bd).
Qed.

Definition checked_small:N:=Eval vm_compute in YbSe(YaGd system_flat).
Definition tail_small:N:=Eval vm_compute in YbSe(YayX checked_small).
Lemma small_computed:YOa(YaGd system_flat)checked_small=true /\YOa(YayX checked_small)tail_small=true.
Proof. split;vm_cast_no_check(eq_refl true). Qed.
Definition requests_price:N:=Eval vm_compute in 200+Qbmu.receipt_extra+tail_small+lean_rate*251658241.
Lemma requests_price_is:200+Qbmu.receipt_extra+tail_small+lean_rate*251658241=requests_price.
Proof. vm_compute;reflexivity. Qed.
Theorem requests_phase:Yjj YDV YDg ->YJF ->Yd02 ->precise_builder ->phase_ok Requests requests_price.
Proof.
intros G Bl M B;rewrite <-requests_price_is.
exact(requests_rated_small lean_rate system_flat checked_small tail_small(system_paid G Bl M B) (some_value _ _(proj1 small_computed)) (some_value _ _(proj2 small_computed))).
Qed.

Definition small_system:N:=Eval vm_compute in system_flat+lean_rate*251658241.
Lemma small_system_eq:system_flat+lean_rate*251658241=small_system.
Proof. vm_compute;reflexivity. Qed.
Theorem small_system_phase:Yjj YDV YDg ->YJF ->Yd02 ->precise_builder ->phase_ok SystemCall small_system.
Proof.
intros G Bl Mg Bd;refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh)(system_paid G Bl Mg Bd))).
intros input ctxt s0 k((D & Facts) & Sys).
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M B(YhK _(proj1 M)Sites))as(U & P).
intros u r z j At Mu E Nt W.
pose proof(Ya65 _ _ _ _ _ Sys u r z j At Mu(Ydb7 _ u M B U P At)E Nt W)as Le.
rewrite <-small_system_eq;pose proof(N.mul_le_mono_l _ _ lean_rate(Yd07 _ u M B U P At));lia.
Qed.
End QbBP.

Module Qb03.
Import words.
Import lemmas.
Import asm.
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
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QU QY Qvy Qdf Qbv Qac QaP Qav QaW QazD Qbs QcE QKy QaM Qc0 QaB QaZ Qq8 QaD QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR Qj8 QauB ProtectedGlobal Qah QqC Qa4e QaPb QaQ6 QaOD Qay QaH Qab QbB.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Open Scope N_scope.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.

Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Import Q1c.

Import QaJ5.
Definition Yd3s:=(strlit "htab_set",Qbyc.YbPQ)::(YavS++YajM).
Lemma YlFz {F}:@Ydk F(listed Yd3s).
Proof.
unfold Yd3s;refine(YbiR _ _ _ _ _ _ _ Qbvw.set_declared(Qbyc.YbyW F)).
exact YN6.
Qed.
Definition union_step:N:=Eval vm_compute in match YdL(listed Yd3s)YbWO with Some n=>n|None=>0 end.
Print union_step.
Lemma union_step_checked:YdL(listed Yd3s)YbWO=Some union_step.
Proof. vm_compute;reflexivity. Qed.
Definition union_counted n:=14+(4+union_step)*n.
Definition YbSr:N:=Eval vm_compute in 100+5*union_counted 3145727.
Print YbSr.
Theorem counted_union_work {F}(s:state 64 F)src count n:
mapped s ->Ya s(strlit "src")src ->Yj s src 24=panSem.Word count ->w2n count<=n ->n<2^63 ->
Qdx.YbV s YA9(union_counted n).
Proof.
intros M Src Count Le Small.
set(loop:=While(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap")))YbWO).
assert(Exact:Qdx.YbV s YA9(union_counted(YHN count))).
{ set(work:=YI loop+(YI loop+union_step)*YHN count).
replace(union_counted(YHN count))with(declaration_work YA9(1+(work+2)))
by(unfold union_counted;change(5+(2+(1+(4+(4+union_step)*YHN count+2)))=14+(4+union_step)*YHN count);lia).
apply(YVM YA9 s(1+(work+2)));intros cap A.
pose proof(YsV _ _ _ _ _ _ Src Count A)as ->;intros i[= <-].
set(entry:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord count)s)).
apply(YGN loop(panLang.Return(Const(n2w 0)))work 2 entry M);[|exact(@Ye7 F _ YN6(panLang.Return(Const(n2w 0)))2 eq_refl)].
apply(YcBx entry(strlit "i")(strlit "cap")YbWO count union_step eq_refl eq_refl eq_refl(@Ye7 F _ YlFz _ _ union_step_checked)M);
unfold entry,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
pose proof(Ya5Y count n Le Small)as V.
intros r t k E Ok W;pose proof(Exact r t k E Ok W)as B.
pose proof(N.mul_le_mono_l _ _(4+union_step)V);unfold union_counted in *;lia.
Qed.
End Qb03.

Module QdVC.
Import words.
Import lemmas.
Import asm.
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
Import Qak QaI QcD QWF Qaf QaX Qat QZ Qag Qbe QfI QFe Qbd QU QY Qvy Qdf Qbv Qac QaP Qav QaW QazD Qbs QcE QKy QaM Qc0 QaB QaZ Qq8 QaD QaL Qae QaJ QyX QG4 QrK QaHU Qar Qr3 Qbx Qa9 Qch QaU Qax Qao QcR Qj8 QauB ProtectedGlobal Qah QqC Qa4e QaPb QaQ6 QaOD Qay QaH Qab QbB.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QrN QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Q91.
Import QkJ QaTt QXL Qml QaKr QUo QLl QDk QaSP QaNc Qaca QaDZ QaTu QhM Qqf QmQ QpT QsE.
Open Scope N_scope.
Import Qb0 Qib QaDZ Qa0B QaJ5 Qpc Qbl QsE Qaa Qb6 Qjw QrN Qwv Qa1 QG.
Import QU QcE QaP QQ QDB QXU QaXm Qj8 Qa4f QaD QaOD QaPb QaQ6 ProtectedGlobal Qb3 Qay QaH QdG QbP Qdn.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panSem panProps.
Import panLang.
Import Ast.
Import QaoN Qamp QbI Qa9 Qbx Qa4 Qar QaG Qbf Qe0 Qbs QaI Qae QT QU QQ QN Qg7 QacU Qac QaO Qao QaT QJ Qaq QZ Qad Qaf Qaa.

Import Qasw Q2L QAH QdF Qh3.
Import QayN Qapc Qajq.
Import Q0O QUb QzJ.
Import QuG Qs5 Qa3 QeP Qav8.
Import Permutation.
Import Qav9 QapD Qd0 Qea.
Import QaiB Qara Qe0 Qc9.
Import lemmas.
Import QeQ Q5m Qr4 Qd0 QcD.
Import Qie Qge QaD Qal3 Qck QY QaL.

Import QBY.
Import QFL Qcd Q4D QlE Qmx.
Import Qr3 QrC Qoi Q6e QXu Qli QBo Q7F.
Import QaqN Qim QeE QF6 QhU Qab.
Import QwO Qk2.
Import QGf QD5 QaSq.
Import QbN QaB QCw.
Import QaLc QaDn.

Import QaSr.
Import QaAO QacC Q6C QR6 Qcm QbO QcA Qax Qf1 QaS QG.
Import Qx2 QaLd.
Import QFe QbD QT9 Qs5 Qgh QaM Qbcv Qak QZ.

Import QNv Qu6 Qrp Qdx Qkr QAi Qd3 QcE QaP QaIC Qdz.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
 
Local Abbreviation listing:=(listed(YavS++YajM)).
Import QvA QJS QzL QbcR QaGU Qag5 QM9 Q1c QvI.
Import Qa2G.
Open Scope N_scope.
 
Import Qb03.
Definition merge_program:prog 64:=Yh guestFn_merge_tx_into_block.
Definition cap_stage(p:prog 64):bool:=match p with Dec k _(panLang.Load One _)(Dec i _ _ _)=>bool_decide(k=strlit "cap") &&bool_decide(i=strlit "i")|_=>false end.
Fixpoint stage_of(p:prog 64):prog 64:=if cap_stage p then p else match p with Seq _ q|Dec _ _ _ q=>stage_of q|_=>Skip end.
Definition merge_stage:prog 64:=Eval vm_compute in stage_of merge_program.
Definition merge_scan:prog 64:=match merge_stage with Dec _ _ _(Dec _ _ _(Seq l _))=>l|_=>Skip end.
Definition merge_round:prog 64:=match merge_scan with While _ b=>b|_=>Skip end.
Local Abbreviation merge_guard:=(Cmp Less(Var Local(strlit "i"))(Var Local(strlit "cap"))).
Local Abbreviation finish:=(panLang.Return(Const(n2w 0))).
Example merge_stage_shape:merge_stage=Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))
(Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)).
Proof. reflexivity. Qed.
 
Definition merge_callee(x:N)(f:mlstring):option N:=
if decide(f=strlit "htab_union_into")then Some x else if decide(f=strlit "htab_item")then Some 53 else
if decide(f=strlit "htab_get")then Some 1255862677210 else if decide(f=strlit "htab_new")then Some 441 else
if decide(f=strlit "htab_set")then Some 51638118288547 else None.
 
Definition merge_step:N:=52893980966300.
Definition merge_counted n M:N:=100+5*union_counted n+(merge_step+union_counted n)*M.
Lemma merge_listing f n x:merge_callee x f=Some n ->f<>strlit "htab_union_into" ->listing f=Some n.
Proof.
unfold merge_callee;intros H N;destruct(decide _)as[E|_];[contradiction|].
repeat(destruct(decide _)as[->|_];[injection H as <-;vm_compute;reflexivity|]);discriminate H.
Qed.
Lemma unmarked {F}(valid:prog 64 ->state 64 F ->Prop):forall p,region_checks valid no_marks p.
Proof.
fix rec 1;intros p;destruct p;cbn[region_checks no_marks];try exact Logic.I;try solve[apply rec|split;apply rec].
destruct o as[[dst[[tag[key h]]|]]|];try exact Logic.I;apply rec.
Qed.
Section Count.
Context {F:Type}(s:state 64 F)(n:N).
Definition union_sites(n:N):Prop:=forall u,reached merge_program s YA9 u ->
exists src c,Ya u(strlit "src")src /\Yj u src 24=panSem.Word c /\w2n c<=n.
Lemma merge_env:n<2^63 ->union_sites n ->@Ykr F merge_program s(merge_callee(union_counted n)).
Proof.
intros Small Sites f ps p sh k D P;destruct(decide(f=strlit "htab_union_into"))as[->|N].
- unfold merge_callee in P;destruct(decide _)as[_|X]in P;[injection P as <-|contradiction].
assert(E:p=YA9).
{ assert(D0:FLOOKUP Yi(strlit "htab_union_into")=Some([(strlit "dst",One);(strlit "src",One)],(YA9,One)))by(vm_compute;reflexivity).
rewrite D0 in D;injection D as _ <- _;reflexivity. }
subst p;intros u r t k At M;destruct(Sites u At)as(src & c & Src & C & Le).
exact(counted_union_work u src c n M Src C Le Small r t k).
- exact(Yfu _ _ _ _(YN6 _ _ _ _ _ D(merge_listing f k _ P N))).
Qed.
Definition outer_entries(M:N):Prop:=forall u v,reached merge_program s merge_stage u ->
eval u(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))=Some v ->exists c,v=ValWord c /\w2n c<=M.
Lemma round_quote x:exists k,region_quote no_marks no_loops(merge_callee x)merge_round=Some k /\k+4<=merge_step+x.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|unfold merge_step;lia].
Qed.
Lemma round_budget:n<2^63 ->union_sites n ->Ycj merge_program s merge_round(merge_step+union_counted n-4).
Proof.
intros Small Sites;destruct(round_quote(union_counted n))as(k & Q & Le).
intros u r t j At M E Good W.
pose proof(Y4f merge_program s no_marks _ _ _(merge_env Small Sites)(unmarked _ _)Q u r t j At M E Good W);lia.
Qed.
Lemma stage_budget M:n<2^63 ->union_sites n ->outer_entries M ->
Ycj merge_program s merge_stage(20+(merge_step+union_counted n)*M).
Proof.
intros Small Sites Outer u r t k At Map;revert r t k.
assert(Go:Qdx.YbV u merge_stage(20+(merge_step+union_counted n)*M));[|exact Go].
pose proof At as At0;rewrite merge_stage_shape in At0|-*.
set(row:=merge_step+union_counted n)in *.
assert(Exact:Qdx.YbV u(Dec(strlit "cap")One(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]))
(Dec(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)))
((1+operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64))+((1+operand_steps(Const(n2w 0):exp 64))+
(1+((YI(While merge_guard merge_round)+(YI(While merge_guard merge_round)+(row-4))*M)+2))))).
{ apply YbdB;intros v V.
destruct(Outer u v At V)as(c & -> & Le).
pose proof(reached_child _ _ _ _ _ _ At0(dec_run _ _ _ _ _ _ V eq_refl))as A1.
apply YbdB;intros z Z;cbn[eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ A1(dec_run(strlit "i")One(Const(n2w 0))(Seq(While merge_guard merge_round)finish)(set_var(strlit "cap")(ValWord c)u)(ValWord(n2w 0))eq_refl eq_refl))as A2.
set(x:=set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "cap")(ValWord c)u))in *.
assert(Mx:mapped x)by exact Map.
apply(YGN _ finish _ 2 x Mx);[|exact(@Ye7 F _ YN6 finish 2 eq_refl)].
intros r t k Run Good W.
pose proof(reached_child _ _ _ _ _ _ A2(seq_left_run _ _ _))as A3.
eapply N.le_trans;[|apply N.add_le_mono_l,N.mul_le_mono_l;exact(N.le_trans _ _ _(YbQa c)Le)].
refine(@YcAt F merge_program s(strlit "i")(strlit "cap")merge_round(row-4)(fun _=>True)_ _ _ _ x t(n2w 0)c r k A3 Mx Logic.I _ _ _ Run Good W).
- intros;exact Logic.I.
- intros;exact Logic.I.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- unfold x,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- intros st v Rs Ms _ _ _ _ r1 t1 j1 E1 G1 W1;exact(round_budget Small Sites st r1 t1 j1 Rs Ms E1 G1 W1). }
intros r t k Run Good W;pose proof(Exact r t k Run Good W)as B.
assert(S1:operand_steps(panLang.Load One(Op asm.Add[Var Local(strlit "outer");Const(n2w 24)]):exp 64)=4)by reflexivity.
assert(S2:operand_steps(Const(n2w 0):exp 64)=1)by reflexivity.
assert(S3:YI(While merge_guard merge_round)=4)by reflexivity.
rewrite S1,S2,S3 in B;assert(4<=row)by(unfold row,merge_step;lia).
replace(4+(row-4))with row in B by lia;lia.
Qed.
Definition stage_mark(k:N)(p:prog 64):option N:=if cap_stage p then Some k else None.
Lemma program_quote k x:exists m,region_quote(stage_mark k)no_loops(merge_callee x)merge_program=Some m /\m<=80+5*x+k.
Proof.
eexists;split;[cbv -[N.max N.add N.mul];reflexivity|lia].
Qed.
 
Theorem merge_counted_work M:mapped s ->n<2^63 ->union_sites n ->outer_entries M ->
Qdx.YbV s merge_program(merge_counted n M).
Proof.
intros Map Small Sites Outer r t j E Good W.
set(k:=20+(merge_step+union_counted n)*M).
destruct(program_quote k(union_counted n))as(m & Q & Le).
assert(Marks:region_checks(reached merge_program s)(stage_mark k)merge_program).
{ apply Y3M;intros q c In.
assert(L:marked_regions(stage_mark k)merge_program=[(merge_stage,k)])by reflexivity.
rewrite L in In;destruct In as[X|[]];injection X as <- <-;exact(stage_budget M Small Sites Outer). }
pose proof(Y4f merge_program s(stage_mark k)_ _ _(merge_env Small Sites)Marks Q s r t j(reached_root _ _)Map E Good W)as B.
unfold merge_counted,k in *;lia.
Qed.
End Count.
End QdVC.

Module QcRq.

Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qi5 Qjb Qc2 QN QT QJ Qaf Qax QDf QU Qaa QY Qbi.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import QbhO QUh QaI QCp Qak Qbz.
Import Qbpa QKU Qfo QdF Qav Qbe Qc0.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import QWS QaXN QaO QaT QCp Qaq QZ QaB Qav Qah.
Import QhO QJS QagJ QaX QaM Qg1 QpJ QiW QDf.
Import Qac.
Import QasG QQ QbX Qav0 Qew Qar Qbm QbW QaG Qa9 Qa4 Qc9.

Local Opaque Yi evaluate.

Import QtA Qaz QgA Qbn Qb5 QaG Qck Qfy QYX.
Import QdcU QdcV Qat4 QbVe QG Qdx Qab.

Theorem wd_merge_bound {F}(initial x:state 64 F)bs pl rows n bo arr tx log builder:
mapped initial ->reached QG.entry_call initial merge_program x ->
YaV x bs pl rows n bo arr tx log builder ->Yo5 x ->
YbV x merge_program Qb03.YbSr.
Proof.
intros M A Tables Empty.
destruct(Yhqe x bs pl rows n bo arr tx log builder Tables)as(hp & old & fresh & Top & _).
pose proof(YhoS initial x hp _ bs tx _ old fresh M A Top Empty)as Zero.
pose proof(YfP7 initial x hp _ bs tx _ old fresh M A Top Zero)as Sites.
exact(QdVC.merge_counted_work x 3145727 0(path_mapped _ _ _ _ M A)ltac:(vm_compute;reflexivity)Sites Zero).
Qed.
End QcRq.

Module QcAF.
Import Qc5 QbC6 Qas QbM.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Import Qdx.
Definition YbSq {F} root(s:state 64 F):=forall e,reached root s(Yh guestFn_destroy_storage)e ->Qdx.YbV e(Yh guestFn_destroy_storage)8000000000000.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Import QYL.
Import Qbsq Qbsr.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP Qcd2 QnK Qlk QSn Q5k Q1c Qbo QPl Qao Qwy Qax Qcr Qaa Qdx QaU.
Local Abbreviation getter:=(Yh guestFn_get_account).
Definition wd_writer_ready {F}(s:state 64 F)addr:=
(forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp /\aligned 3 hp /\w2n hp<=w2n Yy) ->
forall x,reached credit_body s writer_commit x ->
exists en loaded value hp next,
reached credit_body s getter en /\Yl en=Yl s /\Ya en(strlit "addr")addr /\
evaluate(getter,en)=(Some(panSem.Return value),loaded) /\
Ya x(strlit "addr")addr /\Ya x(strlit "a")hp /\fresh_output loaded x hp next /\table_heap_frame loaded x hp next.
Definition wd_reach:=Eval vm_compute in Yxn credit_body.
Example wd_paths:
forallb(Yxh[strlit "modify_state_commit"]YkC(no_destroy wd_reach))(functions guestAst)=true /\
excludes_site YkC(no_destroy wd_reach)credit_body=true /\
forallb(YaE other_commit(in_list wd_reach))(functions guestAst)=true /\
excludes_site other_commit(in_list wd_reach)credit_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example wd_call:FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit_body,One)).
Proof. vm_compute;reflexivity. Qed.
Import Qax.
Theorem cheap_through {F} names allow root(s:state 64 F):
forallb(Yxh names YkC allow)(functions guestAst)=true ->excludes_site YkC allow root=true ->code s=Yi ->
(forall f c x args b ls rt,named names f=true ->reached root s c x ->YJ c f args ->QJ.entry_call x f args b ls rt ->
YbSq b(set_locals ls(dec_clock x))) ->YbSq root s.
Proof.
intros Closed Ok C All e At.
destruct(Yw1 names YkC allow Closed root s(Yh guestFn_destroy_storage)e C Ok At ltac:(vm_compute;reflexivity))
as(f & c & x & args & b & ls & rt & N & Ac & Here & En & In).
exact(All f c x args b ls rt N Ac Here En e In).
Qed.

Theorem wd_credit_destroys input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
wd_writer_ready s ca ->YbSq credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P Ready.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
assert(Read:forall g z val,reached credit_body s getter g ->Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(getter,g)=(Some(panSem.Return val),z) ->withdrawal_complete_tables_layout z bo arr idx w).
{ intros g z val At E Key Run;exact(output_withdrawal_account_complete_layout input ctxt s0 k out g z bo arr idx w ca 0 val D Out
(Yn _ _ _ _ _ _ Site At)(complete_tables_at_frame_layout s g _ _ _ _ E Input)Order Lo HiKey Key U P Run(N.le_0_l _)). }
destruct wd_paths as(Cl & Cr & Sites & Root).
refine(cheap_through[strlit "modify_state_commit"](no_destroy wd_reach)credit_body s Cl Cr(proj1 M)_).
intros f x0 x args b0 ls0 rt0 N0 Ac Here En.
unfold named in N0;cbn[existsb]in N0;apply orb_true_iff in N0 as[N0|N0];[|discriminate N0];apply bool_decide_spec in N0;subst f.
pose proof(Qcr.entry_body _ _ _ _ _ _(YN _ _(proj1 M)_ _ Ac)En)as Id;change(b0=commit_body)in Id;subst b0.
pose proof(YbQ _ _ _ _ _ _ _ _ _ Ac Here En)as At.
assert(Point:x0=writer_commit).
{ pose proof(Qax.YaT _ _ Sites credit_body s x0 x(proj1 M)Root Ac)as Not;unfold other_commit in Not.
assert(Inv:QMg.invokes(strlit "modify_state_commit")x0=true)by(destruct x0;try contradiction Here;destruct Here as(-> & _);reflexivity).
rewrite Inv in Not;cbn[andb]in Not;apply Bool.negb_false_iff in Not;exact(writer_point_shape _ Not). }
subst x0.
assert(Pos:forall en loaded value,reached credit_body s getter en ->Yl en=Yl s ->
Ya en(strlit "addr")ca ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->
exists hp,Yo loaded hp /\aligned 3 hp /\w2n hp<=w2n Yy).
{ intros g z val V E Arg Get.
destruct(proj1(Read g z val V E Arg Get))as(ptr & aa & dd & ee & Ptr & Align & Lim & _).
exists ptr;auto. }
destruct(Ready Pos x Ac)as(g & z & val & hp & top & Visit & E & Arg & Get & Ax & Ap & Fresh & Frame).
set(u:=set_locals ls0(dec_clock x))in *.
assert(A:Ya u(strlit "addr")ca /\Ya u(strlit "a")hp).
{ pose proof En as(vs' & Args' & Lookup' & _);destruct Here as(_ & <-).
cbn[extra.OPT_MMAP eval]in Args';rewrite Ax,Ap in Args';injection Args' as <-.
unfold lookup_code in Lookup';rewrite(YN _ _(proj1 M)_ _ Ac),wd_call in Lookup'.
destruct(_ && _)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as <- <-;split;reflexivity. }
destruct Fresh as[H N Al Span Names Dom Byte Keep _].
assert(After:withdrawal_tables x bo arr idx w).
{ refine(Yah8 z x bo arr idx w hp top(proj1(Read g z val Visit E Arg Get))H N Al Span _ Dom Byte _).
- intros key I;apply Names;intro Eq;subst key;cbn in I;intuition discriminate.
- intros a Old _;exact(table_older_words _ _ _ _ Frame a Old). }
intros e Path r t j Run Ok Work.

exact(YhoP u e bo arr idx w ca hp(path_mapped _ _ _ _ M At)
(YzK x u _ _ _ _ eq_refl After)Lo HiKey(proj1 A)(proj2 A)Path r t j Run Ok Work).
Qed.
End QcAF.

Module QdVD.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.

Import QpK Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy QaNa.
Import Qas3.

Import IRBackCapDecoderItems(Ya0k).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import Qbot.
Section Early.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Definition Ye7O:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=> ~YA6 p /\ (forall k,k<=25 ->kx k)
| _=>False end.
Theorem Yiy2:spec_ok(strlit "rlp_item_header")Ye7O.
Proof.
apply(body_ok F header_table 40 _ _ _ _ _(header_table_ok F)header_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Bad & Hx).
unfold guestFn_rlp_item_header;open_step;unfold header_table,read_table;repeat first[contradiction|exact I|progress intros|progress values|shifts|unknown|open_step|progress unfold fails|match goal with |- _ /\ _=>split end];unfold after in *;try solve[apply Hx;lia|contradiction].
all:try(intros;apply Hx;lia).
all:tests;numbers;try solve[contradiction|apply Hx;lia|lia].
Qed.
End Early.
Import QaJ Qb7P Qb1j QbBS.
Lemma no_byte {F}(s t:state 64 F)pos finish k r:
mapped s -> Ya s(strlit "pos")pos ->Ya s(strlit "end")finish ->
pos<>finish -> ~YA6 pos ->
evaluate(snd YtU,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(snd YtU)s=Some k -> k<=43.
Proof.
intros M P E Ne Bad Run OK W.
set(l:=[(strlit "pos",ValWord pos);(strlit "end",ValWord finish)]).
assert(I:env_is s l).
{ intros x v u;unfold l;cbn[assoc];unfold Ya in P,E.
destruct(YfA x(strlit "pos"))as[->|D];[congruence|].
destruct(YfA x(strlit "end"))as[->|D'];congruence. }
set(T:=[(strlit "rlp_item_header",Ye7O)]).
assert(Valid:@specs_ok F T)by(apply specs_cons;[exact(Yiy2 F)|apply specs_nil]).
set(B:=fun j:N=>j<=43).
assert(G:forall w,goes T 10(snd YtU)l w 0 B(fun _ _=>B) (fun _ _=>B) (fun _ _=>B)).
{ intro w;unfold T,l,B;rewrite Ycds,YcL6;unfold local_word.
open_step.
walk.
all: unfold Ye7O,after in *;tests;try assumption;try lia.
- contradiction.
- split;[exact Bad|intros;lia]. }
pose proof(@goes_sound F T 10 Valid _ s l _ 0 B(fun _ _=>B) (fun _ _=>B) (fun _ _=>B)M I(YNF F _) (G _)r t k Run OK W)as Cost.
destruct r as[[]|];cbn[outcome]in Cost;try contradiction;try exact Cost;first[destruct Cost as(? & _ & Z);exact Z|destruct Cost as(? & ? & _ & _ & Z);exact Z].
Qed.
End QdVD.

Module QdVE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import option.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import QT QN Qu8 Qa2E QaUW QaOr QaaY.
Import QU QvO QawX QaFZ QaY.
Import panSem panProps.
Import Qkp QZ QU QT QN.

Import QaJ QaX QaC QvO QQ.
Import Qbby Qa2E Qu8.
Import QaFZ Qcv Qag.
Import QmR.
Import QfX Qxv QbRj.
Import Qb3 Qay QaH QdG Qb6 Qdt QaUW QaOr.

Import QnN QbBS Qb1i Qb1j Qb7P Qfb Qrp Qdx.
Import list.
Import Qi2 QoY Qyy Qas3.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.

 
Definition walk_rank base limit pos(ends:list(word 64)):=47+624*YpG(w2n base) (Yrd base pos)limit+47*N.of_nat(List.length ends).
Definition walk_invariant {F} base limit(s:state 64 F)n:=
(Ya s(strlit "go") (n2w 0) /\n=0) \/
exists pos finish top floor ends,YAq s base limit pos finish top floor ends /\n=walk_rank base limit pos ends.
Lemma read_moves base pos limit x:YA6 pos ->Yrd base pos<x ->x<=limit ->
1+YpG(w2n base)x limit<=YpG(w2n base) (Yrd base pos)limit.
Proof.
intros B L U;assert(E:pos=(base+(pos-base))%w)by stack_removeProof.wring.
rewrite E in B;pose proof(YbQy base(pos-base)%w B)as S0;fold(Yrd base pos)in S0.
pose proof(Ybld(w2n base) (Yrd base pos) (Yrd base pos+1)limit ltac:(lia)ltac:(lia)).
pose proof(YatP(w2n base)x limit(Yrd base pos+1)limit ltac:(lia)ltac:(lia));lia.
Qed.
Lemma pop_walks {F} (s t:state 64 F)base limit pos finish top floor ends :
YAq s base limit pos finish top floor ends -> pos=finish -> top<>n2w 0 ->
evaluate(Yc55,s)=(None,t) ->
exists n,n+47<=walk_rank base limit pos ends /\ walk_invariant base limit t n.
Proof.
intros(P & E & T & le & chain & Floor) -> nz R.
destruct ends as[|outer rest];[destruct chain;contradiction|].
destruct(Ye0P _ _ _ _ _ _ _ _ _ T chain R)as(prev & tail & order & U).
exists(walk_rank base limit finish rest);split.
- unfold walk_rank;cbn[List.length];rewrite Nat2N.inj_succ;lia.
- right;exists finish,outer,prev,floor,rest;split;[|reflexivity].
unfold YAq;subst t.
assert(Hfloor:Ybzr s floor)by(apply Floor;discriminate).
unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;try assumption. intros _;exact Hfloor.
Qed.

Lemma finish_walks {F} (s t:state 64 F)base limit pos finish top floor ends :
YAq s base limit pos finish top floor ends -> pos=finish ->
evaluate(YbcO,s)=(None,t) ->
exists n,n+47<=walk_rank base limit pos ends /\ walk_invariant base limit t n.
Proof.
intros I P E;rewrite complete_item_shape,evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct I as(Pos & End & Top & Ord & Stack & Floor).
rewrite Top in E;cbn[ValWord asm.word_cmp]in E.
destruct(decide(top=n2w 0))as[->|Diff].
- change(evaluate(Assign Local(strlit "go") (Const(n2w 0)),s)=(None,t))in E.
destruct(YanP _ _ _ _ E)as(v & H & L);injection H as <-.
exists 0;split;[unfold walk_rank;lia|left;split;[|reflexivity]].
unfold Ya;rewrite L,FLOOKUP_UPDATE;reflexivity.
- assert(Z:bool_decide(top=n2w 0)=false)by(destruct(bool_decide(top=n2w 0))eqn:Z;[apply bool_decide_spec in Z;contradiction|reflexivity]).
rewrite Z in E. apply(pop_walks s t base limit pos finish top floor ends);
[unfold YAq;auto 8|exact P|exact Diff|exact E].
Qed.
Theorem decision_walks {F} (s t:state 64 F)base limit pos finish top floor ends h b flag :
mapped s -> YAq s base limit pos finish top floor ends ->
FLOOKUP(locals s) (strlit "h")=Some(Yac1 h b flag) ->
Ya s(strlit "payload") (pos+h)%w -> Ya s(strlit "after") (pos+h+b)%w ->
YN3(finish-pos)%w h b -> (flag=n2w 0 \/ 0<w2n h) ->
evaluate(YaU8,s)=(None,t) ->
exists pos' finish' top' floor' ends',
YAq t base limit pos' finish' top' floor' ends' /\
Yrd base pos<Yrd base pos' /\ Yrd base pos'<=limit /\ N.of_nat(List.length ends')<=N.of_nat(List.length ends)+1.
Proof.
intros M I H P A fit tagged E.
destruct I as(Pos & End & Top & L & stack & Floor).
pose proof(YdwL _ _ _ _ _ _ _ stack)as U.
destruct(Yen7 _ _ _ _(N.of_nat(List.length ends))_ _ _ L U fit tagged)as[skip push].
destruct(YdBD _ _ _ _ _ L fit)as(o1 & o2 & o3).
rewrite(evaluate_eqn YaU8)in E;cbn[YaU8 evaluate_body eval local_word]in E;rewrite H in E.
change((if negb(bool_decide((if negb(bool_decide(flag=n2w 0))then n2w 1 else n2w 0:word 64)=n2w 0))
then evaluate(Yaca,s)else evaluate(Assign Local(strlit "pos") (local_word "after"),s))=(None,t))in E.
destruct(bool_decide(flag=n2w 0))eqn:Z.
- change(evaluate(Assign Local(strlit "pos") (local_word "after"),s)=(None,t))in E.
apply(YMQ _ _ _ _ _ A)in E;subst t.
exists(pos+h+b)%w,finish,top,floor,ends;split;[|unfold YN3 in fit;split;[lia|split;lia]].
unfold YAq,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE.
repeat split;try reflexivity;assumption.
- assert(nz:flag<>n2w 0)by(intros ->;discriminate Z).
change(evaluate(Yaca,s)=(None,t))in E.
destruct(Yd99 s t base limit pos finish top floor ends _ _ M ltac:(unfold YAq;auto 8)P A ltac:(lia)o3 E)as[q I].
exists(pos+h)%w,(pos+h+b)%w,q,(w2n q),(finish::ends);split;[exact I|].
cbn[List.length];rewrite Nat2N.inj_succ;unfold YN3 in fit;destruct tagged as[T|T];[contradiction|];split;[lia|split;lia].
Qed.
Lemma header_reads {F} (s u:state 64 F) (p len:word 64)pc ls sh ls' v:mapped s ->lookup_code Yi(strlit "rlp_item_header") [ValWord p;ValWord len]=Some(pc,(ls,sh)) ->ls'=ls ->
evaluate(pc,set_locals ls' (dec_clock s))=(Some(panSem.Return v),u) ->YA6 p.
Proof.
intros M L -> E;unfold lookup_code in L;rewrite header_lookup in L.
match type of L with(if ?b then _ else _)=_=>destruct b;[injection L as <- <- _|discriminate L]end.
destruct(YaQ YI(Yh guestFn_rlp_item_header) (set_locals(FEMPTY |++ ZIP(map fst[(strlit "p",One);(strlit "len",One)],[ValWord p;ValWord len])) (dec_clock s)))as[k K].
destruct(header_ok F _ _ _ header_lookup(set_locals _(dec_clock s))_[ValWord p;ValWord len] (fun _=>True) (fun _ _ _=>YA6 p)M(YNF F _)eq_refl eq_refl
(conj(fun _ _=>I) (fun _ _ _ _ _ _ B _ _=>B))_ _ k E ltac:(discriminate)K)as(w & _ & B);exact B.
Qed.
Theorem consume_walks {F} (s t:state 64 F)base limit pos finish top floor ends :
mapped s -> YAq s base limit pos finish top floor ends ->
evaluate(Ycjc,s)=(None,t) ->
exists n,n+577<=walk_rank base limit pos ends /\ walk_invariant base limit t n.
Proof.
intros M(Pos & End & Top & ord & chain & Floor)E;rewrite YcL6 in E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & b & ls & sh & ret & z & u & Args & Look & B & U & ->).
cbn[extra.OPT_MMAP eval local_word]in Args;rewrite Pos,End,Pos in Args.
change(Some[ValWord pos;ValWord(finish-pos)%w]=Some vs)in Args;injection Args as <-.
rewrite(proj1 M)in Look.
destruct(YcSd _ _ _ _ _(dec_clock s)_ _ M Look B)as(h & len & flag & -> & fit & tagged).
assert(Read:YA6 pos)by exact(header_reads s z pos(finish-pos)%w _ _ _ _ _ M Look eq_refl B).
pose proof(YczJ _ _ _ _ Look(set_locals ls(dec_clock s))z _(proj1 M)B)as keep.
unfold Yx in keep;injection keep as Mem Globals.
assert(Mz:mapped z)by(eapply YP;[exact B|exact M]).
set(s1:=set_var(strlit "h") (Yac1 h len flag) (set_locals(locals s)z))in *.
destruct(YdH _ _ _ _ _ _ U)as(pval & v & Vp & V & ->).
cbn[s1 YdLs local_word eval set_var set_locals locals extra.OPT_MMAP]in Vp;rewrite !FLOOKUP_UPDATE in Vp.
cbn in Vp;rewrite Pos in Vp.
change(Some(ValWord(pos+(h+n2w 0))%w)=Some pval)in Vp;rewrite(proj1 WORD_ADD_0)in Vp;injection Vp as <-.
set(s2:=set_var(strlit "payload") (ValWord(pos+h)%w)s1)in *.
destruct(YdH _ _ _ _ _ _ V)as(aval & y & Va & Y & ->).
cbn[s2 s1 Ydhi local_word eval set_var set_locals locals extra.OPT_MMAP]in Va;rewrite !FLOOKUP_UPDATE in Va.
change(Some(ValWord((pos+h)+(len+n2w 0))%w)=Some aval)in Va;rewrite(proj1 WORD_ADD_0)in Va;injection Va as <-.
set(s3:=set_var(strlit "after") (ValWord(pos+h+len)%w)s2)in *.
assert(I:YAq s3 base limit pos finish top floor ends).
{ unfold YAq,Ya;cbn[s3 s2 s1 set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
split;[exact Pos|split;[exact End|split;[exact Top|split;[exact ord|]]]].
cbn[s3 s2 s1 set_var set_locals memory];rewrite Mem;split;[exact chain|].
intros ne;specialize(Floor ne);unfold Ybzr in *;cbn[s3 s2 s1 set_var set_locals globals];rewrite Globals;exact Floor. }
destruct(decision_walks s3 y base limit pos finish top floor ends h len flag Mz I eq_refl eq_refl eq_refl fit tagged Y)
as(pos' & end' & top' & floor' & ends' & post & Moves & Room & Depth).
exists(walk_rank base limit pos' ends');split;[pose proof(read_moves base pos limit _ Read Moves Room);unfold walk_rank;lia|right].
exists pos',end',top',floor',ends';split;[|reflexivity].
repeat(apply YdDq;[repeat split;discriminate|]);exact post.
Qed.
Import Qa5 Qdn QpK.
Theorem YjHQ {F} charge g body(inv:state 64 F -> N -> Prop)
(step:forall s n v r u,inv s n -> eval s g=Some(ValWord v) -> v<>n2w 0 -> 0<clock s ->
evaluate(body,dec_clock s)=(r,u) -> r<>Some TimeOut ->
forall k,source_work charge body(dec_clock s)=Some k ->
match r with
| None | Some panSem.Continue => exists m,m<n /\ k+charge(While g body)+m<=n /\ inv u m
| _ => k+charge(While g body)<=n end) :
forall n s r t,inv s n -> evaluate(While g body,s)=(r,t) -> r<>Some TimeOut ->
forall k,source_work charge(While g body)s=Some k ->
k<=charge(While g body) + n.
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s r t I E good k W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as <-;lia|].
destruct(clock s=?0)eqn:C;[injection W as <-;lia|apply N.eqb_neq in C].
cbn[negb andb]in W. destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
pose proof(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)
as next.
destruct(YaQ charge body(dec_clock s))as[j J]. specialize(next _ J).
rewrite <- Ybn,J in W.
destruct res as[res|];[destruct res|];cbn[YmW]in W;
try solve[injection W as <-;nia].
all: destruct next as(m & smaller & debit & next);
destruct(YaQ charge(While g body)u)as[h H];
pose proof(IH _ smaller u _ _ next E good _ H);rewrite H in W;injection W as <-;nia.
Qed.


Import QdVD.
Lemma YfF4 {F} (s t:state 64 F)pos base limit top floor ends k r:
mapped s -> YAq s base limit pos pos top floor ends ->
evaluate(snd YtU,s)=(r,t) ->r<>Some TimeOut ->
source_work YI(snd YtU)s=Some k -> k<=43.
Proof.
intros M(P & E & _)Run OK W.
rewrite Ycds,evaluate_eqn in Run;cbn[evaluate_body eval local_word]in Run.
rewrite Ycds,Ybn in W;cbn[work_layer eval local_word]in W.
rewrite P,E in Run,W;cbn[ValWord word_cmp]in Run,W.
rewrite(proj2(bool_decide_spec _) (eq_refl pos))in Run,W.
change(evaluate(YbcO,s)=(r,t))in Run.
change(Ylp 4(work_layer YI(source_work YI)YbcO s)=Some k)in W.
rewrite <-Ybn in W.
destruct(YaQ YI YbcO s)as[j J].
rewrite J in W;change(Some(4+j)=Some k)in W;injection W as <-;change(4+j<=43).
assert(C:exists c,YdL((fun _=>None))YbcO=Some c /\ c<=39).
{ vm_compute;eexists;split;[reflexivity|discriminate]. }
destruct C as(c & Q & L).
pose proof(Ye7(fun _=>None)ltac:(intros f ps b sh n D Void;discriminate Void)_ c Q s r t j M Run OK J)as Pay;exact(proj1(N.add_le_mono_l j 39 4) (N.le_trans _ _ _ Pay L)).
Qed.

Lemma walk_loop_fine {F} base limit n(s t:state 64 F)r k :
@Ycm F YI(snd YtU)573 ->
mapped s -> walk_invariant base limit s n -> evaluate(While(fst YtU) (snd YtU),s)=(r,t) ->
r<>Some TimeOut -> source_work YI(While(fst YtU) (snd YtU))s=Some k ->
k<=4+n.
Proof.
intros paid M inv run good W.
eapply(YjHQ YI(fst YtU) (snd YtU) (fun st j=>mapped st /\ walk_invariant base limit st j));
[|exact(conj M inv)|exact run|exact good|exact W].
intros st j v res u[Map I]G nz fuel B ok h H.
change(YI(While(fst YtU) (snd YtU)))with 4.
pose proof(paid(dec_clock st)res u h Map B ok H)as Fee.
destruct I as[[Go _]|(pos & finish & top & floor & ends & R & ->)].
- rewrite Ydd3 in G;cbn[eval local_word]in G;rewrite Go in G.
change(Some(ValWord(n2w 0:word 64))=Some(ValWord v))in G;injection G as <-;contradiction.
- assert(Bound:h+4<=walk_rank base limit pos ends).
{ unfold walk_rank;destruct(decide(pos=finish))as[Z|Ne].
- subst finish;pose proof(YfF4(dec_clock st)u _ _ _ _ _ _ _ _ Map R B ok H);lia.
- pose proof R as(P & End & T & O & Fs & _).
destruct(classic(YA6 pos))as[In|Bad].
+ assert(L:Yrd base pos<Yrd base finish).
{ assert(N:Yrd base pos<>Yrd base finish).
{ unfold Yrd;intro D;apply(f_equal(@n2w 64))in D;rewrite !n2w_w2n in D.
apply Ne;replace pos with((pos-base)+base)%w by stack_removeProof.wring.
rewrite D;stack_removeProof.wring. }
lia. }
pose proof(read_moves base pos limit _ In L(YdwL _ _ _ _ _ _ _ Fs));lia.
+ pose proof(no_byte(dec_clock st)u pos finish h res Map P End Ne Bad B ok H);lia. }
destruct res as[res|];[destruct res|];try exact Bound.
+ exfalso;exact(YcP4(snd YtU)eq_refl _ _ B).
+ pose proof(YP _ _ _ _ B Map)as Mu.
assert(Rd:YAq(dec_clock st)base limit pos finish top floor ends)by exact R.
remember(dec_clock st)as cur eqn:Cur in B,H,Rd.
pose proof B as Run.
rewrite Ycds,evaluate_eqn in B;cbn[evaluate_body eval local_word]in B.
pose proof Rd as[P[End rest]].
rewrite P,End in B;cbn[ValWord word_cmp]in B.
assert(Mc:mapped cur)by(subst;exact Map).
destruct(bool_decide(pos=finish))eqn:Z.
* apply bool_decide_spec in Z;subst finish.
pose proof(YfF4 _ _ _ _ _ _ _ _ _ _ Mc Rd Run ok H)as Small.
destruct(finish_walks _ _ _ _ _ _ _ _ _ Rd eq_refl B)as(m & L & Post).
exists m;split;[lia|split;[lia|auto]].
* destruct(consume_walks cur u base limit pos finish top floor ends Mc Rd B)as(m & L & Post).
exists m;split;[lia|split;[lia|auto]].
Qed.
Definition walk_cost(price size:N):N:=17+(47+624*size).
Lemma walk_entry_work {F} (s:state 64 F)p0 len0:@Ycm F YI(snd YtU)573 ->
mapped s ->Ya s(strlit "p")p0 ->Ya s(strlit "len")len0 ->
YbV s(Yh guestFn__rlp_validate_items_body) (walk_cost 573(YpG(w2n p0)0(w2n len0))).
Proof.
intros paid M P0 L0 r t k E nt W;rewrite Ydd2 in E,W.
unfold walk_cost;set(size:=YpG(w2n p0)0(w2n len0)).
replace(17+(47+624*size))with((1+operand_steps(Const(n2w 0):exp 64))+((1+operand_steps(local_word "p"))+
((1+operand_steps(Op Add[local_word "p";local_word "len"]))+
((1+operand_steps(Const(n2w 1):exp 64))+(7+(47+624*size))))))by(change(2+(2+(4+(2+(7+(47+624*size)))))=17+(47+624*size));lia).
eapply Yqr;[|exact E|exact nt|exact W];intros top T u o h U good H;injection T as <-.
refine(Yqr _ _ _ _ _ _ _ _ _ _ U good H);intros pos P v r' j V good' J.
refine(Yqr _ _ _ _ _ _ _ _ _ _ V good' J);intros finish End y ry z Y gy Z.
destruct(YDM _ _ _ _ End)as(base & len & Base & Len & ->).
cbn[local_word eval set_var set_locals locals]in P,Base;rewrite !FLOOKUP_UPDATE in P,Base.
change(FLOOKUP(locals s) (strlit "p")=Some pos)in P.
change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base;rewrite Base in P;injection P as <-.
refine(Yqr _ _ _ _ _ _ _ _ _ _ Y gy Z);intros go Go endst out total Run ok Work;injection Go as <-.
match type of Run with evaluate(_,?st)=_ => set(entry:=st)in * end.
set(limit:=Yrd base(base+len)%w).
assert(off:Yrd base base=0)by(unfold Yrd;rewrite WORD_SUB_REFL;reflexivity).
assert(ranked:walk_invariant base limit entry(walk_rank base limit base[])).
{ right;exists base,(base+len)%w,(n2w 0),0,([]:list(word 64));split;[|reflexivity].
unfold YAq,Ya;cbn[entry set_locals set_var locals];rewrite !FLOOKUP_UPDATE.
split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
rewrite off;split;[lia|split;[split;[reflexivity|unfold limit;lia]|contradiction]]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite Ybn in Work;cbn[work_layer]in Work.
set(loop:=While(fst YtU) (snd YtU))in *.
destruct(evaluate(loop,entry))as[res mid]eqn:L.
assert(ng:res<>Some TimeOut)by(intros ->;injection Run as <- _;contradiction).
destruct(YaQ YI loop entry)as[q Q].
pose proof(walk_loop_fine base limit _ entry mid res q paid M ranked L ng Q)as bound.
change(q<=4+walk_rank base limit base[])in bound.
assert(upper:walk_rank base limit base[]<=47+624*size).
{ cbn[local_word eval set_var set_locals locals]in Len;rewrite !FLOOKUP_UPDATE in Len.
change(FLOOKUP(locals s) (strlit "len")=Some(ValWord len))in Len;change(FLOOKUP(locals s) (strlit "p")=Some(ValWord base))in Base.
unfold Ya in P0,L0;rewrite P0 in Base;injection Base as <-;rewrite L0 in Len;injection Len as <-.
unfold walk_rank;rewrite off;unfold limit,Yrd;replace(p0+len0-p0)%w with len0 by stack_removeProof.wring;unfold size;cbn[List.length];lia. }
rewrite Ybn in Q;unfold loop at 1 in Q;cbn[work_layer]in Q;fold loop in Q;rewrite Q in Work;destruct res;injection Work as <-;
change(1+q<=7+(47+624*size)) || change(1+(q+2)<=7+(47+624*size));nia.
Qed.
End QdVE.

Module QbVJ.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.

Import QpK Qu8 QaFZ QGy QAi Qdn Qb6 Qrp Qyy QaNa.
Import Qas3.

Import IRBackCapDecoderItems(Ya0k).
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.
Import Qbot QdVE.
Section Lists.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Local Abbreviation YbV:=(@Qdx.YbV F).
Definition validate_steps size:N:=144+624*size.
Theorem validate_work(s:state 64 F)p len:mapped s ->Ya s(strlit "p")p ->Ya s(strlit "len")len ->
YbV s(Yh guestFn_rlp_validate_items) (validate_steps(YpG(w2n p)0(w2n len))).
Proof.
intros M P L;set(size:=YpG(w2n p)0(w2n len)).
cbn[Yh guestFn_rlp_validate_items body].
match goal with |- YbV _(DecCall ?key ?sh ?f ?args(Dec ?k1 ?s1 ?e1(Seq ?c ?d)))_ =>
assert(W:YbV s(DecCall key sh f args(Dec k1 s1 e1(Seq c d))) (YI(DecCall key sh f args(Dec k1 s1 e1(Seq c d)))+(2+((1+operand_steps e1)+(1+((YI c+(walk_cost walk_step size+10))+10))))))end.
{ apply bound_call_args;[exact M| |].
- intros vs b ls ret _ Look;destruct(table_body _ _ _ _ _[] (Yh guestFn_scratch_mark)One Look ltac:(vm_compute;reflexivity))as[-> _].
intros r t k;exact(Ye7(YaZ Yak0)Yas8(Yh guestFn_scratch_mark)2 eq_refl(set_locals ls(dec_clock s))r t k M).
- intros v u Mu r t k E ok W.
refine(Yqr _ _ _ _ _ _ _ _ _ _ E ok W);intros e V z o h U G H.
lazymatch type of U with evaluate(Seq ?p0 ?q0,?entry)=_=>refine(YGN p0 q0 _ 10 entry Mu _ _ _ _ _ U G H)end.
+ apply handled_call_args;[exact Mu| |].
* intros vs b ls ret Args Look;destruct(table_body _ _ _ _ _ _ _ _ Look walker_lookup)as[-> ->].
cbn[OPT_MMAP eval lookup_kvar]in Args;cbn[set_var set_locals locals]in Args;rewrite !FLOOKUP_UPDATE in Args.
unfold Ya in P,L;change(OPT_MMAP(fun x=>x) [FLOOKUP(locals s) (strlit "p");FLOOKUP(locals s) (strlit "len")]=Some vs)in Args;rewrite P,L in Args;injection Args as <-.
apply(walk_entry_work _ p len(walk_step_price F));[exact Mu|reflexivity|reflexivity].
* apply(Ye7(YaZ Yak0)Yas8(YbN0(strlit "RlpErr"))10);vm_compute;reflexivity.
+ eapply(Ye7(YaZ Yak0)Yas8 _ 10);vm_compute;reflexivity. }
intros r t k E ok K;pose proof(W r t k E ok K)as Le;unfold validate_steps,walk_cost,walk_step in *;unfold YI in Le;cbn[operand_steps List.fold_right]in Le;lia.
Qed.
Theorem validate_ok:spec_ok(strlit "rlp_validate_items") (priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YpG(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True)).
Proof.
apply Yb6W.
- intros ps b sh D s vs M Ls Sh;rewrite validate_lookup in D;injection D as <- <- <-.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh.
apply validate_work;[exact M| |];unfold Ya;rewrite Ls;reflexivity.
- intros ps b sh D s w vs kx kr M W Ls Sh[Hx Hr]r t k E Nt K.
destruct r as[[]|];try exact(Hx k);exists {|wm:=memory t;wg:=FLOOKUP(globals t)|};split;[apply YNF|exact(Hr _ _ _ I)].
Qed.
Definition total_rate:N:=624.
Definition total_table:specs:=[(strlit "rlp_item_header",header_spec);(strlit "rlp_validate_items",priced(fun vs=>match vs with[panSem.Val(Word p);panSem.Val(Word len)]=>validate_steps(YpG(w2n p)0(w2n len))|_=>0 end) (fun _ _=>True))].
Lemma total_table_ok:@specs_ok F total_table.
Proof. apply specs_cons;[exact(header_ok F)|apply specs_cons;[exact validate_ok|apply specs_nil]]. Qed.
 
Definition total_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=total_base+total_rate*YpG(w2n p)0(w2n len) ->kx k) /\
forall t w' k,YA6 p ->1<=w2n t ->w2n t<=w2n len ->k<=total_rate*YpG(w2n p)0(w2n t) ->kr(ValWord t)w' k
| _=>False end.
Ltac fields:=repeat match goal with |- context[EL 0[?a;?b;?c]]=>rewrite(proj1(el_values a b c)) | |- context[EL 1[?a;?b;?c]]=>rewrite(proj1(proj2(el_values a b c))) | |- context[EL 2[?a;?b;?c]]=>rewrite(proj2(proj2(el_values a b c)))end.
Ltac see:=repeat first[progress visit|progress unfold priced|progress fields].
Theorem total_ok:spec_ok(strlit "rlp_item_total")total_spec.
Proof.
apply(body_ok F total_table 20 _ _ _ _ _ total_table_ok total_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction;destruct H as(Hx & Hr).
unfold guestFn_rlp_item_total;open_step;unfold total_table;see.
all:unfold after,header_cost,validate_steps,total_base,total_rate in *;try solve[apply Hx;lia].
all:try match goal with Fit:YN3 _ ?h ?b,In:YA6 _,Fl:_ \/0<w2n ?h |- _=>pose proof(fun P=>Ygdl p len h b Fit In P)end.
all:try match goal with Fl:_ \/0<w2n ?h,K:0<w2n ?h -> _ |- _=>destruct Fl as[Fl|Fl];[|specialize(K Fl)]end.
all:try solve[exfalso;match goal with Fl:?f=n2w 0,Bad:_<>n2w 0 |- _=>rewrite Fl in Bad;apply Bad;reflexivity end].
all:match goal with Fit:YN3 _ ?h ?b |- _=>destruct(item_span p len h b Fit)as(E & A & B & C & D)end;try solve[apply Hx;lia].
all:match goal with B0:YA6 _,Fit:YN3 _ ?h ?b |- _=>pose proof(YbQy p(n2w 0)ltac:(rewrite(proj1 WORD_ADD_0);exact B0))as First;change(w2n(n2w 0:word 64))with 0 in First;change(0+1)with 1 in First;pose proof(YatP(w2n p)0 1 0(w2n h+w2n b)ltac:(lia)ltac:(lia))end.
all:apply Hr;[assumption|rewrite E;lia..].
Qed.
 
Definition count_base:N:=560.
Definition count_rate:N:=644.
Definition count_steps size:N:=count_base+count_rate*size.
Definition count_spec:spec:=fun vs w kx kr=>match vs with
| [panSem.Val(Word p);panSem.Val(Word len)]=>(forall k,k<=count_steps(YpG(w2n p)0(w2n len)) ->kx k) /\
forall n w' k,w2n n<=YpG(w2n p)0(w2n len) ->k<=count_steps(YpG(w2n p)0(w2n len)) ->kr(ValWord n)w' k
| _=>True end.
Lemma count_lookup:FLOOKUP Yi(strlit "rlp_list_count")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_list_count,One)).
Proof. vm_compute;reflexivity. Qed.
Definition count_table:specs:=[(strlit "rlp_item_total",total_spec)].
Lemma count_table_ok:@specs_ok F count_table.
Proof. apply specs_cons;[exact total_ok|apply specs_nil]. Qed.
Definition counting(p len:word 64) (l:env) (_:world) (a:N):Prop:=exists c o,
l=[(strlit "off",ValWord o);(strlit "count",ValWord c);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\
w2n o<=w2n len /\w2n c<=YpG(w2n p)0(w2n o) /\a<=20+count_rate*YpG(w2n p)0(w2n o).
Lemma count_round(p len o t c:word 64):YA6(p+o)%w ->w2n o<w2n len ->1<=w2n t ->w2n t<=w2n(len-o)%w ->w2n c<=YpG(w2n p)0(w2n o) ->
w2n(o+t)%w=w2n o+w2n t /\w2n o+w2n t<=w2n len /\w2n(c+n2w 1)%w<=w2n c+1 /\
YpG(w2n p)0(w2n o)+1<=YpG(w2n p)0(w2n o+w2n t) /\
YpG(w2n p)0(w2n o)+YpG(w2n(p+o)%w)0(w2n t)<=YpG(w2n p)0(w2n o+w2n t).
Proof.
intros B L T1 T2 C;rewrite sub_value in T2 by lia;pose proof(Ymv len);pose proof(Ymv p).
assert(E:w2n(o+t)%w=w2n o+w2n t)by(apply sum_value;lia).
pose proof(YbQy p o B);pose proof(Ya0k p o(w2n t)ltac:(unfold wrap in *;lia)).
pose proof(Ybld(w2n p)0(w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
pose proof(YatP(w2n p) (w2n o) (w2n o+1) (w2n o) (w2n o+w2n t)ltac:(lia)ltac:(lia)).
split;[exact E|split;[lia|split;[|split;lia]]].
pose proof(Yat4 c(n2w 1))as S1;rewrite Y1m in S1 by(unfold wrap;lia);lia.
Qed.
Theorem count_goes(p len:word 64)w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
count_spec[ValWord p;ValWord len]w kx kr ->
goes count_table 20(Yh guestFn_rlp_list_count) [(strlit "p",ValWord p);(strlit "len",ValWord len)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros(Hx & Hr);unfold guestFn_rlp_list_count;open_step;unfold count_table;see;unfold after,count_steps,count_base in *;try solve[apply Hx;lia].
apply(YfE(counting p len)).
{ exists(n2w 0),(n2w 0);split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|split;lia]. }
intros l u a(c & o & -> & Lo & Lc & La);pose proof(YatP(w2n p)0(w2n o)0(w2n len)ltac:(lia)Lo);unfold count_rate in *;reduce;unfold total_spec;see;unfold after in *;tests.
all:unfold count_base,total_base,total_rate in *.
all:try match goal with B:YA6 _,T1:1<=w2n ?t,T2:w2n ?t<=_ |- _=>destruct(count_round p len o t c B ltac:(assumption)T1 T2 Lc)as(E & A & C & D & G);pose proof(YatP(w2n p)0(w2n o+w2n t)0(w2n len)ltac:(lia)A)end.
all:try solve[apply Hx;lia].
- apply Hx;pose proof(Ya0k p o(w2n(len-o)%w))as R;pose proof(Ymv p);pose proof(Ymv len);rewrite sub_value in * by lia;
specialize(R ltac:(unfold wrap in *;lia));pose proof(Ybld(w2n p)0(w2n o) (w2n o+(w2n len-w2n o))ltac:(lia)ltac:(lia))as J;
replace(w2n o+(w2n len-w2n o))with(w2n len)in * by lia;lia.
- eexists _,_;split;[reflexivity|rewrite E;unfold count_rate;split;[lia|split;lia]].
- apply Hr;lia.
Qed.
Theorem count_ok:spec_ok(strlit "rlp_list_count")count_spec.
Proof.
apply(body_ok F count_table 20 _ _ _ _ _ count_table_ok count_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|[[len]|?|? ?] [|? ?]]];try discriminate Sh;try contradiction.
exact(count_goes p len w kx kr H).
Qed.
End Lists.
End QbVJ.

Module QcRr.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import Q3I Qyp QqD QFl Qml.
Import QDB.
Import QpK Qu8 Qdn Qb6 Qyy Qas3.
Import Qbot QbVJ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.

 
Definition slot_cost:N:=1000.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx & Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in *;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YaZx:match YaZ(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ygt room_cost).
Proof.
apply(YyI F _ _ _ _ _ alloc_lookup);pose proof YaZx as Q;destruct(YaZ(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Y7d 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ygt room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YjN.
Lemma count_all(p len:word 64)k:k<=count_steps(YpG(w2n p)0(w2n len)) ->k<=count_steps YjN.
Proof. pose proof(YbQx(w2n p) (w2n len) (Ymv p) (N.lt_le_incl _ _(Ymv len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygt,priced].
Theorem item_price:@Ycm F YI(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Yta F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in *;
try match goal with K:_<=count_steps _ |- _=>apply count_all in K end;try solve[unfold count_steps,count_base in *;lia].
all:tests;numbers;lia.
Qed.
Lemma count_price:@Ycm F YI(Yh guestFn_rlp_list_count) (count_steps YjN).
Proof.
refine(Yta F(count_table)20 _[strlit "p";strlit "len"]_(count_table_ok F)_).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?];[apply(count_goes a b w);split;intros;eapply count_all;eassumption| |]| |].
all:unfold guestFn_rlp_list_count;look;unfold after,count_steps,count_base,count_rate,YjN in *;try lia.
all:match goal with |- goes _ _(While _ _) ?l _ ?a0 _ _ _ _=>apply(YfE(fun l' _ a'=>l'=l /\a'=a0));[split;reflexivity|intros ? ? ? [-> ->]]end;
repeat match goal with x:panSem.v 64 |- _=>destruct x as[[?]|?|? ?]end;reduce;look;unfold after in *;lia.
Qed.
Definition decode_table:=affine_prices 0 |+ (strlit "rlp_item",item_cost).
Lemma decode_table_ok:@Ydk F(YaZ decode_table).
Proof.
apply set_price;[exact(Y7d 0)|intros ps p sh D].
assert(Q:FLOOKUP Yi(strlit "rlp_item")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_item,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite Q in D;injection D as _ <- _;exact item_price.
Qed.
Definition decode_cost:N:=item_cost+100.
Example decode_checked:match YdL(YaZ decode_table) (Yh guestFn_rlp_decode_fully)with Some n=>n<=?decode_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Theorem decode_price:@Ycm F YI(Yh guestFn_rlp_decode_fully)decode_cost.
Proof.
pose proof decode_checked as Q;destruct(YdL _ _)as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Ye7 _ decode_table_ok _ _ E s r t k M Run Nt W)Q).
Qed.
End Items.
Eval vm_compute in(count_steps YjN,item_cost,decode_cost).
End QcRr.

Module QbRb.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QpK Qu8 Qdn Qb6 Qyy Qas3 Qbot QbVJ.
Open Scope N_scope.
Local Opaque evaluate Yi source_work affine_prices.

 
Definition slot_cost:N:=440.
Definition slot_spec:spec:=fun vs w kx kr=>match vs with[panSem.Val(Word _)]=>(forall k,k<=slot_cost ->kx k) /\forall v w' k,k<=slot_cost ->kr v w' k|_=>True end.
Section Items.
Variable F:Type.
Local Abbreviation spec_ok:=(@spec_ok F).
Lemma slot_lookup:FLOOKUP Yi(strlit "rlp_item_total_unchecked")=Some([(strlit "p",One)],(Yh guestFn_rlp_item_total_unchecked,One)).
Proof. vm_compute;reflexivity. Qed.
Theorem slot_ok:spec_ok(strlit "rlp_item_total_unchecked")slot_spec.
Proof.
apply(body_ok F header_table 30 _ _ _ _ _(header_table_ok F)slot_lookup eq_refl);intros vs w kx kr Sh H.
destruct vs as[|[[p]|?|? ?] [|? ?]];try discriminate Sh;destruct H as(Hx & Hr).
unfold guestFn_rlp_item_total_unchecked;open_step;unfold header_table,read_table;visit;unfold after,read_cost,slot_cost in *;try solve[apply Hx;lia];try solve[apply Hr;lia].
all:tests;numbers;lia.
Qed.
Definition room_cost:N:=200.
Example YaZx:match YaZ(affine_prices 0) (strlit "alloc")with Some n=>n<=?room_cost|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma alloc_lookup:FLOOKUP Yi(strlit "alloc")=Some([(strlit "n",One)],(Yh guestFn_alloc,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma room_ok:spec_ok(strlit "alloc") (Ygt room_cost).
Proof.
apply(YyI F _ _ _ _ _ alloc_lookup);pose proof YaZx as Q;destruct(YaZ(affine_prices 0) (strlit "alloc"))as[n|]eqn:E;[|discriminate Q].
apply N.leb_le in Q;intros s r t k M Run Nt W;exact(N.le_trans _ _ _(Y7d 0 _ _ _ _ _ alloc_lookup E s r t k M Run Nt W)Q).
Qed.
Definition list_table:specs:=[(strlit "rlp_list_count",count_spec);(strlit "rlp_read_length",short_read);(strlit "rlp_fail",fails 10);(strlit "alloc",Ygt room_cost);(strlit "rlp_item_total_unchecked",slot_spec)].
Lemma list_table_ok:@specs_ok F list_table.
Proof. repeat(apply specs_cons;[first[exact(count_ok F)|exact(read_ok F)|exact(fail_ok F)|exact room_ok|exact slot_ok]|]);apply specs_nil. Qed.
Definition item_cost:N:=1000+count_steps YjN.
Lemma count_all(p len:word 64)k:k<=count_steps(YpG(w2n p)0(w2n len)) ->k<=count_steps YjN.
Proof. pose proof(YbQx(w2n p) (w2n len) (Ymv p) (N.lt_le_incl _ _(Ymv len)));unfold count_steps,count_rate;lia. Qed.
Ltac look:=repeat first[progress visit|progress unfold count_spec,slot_spec,Ygt,priced].
Theorem item_price:@Ycm F YI(Yh guestFn_rlp_item)item_cost.
Proof.
refine(Yta F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_item;open_step;unfold list_table;look;unfold after,read_cost,item_cost in *;
try match goal with K:_<=count_steps _ |- _=>apply count_all in K end;try solve[unfold count_steps,count_base in *;lia].
all:tests;numbers;lia.
Qed.
Definition slices_cost:N:=1000+count_steps YjN+540*YjN.
Definition slicing(count:word 64) (l:env) (_:world) (a:N):Prop:=exists o i arr p len,
l=[(strlit "off",ValWord o);(strlit "i",ValWord i);(strlit "arr",ValWord arr);(strlit "count",ValWord count);(strlit "p",ValWord p);(strlit "len",ValWord len)] /\
w2n i<=w2n count /\a<=500+count_steps YjN+540*w2n i.
Theorem slices_price:@Ycm F YI(Yh guestFn_rlp_list_to_slices)slices_cost.
Proof.
refine(Yta F list_table 60 _[strlit "p";strlit "len"]_ list_table_ok _).
intros vs w L;destruct vs as[|a[|b[|? ?]]];try discriminate L;clear L.
destruct a as[[a]|?|? ?];[destruct b as[[b]|?|? ?]| |].
all:unfold guestFn_rlp_list_to_slices;open_step;unfold list_table;look;unfold after,room_cost,slices_cost in *;
try match goal with K:_<=count_steps _ |- _=>apply count_all in K end;try solve[unfold count_steps,count_base in *;lia].
all:match goal with Sz:w2n ?n<=YpG _ _ _ |- goes _ _(While _ _)_ _ _ _ _ _ _=>
assert(Bn:w2n n<=YjN)by(eapply N.le_trans;[exact Sz|apply YbQx;[apply Ymv|apply N.lt_le_incl,Ymv]]);apply(YfE(slicing n))end.
{ eexists _,_,_,_,_;split;[reflexivity|];change(w2n(n2w 0:word 64))with 0;split;[lia|unfold count_steps,count_base in *;lia]. }
intros l u c(o & i & arr & p & len & -> & Li & Lc);reduce;look;unfold after,slot_cost in *;tests;try solve[lia].
all:assert(E:w2n(i+n2w 1)%w=w2n i+1)by(apply YaL5;pose proof(Ymv n);lia).
all:eexists _,_,_,_,_;split;[reflexivity|rewrite E;split;lia].
Qed.
End Items.
End QbRb.

Module QcoJ.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qdn Qcfz Qcpq QEW Qa3J QbIK QcfA Qb6 Qaix Qdx Qaw QT QN QQ Qay Qf2 QbvH Q8D Qb3.
Import Qq6 QJ.
Import Qaq2.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QqD Qbot QbVJ Qas3 Qyy.

Definition YgJw:=Qaq2.capped_prices
|+ (strlit "rlp_item",QbRb.item_cost)
|+ (strlit "rlp_list_count",count_steps YjN)
|+ (strlit "rlp_list_to_slices",QbRb.slices_cost)
|+ (strlit "rlp_decode_fully",QcRr.decode_cost).
Definition capped_prices:=List.fold_left YarZ YeW1 YgJw.
Lemma capped_prices_sound F:@Ydk F(YaZ capped_prices).
Proof.
unfold capped_prices;apply Ya58;unfold YgJw.
refine(YmI _ _ _ _ _ _ _ _(QcRr.decode_price F)).
refine(YmI _ _ _ _ _ _ _ _(QbRb.slices_price F)).
refine(YmI _ _ _ _ _ _ _ _(QcRr.count_price F)).
refine(YmI _ _ _ _ _ _(Qaq2.capped_prices_sound F)_(QbRb.item_price F)).
all:vm_compute;reflexivity.
Qed.
 
Definition decoder_row:N:=Eval vm_compute in match YdL(YaZ capped_prices) (snd YmS)with Some k=>k|None=>0 end.
Print decoder_row.
Example decoder_row_checked:YdL(YaZ capped_prices) (snd YmS)=Some decoder_row.
Proof. vm_compute;reflexivity. Qed.
Definition capped_decoder_price:N:=Eval vm_compute in match Ycdp(YaZ capped_prices) (Yaxu(decoder_from_row decoder_row))with Some k=>k|None=>0 end.
Print capped_decoder_price.
Example capped_decoder_checked:Ycdp(YaZ capped_prices) (Yaxu(decoder_from_row decoder_row))=Some capped_decoder_price.
Proof. vm_compute;reflexivity. Qed.
Local Opaque capped_prices YaZ decoder_from_row Yaxu decoder_row capped_decoder_price.
Theorem capped_decoder {F}:@Y3Y F(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof.
assert(Row:@Ycm F YI(snd YmS)decoder_row)by exact(Ye7 _(capped_prices_sound F)_ _ decoder_row_checked).
assert(Node:@YaaY F(strlit "_decode_witness_node") (Yaxu(decoder_from_row decoder_row))).
{ apply(Yboe _(Yh guestFn__decode_witness_node));[vm_compute;reflexivity|].
exact(@YdI2 F(decoder_from_row decoder_row) (fun s hp fp sp=>decoder_from_row_sound decoder_row s hp fp sp Row)). }
exact(Yb4W _ _ _(capped_prices_sound F) (Yb7p _ _ _(capped_prices_sound F)Node)YcrR _ _ _ capped_decoder_checked).
Qed.
 
Theorem reached_decoder {F} root(start:state 64 F):
(forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y7 s) ->
Ycj root start(Yh guestFn_decode_witness_to_mpt)capped_decoder_price.
Proof. intros A s r t k At M;exact(capped_decoder s M(A s At M)r t k). Qed.
End QcoJ.

Module QcoK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QN QU QQ Qaw Qae Qat QalL QpH Qav QJW QsL QaLC QaEQ.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import asm.
Import QT QaMb Qak QZ QaJ QaF Q48 QaEo Q51.
Import Ast.
Import Parameters.
Import QaX Qaon QaFw QaCw.
Import QaGp QbN QaK1 Qa7S QaPI QaFN Qfx QaBQ Q8D QaBv QmR Qaix QaY Qf2.
Import QaHN Qb3 Qay QaH QpK Qb6 Qdn.
Import QbIt QbET QbEU Qh4 QiJ.
Import panProps.
Import Qb0E QdG.
Import QnC Qaq2 QOT.
Import QddJ.
Import QcoJ.
Definition account_loop_cost(_:exp 64)(_:prog 64):=Some YduY.
Definition leaf_body:=Yh guestFn_decode_account_from_leaf.
Definition leaf_calculation:=normal_quote_using account_loop_cost(YaZ capped_prices)leaf_body.
Definition leaf_cost:N:=Eval vm_compute in match leaf_calculation with Some n=>n|None=>0 end.
Print leaf_cost.
Lemma leaf_calculated:leaf_calculation=Some leaf_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma scan_row {F} p:(p=nonce_step \/p=Ycf6) ->@Ycm F YI p 150.
Proof.
intros D.
assert(Q:exists n,YdL(YaZ capped_prices)p=Some n /\ n<=150).
{ destruct D as[->| ->];vm_compute;eexists;split;[reflexivity|discriminate|reflexivity|discriminate]. }
destruct Q as(n & Q & Le);intros s r t k M E Nt W.
exact(N.le_trans _ _ _(Ye7 _(capped_prices_sound F)p n Q s r t k M E Nt W)Le).
Qed.
Theorem account_price {F}:@Ycm F YI leaf_body leaf_cost.
Proof.
refine(YAk _ _(capped_prices_sound F)_ _ _ leaf_calculated).
unfold leaf_body;cbn[loop_obligations Yh guestFn_decode_account_from_leaf body].
repeat split;intros extra[= <-].
- eapply Ydu0 with(p:=nonce_step);[exact Ygsa|reflexivity|apply scan_row;left;reflexivity|vm_compute;discriminate].
- eapply Ydu0 with(p:=Ycf6);[exact Yfsq|reflexivity|apply scan_row;right;reflexivity|vm_compute;discriminate].
Qed.
End QcoK.

Module QceQ.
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
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU QPT.
Import QuR Q5k Qlk QJ QQ QN QT Qaa Qdx.
Open Scope N_scope.
Import QcAF.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Import Qdn.

Definition wd_clear:=(strlit "destroy_storage",8000000000000)::(strlit "decode_account_from_leaf",QcoK.leaf_cost)::QaEP.decoder_rows.
Definition YjK1:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account";"destroy_account";"modify_state_commit"].
Definition wd_map P:=List.fold_left(YbaL P)YjK1(YVY P).
Lemma YlLx {F} root(start:state 64 F)P:List.Forall(Ycg root start)P ->Ykr root start(YaZ(wd_map P)).
Proof.
intro G;unfold wd_map;apply(Ye8j(YbaL P) (fun w=>Ykr root start(YaZ w)) (fun w f=>YaEQ root start P w f)).
exact(YacT root start P G).
Qed.
Definition wd_cost P(p:prog 64):option N:=option_map Qnj.rc(Qqg.cost(Qnj.known(wd_map P)sharp_rows)Yii 40 p[]).


Definition wd_credit_price:N:=450257744325091.
Print wd_credit_price.
Example wd_credit_check:wd_cost wd_clear credit_body=Some wd_credit_price.
Proof. vm_compute;reflexivity. Qed.
Lemma wd_cost_sound {F} root(start:state 64 F)P p n:
List.Forall(Ycg root start)P ->wd_cost P p=Some n -> Ycj root start p n.
Proof.
intros G Q;unfold wd_cost in Q;destruct(Qqg.cost _ _ _ _ _)as[o|]eqn:C;[injection Q as <-|discriminate Q].
exact(Qqg.YakQ root start YvG Yii YQH YaKW sharp_rows _ 40 _ o(Y0n F) (YlLx _ _ _ G)C).
Qed.
Local Opaque wd_cost.
Lemma wd_create {F}(s:state 64 F):
mapped s ->YbSq credit_body s ->YbV s credit_body wd_credit_price.
Proof.
intros M D.
assert(G:List.Forall(Ycg credit_body s)wd_clear).
{ constructor;[|constructor;[|apply QaEP.decoder_given]].
intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(Yh guestFn_destroy_storage,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as <- <- <-.
intros u r t k At _;exact(D u At r t k).
refine(Qt9.YhB credit_body s "decode_account_from_leaf" _ _ _(Yfu _ _ _ _(@QcoK.account_price F))).
vm_compute;reflexivity. }
intros r t k;exact(wd_cost_sound credit_body s wd_clear credit_body wd_credit_price G wd_credit_check s r t k(reached_root _ _)M).
Qed.
End QceQ.

Module QdfT.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU Qbqo.
Import Qdt.
Open Scope N_scope.

Import QagJ QCR.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Import Qaw Qdx Qb6.
Import QGy.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QvA Qag5 QaGU Qasr QbqB QaK3 Qml Qd3 QaM QU Qc2 Qc9 QaI QaF QaX.
Import QpJ QzL QJ QaJz QbcR.
Import QhO QM9.
Import QJS QW6.
Open Scope N_scope.
 


Definition credited:=YvG |+ (strlit "ws_account_leaf",QaMz.leaf_steps) |+ (strlit "decode_account_from_leaf",QcoK.leaf_cost) |+ (strlit "htab_set",Qbyc.YbPQ) |+ (strlit "get_code",QcAD.YdnI).
Lemma Yiki F:@Ydk F(YaZ credited).
Proof.
unfold credited.
eapply QXU.YcwS;[|vm_compute;reflexivity|exact(@QcAD.YfET F)].
eapply QXU.YcwS;[|vm_compute;reflexivity|exact(Qbyc.YbyW F)].
eapply QXU.YcwS;[| |exact(@QcoK.account_price F)].
- eapply QXU.YcwS;[exact YQH| |exact(QaMz.YbJf F)].
vm_compute;reflexivity.
- vm_compute;reflexivity.
Qed.
Definition account_plan:list step:=[Sink 300 "ws_get_account_optional";Row 40 "u256_byte_length" [top];Sink 300 "htab_item";Sink 300 "lst_new";Sink 300 "lst_push";Sink 300 "bal_ensure_account";Row 40 "memcpy" [top;top;(40,40)];Row 40 "memcpy" [top;top;(24,24)];Row 40 "memcpy" [top;top;(16,16)];Row 60 "lst_upsert_idx" [top;(40,40);top];Row 60 "lst_upsert_idx" [top;(24,24);top];Row 60 "bal_list_remove_idx" [top;(40,40);top];Row 60 "bal_list_remove_idx" [top;(16,16);top];Row 60 "bal_list_remove_idx" [top;(24,24);top];Row 60 "bal_remove_change" [top;(16,16);(40,40);top];Row 60 "bal_remove_change" [top;(24,24);(16,16);top];Row 60 "bal_remove_change" [top;(32,32);(24,24);top];Sink 300 "add_balance_change";Sink 300 "add_nonce_change";Sink 300 "add_code_change";Sink 300 "bal_remove_change";Sink 300 "get_pre_tx_account";Sink 300 "idx_start_account"].
Definition accounted:state2:=List.fold_left(YcDs trial_text)account_plan(credited,sharp_rows).
Definition row_price:option N:=option_map rc(cost(known(fst accounted) (snd accounted)) (Ycb7 trial_text(fst accounted) (snd accounted)60)60 Ydw[]).
Definition account_row_price:N:=Eval vm_compute in match row_price with Some n=>n|None=>0 end.
Print account_row_price.
Lemma row_price_checked:match row_price with Some n=>n=?account_row_price|None=>false end=true.
Proof. vm_cast_no_check(eq_refl true). Qed.
Local Opaque account_plan YvG sharp_rows cost known Ycb7 Ydw.
Lemma row_price_eq:row_price=Some account_row_price.
Proof. pose proof row_price_checked as H;destruct row_price as[n|];[|discriminate H];apply N.eqb_eq in H;rewrite H;reflexivity. Qed.
Lemma accounted_good F:good F accounted.
Proof. unfold accounted;apply(YfbO F _(trial_text_ok F));split;[exact(Yiki F)|exact(Y0n F)]. Qed.
Theorem account_row_work F:@Ycm F YI Ydw account_row_price.
Proof.
intros s r t k M E Nt W;pose proof row_price_eq as Q;unfold row_price in Q;destruct(cost _ _ _ _ _)as[o|]eqn:C;[|discriminate Q];cbn[option_map]in Q;injection Q as <-.
destruct(accounted_good F)as[Env All].
exact(proj1(cost_sound _ _ 60%nat _ s[]o(known_ok F _ _ Env All) (YbQ7 F _ 60%nat _ _(trial_text_ok F)Env All)M(knows_none F s)C r t k E Nt W)).
Qed.
Local Opaque evaluate source_work YbX.
 
Definition account_region_price tail:N:=YI Y2A+(YI YazB+(1+(YbLh account_row_price(YFm 24)Ydw+tail))).
Theorem account_region_at {F} root(start:state 64 F)tail:builder_counts root start ->YCE(YPH root start)YbX tail ->
YCE(YPH root start)Y2A(account_region_price tail).
Proof.
intros Tables Tail;
intros s r t k[R A]M;destruct(account_count_bound _ _ Tables _ R M A)as(tab & pos & Aw & Slot & Count).
unfold account_region_price;rewrite account_scan_shape in R|-*.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterCap u res j.
pose proof(YYq _ _ _ _ _ Aw Slot V)as ->.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ AfterCap);intros z Z BeforeLoop finish exit_ h.
cbn[eval]in Z;injection Z as <-.
apply(@YdVp F root start _ Ydw YbX pos account_row_price tail(YFm 24)).
- exact(f_equal fst builder_outer_controls).
- intros s0 r0 t0 k0 _ M0;exact(account_row_work F s0 r0 t0 k0 M0).
- exact Tail.
- exact BeforeLoop.
- exact M.
- exact A.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;vm_compute;reflexivity.
- exact Count.
Qed.
Definition builder_price tail:N:=YI Yro+(YI Yamd+account_region_price tail).
Theorem builder_at {F} root(start:state 64 F)tail:builder_counts root start ->YCE(YPH root start)YbX tail ->
YCE(YPH root start)Yro(builder_price tail).
Proof.
intros Tables Tail s r t k[R A]M;unfold builder_price;rewrite builder_entry_shape in R|-*.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ R);intros v V AfterIdx u res j.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ AfterIdx);intros z Z AtAccount finish exit_ h.
exact(account_region_at _ _ tail Tables Tail _ exit_ finish h(conj AtAccount A)M).
Qed.
End QdfT.

Module QdVF.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qb3 Qay QN QT QU QQ Qb6 Qdn.
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU Qbqo.
Import Qdt.
Open Scope N_scope.

Import QagJ QCR.
Import QaH QdG Qay Qdt QT QN QQ Qb3 Qoy.
Import Qaw Qdx Qb6.
Import QGy.
Import QAi QbP QpK Qdn.
Import QEW Qaix Qrp.
Import Qa3J QDr.
Import Qa2G.
Import QG1.
Import QvA Qag5 QaGU Qasr QbqB QaK3 Qml Qd3 QaM QU Qc2 Qc9 QaI QaF QaX.
Import QpJ QzL QJ QaJz QbcR.
Import QhO QM9.
Import QJS QW6.
Open Scope N_scope.
Import QdfT QLF QKm Qaca.
Definition wd_tail_cost:=YI YbX+YcjI 0.
Lemma widen_empty {F} root(start:state 64 F)p key n:
YaGi root start p key 0 ->YaGi root start p key n.
Proof.
intros Z s At M A;destruct(Z _ At M A)as(tab & pos & H & S & L);exists tab,pos;split;[exact H|split;[exact S|lia]].
Qed.
Theorem wd_builder {F} root(start:state 64 F):
YaGi root start Y2A(strlit "aw") (YFm 24) ->
YaXz root start 0 ->Ybs1 root start 0 ->
YCE(YPH root start)Yro(builder_price wd_tail_cost).
Proof.
intros Acc Out Inn;apply builder_at.
- constructor;[exact Acc|apply widen_empty;exact Out|apply widen_empty;exact Inn].
- intros s r t k[R A]M;unfold wd_tail_cost;rewrite storage_tail_shape in R|-*.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ R);intros v V Rc u res j.
exact(Yekh root start 0 Out _ res u j(conj Rc A)M).
Qed.
Definition YcQK:=Eval vm_compute in builder_price wd_tail_cost.
Print YcQK.
Example wd_builder_price:builder_price wd_tail_cost=YcQK.
Proof. vm_compute;reflexivity. Qed.
End QdVF.

Module QcoL.

Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qdt QT QN QQ Qay QaH QdG Qb6 Qb3 Qoy QbP Qdn Qml QEW QaK3 Qaw Qb1t QbIK Qasr Q5z QbqB QLY QW6 Q4z QXA QkM QaM QU QaX QaI QaJz QbcR QpJ QzL QhO QM9 QJS QJ Qaa QvA.
Import QKW.
Open Scope N_scope.
Local Opaque Yi evaluate.

Import QLF Qaca QdfT QdVF Qdx Qag5 Qat4.
Lemma wd_env {F} (valid:prog 64 ->state 64 F ->Prop)b c:
YCE valid(Yh guestFn_update_builder_from_tx)b ->
YCE valid merge_program c ->YbcT valid(Yagb b c).
Proof.
intros B C f ps p sh n L Q;unfold Yagb in Q;destruct(decide _)as[->|other].
- injection Q as <-.
assert(D:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(Yh guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;exact B.
- destruct(decide _)as[->|];[injection Q as <-|discriminate].
assert(D:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _ <- _;exact C.
Qed.
Definition wd_inc_price:N:=6+YcQK+Qb03.YbSr.
Example wd_inc_checked:Yl0(Yagb YcQK Qb03.YbSr)0 YhC=Some wd_inc_price.
Proof. vm_compute;reflexivity. Qed.
Theorem wd_inc_work {F} root(start:state 64 F):
YaGi root start Y2A(strlit "aw") (YFm 24) ->
YaXz root start 0 ->Ybs1 root start 0 ->
(forall st,reached root start merge_program st ->YbV st merge_program Qb03.YbSr) ->
YCE(YPH root start)YhC wd_inc_price.
Proof.
intros Ac Out Inn Price.
pose proof(wd_builder root start Ac Out Inn)as B;rewrite wd_builder_price in B.
assert(C:YCE(YPH root start)merge_program Qb03.YbSr).
{ intros s r t k[At _]_;exact(Price s At r t k). }
refine(@QJ.YbcU F(YPH root start) (arena_check YR2)_(counted_loop_extra(Yagb YcQK Qb03.YbSr)0)_(wd_env _ _ _ B C)YhC _ _ wd_inc_checked).
- intros a st b u S Ms[R A]Step;split;[eapply reached_child;eassumption|exact(@Ybo0 F YR2 _ _ _ _ YaBI S Ms A Step)].
- apply YbK0;[|exact(f_equal snd incorporation_arena_checks)].
intros g b Safe extra L st res u j _ Ms Run Ok Work;exact(YbVS _ _ _ _ st j L(proj1 Ms)Work).
Qed.
End QcoL.

Module QdfU.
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
Import Qi2 Qnj QQE QTk Qtx QDG Qqg QCR QDC QBd QwZ QCU QPT.
Import QuR Q5k Qlk QJ QQ QN QT Qaa Qdx.
Open Scope N_scope.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Import QceQ QaKs QcoL QaGZ Qc1.
Definition wd_rates:=[(strlit "create_ether",wd_credit_price);(strlit "incorporate_tx_into_block",wd_inc_price)].
Definition wd_iter_rate:N:=wd_credit_price+796.
Definition wd_end_rate:N:=wd_inc_price+4.
Example wd_rates_ok:wd_cost wd_rates withdrawal_iteration=Some wd_iter_rate /\
wd_cost wd_rates wtail=Some wd_end_rate /\wd_cost wd_rates Qc1.fresh_tx_call=Some 3706.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque wd_cost.
Theorem wd_parts {F} root(start:state 64 F):
Ycj root start credit_body wd_credit_price ->
Ycj root start(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->
Ycj root start withdrawal_iteration wd_iter_rate /\
Ycj root start wtail wd_end_rate /\
Ycj root start Qc1.fresh_tx_call 3706.
Proof.
intros Credit Inc.
assert(G:List.Forall(Ycg root start)wd_rates).
{ constructor.
- intros ps p sh Lookup.
assert(E:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
cbn[fst]in Lookup;rewrite E in Lookup;injection Lookup as <- <- <-;exact Credit.
- constructor;[|constructor].
intros ps p sh Lookup;cbn[fst]in Lookup;rewrite Yezz in Lookup;injection Lookup as <- <- <-;exact Inc. }
destruct wd_rates_ok as(A & B & C).
split;[exact(wd_cost_sound _ _ _ _ _ G A)|split;[exact(wd_cost_sound _ _ _ _ _ G B)|exact(wd_cost_sound _ _ _ _ _ G C)]].
Qed.
End QdfU.

Module QceR.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.


Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QdU QOJ.
Import Q1J QYL Q0W Qg6 QeE Qjc Qbf.


Import QVy QasG.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QaKs QcnO QbVh Qa3 Qnf Qd9 Qcr Qg6 QaGZ.
Import QdfU Qczm QceQ QcoL Qdx QM9 Qay.
Import Qdd8.
Definition withdrawal_cost:=1+(3706+((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 56)]:exp 64)))+
((1+operand_steps(panLang.Load One(panLang.Op asm.Add[Var Local(strlit "pl");panLang.Const(n2w 48)]:exp 64)))+
((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(wd_loop_cost wd_iter_rate+wd_end_rate)))))).
Theorem wd_local_work input ctxt s0 k bo arr pl rows n bs cell s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start wb s ->
Ya s(strlit "pl")pl ->YbO s bo arr pl rows n bs cell ->
Ycj wb s(Yh guestFn_create_ether)wd_credit_price ->
Ycj wb s(Yh guestFn_incorporate_tx_into_block)wd_inc_price ->
YbV s wb withdrawal_cost.
Proof.
intros D start U P Site Pls CatS Credit Inc.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(path_mapped _ _ _ _ M Site)as Ms.
destruct(wd_parts wb s Credit Inc)as(Iter & EndWork & FreshWork).
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).

rewrite wb_shape;unfold withdrawal_cost;apply Yze.
{ intros r t j;apply(FreshWork s r t j);[eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_left_run]|exact Ms]. }
intros mid New.
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact Site|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(YaVD start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w & suffix & stop & W & Passive).
destruct(YtK start s mid 0 M Base Fresh U P Cut0' New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yhv _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).

destruct wrest_shape as(e1 & e2 & Sh & -> & ->);rewrite Sh in At|-*.
intros r t j;eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ At);intros cnt ReadN A1 y res h.
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ A1);intros ptr ReadP A2 y2 res2 h2.
eapply(Y8H _ _ _ _ _ _ _ _ _ _ _ A2);intros i Zv A3 y3 res3 h3.
cbn[eval]in Zv;injection Zv as <-.
match type of A3 with reached _ _ _ ?st=>set(b:=st)in * end.
assert(Nlim:w2n n<=5719505)by(change(w2n mid_heap<=2952790016)in Hi;change(2701131776<=w2n rows)in Rlow;rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yav;[discriminate|]]).
assert(Lp:reached wb s(While withdrawal_guard withdrawal_iteration)b)by(eapply reached_child;[exact A3|apply seq_left_run]).
refine(Yze _ _ b _ _(wd_loop_price wb s b wd_iter_rate(w2n n)Ms Iter Lp Nw ltac:(unfold b;apply YaS)Nlim)_ res3 y3 h3).
intros last Stop rr tt jj;assert(AtEnd:reached wb s wtail last)by(eapply reached_child;[exact A3|apply seq_right_run;exact Stop]).
exact(EndWork last rr tt jj AtEnd(path_mapped _ _ _ _ Ms AtEnd)).
Qed.
End QceR.

Module QcRs.
Import Qc5 QbC6 Qas QbM.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Import QYL.
Import Qbsq Qbsr.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP Qcd2 QnK Qlk QSn Q5k Q1c Qbo QPl Qao Qwy Qax Qcr Qaa Qdx QaU.
Local Abbreviation getter:=(Yh guestFn_get_account).
Import QcAF QdcX.
Theorem wd_cheap_create input ctxt s0 k out s bo arr idx w ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out credit_body s ->
withdrawal_complete_tables_layout s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n ca ->w2n ca+27<=w2n(w_bs w) ->Ya s(strlit "addr")ca ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
YbSq credit_body s.
Proof.
intros D start Out Site Input Order Lo HiKey Akey U P.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Out)as Mo;pose proof(path_mapped _ _ _ _ Mo Site)as M.
refine(wd_credit_destroys input ctxt s0 k out s bo arr idx w ca D Out Site Input Order Lo HiKey Akey U P _).
intros Pos x R;exact(YfI1 s x ca M Akey Pos R).
Qed.
End QcRs.

Module QdfV.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Import QcAF.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Import QYL.
Import Qbsq Qbsr.
Import QcRs Qlk QJ.
Theorem wd_row_create input ctxt s0 k out s bo arr idx w rows j count ls rt:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdraw_credit_call s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*count<=w2n(w_bs w) ->j<count ->
Ya s(strlit "w")(Ygh rows(n2w j)44) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
QJ.entry_call s(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->YbSq credit_body(set_locals ls(dec_clock s)).
Proof.
intros D start Out Site State Order Lo Size Active Row U P(vs & Args & L & Tick).
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(C:code s=Yi)by(exact(YN _ _ Code _ _(Yn _ _ _ _ _ _ Out Site))).
set(addr:=withdrawal_row_address rows j).
assert(K:eval s(Op asm.Add[Var Local(strlit "w");Const(n2w 16)])=Some(ValWord addr))by(exact(Ybc s _ _ _ Row)).
change(extra.OPT_MMAP(eval s)[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite K in Args;destruct(eval s(Var Local(strlit "wei")))as[amount|]eqn:Amount;[injection Args as <-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "create_ether")=Some([(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])],(credit_body,One)))by(vm_compute;reflexivity).
pose proof L as Lookup;unfold lookup_code in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <-|discriminate L].
lazymatch goal with |- YbSq _ ?e=>set(en:=e)in * end.
assert(Path:reached Yaq out credit_body en).
{ eapply reached_child;[exact Site|unfold withdraw_credit_call,Yyz;apply called_run with(rt:=One);exists[ValWord addr;amount];split;[cbn[extra.OPT_MMAP];rewrite K,Amount;reflexivity|split;[exact Lookup|exact Tick]]]. }
destruct(withdrawal_row_in_input rows(w_bs w)j count Lo Size Active)as(Begin & End).
exact(wd_cheap_create input ctxt s0 k out en bo arr idx w addr D Out Path(complete_tables_at_frame_layout s en _ _ _ _ eq_refl State)Order Begin End eq_refl U P).
Qed.
End QdfV.

Module QdfW.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Import QcAF.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Import QYL.
Import Qbsq Qbsr.
Import QcRs Qlk QJ.
Import QdfV Qa3 Qnf Qd9 Qbe Qcr.
Definition wd_caller {F}(en:state 64 F):=forall ls rt,
QJ.entry_call en(strlit "create_ether")[Op asm.Add[Var Local(strlit "w");Const(n2w 16)];Var Local(strlit "wei")]credit_body ls rt ->YbSq credit_body(set_locals ls(dec_clock en)).
Theorem wd_iter_create input ctxt s0 k out s t bo arr idx w rows j n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->reached Yaq out withdrawal_iteration s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->j<n ->
Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
lreach withdrawal_iteration s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Site W Order Lo Span Live Rows Iw U P Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Site(Yac _ _ _ _ Run))as At.
pose proof(YN _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out Site))as C.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Run)as[(Bad & _)|(raw & V & B1)];[discriminate Bad|].
change(eval s(indexed_address(strlit "wd")(strlit "i")44)=Some raw)in V;rewrite(Yud s _ _ _ _ 44 Rows Iw)in V;injection V as <-.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ B1)as[(Bad & _)|(amt & _ & B2)];[discriminate Bad|].
lazymatch type of B2 with lreach _ ?YM0 _ _=>set(b:=YM0)in * end.
destruct(Qd9.Ynb _ _ _ _ _ _ _ _ B2)as[(Bad & _)|(pc & ls & rt & val & mid & (vs & Args & Look & _) & Get & _ & Tail)];[discriminate Bad|].
assert(Cb:code b=Yi)by exact C.
rewrite Cb in Look;pose proof(YbP 8(strlit "u256_mul")ltac:(vm_compute;reflexivity)vs pc ls rt Look(set_locals ls(dec_clock b))mid _ Cb Get)as Data.
injection Data as Mem G;destruct(evaluate_invariants _ _ _ _ Get)as(Dom & _ & Byte & _).
destruct(Qd9.lreach_seq _ _ _ _ _ Tail)as[(Bad & _)|[Left|(last & _ & Right)]];[discriminate Bad| |pose proof(Qcr.lreach_sub _ _ _ _ Right)as Bad;cbn in Bad;intuition discriminate].
destruct(Qd9.YGB _ _ _ _ _ _ Left)as(_ & ->).
intros ls1 rt1 Enter;refine(wd_row_create input ctxt s0 k out _ bo arr idx w rows j n ls1 rt1 D Out At _ Order Lo Span Live _ U P Enter).
- lazymatch goal with |- withdrawal_complete_tables_layout ?g _ _ _ _ =>refine(complete_tables_at_frame_layout mid g bo arr idx w eq_refl _)end.
exact(complete_tables_same_layout bo arr idx w b _ Mem G Dom Byte(complete_tables_at_frame_layout s b _ _ _ _ eq_refl W)).
- unfold Ya,b;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End QdfW.

Module QdVG.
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
Import Qav4 Qbe QaB QT Q8d QU QQ Qab Qaf QJ Qac Qe4 Qbs QN Qad Qam Qae.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import SourceSemantics Parameters.
Import QaHS QbxJ Qbsp QaWU QaV6 QaWL QaAg QfS QCp Qai QG Qaf QbR Qaj Qav Qayi QY QZ Qak Qge QQf Qx8 QaJ Qgh.
Local Abbreviation credit_body:=(Yh guestFn_create_ether).
Local Abbreviation commit_body:=(Yh guestFn_modify_state_commit).
Import QbAP QaGZ Qbeo Qg1 Qil QaY Qd3 QaM Qabq Qdf.
Import Qaa.
Import QYL.
Import Qbsq Qbsr.
Import QcRs Qlk QJ.
Import QdfV Qa3 Qnf Qd9 Qbe Qcr.
Import QdfW Q0W QbBs.
Theorem wd_loop_create input ctxt s0 k out bo arr idx w rows n:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yaq out ->w2n(w_bs w)<=w2n bo ->sourceBase<=w2n rows ->w2n rows+44*n<=w2n(w_bs w) ->
n<=2^32 ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
forall s t j,reached Yaq out(While withdrawal_guard withdrawal_iteration)s ->
(withdrawal_complete_tables_layout)s bo arr idx w ->Ya s(strlit "wd")rows ->Ya s(strlit "i")(n2w j) ->Ya s(strlit "nwd")(n2w n) ->j<=n ->
lreach(While withdrawal_guard withdrawal_iteration)s withdraw_credit_call t ->wd_caller t.
Proof.
intros D start Out Order Lo Size Cap U P initial t j0 Site0 W0 Rows0 I0 N0 B0 Run.
set(I:=fun x=>reached Yaq out(While withdrawal_guard withdrawal_iteration)x /\
withdrawal_complete_tables_layout x bo arr idx w /\Ya x(strlit "wd")rows /\Ya x(strlit "nwd")(n2w n) /\exists j,Ya x(strlit "i")(n2w j) /\j<=n).
assert(Base:I initial)by(exact(conj Site0(conj W0(conj Rows0(conj N0(ex_intro _ j0(conj I0 B0))))))).
assert(Step:forall x y r flag,I x ->eval x withdrawal_guard=Some(ValWord flag) ->flag<>n2w 0 ->clock x<>0 ->evaluate(withdrawal_iteration,dec_clock x)=(r,y) ->(r=None \/r=Some panSem.Continue) ->I y).
{ intros s mid r flag(Site & W & Rows & Nw & j & Iw & Bound)G Nz Tick Body[->| ->].
2:{ pose proof(YfQ withdrawal_iteration eq_refl _ _ _ Body)as Ordinary;contradiction. }
pose proof(Yasq s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
pose proof(withdrawal_iteration_complete_layout input ctxt s0 k out(dec_clock s)mid bo arr idx w rows j n 0 D Out Here((complete_tables_at_frame_layout)s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Body ltac:(lia))as Mid.
assert(L:clock mid<clock s)by(pose proof(evaluate_clock _ _ _ _ Body)as Cl;change(clock mid<=clock s-1)in Cl;lia).
pose proof(YhS(strlit "i")withdrawal_iteration 1 eq_refl(dec_clock s)(n2w j)Iw)as Inc.
pose proof(YhS(strlit "nwd")withdrawal_iteration 0 eq_refl(dec_clock s)(n2w n)Nw)as Count.
pose proof(YhS(strlit "wd")withdrawal_iteration 0 eq_refl(dec_clock s)rows Rows)as Array.
rewrite Body,word_add_n2w in Inc;rewrite Body,(proj1 WORD_ADD_0)in Count,Array.
unfold I;split;[exact(reached_child _ _ _ _ _ _ Site(while_next_run _ _ _ _ _ _ G Nz Tick Body(or_introl eq_refl)))|].
split;[exact Mid|split;[exact Array|split;[exact Count|exists(j+1);split;[exact Inc|lia]]]]. }
destruct(YcXo _ _ _ I _ _ Base Step Run)as[(Bad & _)|(s & flag & (Site & W & Rows & Nw & j & Iw & Bound) & G & Nz & Tick & Lex)];[discriminate Bad|].
pose proof(Yasq s "nwd" j n flag Bound Cap Iw Nw G Nz)as Live.
pose proof(reached_child _ _ _ _ _ _ Site(while_body_run _ _ _ _ G Nz Tick))as Here.
exact(wd_iter_create input ctxt s0 k out(dec_clock s)t bo arr idx w rows j n D Out Here(complete_tables_at_frame_layout s(dec_clock s)bo arr idx w eq_refl W)Order Lo Size Live Rows Iw U P Lex).
Qed.
End QdVG.

Module QdVH.
Import Qbd.
Import Qaz.
Import Qai QZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qah QU Qby.
Import Parameters.
Import Qba Qbk QG Qav QQ Qa0.
Import Qaa QaU Qc0.
Import SourceSemantics.
Import Qab Qaj.
Import lemmas.
Import Qau QY Qan.
Import QaB.
Import QdT.
Import Qck.
Import Qb4.
Import alignment.
Import Qgh.
Import extra.
Import option.
Import Qb7 Qas.
Import Qrk.
Import asm.
Import list.
Import alist.
Import Qcs QhV.
Import ffi.


Import QKt.
Import QeH.
Import QF3.

Import QhA.

Import QQf.
Import QY1.
Import Qdf.
Import QZT.
Import QZM.
Import QqA.
Import QTb.
Import Q0C.
Import QWJ Qew.
Import QMv Q0D.
Import Qsf Q0e.
Import QZk.
Import QQH.

Import Q09.


Import QOJ QZN QWb QV9 QZ5 QLU.
Import Q1x Q08 QhV QfG Q1Q.
Import QW0 QeC Qwp QrZ Qb0 Qam Qcw Qab QaN QaW Qey QdT Qd2 Qc4 Qpv Qac QPr Qbs Qc0 Qbi Qdh Qej Qdm.
Import Qly QgA Qbm Qmu QhW QaL.
Import QtO QT Qah QU Qb7 Qan QmI QQ Qaf Qc1 QJ QN QdD QjX Qav.
Import QfS QCp Qar Qaq QcV Qcb QbX QaT Qbb Qa9 QaI Qge QaD Qck QY QZ QbR Qas QG Qaa.
Import Qcn QcX Qh0 QXe QeW Qn7 Qa4 Qad Qai QaO Qp5 QbI.
Import Qdj QKS Qax Qba Qbx QcH Qos Qb5 Qbn QiO Qae Qmd QsX QvC QqG QaS Qcu QAS Qrg Qt6 Q1R Q2f Qlj Qbk.
Import HostMemory.
Import QPu Q0V QP9.

Import Qem Qrk QdU QOJ.
Import Q1J QYL Q0W Qg6 QeE Qjc Qbf.


Import QVy QasG.
Open Scope N_scope.
Local Opaque Yi guestAst.
Strategy opaque[YrA sys_allowed].
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).


Import QaKs QdVG QdfW Qa3 Qnf Qd9 Qcr Qg6 QaGZ.
Theorem wd_local_credit input ctxt s0 k u bo arr pl rows n bs cell en s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->
reached QG.entry_call start YiW u ->reached YiW u wb s ->
Yl s=Yl u ->Ya s(strlit "pl")pl ->YbO u bo arr pl rows n bs cell ->YcB u bs ->
lreach wb s withdraw_credit_call en ->wd_caller en.
Proof.
intros D start U P AtCall AtBody Frame Pls CatU LinkU Way.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
assert(Base:base_addr start=n2w sourceBase)by exact(Yad _ _ _ D).
pose proof(path_mapped _ _ _ _ M AtCall)as Mu.
assert(Tu:0<=clock u)by lia.
destruct(YTw YalM YiW start u 0 withdrawal_after_block_record M Base U P AtCall Tu)as(b0 & out & _ & Out & _ & CallSite).
pose proof(Yn _ _ _ _ _ _ CallSite AtBody)as Site.
pose proof(YyQ u s bo arr pl rows n bs cell Mu Frame CatU)as CatS.
destruct CatS as((Bs & Low & Plend & Rlow & Rend & Rslot & Nslot) & (idx & O) & InputIndex &
hp & directory & parts & records & zones & keybuf & floor & Dir & Views & HeapFloor & FloorRange & BufName & SkEnd & BRegion & CellRegion & BufRegion & SkRegion).
assert(Csx:code s=Yi)by exact(YN _ _(proj1 Mu)_ _ AtBody).
rewrite wb_shape in Way.
destruct(Qd9.lreach_seq _ _ _ _ _ Way)as[(E & _)|[In|(mid & New & Rest)]];[discriminate E|apply Qd9.YGB in In as(Bad & _);discriminate Bad|].
assert(Fresh:reached QG.entry_call start Qc1.fresh_tx_call s)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ Out Site)|rewrite wb_shape;apply seq_left_run]).
assert(Cut0':0<=clock s)by lia.
destruct(YaVD start s mid 0 bo arr idx M Base Fresh U P Cut0' New O)as(w & suffix & stop & W & Passive).
destruct(YtK start s mid 0 M Base Fresh U P Cut0' New)as(base & H & T & G & Dom & Byte & Older).
pose proof W as(mid_heap & a & d & e & Hm & Al & Hi & SkW & J & Cap & Bb & Ts & _ & _ & _ & _ & _ & _ & Bgap & Btend & Lr & Lw & Ls & End & _);rewrite G,Bs in Bb;injection Bb as Eq;rewrite T in Ts;injection Ts as Ts.
assert(Field:forall off,off<=56 ->Yj mid pl off=Yj s pl off).
assert(Bfit:w2n bs<=w2n base)by(rewrite Eq,Ts;lia).
{ intros off Bound;unfold Yj;apply Older;rewrite Yq by(pose proof(w2n_lt base);lia);lia. }
assert(Plm:Ya mid(strlit "pl")pl)by(unfold Ya;rewrite(Yhv _ _ _ _ New);exact Pls).
assert(At:reached wb s wrest mid)by(eapply reached_child;[apply reached_root|rewrite wb_shape;apply seq_right_run;exact New]).
destruct wrest_shape as(e1 & e2 & Sh & -> & ->);rewrite Sh in At,Rest.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Rest)as[(E & _)|(cnt & ReadN & Rest1)];[discriminate E|].
pose proof(withdrawal_field_read mid pl 56 n cnt Plm(eq_trans(Field 56 ltac:(lia))Nslot)ReadN)as ->.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Rest1)as[(E & _)|(ptr & ReadP & Rest2)];[discriminate E|].
lazymatch type of ReadP with eval ?st _=_=>pose proof(withdrawal_field_read st pl 48 rows ptr ltac:(apply Yav;[discriminate|exact Plm]) (eq_trans(Field 48 ltac:(lia))Rslot)ReadP)as -> end.
destruct(Qnf.lreach_dec _ _ _ _ _ _ _ Rest2)as[(E & _)|(i & Zv & Rest3)];[discriminate E|].
cbn[eval]in Zv;injection Zv as <-.
match type of Rest3 with lreach _ ?st _ _=>set(b:=st)in * end.
destruct(Qd9.lreach_seq _ _ _ _ _ Rest3)as[(E & _)|[In|(last & _ & Later)]];[discriminate E| |pose proof(Qcr.lreach_sub _ _ _ _ Later)as Bad;cbn in Bad;intuition discriminate].
assert(BodyLoop:reached wb s(While withdrawal_guard withdrawal_iteration)b).
{ assert(A1:=reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ ReadN eq_refl)).
assert(A2:=reached_child _ _ _ _ _ _ A1(dec_run _ _ _ _ _ _ ReadP eq_refl)).
assert(A3:=reached_child _ _ _ _ _ _ A2(dec_run(strlit "i")One(panLang.Const(n2w 0))_(set_var(strlit "wd")(ValWord rows)(set_var(strlit "nwd")(ValWord n)mid)) (ValWord(n2w 0))eq_refl eq_refl)).
eapply reached_child;[exact A3|apply seq_left_run]. }
pose proof(Yn _ _ _ _ _ _ Site BodyLoop)as Here.
pose proof(YzK mid b _ _ _ _ eq_refl W)as Wb.
assert(Nlim:w2n n<=2^32)by(change(w2n mid_heap<=2952790016)in Hi;change(w2n n<=4294967296);rewrite Eq in Rend;lia).
assert(Nw:Ya b(strlit "nwd")(n2w(w2n n)))by(rewrite n2w_w2n;unfold b;repeat first[apply YaS|apply Yav;[discriminate|]]).
assert(Rw:Ya b(strlit "wd")rows)by(unfold b;apply Yav;[discriminate|apply YaS]).
assert(Order:w2n(w_bs w)<=w2n bo)by(exact(YbBc input ctxt s0 k out _ b bo arr idx w D Out Here Wb)).
assert(Src:sourceBase<=w2n bs)by(lia).
assert(LinkM:Yaj8 b w).
{ apply(YmT mid b(w_bs w)eq_refl);rewrite<-Eq.
apply(YdDZ s mid bs base mid_heap ltac:(lia)ltac:(rewrite Eq,Ts;lia)H Hm ltac:(rewrite Ts;lia)Dom Byte(fun a L E=>Older a ltac:(lia)ltac:(lia)));exact(YmT u s bs Frame LinkU). }
exact(wd_loop_create input ctxt s0 k out bo arr idx w rows(w2n n)D Out Order Rlow
ltac:(rewrite Eq in Rend;exact Rend)Nlim U P b en 0 Here(conj Wb LinkM)Rw ltac:(unfold b;apply YaS)Nw ltac:(lia)In).
Qed.
End QdVH.

Module QdfX.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QaYk QAO Qat4 Qac QKU QbX Qdx QQ.
Import QdVH QaXo QceQ QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem withdrawal_create_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->
Ycj wb sys(Yh guestFn_create_ether)wd_credit_price).
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh)(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k((D & Un) & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
pose proof(You 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.

destruct(YcdJ input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo & arr & pl & rows & n & bs & cell & Pl & Prior & Link).
unfold Ygu in Un;cbv zeta in Un;destruct Un as(M0 & Sites0 & _).
destruct(YhG(set_clock k s0)M0 B(YhK _(proj1 M0)Sites0))as(U0 & P0).
destruct withdraw_once as(Once & Lex & Mark & Shape).
destruct(Ya2r _ sys _ _ _ Once Lex Mark(proj1 M0)Root)as(bb & caller & args & ls & rt & Rb & At & Site & Enter & Eq).
rewrite Shape in At,Site.
assert(Rs:reached QG.entry_call(set_clock k s0)YiW caller)by exact(Yn _ _ _ _ _ _ Rb(Yac _ _ _ _ At)).
assert(Body:reached YiW caller wb sys).
{ rewrite Eq;unfold YJ in Site;cbn in Site;destruct Site as(_ & <-);eapply reached_child;[apply reached_root|econstructor;exact Enter]. }
assert(Frame:Yl sys=Yl caller)by(rewrite Eq;reflexivity).
assert(Ms:mapped(YhN 2 sys))by exact(path_mapped _ _ _ _ M R).
assert(Back:Yl caller=Yl(YhN 2 sys))by exact(eq_sym Frame).
intros st r t j Path Mt.
destruct(Yfiu sys st C Path)as(en & locals & ret & L & Ent & ->).
pose proof(wd_local_credit input ctxt s0 k caller bo arr pl rows n bs cell en sys D U0 P0 Rs Body Frame Pl
(YyQ _ _ _ _ _ _ _ _ _ Ms Back Prior)
(YmT _ _ _ Back Link)L locals ret Ent)as Cheap.
exact(wd_create _ Mt Cheap r t j).
Qed.
End Facts.
End QdfX.

Module QdfY.

Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QcRq QAO Qat4 Qac QKU QbX Qdx QQ.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Theorem withdrawal_merge_price:covered_starts(fun _ _ s0 k=>forall sys,reached QG.entry_call(set_clock k s0)wb sys ->
forall st,reached wb sys merge_program st ->YbV st merge_program Qb03.YbSr).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))).
intros input ctxt s0 k(D & Facts & Meter & Runs & _)sys Root.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
pose proof(You 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.
intros st At;pose proof(You 2 _ _ _ _ At)as Path.
destruct wd_merge_cut as(Closed & Base & Bad & _).
destruct(Yft _ _ _ Closed _ _ _ _ C Base Bad Path)as(p & inc & Mark & Seen & After).
pose proof(Yc9 _ _ _ _ _ C Seen Mark)as E;destruct wd_prep_cut as(_ & _ & _ & Only);rewrite Only in E.
assert(p=withdrawal_merge)as -> by(destruct E as[<-|[<-|[<-|[<-|[]]]]];reflexivity).
destruct(YhoQ inc _(YN _ _ C _ _ Seen)After)as(b & t & Build & Frame & Run & Same & Cl).
destruct(YauK b t(YN _ _(YN _ _ C _ _ Seen)_ _ Build)Run)
as(first & z & Visit & Entry & Loop & Tail & Keep & last & ret & T & F & Time).
assert(Tz:0+1+1<=clock z)by(pose proof(evaluate_clock _ _ _ _ T);unfold YhN in Cl;cbn[clock set_clock]in Cl;lia).
destruct(Yd4Y input ctxt s0(k+2) (0+1)_ _ _ _ _ D U1 P1 Seeds Txs R Seen Build Frame Visit Entry Loop Tz)
as(Empty & bs & pl & rows & n & bo & arr & tx & log & builder & Group).
assert(Sf:Yl st=Yl z)by exact(eq_trans Same(Keep Empty)).
apply(wd_merge_bound(set_clock k s0)st bs pl rows n bo arr tx log builder M(Yn _ _ _ _ _ _ Root At)).
- change(YaV(Yl st)bs pl rows n bo arr tx log builder);rewrite Sf;exact Group.
- change(Yo5(Yl st));rewrite Sf;exact Empty.
Qed.
End Facts.
End QdfY.

Module QdfZ.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Basic Ast HostMemory.
Import SourceSemantics.
Import QN QT Qdt QG QQ QJ Qaa Qaj Qau QdC QcB Qai QkM Qam QsZ QsE Qod Qkz QkE QaN Qcx Qwr QCB QvA QpJ QhO.
Import QjV Qgi Qgl QmQ QrN Qqf QKW QJP QLF QD0 QGn QMc QKm QJV.
Import Q7g Qaca Q91.
Open Scope N_scope.
Import Qec Qk1 Qai Qcx Qcg QbJ.
Import QaIb.
Local Opaque inner_limit YgD evaluate Yi guestAst panSem.evaluate evaluate_decls.
Local Opaque YE8 YsH YhC.
Import QaUb QaUc QaRu QaUd Qayc QasG QaKs QaU Qax QcR Qch Qbk QJS QagJ Qau9 Qaf Qcg QbJ.
Local Abbreviation wb:=(Yh guestFn_process_withdrawals).
Import QaVL QcRq QAO Qat4 Qac QKU QbX Qdx QQ.
Import QaYl QaXo QceQ QaXq QaTs QaSa Qaud QVy Qb7 Qg6 Qab Qa3 QrZ QaGZ Qba Qao.
Import QceR.
Section Facts.
Hypothesis Ydh:covered_starts Ygu.
Hypothesis Yf7:covered_starts YF8.
Import QdfX Qczl QdfY QcnT QcoL QceR.
Theorem withdrawal_phase:phase_ok Withdrawals QceR.withdrawal_cost.
Proof.
change(Yjj wb withdrawal_cost).
refine(Yb9 _ _ _(YaI _ _
(YaI _ _(YaI _ _ Yh1 Ydh)(YaI _ _(YqP 2 _ Ydh)(YqP 2 _ Yf7)))
(YaI _ _(YaI _ _(Yd5u Ydh Yf7)(Yd5p Ydh Yf7))
(YaI _ _(withdrawal_create_price Ydh Yf7)(withdrawal_merge_price Ydh Yf7))))).
intros input ctxt s0 k(((D & Un) & Facts & Meter & Runs & _) & (Counts & Accounts) & Price & Merge)sys r t j Root Ms.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock(k+2)s0)M B(YhK _(proj1 M)Sites))as(U & P).
destruct(YcH _ _ _ U P)as(U1 & P1).
assert(Seeds:Yb3(set_clock(k+2)s0)(0+1)).
{ destruct(proj2 Meter 0 U1 P1)as((_ & Facts) & _);destruct(Facts(N.le_0_l _))as((Seeds & _) & _).
intros h G;exact(Seeds h ltac:(lia)). }
destruct(Runs 0(N.le_0_l _)U1 P1)as(Txs & _).
pose proof(You 2 _ _ _ _ Root)as R.
pose proof(YN _ _(proj1 M)_ _ R)as C.

destruct(YcdJ input ctxt s0(k+2) (0+1)_ D U1 P1 Seeds Txs R(N.le_add_l _ _))as(bo & arr & pl & rows & n & bs & cell & Pl & Prior & Link).
unfold Ygu in Un;cbv zeta in Un;destruct Un as(M0 & Sites0 & _).
destruct(YhG(set_clock k s0)M0 B(YhK _(proj1 M0)Sites0))as(U0 & P0).
destruct(Counts sys Root)as(Out & Inn).
pose proof(wd_inc_work wb sys(Accounts sys Root)Out Inn(Merge sys Root))as Inc.
assert(Budget:Ycj wb sys(Yh guestFn_incorporate_tx_into_block)wd_inc_price).
{ intros x rr tt jj At H;exact(Inc x rr tt jj(conj At(Yb3F(set_clock k s0)x 0 M0 B U0 P0
(Yn _ _ _ _ _ _ Root At)(N.le_0_l _)))H). }
exact(wd_local_work input ctxt s0 k bo arr pl rows n bs cell sys D U0 P0 Root Pl
(YyQ(YhN 2 sys)sys bo arr pl rows n bs cell Ms eq_refl Prior)
(Price sys Root)Budget r t j).
Qed.
End Facts.

Eval vm_compute in QceR.withdrawal_cost.
End QdfZ.

Module Qa0K.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qut QqF QbP.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH QzL QzC Qd3 QY.
Import QpJ QFk QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Local Opaque root_lookup.

Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Local Opaque root_lookup.
 
Definition depth:N:=2000000.
 
 
Definition lift(c:N):N:=c+(if w2n Yy<?c then 100 else 0).
Lemma YbJi a b:a<=b ->lift a<=lift b.
Proof. intro H;unfold lift;destruct(N.ltb_spec(w2n Yy)a),(N.ltb_spec(w2n Yy)b);lia. Qed.
Section Paid.
Context {F:Type}.
Variable C:N.
Definition room(s:state 64 F):=1+depth+lift(YwO(globals s)).
Definition left(r:option(panSem.result 64)) (t:state 64 F):=match r with None|Some panSem.Break|Some panSem.Continue|Some(panSem.Return _)=>C*room t|_=>0 end.
Definition pays(s:state 64 F)p a:=forall r t k,evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work YI p s=Some k ->k+left r t<=a+C*room s.
Lemma pays_work s p a:pays s p a ->YbV s p(a+C*room s).
Proof. intros P r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Lemma pays_more s p a b:pays s p a ->a<=b ->pays s p b.
Proof. intros P L r t k E Nt W;pose proof(P r t k E Nt W);lia. Qed.
Definition fits n gs:=YwO gs<=n.
Lemma fits_other n gs key v:YaZF Global key=true ->fits n gs ->fits n(gs |+ (key,v)).
Proof.
intros K;apply bool_decide_spec in K;unfold fits,YwO;rewrite FLOOKUP_UPDATE;destruct(decide _);[|auto].
subst;intuition congruence.
Qed.
Lemma pays_flat allow(s:state 64 F)p b:(forall n,@YtB(fits n)F allow) ->arena_check allow p=true ->mapped s ->YbV s p b ->pays s p b.
Proof.
intros Env Chk M W r t k E Nt K;pose proof(W r t k E Nt K)as Le.
assert(G:successful r ->room t<=room s).
{ intro Ok;apply N.add_le_mono_l,YbJi;exact(Yp8(fits(YwO(globals s))) (fits_other _)allow(Env _)p Chk s t r M(N.le_refl _)E Ok). }
destruct r as[[]|];unfold left;try lia.
all:specialize(G I);nia.
Qed.
Lemma pays_dec(s:state 64 F)key sh e q n:(forall v,eval s e=Some v ->sh=shape_of v ->pays(set_var key v s)q n) ->pays s(Dec key sh e q) (YI(Dec key sh e q)+n).
Proof.
intros Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|];[|injection W as <-;injection E as <- <-;unfold left;lia].
destruct(bool_decide _)eqn:Bs;[|injection W as <-;injection E as <- <-;unfold left;lia].
assert(Shp:sh=shape_of v)by(apply bool_decide_spec in Bs;congruence).
rewrite <-?Ybn in W.
change(set_locals(locals s |+ (key,v))s)with(set_var key v s)in *.
destruct(evaluate(q,set_var key v s))as[o z]eqn:B;injection E as <- <-.
destruct(YaQ YI q(set_var key v s))as[j J];rewrite J in W;injection W as <-.
pose proof(Q v eq_refl Shp o z j B Nt J)as P;change(room(set_var key v s))with(room s)in P.
match goal with |-context[left o ?u]=>assert(Lf:left o u=left o z)by(destruct o as[[]|];reflexivity);rewrite Lf end;lia.
Qed.
Lemma pays_seq(s:state 64 F)p q a b:pays s p a ->(forall u,evaluate(p,s)=(None,u) ->pays u q b) ->pays s(Seq p q) (1+(a+b)).
Proof.
intros P Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[z|]u]eqn:L;rewrite <-?Ybn in W;
destruct(YaQ YI p s)as[j J];rewrite J in W.
- injection E as <- <-;pose proof(P _ _ _ L Nt J);injection W as <-;change(1+j+left(Some z)u<=1+(a+b)+C*room s);lia.
- destruct(YaQ YI q u)as[h H];rewrite H in W.
pose proof(P _ _ _ L ltac:(discriminate)J)as X;pose proof(Q _ eq_refl _ _ _ E Nt H);cbn[left]in X.
injection W as <-;change(1+(j+h)+left r t<=1+(a+b)+C*room s);lia.
Qed.
Lemma pays_if(s:state 64 F)e p q a b:(forall w,eval s e=Some(ValWord w) ->w<>n2w 0 ->pays s p a) ->(eval s e=Some(ValWord(n2w 0)) ->pays s q b) ->
pays s(If e p q) (YI(If e p q)+N.max a b).
Proof.
intros P Q r t k E Nt W;rewrite Ybn in W;cbn[work_layer]in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[[[w]| |]|]eqn:G;try solve[injection W as <-;injection E as <- <-;unfold left;lia].
rewrite <-?Ybn in W.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in *.
- apply bool_decide_spec in Z;subst w;destruct(YaQ YI q s)as[j J];rewrite J in W;injection W as <-.
pose proof(Q eq_refl _ _ _ E Nt J);lia.
- assert(w<>n2w 0)by(intro e0;apply(proj2(bool_decide_spec _))in e0;congruence).
destruct(YaQ YI p s)as[j J];rewrite J in W;injection W as <-.
pose proof(P w eq_refl ltac:(assumption)_ _ _ E Nt J);lia.
Qed.
 
Definition takes(s:state 64 F)f args d:=forall body ls rt v z,QJ.entry_call s f args body ls rt ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->room z+d<=room s.
Lemma pays_bind key sh f args q(s:state 64 F)a b d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbV(set_locals ls(dec_clock s))body a) ->takes s f args d ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->
mapped s ->pays s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Cont M r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YP _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;injection E as <- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as <-;injection E as <- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaQ YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as <- <-;specialize(P good H).
match goal with |-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as <-;nia.
Qed.
Lemma pays_call f args(s:state 64 F)a d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbV(set_locals ls(dec_clock s))body a) ->takes s f args d ->d<=1+depth ->
pays s(panLang.Call(Some(None,None))f args) (YI(panLang.Call(Some(None,None))f args)+(a-C*d)).
Proof.
intros Cost Grow Small r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as <-;injection E as <- <-;cbn[left];assert(1+depth<=room s)by(unfold room;lia);nia].
pose proof(Grow _ _ _ _ _ En B)as Up;injection W as <-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as <- <-;cbn[left];
repeat match goal with |-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma Yj8O f args(s:state 64 F)a:
(forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->
pays s(panLang.Call(Some(None,None))f args) (YI(panLang.Call(Some(None,None))f args)+a).
Proof.
intros Cost r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;split;[exact Args|split;[exact L|apply N.eqb_neq,Z]]).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
destruct o as[res|];[destruct res|];cbn beta iota in W,E;try solve[injection W as <-;injection E as <- <-;cbn[left]in *;nia].
injection W as <-.
repeat match type of E with(if ?b then _ else _)=_=>destruct b|match ?b with _=>_ end=_=>destruct b end;injection E as <- <-;cbn[left]in *;
repeat match goal with |-context[room(set_locals ?l ?u)]=>change(room(set_locals l u))with(room u)end;nia.
Qed.
Lemma YeRk key sh f args q(s:state 64 F)a b:
(forall body ls rt,QJ.entry_call s f args body ls rt ->pays(set_locals ls(dec_clock s))body a) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->pays u q b) ->
mapped s ->pays s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+b)).
Proof.
intros Cost Cont M r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;cbn[left]in *;lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;cbn[left]in *;lia].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid;change(room(set_locals ls(dec_clock s)))with(room s)in Paid.
assert(Mz:mapped z)by exact(YP _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;injection E as <- <-;cbn[left]in *;lia].
cbn[left]in Paid.
destruct(andb _ _)eqn:Sh;[|injection W as <-;injection E as <- <-;cbn[left]in *;lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaQ YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as <- <-;specialize(P good H).
match goal with |-context[left ?o ?u]=>assert(Lf:left o u=left o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as <-;nia.
Qed.
 
Theorem pays_rounds g body(inv:state 64 F ->N ->Prop)price
(step:forall s n v r u,inv s n ->eval s g=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->evaluate(body,dec_clock s)=(r,u) ->r<>Some TimeOut ->
pays(dec_clock s)body price /\ match r with None|Some panSem.Continue=>exists m,m<n /\inv u m|_=>0<n end):
forall n s,inv s n ->pays s(While g body) (YI(While g body)+(YI(While g body)+price)*n).
Proof.
induction n as[n IH]using(well_founded_induction N.lt_wf_0).
intros s I r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|fs|nm fs]|]eqn:G;try solve[injection W as <-;injection E as <- <-;cbn[left];lia].
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W;[injection W as <-;injection E as <- <-;cbn[left];lia|].
destruct(clock s=?0)eqn:K;[injection E as <- <-;contradiction|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(body,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(step _ _ _ _ _ I G ltac:(intro e;apply(proj2(bool_decide_spec _))in e;congruence)ltac:(lia)B nt)as[bound next].
destruct(YaQ YI body(dec_clock s))as[j J];pose proof(bound _ _ _ B nt J)as Pd;change(room(dec_clock s))with(room s)in Pd.
rewrite <-Ybn,J in W.
destruct res as[res|];[destruct res|];cbn[YmW]in W;cbn[left]in Pd;
try solve[injection W as <-;injection E as <- <-;cbn[left];nia].
all:destruct next as(m & smaller & next);
destruct(YaQ YI(While g body)u)as[h H];
pose proof(IH _ smaller u next _ _ _ E good H);rewrite H in W;injection W as <-;nia.
Qed.
End Paid.

 
Definition growing:list mlstring:=List.map strlit["htab_item";"htab_has";"htab_set";"ws_storage_root_of";"mpt_from_witness";"u256_is_zero";"u256_to_be_min";"rlp_encode_bytes";"memcpy";"mpt_set";"mpt_root";"alloc";
"keccak256";"key_to_nibbles";"mpt_nibble_key";"_mpt_delete_node";"_mpt_insert_node";
"rlp_list_header_len";"rlp_encode_list_header";"rlp_value_encoded_len";"node_ref_len";"node_write_ref";"_node_rlp_begin";"_node_needs_rlp";"_node_rlp_finish";"_node_rlp_fill";"node_rlp";"node_hash";
"scratch_alloc";"scratch_mark";"scratch_release";"mpt_fail"].
Definition grows f:=existsb(fun g=>bool_decide(f=g))growing.
Definition heap_checked f:=match FLOOKUP Yi f with None=>false|Some(_,(p,_))=>orb(bool_decide(f=strlit "alloc"))(andb(YjK[]p)(andb(YhO p)(excludes_site YlV Yl9 p)))end.
Lemma growing_checked:List.forallb heap_checked growing=true.
Proof. vm_compute;reflexivity. Qed.
Lemma body_fits {F} n p(s t:state 64 F)v:YjK[]p=true ->YhO p=true ->excludes_site YlV Yl9 p=true ->
mapped s ->fits n(globals s) ->evaluate(p,s)=(Some(panSem.Return v),t) ->fits n(globals t).
Proof.
intros A B D M Fit E;unfold fits in *.
assert(Q:(exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy) \/YwO(globals s)=1+w2n Yy).
{ unfold YwO;destruct(FLOOKUP(globals s)(strlit "heap_ptr"))as[[[hp]|?|? ?]|]eqn:H;try(right;reflexivity).
destruct(N.leb_spec(w2n hp)(w2n Yy));[left;exists hp;split;[reflexivity|assumption]|right;reflexivity]. }
destruct Q as[(hp & H & Le)|Full].
- destruct(Yhk p s t(w2n hp)v(proj1 M)A B D(ex_intro _ hp(conj H(conj(N.le_refl _)Le)))E)as(hq & Hq & Lo & Hi).
unfold YwO in *;rewrite H in Fit;rewrite Hq;cbn[ValWord]in *.
destruct(N.leb_spec(w2n hp)(w2n Yy));[|lia];destruct(N.leb_spec(w2n hq)(w2n Yy));lia.
- pose proof(YcSP(globals t))as Cap;rewrite Full in Fit;change(w2n Yy)with 2952790016 in Fit;lia.
Qed.
Theorem growing_env {F} n:@YtB(fits n)F grows.
Proof.
intros f Ok vs p ls sh L s t v M Fit E;unfold grows in Ok;apply existsb_exists in Ok as(g & In & Eq);apply bool_decide_spec in Eq;subst g.
pose proof(proj1(List.forallb_forall _ _)growing_checked f In)as Q;unfold heap_checked in Q.
pose proof L as L0;unfold lookup_code in L0;destruct(FLOOKUP Yi f)as[[ps[q rt]]|]eqn:D;[|discriminate Q].
destruct(andb _ _)in L0;[injection L0 as -> <- <-|discriminate L0].
apply orb_true_iff in Q as[Q|Q].
- apply bool_decide_spec in Q;subst f;destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(w & -> & _).
exact(N.le_trans _ _ _(proj1(Yex2 _ _ _ _ s t v(proj1 M)L E))Fit).
- apply andb_true_iff in Q as[A Q];apply andb_true_iff in Q as[B X].
match type of E with evaluate(_,?u)=_=>exact(body_fits n p u t v A B X M Fit E)end.
Qed.
 
Definition below_heap {F} (s t:state 64 F):=YwO(globals t)<=YwO(globals s).
Lemma flat_grows {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->successful r ->below_heap s t.
Proof. intros Chk M E Ok;exact(Yp8(fits(YwO(globals s)))(fits_other _)grows(growing_env _)p Chk s t r M(N.le_refl _)E Ok). Qed.
Lemma bound_return {F} key sh f args q(s t:state 64 F)v:evaluate(DecCall key sh f args q,s)=(Some(panSem.Return v),t) ->
exists body ls rt rv z y,QJ.entry_call s f args body ls rt /\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) /\
evaluate(q,set_var key rv(set_locals(locals s)z))=(Some(panSem.Return v),y) /\globals t=globals y.
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E;apply N.eqb_neq in Z.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end.
eexists body,ls,rt,_,z,y;split;[exists vs;auto|split;[exact B|split;[exact Q|reflexivity]]].
Qed.
Lemma bound_none {F} key sh f args q(s t:state 64 F):evaluate(DecCall key sh f args q,s)=(None,t) ->exists(st y:state 64 F),evaluate(q,st)=(None,y).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate E].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|];rewrite ?fix_clock_evaluate in E.
destruct(evaluate(body,_))as[o z]eqn:B;destruct o as[[]|];try discriminate E.
destruct(andb _ _);[|discriminate E].
match type of E with context[evaluate(q,?en)]=>destruct(evaluate(q,en))as[o y]eqn:Q;injection E as -> <- end;eauto.
Qed.
Lemma alloc_room {F} n pc ls rt(s t:state 64 F)v:code s=Yi ->lookup_code Yi(strlit "alloc")[ValWord n]=Some(pc,(ls,rt)) ->
evaluate(pc,set_locals ls s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros C0 L E;unfold lookup_code in L;rewrite Yet in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate L].
apply(YdK _ _ n v)in E;[|exact C0|reflexivity];destruct E as(p & Old & Room & Cap & _ & _ & Writes).
unfold room,lift,YwO;cbn[globals set_locals]in Old,Writes;rewrite Writes,FLOOKUP_UPDATE,Old.
destruct(decide(strlit "heap_ptr"=strlit "heap_ptr"));[|congruence]. cbn[ValWord].
destruct(N.leb_spec(w2n(Yaa p n))(w2n Yy));[|lia].
destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n(Yaa p n)));[lia|].
destruct(N.leb_spec(w2n p)(w2n Yy))as[Within|Outside];[specialize(Room Within);destruct(N.ltb_spec(w2n Yy)(w2n Yy-w2n p));lia|].
destruct(N.ltb_spec(w2n Yy)(1+w2n Yy));lia.
Qed.
Lemma alloc_takes {F} key sh e q(s t:state 64 F)v n:arena_check grows q=true ->mapped s ->eval s e=Some(ValWord n) ->
evaluate(DecCall key sh(strlit "alloc") [e]q,s)=(Some(panSem.Return v),t) ->room t+N.min(w2n n)100<=room s.
Proof.
intros Chk M Ev E;destruct(bound_return _ _ _ _ _ _ _ _ E)as(body & ls & rt & rv & z & y & (vs & Args & L & Ck) & B & Q & G).
cbn[extra.OPT_MMAP]in Args;rewrite Ev in Args;injection Args as <-;rewrite(proj1 M)in L.
pose proof(alloc_room _ _ _ _(dec_clock s)z rv(proj1 M)L B)as Drop;change(room(dec_clock s))with(room s)in Drop.
assert(Mz:mapped z)by exact(YP _ _ _ _ B M).
pose proof(flat_grows q _ y _ Chk(Mz:mapped(set_var key rv(set_locals(locals s)z)))Q I)as Le;unfold below_heap in Le;cbn[set_var set_locals globals]in Le.
apply YbJi in Le;unfold room in *;rewrite G;lia.
Qed.
Definition key_short:=match Yh guestFn_mpt_nibble_key with Seq a _=>a|_=>panLang.Skip end.
Definition key_long:=match Yh guestFn_mpt_nibble_key with Seq _ b=>b|_=>panLang.Skip end.
Lemma nibble_takes {F}(s t:state 64 F)v:mapped s ->Ya s(strlit "klen")(n2w 32) ->evaluate(Yh guestFn_mpt_nibble_key,s)=(Some(panSem.Return v),t) ->
room t+64<=room s.
Proof.
intros M K E;change(evaluate(Seq key_short key_long,s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(key_short,s))as[r u]eqn:A;unfold key_short in A;cbn[Yh guestFn_mpt_nibble_key body]in A.
rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
match type of A with context[match ?x with _=>_ end]=>destruct x as[[[w]| |]|]end;try(injection A as <- <-;discriminate E).
destruct(bool_decide _);cbn[negb]in A.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;injection A as <- <-.
unfold key_long in E;cbn[Yh guestFn_mpt_nibble_key body]in E.
refine(alloc_takes _ _ _ _ s t v(n2w 64)_ M _ E);[vm_compute;reflexivity|].
cbn[eval extra.OPT_MMAP];unfold Ya in K;rewrite K;vm_compute;reflexivity.
- rewrite evaluate_eqn in A;cbn[evaluate_body]in A;rewrite fix_clock_evaluate in A.
match type of A with context[evaluate(?c,s)]=>destruct(evaluate(c,s))as[r1 u1]eqn:C1 end.
assert(L1:successful r1 ->below_heap s u1)by(intro Ok;refine(flat_grows _ s u1 r1 _ M C1 Ok);vm_compute;reflexivity).
pose proof(YP _ _ _ _ C1 M)as M1.
destruct r1 as[x|].
+ injection A as <- <-;injection E as -> <-.
exfalso;rewrite evaluate_eqn in C1;cbn[evaluate_body]in C1.
repeat match type of C1 with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate C1.
+ pose proof(L1 I)as Le;unfold below_heap in Le.
destruct r as[x|].
* injection E as -> <-.
assert(Lt:room u+64<=room u1).
{ refine(alloc_takes _ _ _ _ u1 u v(n2w 64)_ M1 _ A);[vm_compute;reflexivity|reflexivity]. }
apply YbJi in Le;unfold room in *;lia.
* exfalso;destruct(bound_none _ _ _ _ _ _ _ A)as(st & y & Q).
destruct(Ypm _ _ _ _ Q)as(z & _ & R).
rewrite evaluate_eqn in R;cbn[evaluate_body]in R.
repeat match type of R with match ?x with _=>_ end=_=>destruct x|(if ?x then _ else _)=_=>destruct x end;discriminate R.
Qed.


Definition set_rest:=match Yh guestFn_mpt_set with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Lemma set_takes {F}(s:state 64 F)a b c d:mapped s ->takes s(strlit "mpt_set")[a;b;panLang.Const(n2w 32);c;d]64.
Proof.
intros M body ls rt v z(vs & Args & L & Ck)B.
rewrite(proj1 M)in L;unfold lookup_code in L.
assert(D:FLOOKUP Yi(strlit "mpt_set")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)],(Yh guestFn_mpt_set,One)))by(vm_compute;reflexivity).
rewrite D in L;destruct(andb _ _)in L;[injection L as <- <- <-|discriminate L].
cbn[extra.OPT_MMAP]in Args.
destruct(eval s a)as[va|];[|discriminate Args];destruct(eval s b)as[vb|];[|discriminate Args];
destruct(eval s c)as[vc|];[|discriminate Args];destruct(eval s d)as[vd|];[|discriminate Args];injection Args as <-.
set(en:=set_locals _(dec_clock s))in B.
assert(Me:mapped en)by exact M.
assert(K:eval en(Var Local(strlit "klen"))=Some(ValWord(n2w 32)))by(vm_compute;reflexivity).
change(evaluate(DecCall(strlit "nk")(Comb[One;One])(strlit "mpt_nibble_key")[Var Local(strlit "m");Var Local(strlit "key");Var Local(strlit "klen")]set_rest,en)=(Some(panSem.Return v),z))in B.
destruct(bound_return _ _ _ _ _ _ _ _ B)as(body2 & l2 & rt2 & rv & u & y & (vs2 & Args2 & L2 & Ck2) & B2 & Q & G).
rewrite(proj1 Me)in L2;unfold lookup_code in L2.
assert(D2:FLOOKUP Yi(strlit "mpt_nibble_key")=Some([(strlit "m",One);(strlit "key",One);(strlit "klen",One)],(Yh guestFn_mpt_nibble_key,Comb[One;One])))by(vm_compute;reflexivity).
rewrite D2 in L2;destruct(andb _ _)in L2;[injection L2 as <- <- <-|discriminate L2].
cbn[extra.OPT_MMAP]in Args2;rewrite K in Args2.
destruct(eval en(Var Local(strlit "m")))as[v1|];[|discriminate Args2];destruct(eval en(Var Local(strlit "key")))as[v2|];[|discriminate Args2];injection Args2 as <-.
match type of B2 with evaluate(_,?e2)=_=>assert(Lt:room u+64<=room e2)by(refine(nibble_takes e2 u rv Me _ B2);vm_compute;reflexivity);change(room e2)with(room s)in Lt end.
assert(Mu:mapped u)by exact(YP _ _ _ _ B2 Me).
assert(Ck3:arena_check grows set_rest=true)by(vm_compute;reflexivity).
pose proof(flat_grows set_rest _ y _ Ck3(Mu:mapped(set_var(strlit "nk")rv(set_locals(locals en)u)))Q I)as Le.
unfold below_heap in Le;cbn[set_var set_locals globals]in Le;apply YbJi in Le;unfold room in *;rewrite G;lia.
Qed.
Lemma grows_takes {F}(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args 0.
Proof.
intros M Ok body ls rt v z(vs & Args & L & Ck)B;rewrite(proj1 M)in L.
pose proof(growing_env(YwO(globals s))f Ok vs body ls rt L(dec_clock s)z v M(N.le_refl _)B)as Le;unfold fits in Le;apply YbJi in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia.
Qed.

 
Section Quote.
Context {F:Type}.
Variable C:N.
Variable root:prog 64.
Variable start:state 64 F.
Variable callee:mlstring ->option N.
Hypothesis Env:Ykr root start callee.
Variable marks:prog 64 ->option N.
Variable bodies:mlstring ->option N.
Hypothesis bodies_ok:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->bodies f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Definition Yd94 f(args:list(exp 64)):N:=match args with[panLang.Const w]=>if bool_decide(f=strlit "alloc")then N.min(w2n w)100 else 0|_=>0 end.
Definition Ygz3 f:=orb(bool_decide(f=strlit "mpt_set"))(match bodies f with Some _=>true|None=>false end).
Fixpoint has_set(p:prog 64):bool:=match p with
| Dec _ _ _ b=>has_set b|DecCall _ _ f _ b=>orb(orb(bool_decide(f=strlit "alloc"))(Ygz3 f))(has_set b)
| Seq a b|If _ a b=>orb(has_set a)(has_set b)|While _ b=>has_set b
| panLang.Call _ f _=>Ygz3 f|_=>false end.
Definition flat_quote p:=if has_set p then None else if arena_check grows p then region_quote no_marks no_loops callee p else None.
Definition set_call f(args:list(exp 64)):=match args with[_;_;panLang.Const k;_;_]=>andb(bool_decide(f=strlit "mpt_set"))(w2n k=?32)|_=>false end.
Fixpoint heap_quote p:option N:=match marks p with Some n=>Some n|None=>match flat_quote p with Some n=>Some n|None=>match p with
| Dec _ _ _ b=>Ylp(YI p)(heap_quote b)
| DecCall _ _ f args b=>match bodies f with Some u=>Ylp(YI p)(Yto(Some u)(heap_quote b))|None=>if grows f then Ylp(YI p)(Yto(callee f)(option_map(fun k=>k-C*Yd94 f args)(heap_quote b)))else None end
| Seq a b=>Ylp 1(Yto(heap_quote a)(heap_quote b))
| If _ a b=>Ylp(YI p)(YCC N.max(heap_quote a)(heap_quote b))
| panLang.Call(Some(None,None))f args=>if set_call f args then match callee f with Some u=>if u<=?64*C then Some(YI p)else None|None=>None end else match bodies f with Some u=>Some(YI p+u)|None=>None end
| _=>None end end end.
Definition paid p a:=forall s,reached root start p s ->mapped s ->pays C s p a.
Lemma call_cost p f args(s:state 64 F)u body ls rt:reached root start p s ->mapped s ->callee f=Some u ->
child_run p s body(set_locals ls(dec_clock s)) ->QJ.entry_call s f args body ls rt ->YbV(set_locals ls(dec_clock s))body u.
Proof.
intros R M Cu Step(vs & _ & L & _);rewrite(proj1 M)in L;unfold lookup_code in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(andb _ _)in L;[injection L as -> <- <-|discriminate L].
intros r t k;exact(Env f ps body sh u D Cu _ r t k(reached_child _ _ _ _ _ _ R Step)M).
Qed.
Lemma Yfq3(s:state 64 F)f args:mapped s ->grows f=true ->takes s f args(Yd94 f args).
Proof.
intros M Gr;pose proof(grows_takes s f args M Gr)as Zero;unfold Yd94.
destruct args as[|a[|? ?]];try exact Zero;destruct a;try exact Zero.
destruct(bool_decide(f=strlit "alloc"))eqn:Fe;[|exact Zero];apply bool_decide_spec in Fe;subst f.
intros body ls rt v z(vs & Args & L & Ck)B;cbn[extra.OPT_MMAP eval]in Args;injection Args as <-;rewrite(proj1 M)in L.
exact(alloc_room _ _ _ _(dec_clock s)z v(proj1 M)L B).
Qed.
Lemma quote_marks p n:(forall q m,List.In(q,m)(marked_regions marks p) ->paid q m) ->heap_quote p=Some n ->paid p n.
Proof.
revert p n;fix rec 1;intros p n Mk Q s R M.
assert(Holes:match marks p with Some m=>paid p m|None=>True end).
{ destruct(marks p)eqn:E;[|exact I];apply Mk;destruct p;cbn[marked_regions];rewrite E;left;reflexivity. }
destruct p;cbn[heap_quote]in Q;destruct(marks _)as[mk0|]eqn:Em;try(injection Q as <-;exact(Holes s R M)).
all:destruct(flat_quote _)as[k|]eqn:Fl;try(injection Q as <-;unfold flat_quote in Fl;destruct(has_set _);[discriminate Fl|];destruct(arena_check _ _)eqn:Chk;[|discriminate Fl];
refine(pays_flat C grows s _ k(fun j=>growing_env j)Chk M _);intros r t j;exact(Y4f root start no_marks callee _ k Env(unmarked _ _)Fl s r t j R M)).
all:try discriminate Q;clear Fl Holes;cbn[marked_regions]in Mk;rewrite Em in Mk.
- destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as <-.
apply pays_dec;intros v V Sh;refine(rec p k Mk B _ _ _).
+ exact(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ V Sh)).
+ exact M.
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as <-.
apply pays_seq.
+ exact(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M).
+ intros u Run;exact(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Run))(YP _ _ _ _ Run M)).
- destruct(heap_quote p1)as[k1|]eqn:B1;[|discriminate Q];destruct(heap_quote p2)as[k2|]eqn:B2;[|discriminate Q];injection Q as <-.
apply pays_if.
+ intros w W Nz;refine(rec p1 k1(fun q m In=>Mk q m(List.in_or_app _ _ _(or_introl In)))B1 s _ M).
pose proof(branch_run e p1 p2 s w W)as Step;destruct(bool_decide(w=n2w 0))eqn:Z in Step;[exfalso;apply Nz,(proj1(bool_decide_spec _)Z)|];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
+ intros W;refine(rec p2 k2(fun q m In=>Mk q m(List.in_or_app _ _ _(or_intror In)))B2 s _ M).
pose proof(branch_run e p1 p2 s _ W)as Step;destruct(bool_decide(_=n2w 0))eqn:Z in Step;[|exfalso;pose proof(proj2(bool_decide_spec _)(eq_refl(n2w 0:word 64)))as Z';congruence];cbn[negb]in Step;exact(reached_child _ _ _ _ _ _ R Step).
- destruct o as[[[dst|] [h|]]|];try discriminate Q.
destruct(set_call _ _)eqn:Sc;
[|destruct(bodies _)as[u|]eqn:Bu;[|discriminate Q];injection Q as <-;apply Yj8O;intros body ls rt Enter;pose proof Enter as(vs & _ & L0 & _);
pose proof(reached_child _ _ _ _ _ _ R(called_run _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0;
match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end;
destruct(_ && _)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M)].
destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(N.leb_spec u(64*C));[|discriminate Q];injection Q as <-.
unfold set_call in Sc.
repeat match type of Sc with match ?y with _=>_ end=_=>is_var y;destruct y;try discriminate Sc end.
apply andb_true_iff in Sc as[Sf Sk];apply bool_decide_spec in Sf;apply N.eqb_eq in Sk;subst.
match type of Sk with w2n ?k=_=>assert(k=n2w 32)as->by(rewrite <-(n2w_w2n k),Sk;reflexivity)end.
eapply pays_more;[refine(pays_call C _ _ s u 64 _(set_takes s _ _ _ _ M)ltac:(vm_compute;discriminate))|lia].
intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(called_run _ _ _ _ _ _ _ Enter)Enter).
- destruct(bodies _)as[u|]eqn:Bu.
+ destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as <-.
eapply pays_more;[refine(YeRk C _ _ _ _ p s u k _ _ M)|apply N.le_refl].
* intros body ls rt Enter;pose proof Enter as(vs & _ & L0 & _);
pose proof(reached_child _ _ _ _ _ _ R(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb;unfold lookup_code in L0;rewrite(proj1 M)in L0.
match type of L0 with context[FLOOKUP Yi ?g]=>destruct(FLOOKUP Yi g)as[[ps0[p0 sh0]]|]eqn:D0;[|discriminate L0]end.
destruct(_ && _)%bool in L0;[injection L0 as -> <- <-|discriminate L0];exact(bodies_ok _ _ _ _ _ _ D0 Bu Rb M).
* intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
+ destruct(grows _)eqn:Gr;[|discriminate Q];destruct(callee _)as[u|]eqn:Cu;[|discriminate Q];destruct(heap_quote p)as[k|]eqn:B;[|discriminate Q];injection Q as <-.
eapply pays_more;[refine(pays_bind C _ _ _ _ p s u k _ _(Yfq3 s _ _ M Gr)_ M)|apply N.le_refl].
* intros body ls rt Enter;exact(call_cost _ _ _ s u body ls rt R M Cu(bound_run _ _ _ _ _ _ _ _ _ Enter)Enter).
* intros u' z v Eq Step Mz;refine(rec p k Mk B u'(reached_child _ _ _ _ _ _ R Step)_);rewrite Eq;exact Mz.
Qed.
End Quote.

 
Lemma counted_pays {F} C root(start s:state 64 F)i e b pos row L:
framed_stride i b=Some 1 ->L<2^63 ->
(forall st u:state 64 F,eval st e=Some(ValWord pos) ->evaluate(b,st)=(None,u) ->eval u e=Some(ValWord pos)) ->
(forall st:state 64 F,eval st e=Some(ValWord pos) ->eval(dec_clock st)e=Some(ValWord pos)) ->
framed_stride i b=Some 1 ->paid C root start b row ->
reached root start(While(below i e)b)s ->mapped s ->Ya s i(n2w 0) ->eval s e=Some(ValWord pos) ->w2n pos<=L ->
pays C s(While(below i e)b) (scan_cost(below i e)b row L).
Proof.
intros Step Small Keep Tick _ Body Site M Zero Upper Fit.
set(inv:=fun(st:state 64 F)(n:N)=>exists v,Ya st i(n2w v) /\v<=w2n pos /\reached root start(While(below i e)b)st /\mapped st /\eval st e=Some(ValWord pos) /\n=L+1-v).
refine(pays_rounds C(below i e)b inv row _(L+1)s _).
2:{ exists 0;split;[exact Zero|split;[lia|split;[exact Site|split;[exact M|split;[exact Upper|lia]]]]]. }
intros st n w r u(v & Idx & Le & Here & Map & Up & ->)G Nz Ck Run Ok.
pose proof(Ycgu st i e v pos w Idx Up ltac:(lia)ltac:(lia)G Nz)as Lt.
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz ltac:(lia)))as Inside.
split;[exact(Body(dec_clock st)Inside Map)|].
pose proof(YajL _ _ _ Step(dec_clock st)(n2w v)Idx)as Next;rewrite Run in Next.
destruct r as[r|];[destruct r|];try lia;try contradiction.
exists(L+1-(v+1));split;[lia|];exists(v+1);split;[rewrite <-word_add_n2w;exact Next|split;[lia|]].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|lia|exact Run|auto]]|].
split;[exact(YP _ _ _ _ Run Map)|split;[exact(Keep(dec_clock st)u(Tick st Up)Run)|reflexivity]].
Qed.
End Qa0K.

Module QceS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import Ast.
Import Qag7 Qm0 Ql6 QboF.
Import lemmas.
Import alist.
Import extra.
Import option.
Import panSem panProps.

Import Qak QN QT Qaa.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Import QaC QbN QaY QaB.
Import Qacb Qacc Qiz Q7A QZ QQ Qe7 Qag Qcv Qfb QoF QbP Qbl.
Import QcJ Qg1 QY QcE.
Import Parameters SourceSemantics.

Import Qh2 Q6m QWV Qd3 Qae Qat QcN QhJ Qa2 ProtectedGlobal QbP.
Import Qabb.
Import Qaea Q0w Qa7 QaJ QaF QaaJ.
Import Qgk QhD Quu Q0L Qf2 Qaw QSS QRB Qav QJW.
Import Q9L Q52 QsL QbD.
Import Qm6.
Import QaeE QadN Qafq.
Import Q53 Qaks.
Import Q38 Q9K QBh Qbu Qbt.
Import Qmb Qb0.
Import QkP.
Import QCs Qakt Qbc QdB.
Import Qlt Qfk QlL.
Import QatT QaeZ.
Import QnG Qdl.
Import QMr Qatr.
Import QaP QapQ QawC Qaeb QawB Qagp.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.

Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qb76 Qa6o Qm0 Qaeb QnR QfI.
Import QcBE Qo1 Qnm Qol.
Import Qee Qa0.
Import QnW Qff QaL.
Import QbL QaJA Qmj Qna.
Import QaYv QaXA.
Import QaZC QaZD Q1f.
Import QawD QaCY Qm1 Qaw.
Import QaBe Qapj QapR.
Import Qaoo QU.
Import Qa3N QaY Qkk QaS.
Import Qa43.
Import SourceSemantics.
Import Qtq.
Import QaEr QbbE.
Import Qio QabE.
Import QaXB.
Import Qb77.
Import QcfE QcfF QcfG.
Import QcSZ QcS0.
Import Qcpv QcfC Qcpw.
Import QcfD QcBF.
Import QcSW QcSX Qnm Qo1 QfI Qm0.

Import QaUi QlP Qn6 QhB Qe5.

Import Qa6o QaHh QbkP QbbF QaF1 QaTz Qa7U QaYC Qayf Qaqg Qagp Ql6 QboF Qag7 Qat.
Import QeS Qa0K.
Open Scope N_scope.
Local Opaque evaluate Yi.
 
Lemma grown {F} p(s t:state 64 F)r:arena_check grows p=true ->mapped s ->evaluate(p,s)=(r,t) ->QiZ.successful r ->room t<=room s.
Proof. intros C M E Ok;pose proof(flat_grows p s t r C M E Ok)as Le;apply YbJi in Le;unfold room;lia. Qed.
Lemma YlvZ:arena_check grows buffer_tail=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque buffer_tail Ya4f.
Lemma YexM {F} (s t:state 64 F)n v:Ya s(strlit "payload")n ->w2n n+9<dimword 64 ->1<=w2n n ->mapped s ->
evaluate(Yaxr,s)=(Some(panSem.Return v),t) ->room t+2<=room s.
Proof.
intros P Room One0 M E;destruct(Ya8 _ _ _ _ _ _ _ _ E)
as(vs & pc & ls & rt & val & z & u & A & L & Call & Run & ->).
cbn[extra.OPT_MMAP eval]in A;unfold YxJ in A;rewrite P in A;injection A as <-;rewrite(proj1 M)in L.
assert(D:FLOOKUP Yi(strlit "rlp_list_header_len")=Some([(strlit "payload_len",One)],(Yh guestFn_rlp_list_header_len,One)))by(vm_compute;reflexivity).
destruct(YdY _ _ _ _ _ _ _ _ D L)as(w & [= <-] & Arg & ->).
destruct(Ycro(set_locals ls(dec_clock s))z _ val(proj1 M)Arg Call)as(h & H & ->).
assert(Low:room z<=room s).
{ pose proof(growing_env(YwO(globals s))(strlit "rlp_list_header_len")ltac:(vm_compute;reflexivity)_ _ _ _ L(dec_clock s)z _ M(N.le_refl _)Call)as Le;
unfold fits in Le;apply YbJi in Le;unfold room;change(globals(dec_clock s))with(globals s)in Le;lia. }
pose proof(YP _ _ _ _ Call M)as Mz.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Args:Ya entry(strlit "hl")(n2w h) /\Ya entry(strlit "payload")n).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Args as[Hl Pay].
unfold YaVo in Run;pose proof(alloc_takes(strlit "buf")One Ya4f buffer_tail entry u v(n2w h+n)%w YlvZ Mz(YiJ1 entry _ _ Hl Pay)Run)as Drop.
change(room entry)with(room z)in Drop;change(room(YcP s u(strlit "hl")))with(room u).
assert(W:w2n(n2w h+n)%w=h+w2n n).
{ unfold word_add;rewrite w2n_n2w,w2n_n2w;change(dimword 64)with 18446744073709551616 in *;rewrite(N.mod_small h)by lia;apply N.mod_small;lia. }
rewrite W in Drop;lia.
Qed.
Lemma Yd5d n f:1<=Yqo n f.
Proof. unfold Yqo;destruct(YbnN n f)eqn:B;[lia|]. pose proof(YaOo n);lia. Qed.
Lemma Yjrm {F} (s t:state 64 F)fr node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 1) ->
memory s(fr+n2w 40)%w=panSem.Word payload ->memory s(fr+n2w 24)%w=panSem.Word compact ->
memory s(fr+n2w 32)%w=panSem.Word clen ->
Yp9 s compact clen cf ->Yp9 s value vlen vf ->
eval s(Yle 48)=Some(ValWord value) ->eval s(Yle 56)=Some(ValWord vlen) ->
(forall a,YaXJ node compact value clen vlen a ->w2n a+8<=w2n hp) ->w2n node+24<=w2n hp ->
w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->w2n payload+9<dimword 64 ->
w2n payload=Yqo clen cf+Yqo vlen vf ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
room t+2<=room s.
Proof.
intros Map Hp Fit Node Fr Tag Payload Compact Length CF VF Ptr Size Sep Before CS VS PS Sum Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 1))by(apply(YK5 s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay & v & Rp & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf & w & Rc & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(len & last & Rl & E & ->).
assert(Vp:pay=ValWord payload).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 40 payload pay);[|exact Payload|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:len=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 32 clen len);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst len;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YLS 2 Yaag)(Seq(YLS 3 Y9S)Yaxr),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 2 Yaag)eq_refl a b(Some(panSem.Return v))R)E)as(mid & Ext & Later).
assert(Keys:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "payload")payload /\
Ya entry(strlit "cbuf")compact /\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne & K & Pa & Co & Cl).
pose proof(YcBH _ _ _ _(or_introl eq_refl)K Ext)as ->.
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 3 Y9S)eq_refl a b(Some(panSem.Return v))R)Later)as(mid & Branch & Header).
pose proof(YcBH _ _ _ _(or_intror eq_refl)K Branch)as ->.
refine(YexM entry last payload ret Pa PS _ Map Header).
rewrite Sum;pose proof(Yd5d clen cf);pose proof(Yd5d vlen vf);lia.
Qed.
Lemma YiHB {F} (s t:state 64 F)frame fr node hp fp sp st pad compact clen cf child tag len ret:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->holds frame(memory s) ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 2) ->memory s(fr+n2w 40)%w=panSem.Word(n2w(Yqo clen cf)) ->
memory s(fr+n2w 24)%w=panSem.Word compact ->memory s(fr+n2w 32)%w=panSem.Word clen ->
Yp9 s compact clen cf ->((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) ->
eval s(Yle 48)=Some(ValWord child) ->
(forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len) ->
Yaa2 frame hp ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yh8(cells frame)(YnM(w2n st)200) ->Yh8(cells frame)(YnM(w2n pad)136) ->
(YX5 child tag len ->ordinaryDomain(child+n2w 16)%w /\w2n len+136<dimword 64 /\~cells frame(child+n2w 24)%w) ->
let count:=Yqo clen cf+w2n(Y6q child tag len)in count+9<dimword 64 ->w2n clen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
room t+2<=room s.
Proof.
intros M P Ord Own StG Pg Node Fr Tag Initial Compact Length First Low Ptr Sources Out As Ap Rs Rpad St Pad Digest count Small CS C8 C16 Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 2))by(apply(YK5 s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay & v & Rp & B & ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(buf & w & Rc & D & ->).
destruct(returned_decl _ _ _ _ _ _ _ D)as(clvalue & last & Rl & E & ->).
assert(Vp:pay=ValWord(n2w(Yqo clen cf))).
{ lazymatch type of Rp with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 40(n2w(Yqo clen cf))pay);[|exact Initial|exact Rp]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay.
assert(Vb:buf=ValWord compact).
{ lazymatch type of Rc with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 24 compact buf);[|exact Compact|exact Rc]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst buf.
assert(Vl:clvalue=ValWord clen).
{ lazymatch type of Rl with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 32 clen clvalue);[|exact Length|exact Rl]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst clvalue;lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YLS 2 Yaag)(Seq(YLS 3 Y9S)Yaxr),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 2 Yaag)eq_refl a b(Some(panSem.Return v))R)E)as(mid & Ext & Later).
assert(Keys:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 2) /\Ya entry(strlit "payload")(n2w(Yqo clen cf)) /\
Ya entry(strlit "cbuf")compact /\Ya entry(strlit "clen")clen).
{ unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct Keys as(Ne & K & Pa & Co & Cl).
rewrite evaluate_eqn in Ext;cbn[YLS evaluate_body eval]in Ext;rewrite K in Ext;change(evaluate(Yaag,entry)=(None,mid))in Ext.
assert(Fe:eval entry(Yle 48)=eval s(Yle 48))by(apply(Y1k s entry node 48 Node Ne);reflexivity).
destruct(YfWO entry mid(Yqo clen cf)child(proj1 M)Pa(eq_trans Fe Ptr)Ext)as(Measured & Data).
destruct(Sources _ Own)as(_ & Tg & Le0).
assert(W:Y8N entry child=Y6q child tag len)by(unfold Y8N,Yai1,child_length;change(memory entry)with(memory s);rewrite Tg,Le0;reflexivity).
rewrite W in Measured.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Ext)as(D0 & _ & BE & _).
assert(Keep:forall key w,Ya entry key w ->framed key Yaag=true ->Ya mid key w).
{ intros key word Prev Check;unfold Ya;rewrite(Ybl key Yaag Check _ _ _ Ext Logic.I);exact Prev. }
assert(Km:Ya mid(strlit "k")(n2w 2))by(exact(Keep _ _ K eq_refl)).
assert(Nm:Ya mid(strlit "node")node)by(exact(Keep _ _ Ne eq_refl)).
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 3 Y9S)eq_refl a b(Some(panSem.Return v))R)Later)as(after & Skip & Header).
rewrite evaluate_eqn in Skip;cbn[YLS evaluate_body eval]in Skip;rewrite Km in Skip;change(evaluate(panLang.Skip,mid)=(None,after))in Skip;rewrite evaluate_eqn in Skip;injection Skip as <-.
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
pose proof(YexM mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count;pose proof(Yd5d clen cf);lia) (YP _ _ _ _ Ext M)Header)as Drop.
unfold room in *;rewrite G in Drop;exact Drop.
Qed.
Lemma YhOY {F} (s t:state 64 F)frame fr node hp fp sp st pad child tag len value vlen vf ret:
let width:=Ya0f child tag len in let sz:=Yaff width 0 16 in
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->memory s node=panSem.Word(n2w 3) ->
memory s(fr+n2w 40)%w=panSem.Word(n2w 0) ->
sz+Yqo vlen vf+9<dimword 64 ->
eval s(Yle 160)=Some(ValWord value) ->eval s(Yle 168)=Some(ValWord vlen) ->Yp9 s value vlen vf ->
(forall m,holds frame m ->forall a,YaFV node value vlen a ->m a=memory s a) ->
Yaa2 frame hp ->holds frame(memory s) ->w2n vlen+9<dimword 64 ->
~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
(forall i,i<16 ->ordinaryDomain(slot_address node i)) ->
Yboh frame node child tag len ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->
Yh8(cells frame)(YnM(w2n st)200) ->Yh8(cells frame)(YnM(w2n pad)136) ->
(forall i,i<16 ->YX5(child i)(tag i)(len i) ->
ordinaryDomain(child i+n2w 16)%w /\w2n(len i)+136<dimword 64 /\~cells frame(child i+n2w 24)%w) ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
room t+2<=room s.
Proof.
intros width sz M Ptrs Ord StG Pg Node Fr Tag Initial Small V L First Sources Outside Own Len C8 C16 Table Reads As Ap Rs Rp St Pad Hash Run;set(count:=sz+Yqo vlen vf).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(k & u & Read & A & ->).
assert(Ek:k=ValWord(n2w 3))by(apply(YK5 s _ node 0 _ _ Node);[rewrite(proj1 WORD_ADD_0);exact Tag|exact Read]);subst k.
destruct(returned_decl _ _ _ _ _ _ _ A)as(pay & v & Rp0 & B & ->).
assert(Vp:pay=ValWord(n2w 0)).
{ lazymatch type of Rp0 with eval ?st _=_=>eapply(YK5 st(strlit "fr")fr 40(n2w 0)pay);[|exact Initial|exact Rp0]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Fr. }
subst pay;destruct(returned_decl _ _ _ _ _ _ _ B)as(cbuf & w & Rc & D0 & ->).
destruct(returned_decl _ _ _ _ _ _ _ D0)as(clen & last & Rl & E & ->).
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
change(evaluate(Seq(YLS 2 Yaag)(Seq(YLS 3 Y9S)Yaxr),entry)=(Some(panSem.Return ret),last))in E.
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 2 Yaag)eq_refl a b(Some(panSem.Return v))R)E)as(mid & Ext & Later).
assert(Keys:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 3) /\Ya entry YxJ(n2w 0)).
{ unfold entry,Ya,YxJ;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Keys as(Ne & Ke & Pe).
rewrite evaluate_eqn in Ext;cbn[YLS evaluate_body eval]in Ext;rewrite Ke in Ext;change(evaluate(panLang.Skip,entry)=(None,mid))in Ext;rewrite evaluate_eqn in Ext;injection Ext as <-.
destruct(Ydl _ _ _ _ _(fun a b v R=>Ywh(YLS 3 Y9S)eq_refl a b(Some(panSem.Return v))R)Later)as(mid & Scan & Header).
rewrite evaluate_eqn in Scan;cbn[YLS evaluate_body eval]in Scan;rewrite Ke in Scan;change(evaluate(Y9S,entry)=(None,mid))in Scan.
assert(Fe:forall i,eval entry(Yle i)=eval s(Yle i))by(intro;apply(Y1k s entry node i Node Ne);reflexivity).
pose proof(Yfxc entry mid frame node child tag len value vlen vf 0 Reads Table M Own Ne Pe(eq_trans(Fe 160)V)(eq_trans(Fe 168)L)First Scan)as Measured.
pose proof(Yfxp entry mid(proj1 M)Scan)as Data.
pose proof(f_equal fst Data)as Mem;pose proof(f_equal snd Data)as G;change(memory mid=memory s)in Mem;change(globals mid=globals s)in G.
pose proof(evaluate_invariants _ _ _ _ Scan)as(D & _ & BE & _).
assert(Nm:Ya mid(strlit "node")node)by(unfold Ya;rewrite(Ybl(strlit "node")Y9S eq_refl entry mid None Scan Logic.I);exact Ne).
assert(Km:Ya mid(strlit "k")(n2w 3))by(unfold Ya;rewrite(Ybl(strlit "k")Y9S eq_refl entry mid None Scan Logic.I);exact Ke).
assert(Fm:forall i,eval mid(Yle i)=eval s(Yle i))by(intro;apply(Y1k s mid node _ Node Nm D);rewrite Mem;reflexivity).
assert(Fir:Yp9 mid value vlen vf)by(apply(Y5x s mid _ _ _ D BE);[rewrite Mem;reflexivity|exact First]).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold count;lia]).
pose proof(YexM mid last(n2w count)ret Measured ltac:(rewrite C;exact Small)ltac:(rewrite C;unfold count,sz;pose proof(Yd5d vlen vf);lia) (YP _ _ _ _ Scan M)Header)as Drop.
unfold room in *;rewrite G in Drop;exact Drop.
Qed.
Lemma Yjq9 {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmP s sp(fr::rest) ->Ya s(strlit "nd")node ->YbY4 s fr node ->
evaluate(YGn,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_ & Low & Top & Links)Nd(hp & payload & compact & clen & cf & value & vlen & vf & Hp & Fit & Tag & Pay & Comp & Cl &
CF & VF & Ptr & Len & Pm & Lm & Sep & Before & CS & VS & PS & Sum)Call.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
unfold lookup_code in L;rewrite(proj1 Map),YbGR in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr /\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Yle i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yle;cbn[eval];rewrite(Ybc entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
change(room z+2<=room entry);exact(Yjrm entry z fr node hp payload compact clen cf value vlen vf ret Map Hp Fit(proj2 Keys) (proj1 Keys)
Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm) (Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run).
Qed.
Lemma YiHv {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmP s sp(fr::rest) ->Ya s(strlit "nd")node ->YcQl s fr node ->
evaluate(YGn,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_ & Low & Top & Links)Nd(hp & fp & scratch & st & pad & compact & clen & cf & child & tag & len &
P & Ord & StG & Pg & Kind & Pay & Comp & Len & First & Before & Ptr & Pm & Tag & Length & Outside &
As & Ap & Rs & Rp & St & Pad & Digest & Small & Size & C8 & C16)Call.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YaLH _ _ _ _ _ _ _ _ _ _ YbGR L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr /\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Yle i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yle;cbn[eval];rewrite(Ybc entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=YbPc(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite <-Tag,<-Length;repeat split;apply H;left;unfold Yavx;cbn;auto. }
change(room z+2<=room entry);exact(YiHB entry z frame fr node hp fp scratch st pad compact clen cf child tag len ret
Map P Ord ltac:(intros a _;reflexivity)StG Pg(proj2 Keys)(proj1 Keys)Kind Pay Comp Len First Before(Field 48 child Ptr Pm)
Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run).
Qed.
Lemma YhOS {F} (s t:state 64 F)sp fr rest node:mapped s ->
YmP s sp(fr::rest) ->Ya s(strlit "nd")node ->YbY2 s fr node ->
evaluate(YGn,s)=(None,t) ->room t+2<=room s.
Proof.
intros Map(_ & Low & Top & Links)Nd(hp & fp & scratch & st & pad & child & tag & len & value & vlen & vf &
P & Ord & StG & Pg & Tag & Initial & Small & Ptr & Len & Pm & Lm & First & Below & Size & C8 & C16 &
Table & Reads & As & Ap & Rs & Rp & St & Pad & Hash)Call.
destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 Map)in L;destruct(YaLH _ _ _ _ _ _ _ _ _ _ YbGR L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Keys:Ya entry(strlit "fr")fr /\Ya entry(strlit "node")node)by(split;reflexivity).
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->
eval entry(Yle i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yle;cbn[eval];rewrite(Ybc entry _ _ _(proj2 Keys)).
cbn[ValWord mem_load mem_load_f];change(memaddrs entry)with(memaddrs s);change(memory entry)with(memory s);
destruct(classical_dec _)as[Yes|No];[rewrite Cell;reflexivity|contradiction]. }
set(frame:=Ya86(memory s)node child tag value vlen).
change(room z+2<=room entry);exact(YhOY entry z frame fr node hp fp scratch st pad child tag len value vlen vf ret
Map P Ord StG Pg(proj2 Keys)(proj1 Keys)Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First
ltac:(intros m H a Source;apply H;right;left;exact Source)
(YdUq _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table
(YdUr _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run).
Qed.
Theorem YfX5 {F} root(start u t:state 64 F)sp fr rest:Ya6h root start ->mapped u ->reached root start Y6V u ->YmP u sp(fr::rest) ->
evaluate(YGn,u)=(None,t) ->room t+2<=room u.
Proof.
intros Sites Map At P Call;destruct(Sites _ _ _ _ At P _ Call)as(node & Nd & [Leaf|[Ext|Branch]]);
[exact(Yjq9 u t sp fr rest node Map P Nd Leaf Call)|exact(YiHv u t sp fr rest node Map P Nd Ext Call)|exact(YhOS u t sp fr rest node Map P Nd Branch Call)].
Qed.
End QceS.

Module Qdf0.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Import Qbto QboI Qhw QM9 Qdx QdG.
Import Qa9g Qa3R.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qag7.
Import QboJ QaSk QEP Qab.
Import QbmL QbvT.
Import Qgi Qgl Qqf QmQ.
Import Qa7G QbLR QbQD QJ9 QaUV QbQE QlP QbyU QLl Qnj QqD Qau Qaj QhM.
Import panSem.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QbmJ QaK4 QG Qag7.
Import Qa88 Qaf.
Import Qbd9.
Import QaM.
Import Qp9.

Import Qb2e QbyV QbJg QlP Qayf Qoh Qaw.
Import Qab Qm1.
Import QdQ Qhj Ql6.
Import QaP.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qn6 QiC.
Import Qaw.
Import QLz QaUV Qayf Qaqg QoS QaF2 Qbjt QbyV Qm1 QaA0 Qmf QM9 QaYC Qoh QbMY Qrp.
Import Qa0K QceS.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition nd_e:exp 64:=match Yj0 with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end.
Definition kind_e:exp 64:=match Yj0 with Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Lemma walk_shape:Yj0=Dec(strlit "nd")One nd_e(Dec(strlit "k")One kind_e(Dec(strlit "child")One(panLang.Const(n2w 0))(Dec(strlit "found")One(panLang.Const(n2w 0))(Seq Ywk Y6V)))).
Proof. vm_compute;reflexivity. Qed.
Definition scan_price:N:=Eval vm_compute in match cell_body walk_table Ywk with Some n=>n|None=>0 end.
Definition push_price:N:=Eval vm_compute in match cell_body walk_table YXy with Some n=>n|None=>0 end.
Lemma arms_checked:cell_body walk_table Ywk=Some scan_price /\cell_body walk_table YXy=Some push_price /\
arena_check grows Ywk=true /\arena_check grows YXy=true /\arena_check grows YcQf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition push_row:N:=(1+operand_steps nd_e)+((1+operand_steps kind_e)+((1+operand_steps(panLang.Const(n2w 0):exp 64))+((1+operand_steps(panLang.Const(n2w 0):exp 64))+(1+(scan_price+(YI Y6V+push_price)))))).
Eval vm_compute in(scan_price,push_price,push_row).
Lemma walk_grows:arena_check grows Yj0=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_table scan_price push_price Yj0 Ywk nd_e kind_e.
Lemma dec_at {F} k sh e q(s:state 64 F)n:(forall v,eval s e=Some v ->YbV(set_var k v s)q n) ->YbV s(Dec k sh e q) ((1+operand_steps e)+n).
Proof. intros H r t j E Nt W;exact(Yqr k sh e q s t r j n(fun v V u o h=>H v V o u h)E Nt W). Qed.
Lemma taken_if {F} e p q(s t:state 64 F)w b:eval s e=Some(ValWord w) ->w<>n2w 0 ->YbV s p b ->YbV s(If e p q)(YI(If e p q)+b).
Proof.
intros G Nz W r u k E Nt K;rewrite Ybn in K;cbn[work_layer]in K;rewrite G in K.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite G in E;rewrite <-?Ybn in K;unfold ValWord in E,K;cbv beta iota in E,K.
destruct(bool_decide(w=n2w 0))eqn:Z;[exfalso;exact(Nz(proj1(bool_decide_spec _)Z))|];cbn[negb]in E,K.
destruct(YaQ YI p s)as[j J];rewrite J in K;cbv beta iota in K.
unfold Ylp in K;cbn[option_map]in K;assert(Eq:k=YI(If e p q)+j)by congruence.
rewrite Eq;pose proof(W r u j E Nt J);lia.
Qed.
Section Step.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:Ya7p root start.
Hypothesis Sites:Ya6h root start.
Theorem walk_step(s t:state 64 F)sp q rest k:reached root start Yj0 s ->mapped s ->Y7 s ->YmP s sp(q::rest) ->
evaluate(Yj0,s)=(None,t) ->source_work YI Yj0 s=Some k ->
exists next after,YmP t next after /\((exists new,after=new::q::rest) /\k<=push_row /\room t<=room s \/after=rest /\k<=walk_row /\room t+2<=room s).
Proof.
intros Here M(hp & fp & ptr & (Hp & Fp & Sp) & Ordered)Packed Run Work;pose proof(proj1 M)as C.
pose proof(walk_row_work F s None t k M Run ltac:(discriminate)Work)as Any.
pose proof(grown Yj0 s t None walk_grows M Run Logic.I)as Mono.
pose proof Run as Run0;pose proof Here as Here0.
destruct Packed as(G & Low & Top & Links);rewrite G in Sp;injection Sp as <-.
rewrite walk_shape in Run,Here.
destruct(YdH _ _ _ _ _ _ Run)as(nd & a & Read & A & ->).
destruct(Yhm _ _ _ Read)as(node & ->).
destruct(YdH _ _ _ _ _ _ A)as(kind & b & Tag & B & ->).
destruct(Yhm _ _ _ Tag)as(kd & ->).
destruct(YdH _ _ _ _ _ _ B)as(child & c & [= <-] & D & ->).
destruct(YdH _ _ _ _ _ _ D)as(found & last & [= <-] & E & ->).
destruct(Ya3 _ _ _ _ E)as(mid & Scan & Choice).
lazymatch type of Scan with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(K:Ya entry YbF q /\Ya entry(strlit "child")(n2w 0)).
{ unfold entry,YbF,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
assert(Initial:YmP entry sp(q::rest))by(exact(conj G(conj Low(conj(proj1 K)Links)))).
pose proof(reached_child _ _ _ _ _ _ Here(dec_run _ _ _ _ _ _ Read eq_refl))as H1.
pose proof(reached_child _ _ _ _ _ _ H1(dec_run _ _ _ _ _ _ Tag eq_refl))as H2.
pose proof(reached_child _ _ _ _ _ _ H2(dec_run(strlit "child")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H3.
pose proof(reached_child _ _ _ _ _ _ H3(dec_run(strlit "found")One(panLang.Const(n2w 0))_ _(ValWord(n2w 0))eq_refl eq_refl))as H4.
assert(Site:reached root start Y6V mid)by exact(reached_child _ _ _ _ _ _ H4(seq_right_run _ _ _ _ Scan)).
pose proof(YbvA entry mid sp q rest C Initial Scan)as Mid.
destruct arms_checked as(Q1 & Q2 & G1 & G2 & G3).
assert(Me:mapped entry)by exact M;pose proof(YP _ _ _ _ Scan Me)as Mm.
pose proof(grown Ywk entry mid None G1 Me Scan Logic.I)as Gs;change(room entry)with(room s)in Gs.
change(room(YcP s _ _))with(room last)in Mono|-*.
destruct(YeOO entry mid last hp fp sp q rest C(conj Hp(conj Fp G))Ordered Initial(proj2 K)Scan(Protect mid sp q rest Site Mid)Choice)as(next0 & after0 & Final0 & _).
pose proof Choice as Choice0;unfold Y6V in Choice;rewrite evaluate_eqn in Choice;cbn[evaluate_body]in Choice.
destruct(eval mid YbGF)as[[[w]|?|? ?]|]eqn:Dec0;try discriminate Choice.
destruct(bool_decide(w=n2w 0))eqn:Z;cbn[negb]in Choice.
-  
pose proof(Ycux mid last sp q rest(proj1 Mm)Mid(Protect mid sp q rest Site Mid)Choice)as(Final & Pop).
exists sp,rest;split;[repeat(apply YbLB;[discriminate|]);exact Final|right].
split;[reflexivity|split;[exact Any|]].
rewrite pop_code in Choice;destruct(Ya3 _ _ _ _ Choice)as(fin & Call & Tail).
pose proof(YfX5 root start mid fin sp q rest Sites Mm Site Mid Call)as Drop.
pose proof(grown YcQf fin last None G3(YP _ _ _ _ Call Mm)Tail Logic.I)as Gt.
lia.
-  
assert(Nz:w<>n2w 0)by(intro e;rewrite(proj2(bool_decide_spec _)e)in Z;discriminate Z).
assert(Moved:exists new next,YmP last next(new::q::rest)).
{ destruct(YbzS entry mid Ywk _ _ eq_refl(proj2 K)Scan)as(nod & Child).
assert(Keep:forall key,In key[strlit "heap_ptr";strlit "frame_mem_ptr";strlit "scratch_ptr"] ->FLOOKUP(globals mid)key=FLOOKUP(globals entry)key).
{ intros key Kk;exact(YbD _ _(Ybw _ 4)Ywk(scan_preserves_pointer key Kk)entry mid None C Scan). }
destruct Ordered as(_ & Fit & Low1 & Order & High & _).
destruct Mid as(Su & _ & TopM & LinksM).
destruct(Yb5z mid last sp fp hp nod(q::rest) (proj1 Mm)Su ltac:(rewrite Keep by(cbn;auto);exact Fp)
ltac:(unfold scratchStart in Low1;lia)TopM LinksM Child ltac:(rewrite Keep by(cbn;auto);exact Hp)Fit Low1 Choice)
as(new & _ & _ & _ & New & _).
exists new,new;exact New. }
destruct Moved as(new & next & Final).
exists next,(new::q::rest);split;[repeat(apply YbLB;[discriminate|]);exact Final|left].
split;[exists new;reflexivity|split;[|exact Mono]].
assert(At:YbV s Yj0 push_row);[|exact(At None _ k Run0 ltac:(discriminate)Work)].
clear Run0 Work Any;rewrite walk_shape;unfold push_row.
apply dec_at;intros v V;rewrite V in Read;injection Read as ->.
apply dec_at;intros v V1;rewrite V1 in Tag;injection Tag as ->.
apply dec_at;intros v V2;injection V2 as <-.
apply dec_at;intros v V3;injection V3 as <-.
apply Yze;[exact(fun r1 t1 k1 E1 N1 W1=>YaAa F _ _ _(Ya1k F)Q1 entry r1 t1 k1 Me E1 N1 W1)|].
intros m2 Scan2;change(evaluate(Ywk,entry)=(None,m2))in Scan2;rewrite Scan in Scan2;injection Scan2 as <-.
unfold Y6V;apply(taken_if _ _ _ mid last w _ Dec0 Nz).
exact(fun r1 t1 k1 E1 N1 W1=>YaAa F _ _ _(Ya1k F)Q2 mid r1 t1 k1 Mm E1 N1 W1).
Qed.
End Step.
End Qdf0.

Module Qdf1.
Import QlP Qbjt.


Import Qbjw Qo5 QDv.

Import Q5s Qa9m Qbc8 QaTI QaWG.
Import Qbla QbfK.

Import QbhJ.
Import Q22 Qkq Qq1 Qkx Qi1 Qq4 QqN QYD QnM Q2W Qqt.
Import Q6p QaMN Qa78.
Import QaYD QaIi QbfJ QzX QbhI.
Import QbbY Qa35 QbhH QaYC Qao Qa3 QT QU Qac QQ Qau Qaj QdC QcB.
Import QXt.
Import QZc QyG.
Import Qxd QcY Qgi QO1 Qgl QsH.
Import Qbj1.
Import QbE Qce QaZ.
Import Qhn QAd Qnb Qsm.
Import Qjy Qld Qai QbK QaN QJq Qp2.
Import Qaa Qbj Qcy Qa5 QbG Qcz QbH.
Import QG QN Qap QaE QaQ QJ Qaf.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.

Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QRs QkS QaTI.
Import Qxx Qp2 QzD.

Import Q7l QkF QtE QeP Qb2.
Import Q5s Q6p QyG.
Import Qjw Qcc Qek.
Import Q4C QaXL Qji Qlg Qq1 Qbh QA3 Qai Qq4 Qaa QaQ.

Import QT QN QaUp QQ Q22 QqN Qqt Qaj Qau QdC QcB QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS Q2W.
Import QaA1.
Import QbK QJ.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QTe QFR.
Import Qa5l.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Import Qbto QboI Qhw QM9 Qdx QdG.
Import Qa9g Qa3R.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qag7.
Import QboJ QaSk QEP Qab.
Import QbmL QbvT.
Import Qgi Qgl Qqf QmQ.
Import Qa7G QbLR QbQD QJ9 QaUV QbQE QlP QbyU QLl Qnj QqD Qau Qaj QhM.
Import panSem.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QbmJ QaK4 QG Qag7.
Import Qa88 Qaf.
Import Qbd9.
Import QaM.
Import Qp9.

Import Qb2e QbyV QbJg QlP Qayf Qoh Qaw.
Import Qab Qm1.
Import QdQ Qhj Ql6.
Import QaP.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qn6 QiC.
Import Qaw.
Import QLz QaUV Qayf Qaqg QoS QaF2 Qbjt QbyV Qm1 QaA0 Qmf QM9 QaYC Qoh QbMY Qrp.
Import QceS.
Import Qdf0 QaEq Qcw Qf2 QcE QzC QGk.
Import Qa0K.
Open Scope N_scope.
Local Opaque evaluate Yi source_work.
 
Definition rate:N:=120000000000000.
Local Opaque walk_table Yj0.
Fixpoint straight(p:prog 64) : bool :=
match p with Dec _ _ _ q | DecCall _ _ _ _ q=>straight q
| Seq x y | If _ x y=>straight x && straight y
| panLang.Call(Some(_,None))_ _|panLang.Skip=>true
| While _ b=>straight b
| _=>ordinary_code p end.
Lemma straight_sound {F} p : straight p=true -> forall(s t:state 64 F)r,
evaluate(p,s)=(r,t) -> Yaw8 r.
Proof.
induction p;cbn[straight];intros H st t r E;try solve[exact(Yaod _ H _ _ _ E)|discriminate H].
all: rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as <- _;exact I.
- destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as <- _;exact I].
destruct(evaluate(p,_))as[o u]eqn:R;injection E as <- _;exact(IHp H _ _ _ R).
- apply Bool.andb_true_iff in H as[A B];destruct(evaluate(p1,st))as[[o|]u]eqn:L;[injection E as <- <-;exact(IHp1 A _ _ _ L)|exact(IHp2 B _ _ _ E)].
- apply Bool.andb_true_iff in H as[A B];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as <- _;exact I].
destruct(negb _);[exact(IHp1 A _ _ _ E)|exact(IHp2 B _ _ _ E)].
- remember(clock st)as n eqn:C;revert st C E;induction n as[n IHn]using(well_founded_induction N.lt_wf_0);intros st -> E.
destruct(eval st e)as[[[w]|fs|nm fs]|];try solve[injection E as <- _;exact I].
destruct(negb _);[|injection E as <- _;exact I];destruct(clock st=?0)eqn:Zero;[injection E as <- _;exact I|].
destruct(evaluate(p,dec_clock st))as[out u]eqn:B;pose proof(IHp H _ _ _ B)as Ok;destruct out as[out|].
+ destruct out;try contradiction;injection E as <- _;exact I.
+ pose proof(evaluate_clock _ _ _ _ B)as Bound;cbn[clock dec_clock set_clock]in Bound;apply N.eqb_neq in Zero.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
exact(IHn(clock u)ltac:(lia)u eq_refl E).
- destruct o as[[dst[[tag[key h]]|]]|];try discriminate H.
destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as <- _;exact I].
destruct(negb _);[injection E as <- _;exact I|];destruct dst as[[kind key]|];[destruct(is_valid_value _ _ _ _)|];injection E as <- _;exact I.
- destruct(extra.OPT_MMAP _ _);[|injection E as <- _;exact I];destruct(lookup_code _ _ _)as[[pc[ls rt]]|];[|injection E as <- _;exact I].
destruct(clock st=?0);[injection E as <- _;exact I|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[res|]u];[destruct res|];try solve[injection E as <- _;exact I].
destruct(_ && _)%bool;[|injection E as <- _;exact I];destruct(evaluate(p,_))as[o z]eqn:B;injection E as <- _;exact(IHp H _ _ _ B).
Qed.
Lemma walk_plain:straight Yj0=true /\straight(While YjV Yj0)=true.
Proof. Local Transparent Yj0. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yj0.
Lemma rate_checked:walk_row+push_row+8<=2*rate /\fill_loop_price<=rate*depth /\fill_price<=rate*depth.
Proof. vm_compute;repeat split;discriminate. Qed.
Lemma loop_steps:YI(While YjV Yj0)=4.
Proof. vm_compute;reflexivity. Qed.
Local Opaque walk_row push_row rate fill_loop_price fill_price depth YjV.
Section Loop.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Protect:Ya7p root start.
Hypothesis Sites:Ya6h root start.
Hypothesis Size:YbkH root start.
Definition A:N:=4+push_row.
Lemma guard_off(s:state 64 F)sp frames:YmP s sp frames ->eval s YjV=Some(ValWord(n2w 0)) ->frames=[].
Proof.
Local Transparent YjV.
intros(_ & _ & Top & Links)G;destruct frames as[|q rest];[reflexivity|exfalso].
destruct Links as(_ & NZ & _).
change(FLOOKUP(locals s)(strlit "top")=Some(ValWord q))in Top;cbn[YjV Yyv eval]in G;rewrite Top in G.
cbn -[bool_decide w2n n2w]in G;injection G as G.
unfold asm.word_cmp in G;cbn -[bool_decide w2n n2w]in G;rewrite ?(proj2(bool_decide_spec _)NZ)in G;repeat match type of G with context[bool_decide ?b]=>destruct(bool_decide b)eqn:?;cbn in G end;try discriminate G;
repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;try contradiction.
Qed.
Lemma guard_empty(s:state 64 F)sp v:YmP s sp[] ->eval s YjV=Some(ValWord v) ->v=n2w 0.
Proof.
intros(_ & _ & Top & _)G;change(FLOOKUP(locals s)(strlit "top")=Some(ValWord(n2w 0)))in Top;cbn[YjV Yyv eval]in G;rewrite Top in G.
change(Some(ValWord(n2w 0))=Some(ValWord v))in G;injection G as <-;reflexivity.
Qed.
Local Opaque YjV.
Lemma walk_total:forall c(s t:state 64 F)sp frames k,clock s=c ->reached root start(While YjV Yj0)s ->mapped s ->Y7 s ->YmP s sp frames ->
evaluate(While YjV Yj0,s)=(None,t) ->source_work YI(While YjV Yj0)s=Some k ->
k+rate*room t+A*N.of_nat(List.length frames)<=4+rate*room s.
Proof.
pose proof rate_checked as(Rt & _ & _).
induction c as[c IH]using(well_founded_induction N.lt_wf_0).
intros s t sp frames k Ck Here M Ar Packed E W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W;rewrite loop_steps in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s YjV)as[[[v]|fs|nm fs]|]eqn:G;try discriminate E.
destruct(bool_decide(v=n2w 0))eqn:Z;cbn[negb andb]in E,W.
{ apply bool_decide_spec in Z;subst v;rewrite(guard_off s sp frames Packed G);injection W as <-;injection E as <-;cbn;lia. }
destruct(clock s=?0)eqn:K;[discriminate E|apply N.eqb_neq in K].
cbn[negb andb]in W;destruct(evaluate(Yj0,dec_clock s))as[res u]eqn:B.
assert(Nz:v<>n2w 0)by(intro e;apply(proj2(bool_decide_spec _))in e;congruence).
destruct(YaQ YI Yj0(dec_clock s))as[j J].
rewrite <-?Ybn,J in W.
destruct frames as[|q rest].
{ exfalso;exact(Nz(guard_empty s sp v Packed G)). }
pose proof(proj1 walk_plain)as P3.
destruct res as[res|].
{ exfalso;pose proof(straight_sound Yj0 P3 _ _ _ B)as Bad;destruct res;try discriminate E;exact Bad. }
pose proof(reached_child _ _ _ _ _ _ Here(while_body_run _ _ _ _ G Nz K))as Inside.
destruct(walk_step root start Protect Sites(dec_clock s)u sp q rest j Inside M Ar Packed B J)as(next & after & New & Move).
cbn[YmW]in W;destruct(YaQ YI(While YjV Yj0)u)as[h H];rewrite H in W.
assert(Next:reached root start(While YjV Yj0)u)by(eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact Nz|exact K|exact B|auto]]).
assert(Lt:clock u<c). { pose proof(run_clock _ _ _ _ B)as Le;change(clock(dec_clock s))with(clock s-1)in Le;rewrite <-Ck;lia. }
pose proof(IH _ Lt u t next after h eq_refl Next(YP _ _ _ _ B M) (YbSj(dec_clock s)u None M Ar B Logic.I)New E H)as Rest.
change(room(dec_clock s))with(room s)in Move.
assert(Kq:k=4+(j+h))by(cbn[option_map Ylp Yto YCC]in W;congruence);rewrite Kq.
unfold A in *;destruct Move as[((new & ->) & J1 & R1)|(-> & J1 & R1)];cbn[List.length]in *;rewrite ?Nat2N.inj_succ in *;nia.
Qed.
Theorem walk_pays(s:state 64 F)q:reached root start(While YjV Yj0)s ->mapped s ->Y7 s ->YmP s q[q] ->
pays rate s(While YjV Yj0)4.
Proof.
intros Here M Ar Packed r t k E Nt W;pose proof rate_checked as(_ & Lp & _).
pose proof(sharp_walk_work root start Size s r t k Here M E Nt W)as Any.
destruct r as[r|];[|unfold left;pose proof(walk_total _ s t q[q]k eq_refl Here M Ar Packed E W);lia].
assert(depth<=room s)by(unfold room;lia).
destruct r;cbn[left];try nia.
all:exfalso;exact(straight_sound _(proj2 walk_plain)_ _ _ E).
Qed.
End Loop.
End Qdf1.

Module QdVI.
Import QlP Qbjt.


Import Qbjw Qo5 QDv.

Import Q5s Qa9m Qbc8 QaTI QaWG.
Import Qbla QbfK.

Import QbhJ.
Import Q22 Qkq Qq1 Qkx Qi1 Qq4 QqN QYD QnM Q2W Qqt.
Import Q6p QaMN Qa78.
Import QaYD QaIi QbfJ QzX QbhI.
Import QbbY Qa35 QbhH QaYC Qao Qa3 QT QU Qac QQ Qau Qaj QdC QcB.
Import QXt.
Import QZc QyG.
Import Qxd QcY Qgi QO1 Qgl QsH.
Import Qbj1.
Import QbE Qce QaZ.
Import Qhn QAd Qnb Qsm.
Import Qjy Qld Qai QbK QaN QJq Qp2.
Import Qaa Qbj Qcy Qa5 QbG Qcz QbH.
Import QG QN Qap QaE QaQ QJ Qaf.
Import SourceAllocation.
Import Classical.
Import ZArith.
Import option.
Import words alignment.
Import finite_map alist.
Import Base.
Import list.

Import extra.
Import alignment.
Import SourceSemantics.
Import Lia.
Import QRs QkS QaTI.
Import Qxx Qp2 QzD.

Import Q7l QkF QtE QeP Qb2.
Import Q5s Q6p QyG.
Import Qjw Qcc Qek.
Import Q4C QaXL Qji Qlg Qq1 Qbh QA3 Qai Qq4 Qaa QaQ.

Import QT QN QaUp QQ Q22 QqN Qqt Qaj Qau QdC QcB QcL Qaw Qbj QaRI Qpk QpS QaVT QEQ QFf QaVS Q2W.
Import QaA1.
Import QbK QJ.
Import QG Qkx Qkq Qi1 QiN Qok QFR QYD Qagc QnM Q30.
Import Submission.
Import Ast GasLimit.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import ffi.
Import QTe QFR.
Import Qa5l.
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
Import QT QU QaJ QaX QN QbN Qbc Qr7 QpN Qdz QaY QZ Qav.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Import Qbto QboI Qhw QM9 Qdx QdG.
Import Qa9g Qa3R.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qag7.
Import QboJ QaSk QEP Qab.
Import QbmL QbvT.
Import Qgi Qgl Qqf QmQ.
Import Qa7G QbLR QbQD QJ9 QaUV QbQE QlP QbyU QLl Qnj QqD Qau Qaj QhM.
Import panSem.
Import Qae Qat QN QU.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import Qh2 Qav QeK.
Import QbmJ QaK4 QG Qag7.
Import Qa88 Qaf.
Import Qbd9.
Import QaM.
Import Qp9.

Import Qb2e QbyV QbJg QlP Qayf Qoh Qaw.
Import Qab Qm1.
Import QdQ Qhj Ql6.
Import QaP.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Import Qoe QoR QiQ.
Import Qpm.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import Qn6 QiC.
Import Qaw.
Import QLz QaUV Qayf Qaqg QoS QaF2 Qbjt QbyV Qm1 QaA0 Qmf QM9 QaYC Qoh QbMY Qrp.
Import QceS.
Import Qdf0 QaEq Qcw Qf2 QcE QzC QGk.

Import QvI QzL Qdf1 Qa0K.
Open Scope N_scope.
Local Opaque evaluate.
 
Definition walk_facts {F}(start:state 64 F):Prop:=mapped start /\(forall st,reached QG.entry_call start(Yh guestFn__node_rlp_fill)st ->Y7 st) /\
Ya6h QG.entry_call start /\Ya7p QG.entry_call start /\YbkH QG.entry_call start.
Theorem covered_walk_facts:covered_starts(fun _ _ s0 k=>walk_facts(set_clock k s0)).
Proof.
refine(Yb9 _ _ _(YaI _ _ Yh1 YaIa)).
intros input ctxt s0 k(D & Funds & Output & Next & Steps & Writers & Arrays & Withdrawals & Layout).
unfold start_setup in D;cbv zeta.
set(start:=set_clock k s0)in *.
assert(Roots:YaEJ start)by(intros lower U P h T At;destruct(Funds lower U P h T At)as(n & Pot & _);exists n;exact Pot).
pose proof(YaZZ input ctxt s0 k D Roots Next)as Records.
destruct(Ya1C input ctxt s0 k D Output Layout Records)as(Sites & Zero).
destruct(YcUg input ctxt s0 k D Sites Writers)as(Setters & Pools).
assert(P:YbQO(set_clock k s0)).
{ intros node h en q caller args At Path Here Case Cell NZ _ _ _.
exact(Pools node h en q caller args At Path Here Case Cell NZ). }
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ guestAst _ s0 D)).
pose proof(Yad _ _ _ D)as B;change(base_addr start=n2w 2701131776)in B.
assert(Entries:Yajx start).
{ apply(Ya31 input ctxt s0 k D Sites(Arrays Sites)).
exact(Withdrawals Sites). }
pose proof(YdF1 input ctxt s0 k D Sites(Ycpx input ctxt s0 k D)Entries P)as Measured.
pose proof(YdK7 start M B Sites)as Fill;pose proof(YdF0 QG.entry_call start M Measured)as Pres.
split;[exact M|split;[exact Fill|split;[exact Measured|split;[exact Pres|exact(YdBm start M Fill Pres)]]]].
Qed.
Local Opaque Yi source_work.
Definition full:=over(trie_tops++trie_layers).
Definition paid_everywhere p n:Prop:=covered_starts(fun _ _ s0 k=>paid rate QG.entry_call(set_clock k s0)p n).
Definition tail_after:prog 64:=match YKD with Seq _ b=>b|_=>panLang.Skip end.
Lemma tail_shape:YKD=Seq(While YjV Yj0)tail_after.
Proof. vm_compute;reflexivity. Qed.
Definition no_bodies(_:mlstring):option N:=None.
Definition tail_price:N:=Eval vm_compute in match heap_quote rate full no_marks no_bodies tail_after with Some n=>1+(4+n)|None=>0 end.
Definition fill_marks(p:prog 64):option N:=match p with Seq(While _ _)_=>Some tail_price|_=>None end.
Definition fill_paid:N:=Eval vm_compute in match heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)with Some n=>n|None=>0 end.
Definition fill_only(f:mlstring):option N:=if bool_decide(f=strlit "_node_rlp_fill")then Some fill_paid else None.
Definition rlp_paid:N:=Eval vm_compute in match heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)with Some n=>n|None=>0 end.
Definition rlp_only(f:mlstring):option N:=if bool_decide(f=strlit "node_rlp")then Some rlp_paid else None.
Definition hash_paid:N:=Eval vm_compute in match heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)with Some n=>n|None=>0 end.
Definition hash_only(f:mlstring):option N:=if bool_decide(f=strlit "node_hash")then Some hash_paid else None.
Definition root_paid:N:=Eval vm_compute in match heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)with Some n=>n|None=>0 end.
Eval vm_compute in(tail_price,fill_paid,rlp_paid,hash_paid,root_paid).
Lemma quotes_checked:heap_quote rate full no_marks no_bodies tail_after=Some(tail_price-5) /\heap_quote rate full fill_marks no_bodies(Yh guestFn__node_rlp_fill)=Some fill_paid /\
heap_quote rate full no_marks fill_only(Yh guestFn_node_rlp)=Some rlp_paid /\heap_quote rate full no_marks rlp_only(Yh guestFn_node_hash)=Some hash_paid /\
heap_quote rate full no_marks hash_only(Yh guestFn_mpt_root)=Some root_paid /\tail_price=1+(4+(tail_price-5)) /\0<fill_paid /\0<rlp_paid /\0<hash_paid /\0<root_paid.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma fill_regions:marked_regions fill_marks(Yh guestFn__node_rlp_fill)=[(YKD,tail_price)].
Proof. vm_compute;reflexivity. Qed.
Lemma no_regions p:marked_regions no_marks p=[].
Proof.
assert(N0:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p0 q m In;destruct p0;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
destruct(marked_regions no_marks p)as[|[q m]l]eqn:E;[reflexivity|destruct(N0 p q m);rewrite E;left;reflexivity].
Qed.
Lemma bodies_named:FLOOKUP Yi(strlit "node_rlp")=Some([(strlit "node",One)],(Yh guestFn_node_rlp,Comb[One;One])) /\
FLOOKUP Yi(strlit "node_hash")=Some([(strlit "node",One)],(Yh guestFn_node_hash,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque full rate heap_quote fill_paid rlp_paid hash_paid root_paid tail_price.
Lemma one_body {F} root(start:state 64 F)g args q sh u:FLOOKUP Yi g=Some(args,(q,sh)) ->paid rate root start q u ->
forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->(if bool_decide(f=g)then Some u else None)=Some n ->reached root start p s ->mapped s ->pays rate s p n.
Proof.
intros D P f ps p sh' n s Df B R M;destruct(bool_decide(f=g))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as <-.
rewrite D in Df;injection Df as _ -> _;exact(P s R M).
Qed.
Theorem root_heap_paid:paid_everywhere(Yh guestFn_mpt_root)root_paid.
Proof.
refine(Yb9 _ _ _(YaI _ _ trie_env_covered covered_walk_facts)).
intros input ctxt s0 k(Env & Map & Arena & Sites & Protect & Size);change(over(trie_tops++trie_layers))with full in Env.
set(start:=set_clock k s0)in *.
destruct quotes_checked as(Q0 & Q1 & Q2 & Q3 & Q4 & Tp & _);destruct bodies_named as(D1 & D2).
assert(None0:forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->no_bodies f=Some n ->reached QG.entry_call start p s ->mapped s ->pays rate s p n)by(intros;discriminate).
assert(P0:paid rate QG.entry_call start YKD tail_price).
{ intros s R M;destruct(YeBE start s Map Arena R)as(Ar & q & Packed);rewrite tail_shape in R |- *;rewrite Tp.
apply pays_seq;[exact(walk_pays QG.entry_call start Protect Sites Size s q(reached_child _ _ _ _ _ _ R(seq_left_run _ _ _))M Ar Packed)|].
intros u E;refine(quote_marks rate QG.entry_call start full Env no_marks no_bodies None0 tail_after _ _ Q0 u(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ E))(YP _ _ _ _ E M)).
intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P1:paid rate QG.entry_call start(Yh guestFn__node_rlp_fill)fill_paid).
{ refine(quote_marks rate QG.entry_call start full Env fill_marks no_bodies None0 _ _ _ Q1).
intros q0 m I0;rewrite fill_regions in I0;destruct I0 as[I0|[]];injection I0 as <- <-;exact P0. }
assert(P2:paid rate QG.entry_call start(Yh guestFn_node_rlp)rlp_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks fill_only(one_body _ _ _ _ _ _ _ YbXj P1)_ _ _ Q2);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
assert(P3:paid rate QG.entry_call start(Yh guestFn_node_hash)hash_paid).
{ refine(quote_marks rate QG.entry_call start full Env no_marks rlp_only(one_body _ _ _ _ _ _ _ D1 P2)_ _ _ Q3);intros q0 m I0;rewrite no_regions in I0;destruct I0. }
refine(quote_marks rate QG.entry_call start full Env no_marks hash_only(one_body _ _ _ _ _ _ _ D2 P3)_ _ _ Q4);intros q0 m I0;rewrite no_regions in I0;destruct I0.
Qed.
End QdVI.

Module QbVK.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qa0K.
Import QaEq.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
 
Lemma work_more {F}(s:state 64 F)p a b:YbV s p a ->a<=b ->YbV s p b.
Proof. intros W L r t k E Nt K;pose proof(W r t k E Nt K);lia. Qed.
Definition heap_cap_cost r1 r3 r4 w e L c:=YaqL(count_word "sw") (YaqL zero
(1+((scan_cost(below(strlit "i") (var "cap"))YEj r1 L+c*(2952790118+depth))+tail_cost r3 r4 w e L))).
Lemma room_cap {F}(s:state 64 F):room s<=2952790118+depth.
Proof. unfold room,lift;pose proof(YcSP(globals s))as H;destruct(_ <? _);lia. Qed.
Definition paying z(f:mlstring):option N:=if bool_decide(f=strlit "mpt_root")then Some z else None.
Lemma YdTv {F} root(start:state 64 F)C z:paid C root start(Yh guestFn_mpt_root)z ->
forall f ps p sh n s,FLOOKUP Yi f=Some(ps,(p,sh)) ->paying z f=Some n ->reached root start p s ->mapped s ->pays C s p n.
Proof.
intros P f ps p sh n s Df B R M;unfold paying in B;destruct(bool_decide(f=strlit "mpt_root"))eqn:E;[|discriminate B];apply bool_decide_spec in E;subst f;injection B as <-.
pose proof YcNC as D0;revert D0 P;generalize(Yh guestFn_mpt_root);intros q D0 P;rewrite D0 in Df;injection Df as _ <- _;exact(P s R M).
Qed.
Definition heap_root_calc L c za callee w:=
bind(heap_quote c callee no_marks(paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YaCV) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)YEj) (fun r1=>
bind(region_quote no_marks no_loops callee YWX) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YacB) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YaoX root start L.
Hypothesis Env:Ykr root start callee.
Hypothesis Wit:Ycj root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=YdTv root start C za Rootp.
Local Opaque slot_row YEj YWX account_row YaCV YbQn YacB scan_cost.
Lemma heap_pass_row r:paid C root start slot_row r ->paid C root start YaXT(YbLO r L).
Proof.
intros Row s R M.
destruct phrases as(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & E3).
rewrite E1 in R|-*;unfold YbLO;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as <-.
pose proof(proj1(proj2 Counts)_ R1 M)as(tab & pos & Tab & Slot & Fit).
rewrite E2 in R1|-*;apply pays_dec;intros v V Sh2.
pose proof(reached_child _ _ _ _ _ _ R1(dec_run _ _ _ _ _ _ V Sh2))as R2.
pose proof(YYq _ _ _ _ _ Tab Slot V)as ->.
rewrite E3 in R2|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "j")(var "icount")slot_row pos r L _ small _ _ _ Row _ _ _ _ Fit).
+ exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+ intros st y;exact(YapH "icount" slot_row pos st y(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides))).
+ intros st H;exact H.
+ exact(f_equal(fun x=>fst(fst(fst(fst(fst(fst(fst(fst x)))))))) (proj1 root_strides)).
+ exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
+ exact M.
+ apply Y7k;[discriminate|apply YNM].
+ exact(YNM _(strlit "icount")pos).
- intros u Run;refine(pays_flat C grows u _ _(fun j=>growing_env j)_(YP _ _ _ _ Run M)(Ye8Y u)).
vm_compute;reflexivity.
Qed.
Lemma heap_pass r t:paid C root start slot_row r ->paid C root start YaCV t ->paid C root start YadL(pass_cost r L t).
Proof.
intros Row Rest s R M.
destruct phrases as(_ & _ & _ & _ & _ & _ & _ & _ & E1 & E2 & _).
rewrite E1 in R|-*;unfold pass_cost;apply pays_dec;intros z Z Sh.
pose proof(reached_child _ _ _ _ _ _ R(dec_run _ _ _ _ _ _ Z Sh))as R1;cbn[zero eval]in Z;injection Z as <-.
rewrite E2 in R1|-*;apply pays_seq.
- refine(counted_pays C root start _(strlit "pass")(panLang.Const(n2w 2))YaXT(n2w 2)_ 2 _ _ _ _ _(heap_pass_row r Row)_ _ _ eq_refl _).
+ exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+ vm_compute;reflexivity.
+ intros st v _ _;reflexivity.
+ intros st _;reflexivity.
+ exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst(fst x))))))) (proj1 root_strides)).
+ exact(reached_child _ _ _ _ _ _ R1(seq_left_run _ _ _)).
+ exact M.
+ apply YNM.
+ vm_compute;discriminate.
- intros u Run;exact(Rest u(reached_child _ _ _ _ _ _ R1(seq_right_run _ _ _ _ Run))(YP _ _ _ _ Run M)).
Qed.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start YEj r1 ->Ycj root start YWX r3 ->
Ycj root start account_row r4 ->Ycj root start YacB e ->
Ycj root start YXb(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbV s YXb(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(proj1 Counts s R M)as(tab & pos & Tab & Slot & Fit).
destruct phrases as(E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & _).
destruct root_strides as(St & Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(Yacy root start);[exact R|];intros v V R1.
pose proof(YYq _ _ _ _ _ Tab Slot V)as ->.
apply(Yacy root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as <-.
set(s2:=set_var(strlit "i")_ _)in *.
assert(Cap:Ya s2(strlit "cap")pos)by(apply Y7k;[discriminate|apply YNM]).
rewrite E2 in R2|-*.
apply Yze.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")YEj pos r1 L _ small _ _ _ Row1 _ M(YNM _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(YapH "cap" YEj pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact(room_cap s2). }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YP _ _ _ _ Run M)as M3.
pose proof(YcrC(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YcIY;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs & _ & Look & _).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply Y7k;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply YaIe;intros z Z Run4;cbn[zero eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YWX YbaY pos r3 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small
|intros st y;exact(YapH "cap" YWX pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YNM|apply Y7k;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab & apos & Atab & Aslot & Afit).
rewrite E6 in R6|-*;apply(Yacy root start);[exact R6|];intros av AV R7.
pose proof(YYq _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply YaIe;intros z Z Run7;cbn[zero eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YacB apos r4 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small
|intros st y;exact(YapH "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YNM|apply Y7k;[discriminate|apply YNM]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.

Local Opaque region_quote heap_quote YXb YadL mark_at pass_cost heap_cap_cost.
Lemma heap_root_marks a b:
marked_regions(mark_at "pass" a)YEj=[(YadL,a)] /\ marked_regions(mark_at "cap" b)replay=[(YXb,b)].
Proof. exact(root_marks a b). Qed.
Lemma heap_root_paid n:heap_root_calc L C za callee w=Some n ->Ycj root start replay n.
Proof.
intros Q;unfold heap_root_calc in Q.
pose proof(fun p m=>Y4f root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(r & Q0 & Q);apply bind_some in Q as(t & Qt & Q);apply bind_some in Q as(r1 & Q1 & Q).
apply bind_some in Q as(r3 & Q3 & Q);apply bind_some in Q as(r4 & Q4 & Q);apply bind_some in Q as(e & Qe & Q).
assert(Pass:paid C root start YadL(pass_cost r L t)).
{ refine(heap_pass r t _ _);[exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Q0)|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Row1:paid C root start YEj r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(heap_root_marks(pass_cost r L t)0))in In;destruct In as[[= <- <-]|[]];exact Pass. }
pose proof(heap_cap_paid r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(Y4f root start _ _ replay n Env _ Q);apply Y3M;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QbVK.

Module Qdf2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import QiJ.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import Qczu QSc Qh4 QRx QSq QQI Q6l.
Import QddI.
Import QRX QQe QQ1 QOT QLz QI6.
Import QczG Qcr.

Import Qi2 QoY QE5 QAL QaH.
Import finite_map.
Lemma Yfzl {F} f cost P(s:state 64 F)vs body ls sh k r t:
@spec_ok F f(QoY.priced cost P) ->mapped s ->lookup_code Yi f vs=Some(body,(ls,sh)) ->
evaluate(body,set_locals ls(dec_clock s))=(r,t) ->r<>Some TimeOut ->source_work YI body(set_locals ls(dec_clock s))=Some k ->
k<=cost vs /\ match r with Some(panSem.Return v)=>P vs v|_=>True end.
Proof.
intros Tp M L Run Nt K.
unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[ps[b ret]]|]eqn:D;[|discriminate L].
destruct(andb _ _)eqn:Ok;[|discriminate L];injection L as <- <- <-.
apply Bool.andb_true_iff in Ok as[_ Sh];apply bool_decide_spec in Sh.
assert(Shapes:List.map snd ps=List.map(shape_of(a:=64))vs).
{ clear -Sh;revert vs Sh;induction ps as[|p ps IH];intros vs Sh;inversion Sh;subst;[reflexivity|cbn[map];f_equal;[assumption|apply IH;assumption]]. }
specialize(Tp ps b ret D(set_locals(FEMPTY |++ ZIP(map fst ps,vs)) (dec_clock s)) {|wm:=memory s;wg:=fun x=>FLOOKUP(globals s)x|} vs(fun n=>n<=cost vs) (fun v _ n=>n<=cost vs /\P vs v)M(conj eq_refl(fun x=>eq_refl))eq_refl Shapes(conj(fun _ H=>H) (fun _ _ _ H A=>conj H A))r t k Run Nt K).
destruct r as[[]|];try solve[split;auto].
destruct Tp as(w & _ & T);exact T.
Qed.
End Qdf2.

Module QdVJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import list rich_list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import asm.
Import Ast.
Import panProps.
Import QN QQ Qay QJ Qdx.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qi2 QoY QE5 QAL QaH.
Import finite_map.

Import Qdf2 QU QT QN.
Import List.
Import extra.
Import ListNotations.
Lemma YjH2 {F} (s:state 64 F)args body ls rt v z j:
mapped s ->QJ.entry_call s(strlit "u256_to_be_min")args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
source_work YI body(set_locals ls(dec_clock s))=Some j ->YGV 0 32 v.
Proof.
intros M(vs & _ & L & _)E W;rewrite(proj1 M)in L.
exact(proj2(Yfzl _ _ _ _ _ _ _ _ _ _ _(Yd2b F)M L E ltac:(discriminate)W)).
Qed.
Lemma Ylbx {F} (s:state 64 F)x y name body ls rt n:
mapped s ->Ya s name n ->w2n n<=32 ->
QJ.entry_call s(strlit "rlp_encode_bytes") [x;y;Var Local name]body ls rt ->
Qdx.YbV(set_locals ls(dec_clock s))body 1440.
Proof.
intros M N B(vs & A & L & _)r t k E Nt W;rewrite(proj1 M)in L.
cbn[extra.OPT_MMAP eval]in A;unfold Ya in N;rewrite N in A.
assert(Shape:exists a b,vs=[a;b;ValWord n]).
{ revert A;generalize(eval s x),(eval s y);intros[a|][b|]Q;try discriminate Q;injection Q as <-;eauto. }
destruct Shape as(a & b & ->).
pose proof(proj1(Yfzl _ _ _ _ _ _ _ _ _ _ _(YaGX F)M L E Nt W))as H.
change(k<=Yr3(w2n n))in H;unfold Yr3 in H;lia.
Qed.
End QdVJ.

Module QcRt.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qdf2 QAL.
Import Qa0K.
Import Qczu QbVK Qh4 QRx QSq QQI Q6l.
Import QdVJ QE5 QeS.











Open Scope N_scope.
Local Opaque evaluate Yi.

















Local Opaque root_lookup.


Local Opaque root_lookup.
 


Section WithPost.
Context {F:Type}.
Variable C:N.
Lemma Yj8P(PostV:panSem.v 64->Prop)key sh f args q(s:state 64 F)a b d:
(forall body ls rt,QJ.entry_call s f args body ls rt ->YbV(set_locals ls(dec_clock s))body a) ->takes s f args d ->
(forall body ls rt v z j,QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) ->
source_work YI body(set_locals ls(dec_clock s))=Some j ->PostV v) ->
(forall(u z:state 64 F)v,u=set_var key v(set_locals(locals s)z) ->child_run(DecCall key sh f args q)s q u ->mapped z ->PostV v ->pays C u q b) ->
mapped s ->pays C s(DecCall key sh f args q) (YI(DecCall key sh f args q)+(a+(b-C*d))).
Proof.
intros Cost Grow Post Cont M r t k E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yi4 in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|injection W as <-;injection E as <- <-;cbn[left];lia].
destruct(lookup_code _ _ _)as[[body[ls rt]]|]eqn:L;[|injection W as <-;injection E as <- <-;cbn[left];lia].
destruct(clock s=?0)eqn:Z;[injection W as <-;injection E as <- <-;contradiction|]. rewrite ?fix_clock_evaluate in E.
apply N.eqb_neq in Z.
assert(En:QJ.entry_call s f args body ls rt)by(exists vs;auto).
destruct(evaluate(body,set_locals ls(dec_clock s)))as[o z]eqn:B.
assert(Good:o<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ YI body(set_locals ls(dec_clock s)))as[j J];rewrite J in W.
pose proof(Cost _ _ _ En _ _ _ B Good J)as Paid.
assert(Mz:mapped z)by exact(YP _ _ _ _ B M).
destruct o as[res|];[destruct res|];cbn beta iota in W;try solve[injection W as <-;injection E as <- <-;cbn[left];lia].
pose proof(Grow _ _ _ _ _ En B)as Up.
destruct(andb _ _)eqn:Sh;[|injection W as <-;injection E as <- <-;cbn[left];lia].
apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1;apply bool_decide_spec in S2.
lazymatch type of W with context[source_work _ q ?entry] =>
destruct(YaQ YI q entry)as[h H];rewrite H in W;
destruct(evaluate(q,entry))as[o2 y]eqn:Q;
pose proof(Cont entry z _ eq_refl ltac:(eapply continuation_run;eassumption)Mz(Post _ _ _ _ _ _ En B J)o2 y h Q)as P;change(room entry)with(room z)in P end.
injection E as <- <-;specialize(P good H).
match goal with |-context[left _ ?o ?u]=>assert(Lf:left C o u=left C o y)by(destruct o as[[]|];reflexivity);rewrite Lf end.
injection W as <-;nia.
Qed.

End WithPost.













Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).



Definition mslot n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "u256_to_be_min")then Some n else None|_=>None end.
Definition Yb0W:=fst(List.hd(panLang.Skip,0) (marked_regions(mslot 0)slot_row)).
Definition YbF7:=Yan7 1 Yb0W.
Definition Ycr9:=Yan7 1 YbF7.
Definition Ybc4:=Yan7 1 Ycr9.
Definition YdGV:=match Yb0W with DecCall _ _ _ a _=>a|_=>[]end.
Definition YcPi:=match YbF7 with DecCall _ _ _(a::_)_=>a|_=>panLang.Const(n2w 0)end.
Definition YcPh:=match YbF7 with DecCall _ _ _(_::a::_)_=>a|_=>panLang.Const(n2w 0)end.
Lemma YleZ:Yb0W=DecCall(strlit "n")One(strlit "u256_to_be_min")YdGV YbF7 /\
YbF7=DecCall(strlit "w")One(strlit "rlp_encode_bytes") [YcPi;YcPh;Var Local(strlit "n")]Ycr9 /\
Ycr9=DecCall(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]Ybc4.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ye8V n:marked_regions(mslot n)slot_row=[(Yb0W,n)].
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yb0W YbF7 Ycr9 Ybc4 YdGV YcPi YcPh.
Definition YeIb C b:=YI Ycr9+(84+(b-C*40)).
Definition YeqA C b:=YI YbF7+(1440+(YeIb C b-C*0)).
Definition Yc9Z C b:=YI Yb0W+(10000+(YeqA C b-C*0)).
Section Cost.
Context {F:Type}(root:prog 64)(start:state 64 F)(C:N)(callee:mlstring->option N).
Hypothesis Env:Ykr root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Lemma Ye8W b:paid C root start Ybc4 b ->paid C root start Yb0W(Yc9Z C b).
Proof.
intros Copy s R M;destruct YleZ as(E1 & E2 & E3).
unfold Yc9Z;rewrite E1 in R|-*.
refine(Yj8P C(YGV 0 32) (strlit "n")One(strlit "u256_to_be_min")YdGV YbF7 s 10000(YeqA C b)0 _(grows_takes s(strlit "u256_to_be_min")YdGV M eq_refl)_ _ M).
- intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R M Min(bound_run _ _ _ _ _ _ _ _ _ En)En).
- intros body ls rt v z j;exact(YjH2 s _ body ls rt v z j M).
- intros u z v Eq Step Mz Post.
assert(Mu:mapped u)by(rewrite Eq;exact Mz).
pose proof(reached_child _ _ _ _ _ _ R Step)as R1.
destruct v;try contradiction;match goal with a:panSem.word_lab 64|-_=>destruct a as[n]end.
unfold YeqA;rewrite E2 in R1|-*.
refine(pays_bind C(strlit "w")One(strlit "rlp_encode_bytes") [YcPi;YcPh;Var Local(strlit "n")]Ycr9 u 1440(YeIb C b)0 _(grows_takes u(strlit "rlp_encode_bytes") [YcPi;YcPh;Var Local(strlit "n")]Mu eq_refl)_ Mu).
+ intros body ls rt En;exact(Ylbx u YcPi YcPh(strlit "n")_ _ _ n Mu ltac:(rewrite Eq;apply YNM) (proj2 Post)En).
+ intros m y v Emy Step2 My.
assert(Mm:mapped m)by(rewrite Emy;exact My).
pose proof(reached_child _ _ _ _ _ _ R1 Step2)as R2.
unfold YeIb;rewrite E3 in R2|-*.
refine(pays_bind C(strlit "enc")One(strlit "alloc") [panLang.Const(n2w 40)]Ybc4 m 84 b 40 _(Yfq3 m(strlit "alloc") [panLang.Const(n2w 40)]Mm eq_refl)_ Mm).
* intros body ls rt En;exact(call_cost root start callee Env _ _ _ _ _ _ _ _ R2 Mm Alloc(bound_run _ _ _ _ _ _ _ _ _ En)En).
* intros last t val -> Step3 Mt;exact(Copy _(reached_child _ _ _ _ _ _ R2 Step3)Mt).
Qed.
End Cost.
End QcRt.

Module QcoM.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qa0K.
Import QbVK Qh4 QRx QSq QQI Q6l.
Import QcRt.











Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).

Lemma mpt_code:Y2V "mpt_from_witness" mpt_in.
Proof. unfold Y2V;rewrite witness_decl;reflexivity. Qed.
Definition at_mpt n(p:prog 64):option N:=match p with DecCall _ _ f _ _=>if decide(f=strlit "mpt_from_witness")then Some n else None|_=>None end.
Definition funding_site:=fst(List.hd(panLang.Skip,0) (marked_regions(at_mpt 0)YEj)).
Definition funding_tail:=Yan7 1 funding_site.
Definition funding_args:=match funding_site with DecCall _ _ _ a _=>a|_=>[]end.
Lemma funding_shape:funding_site=DecCall(strlit "mpt")One(strlit "mpt_from_witness")funding_args funding_tail.
Proof. vm_compute;reflexivity. Qed.
Lemma funding_marks n:marked_regions(at_mpt n)YEj=[(funding_site,n)] /\ marked_regions(mark_at "pass" n)funding_tail=[(YadL,n)].
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque funding_tail funding_args funding_site.
Definition fee b:=YI funding_site+(from_base+b).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YaoX root start L.
Hypothesis Env:Ykr root start callee.
Hypothesis Wit:Ycj root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Fund:forall s,reached root start mpt_in s -> mapped s ->pays C s mpt_in from_base.
Lemma funded_site b:paid C root start funding_tail b ->paid C root start funding_site(fee b).
Proof.
intros Tail s R M;unfold fee;rewrite funding_shape in R|-*.
refine(YeRk C _ _ _ _ _ s from_base b _ _ M).
- intros body ls rt En.
pose proof(bound_run(strlit "mpt")One _ _ funding_tail _ _ _ _ En)as Run.
pose proof(YVC _ _ _ _ _ _ _ M En mpt_code)as ->.
exact(Fund _(reached_child _ _ _ _ _ _ R Run)M).
- intros u z v -> Step Mz;exact(Tail _(reached_child _ _ _ _ _ _ R Step)Mz).
Qed.
End Composition.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.




Definition low_root_calc L c za callee w:=
bind(heap_quote c callee no_marks(paying za)Ybc4) (fun d=>bind(heap_quote c callee(mslot(Yc9Z c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YaCV) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>
bind(heap_quote c callee(at_mpt(fee b)) (paying za)YEj) (fun r1=>
bind(region_quote no_marks no_loops callee YWX) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YacB) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YaoX root start L.
Hypothesis Env:Ykr root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:Ycj root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=YdTv root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s -> mapped s ->pays C s mpt_in from_base.
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->Ycj root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>Y4f root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d & Qd & Q);apply bind_some in Q as(r & Q0 & Q);apply bind_some in Q as(t & Qt & Q);apply bind_some in Q as(b & Qb & Q);apply bind_some in Q as(r1 & Q1 & Q).
apply bind_some in Q as(r3 & Q3 & Q);apply bind_some in Q as(r4 & Q4 & Q);apply bind_some in Q as(e & Qe & Q).
assert(Copy:paid C root start Ybc4 d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite Ye8V in In;destruct In as[[= <- <-]|[]];exact(Ye8W root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YadL(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start YEj r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(Y4f root start _ _ replay n Env _ Q);apply Y3M;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QcoM.

Module QcRu.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS QfC QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qah QiJ QqG Qcm QcA Qcu QbO Qax Qf1.
Import Classical.
Import Qh4 QzL.
Import Qae.
Import QbL.
Import Q65.
Import Q6l.
Import List.
Import Qh4 Q8C Qa0K.
Open Scope N_scope.
Lemma shifted {F} C(s:state 64 F)p b:Yga C s p b ->pays C s p b.
Proof.
intros P r t k E Nt W;destruct(P r t k E Nt W)as(Le & Heap).
assert(Up:QiJ.room s+depth<=room s)by(unfold QiJ.room,room,lift;lia).
unfold owed in Le.
assert(Any:k<=b+C*room s)by nia.
assert(Low:resumes r=true ->room t=QiJ.room t+depth).
{ intro Ok;destruct(Heap Ok)as(low & H);destruct(YaZy low t H)as(hp & (hq & Hq & Lo & Hi) & R).
pose proof(YD9 t hq Hq Hi)as Eq;unfold QiJ.room,room,lift in *;destruct(N.ltb_spec(w2n Yy)(YwO(globals t)));lia. }
destruct r as[[]|];cbn[left];try lia;cbn[resumes]in *;rewrite(Low eq_refl);nia.
Qed.
End QcRu.

Module QcAG.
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
Import QN QT QU QaC Qat QQ QaP QaL Qae QaF QZ Qad Qtc QJ Qaf Qaa QG QaS Qco Qc9 Qds.
Import QY Qd0 QaI QgP Qea Qud Qbs QbI QaO QJ0 QaB Qak QdR Qgt Qsj Qcq QkP QaT Qcu Qpw QaN Qn3 Qp3 Qao QbO QkR Qk0 Qax Qbi Qjv Ql9 QcS Qaj Qau QiB QcA QfE Qf9 Qcm Qb0 Qam Qn0 Qab QaJ QcL Qf1 Qaw QaW QcB QdC Qfw QaKY QaMI QgV Qb3 Qbl QaH Qay Qac QhD Qai QbG Qib Qag.
Open Scope N_scope.
Local Definition sourceBase:N:=2701131776.
Local Opaque evaluate Yi guestAst.
Import QvI Qa0K Qae QeS.
Definition Yef9(p:prog 64):=match p with Dec f _ _(Dec i _ _ _)=>bool_decide(f=strlit "cap") && bool_decide(i=strlit "i")|_=>false end.
Theorem YfzP {F}(start u:state 64 F)lower:mapped start ->base_addr start=n2w sourceBase ->
YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock u ->
reached QG.entry_call start YXb u ->Y7 u.
Proof.
intros M B U P Time Site.
refine(YkX Yef9 start u YXb lower _ _ eq_refl eq_refl _ _ _ M B U P eq_refl Site Time).
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.


Lemma YfzU {F}(s:state 64 F):Y7 s ->Qa0K.room s<=251658241+depth.
Proof.
intros(hp & fp & sp & (Ph & _) & Low & High & _).
change(2701131776<=w2n hp)in Low;change(w2n hp<=2952790016)in High.
unfold Qa0K.room,lift,YwO;rewrite Ph;cbn[ValWord];change(w2n Yy)with 2952790016.
rewrite(proj2(N.leb_le _ _)High). destruct(2952790016 <? 2952790016-w2n hp)eqn:Q;[apply N.ltb_lt in Q|];lia.
Qed.
End QcAG.

Module QdVK.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qa0K.
Import QaEq.












Open Scope N_scope.
Local Opaque evaluate Yi.



















Import QbVK.
Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Definition heap_cap_cost r1 r3 r4 w e L c:=YaqL(count_word "sw") (YaqL zero
(1+((scan_cost(below(strlit "i") (var "cap"))YEj r1 L+c*(251658241+depth))+tail_cost r3 r4 w e L))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YaoX root start L.
Hypothesis Env:Ykr root start callee.
Hypothesis Wit:Ycj root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Hypothesis Space:forall s,reached root start YXb s ->room s<=251658241+depth.
Lemma heap_cap_paid r1 r3 r4 e:paid C root start YEj r1 ->Ycj root start YWX r3 ->
Ycj root start account_row r4 ->Ycj root start YacB e ->
Ycj root start YXb(heap_cap_cost r1 r3 r4 w e L C).
Proof.
intros Row1 Row3 Row4 End s x y k R M;revert x y k;change(YbV s YXb(heap_cap_cost r1 r3 r4 w e L C)).
pose proof(Space _ R)as Initial.
pose proof(proj1 Counts s R M)as(tab & pos & Tab & Slot & Fit).
destruct phrases as(E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & _).
destruct root_strides as(St & Keep).
rewrite E1 in R|-*;unfold heap_cap_cost;apply(Yacy root start);[exact R|];intros v V R1.
pose proof(YYq _ _ _ _ _ Tab Slot V)as ->.
apply(Yacy root start);[exact R1|];intros z Z R2;cbn[zero eval]in Z;injection Z as <-.
set(s2:=set_var(strlit "i")_ _)in *.
assert(Cap:Ya s2(strlit "cap")pos)by(apply Y7k;[discriminate|apply YNM]).
rewrite E2 in R2|-*.
apply Yze.
{ refine(work_more _ _ _ _(pays_work C _ _ _(counted_pays C root start s2(strlit "i")(var "cap")YEj pos r1 L _ small _ _ _ Row1 _ M(YNM _ _ _)Cap Fit))_).
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- intros st y;exact(YapH "cap" YEj pos st y(f_equal(fun x=>snd(fst(fst(fst(fst x)))))St)).
- intros st H;exact H.
- exact(f_equal(fun x=>snd(fst(fst(fst(fst(fst x))))))St).
- exact(reached_child _ _ _ _ _ _ R2(seq_left_run _ _ _)).
- apply N.add_le_mono_l,N.mul_le_mono_l;exact Initial. }
intros s3 Run.
pose proof(reached_child _ _ _ _ _ _ R2(seq_right_run _ _ _ _ Run))as R3;pose proof(YP _ _ _ _ Run M)as M3.
pose proof(YcrC(strlit "cap")_ s2 s3 pos Keep Cap Run)as Cap3.
rewrite E3 in R3|-*;unfold tail_cost;rewrite E3 at 1.
apply YcIY;[| |exact M3].
{ intros body ls rt Enter a b c.
pose proof(reached_child _ _ _ _ _ _ R3(bound_run _ _ _ _ _ _ _ _ _ Enter))as Rb.
destruct Enter as(vs & _ & Look & _).
assert(body=Yh guestFn_mpt_from_witness)as ->.
{ unfold lookup_code in Look;rewrite(proj1 M3)in Look.
assert(D:FLOOKUP Yi(strlit "mpt_from_witness")=Some([(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)],(Yh guestFn_mpt_from_witness,One)))by(vm_compute;reflexivity).
rewrite D in Look;destruct(andb _ _)in Look;[injection Look;congruence|discriminate Look]. }
exact(Wit _ a b c Rb M3). }
intros s4 z4 v4 Eq4 Step4 M4z.
pose proof(reached_child _ _ _ _ _ _ R3 Step4)as R4.
assert(M4:mapped s4)by(rewrite Eq4;exact M4z).
assert(Cap4:Ya s4(strlit "cap")pos)by(rewrite Eq4;apply Y7k;[discriminate|exact Cap3]).
clear Eq4 Step4 M4z. rewrite E4 in R4|-*.
apply YaIe;intros z Z Run4;cbn[zero eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ R4(seq_right_run _ _ _ _ Run4))as R5.
rewrite E5 in R5|-*.
apply(counted_seq root start _(strlit "i") (var "cap")YWX YbaY pos r3 _ L);
[exact(f_equal(fun x=>snd(fst(fst(fst x))))St)|exact small
|intros st y;exact(YapH "cap" YWX pos st y(f_equal(fun x=>snd(fst(fst x)))St))
|intros st H;exact H|exact Row3|exact R5|exact M4|apply YNM|apply Y7k;[discriminate|exact Cap4]|exact Fit|].
intros s6 _ R6 M6.
pose proof(proj2(proj2 Counts)s6 R6 M6)as(atab & apos & Atab & Aslot & Afit).
rewrite E6 in R6|-*;apply(Yacy root start);[exact R6|];intros av AV R7.
pose proof(YYq _ _ _ _ _ Atab Aslot AV)as ->.
rewrite E7 in R7|-*.
apply YaIe;intros z Z Run7;cbn[zero eval]in Z;injection Z as <-.
pose proof(reached_child _ _ _ _ _ _ R7(seq_right_run _ _ _ _ Run7))as R8.
rewrite E8 in R8|-*.
apply(counted_seq root start _(strlit "i") (var "acap")account_row YacB apos r4 e L);
[exact(f_equal(fun x=>snd(fst x))St)|exact small
|intros st y;exact(YapH "acap" account_row apos st y(f_equal snd St))
|intros st H;exact H|exact Row4|exact R8|exact M6|apply YNM|apply Y7k;[discriminate|apply YNM]|exact Afit|].
intros s9 _ R9 M9 a b c;exact(End s9 a b c R9 M9).
Qed.
End Composition.
End QdVK.

Module QdVL.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
Import extra.
Import SourceSemantics.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.
Import QeI QtV Qfb QhZ.
Import Qu1 QHX Qml.
Import QDs Qut QqF.
Import QqE QUn QBx Qpc.
Import QXV.
Import Qkz QxP.
Import QkE QLl.
Import QZH Qd3 QY.
Import QpJ QwN Qq4 QqN Qqt Qq6.
Import QM9 Qdx.
Import QvI QeS QdK QaS Qcm QbO Qcu Qax QfC Qf1 QJ Qaa QhQ Qay QbP Qaw QaP QiZ Qa5 QbL Qhp QzL QG3 Qae Qat Qio QzC QFk.
Import Qa0K.
Import QbVK Qh4 QRx QSq QQI Q6l.
Import QcRt.











Open Scope N_scope.
Local Opaque evaluate Yi.



















Local Opaque root_lookup.
Local Abbreviation replay:=(Yh guestFn_compute_state_root).
Import QcoM QdVK.
Definition low_root_calc L c za callee w:=
bind(heap_quote c callee no_marks(paying za)Ybc4) (fun d=>bind(heap_quote c callee(mslot(Yc9Z c d)) (paying za)slot_row) (fun r=>bind(heap_quote c callee no_marks(paying za)YaCV) (fun t=>
bind(heap_quote c callee(mark_at "pass" (pass_cost r L t)) (paying za)funding_tail) (fun b=>
bind(heap_quote c callee(at_mpt(fee b)) (paying za)YEj) (fun r1=>
bind(region_quote no_marks no_loops callee YWX) (fun r3=>bind(region_quote no_marks no_loops callee account_row) (fun r4=>bind(region_quote no_marks no_loops callee YacB) (fun e=>
region_quote(mark_at "cap" (heap_cap_cost r1 r3 r4 w e L c))no_loops callee replay)))))))).
Section Composition.
Context {F:Type}.
Variable root:prog 64.
Variable start:state 64 F.
Variables L C w za:N.
Variable callee:mlstring ->option N.
Hypothesis small:L<2^63.
Hypothesis Counts:YaoX root start L.
Hypothesis Env:Ykr root start callee.
Hypothesis Alloc:callee(strlit "alloc")=Some 84.
Hypothesis Min:callee(strlit "u256_to_be_min")=Some 10000.
Hypothesis Wit:Ycj root start(Yh guestFn_mpt_from_witness)w.
Hypothesis Rootp:paid C root start(Yh guestFn_mpt_root)za.
Let Paying:=YdTv root start C za Rootp.
Hypothesis Fund:forall s,reached root start mpt_in s -> mapped s ->pays C s mpt_in from_base.
Hypothesis Space:forall s,reached root start YXb s ->room s<=251658241+depth.
Lemma funded_root_paid n:low_root_calc L C za callee w=Some n ->Ycj root start replay n.
Proof.
intros Q;unfold low_root_calc in Q.
pose proof(fun p m=>Y4f root start no_marks callee p m Env(unmarked _ p))as Plain.
assert(None1:forall p q m,List.In(q,m)(marked_regions no_marks p) ->False).
{ fix rec 1;intros p q m In;destruct p;cbn[marked_regions no_marks]in In;try exact In;try exact(rec _ _ _ In);
try(apply in_app_or in In as[In|In];exact(rec _ _ _ In)).
destruct o as[[dst[[tag[key h]]|]]|];try exact In;exact(rec _ _ _ In). }
apply bind_some in Q as(d & Qd & Q);apply bind_some in Q as(r & Q0 & Q);apply bind_some in Q as(t & Qt & Q);apply bind_some in Q as(b & Qb & Q);apply bind_some in Q as(r1 & Q1 & Q).
apply bind_some in Q as(r3 & Q3 & Q);apply bind_some in Q as(r4 & Q4 & Q);apply bind_some in Q as(e & Qe & Q).
assert(Copy:paid C root start Ybc4 d)by exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qd).
assert(Slot:paid C root start slot_row r).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q0);intros q m In.
rewrite Ye8V in In;destruct In as[[= <- <-]|[]];exact(Ye8W root start C callee Env Alloc Min d Copy). }
assert(Pass:paid C root start YadL(pass_cost r L t)).
{ refine(heap_pass root start L C small Counts r t _ _);[exact Slot|exact(quote_marks C root start callee Env no_marks(paying za)Paying _ _(fun q m In=>False_ind _(None1 _ _ _ In))Qt)]. }
assert(Tail:paid C root start funding_tail b).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Qb);intros q m In.
rewrite(proj2(funding_marks(pass_cost r L t)))in In;destruct In as[[= <- <-]|[]];exact Pass. }
assert(Row1:paid C root start YEj r1).
{ refine(quote_marks C root start callee Env _(paying za)Paying _ _ _ Q1);intros q m In.
rewrite(proj1(funding_marks(fee b)))in In;destruct In as[[= <- <-]|[]];exact(funded_site root start C Fund b Tail). }
pose proof(heap_cap_paid root start L C w small Counts Wit Space r1 r3 r4 e Row1(Plain _ _ Q3) (Plain _ _ Q4) (Plain _ _ Qe))as Cap.
refine(Y4f root start _ _ replay n Env _ Q);apply Y3M;intros q m In.
rewrite(proj2(heap_root_marks 0(heap_cap_cost r1 r3 r4 w e L C)))in In;destruct In as[[= <- <-]|[]].
intros s x y k R M;exact(Cap s x y k R M).
Qed.
End Composition.
End QdVL.

Module QcRv.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QvI QQe.
Import Qa5 QtE QkF QeP Qdx.
Import QdG Qaa.

Import QQj QJ9 QQ1 QI6 QDk QJ Qaa.
Import QQI QRx QOT.
Import QSz QRR QhM Qml QLz.
Import QRX.
Import QczG.
Import Qh4 Q8C Qdf1 QdVI.
Import Qa0K QbVK QcoM QcRu.


















Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.


Local Abbreviation replay:=(Yh guestFn_compute_state_root).




Import Qau QdC QcB QhM QcAG QdVL.
Definition YcCp:N:=Eval vm_compute in match low_root_calc table_limit rate root_paid(over cached)YS4 with Some n=>n|None=>0 end.
Lemma YhaK:low_root_calc table_limit rate root_paid(over cached)YS4=Some YcCp /\dead_cost replay<=YcCp.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Eval vm_compute in YcCp.
Lemma rate_covers:witness_rate<=rate.
Proof. vm_compute;discriminate. Qed.
Local Opaque low_root_calc rate root_paid over YS4 YcCp cached.
Theorem state_root_low:phase_ok StateRoot YcCp.
Proof.
refine(Yb9 _ _ _(YaI _ _(YaI _ _ Yh1 Ydh) (YaI _ _ YbWQ(YaI _ _ cached_prices_ok(YaI _ _ YbrT(YaI _ _(funded_mpt _ rate_covers)root_heap_paid)))))).
intros input ctxt s0 k((D&Facts) & Counts & Env & Bw & Fund & Rootp)en r t j At M E Good Work.
destruct(N.eq_dec(clock en)0)as[Z|Live].
- rewrite Ybn in Work;exact(N.le_trans _ _ _(YaNp _ _ en j Z Work)(proj2 YhaK)).
- refine(funded_root_paid replay en table_limit rate YS4 root_paid(over cached)_(Counts en At _)_ _ _ _ _ _ _ _(proj1 YhaK)en r t j(reached_root _ _)M E Good Work).
+ reflexivity.
+ lia.
+ intros f ps p sh n D0 Q s1 r1 t1 i As;exact(Env f ps p sh n D0 Q s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+ vm_compute;reflexivity.
+ vm_compute;reflexivity.
+ intros s1 r1 t1 i As;exact(Bw s1 r1 t1 i(Yn _ _ _ _ _ _ At As)).
+ intros s1 As;exact(Rootp s1(Yn _ _ _ _ _ _ At As)).
+ intros s1 As M1;exact(shifted _ _ _ _(Fund s1(Yn _ _ _ _ _ _ At As)M1)).
+ intros s1 As;apply YfzU.
unfold start_setup in D;unfold Ygu in Facts;cbv zeta in Facts;destruct Facts as(M0 & Sites & _).
pose proof(Yad _ _ _ D)as B.
destruct(YhG(set_clock k s0)M0 B(YhK _(proj1 M0)Sites))as(Un & P).
exact(YfzP _ s1 0 M0 B Un P(N.le_0_l _) (Yn _ _ _ _ _ _ At As)).
Qed.
End QcRv.

Module Qbym.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).

 
 
Definition rows_cap:N:=3888119741.
Definition few(n:word 64):Prop:=w2n n<=rows_cap \/half<=w2n n.
Lemma signed_true(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)<>n2w 0 ->w2n c<w2n n /\w2n n<half.
Proof.
intros C G;apply Yv4 in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[|rewrite YcaW in G by assumption;discriminate G].
rewrite Ya9F in G by assumption;apply N.ltb_lt in G;split;assumption.
Qed.
Lemma signed_false(c n:word 64):w2n c<half ->(if word_cmp asm.Less c n then n2w 1 else n2w 0:word 64)=n2w 0 ->w2n n<=w2n c \/half<=w2n n.
Proof.
intros C G;apply YAx in G;destruct(N.lt_ge_cases(w2n n)half)as[L|H];[left|right;exact H].
rewrite Ya9F in G by assumption;apply N.ltb_ge in G;exact G.
Qed.
Lemma prefix_step(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->inside(d+k*e)%w(w2n e) ->inside d((w2n k+1)*w2n e).
Proof.
intros P Pos In;destruct P as[Z|[Lo Hi]].
- assert(Zk:w2n k=0)by nia;assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In.
- destruct(N.eq_dec(w2n k)0)as[Zk|Nk].
{ assert(Ek:(k*e)%w=n2w 0)by(unfold word_mul;rewrite Zk;reflexivity).
rewrite Ek,(proj1 WORD_ADD_0)in In;rewrite Zk;replace((0+1)*w2n e)with(w2n e)by lia;exact In. }
assert(Ek:w2n(k*e)%w=w2n k*w2n e)by(unfold word_mul;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with wrap;unfold YcQ,wrap in *;lia).
assert(Ed:w2n(d+k*e)%w=w2n d+w2n k*w2n e)by(rewrite sum_value;rewrite Ek;[reflexivity|unfold YcQ,wrap in *;lia]).
right;unfold inside in In;rewrite Ed in In;split;[exact Lo|lia].
Qed.
Definition far_price:N:=190*YjN+10000.
Lemma prefix_price(d k e:word 64):inside d(w2n k*w2n e) ->15<w2n e ->Yzk(Yjg(w2n e))*w2n k<=164*YjN /\Yjg(w2n e)<=300+20*YjN.
Proof.
intros P Pos;apply Y70 in P;unfold Yzk,step_price,Yjg,Y3t,YjN in *.
split;[|lia];assert(16*w2n k<=w2n k*w2n e)by nia.
assert(20*N.min(w2n e)31104957928*w2n k<=20*(w2n k*w2n e))by nia.
nia.
Qed.
 
Definition far_state(base:env) (m:N) (dst e Lf lo mid right:word 64) (h:N) (l:env) (_:world) (a:N):Prop:=exists i j k:word 64,
l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::(strlit "right",ValWord right)::(strlit "mid",ValWord mid)::(strlit "left",ValWord Lf)::base /\
(w2n lo<=w2n i<=w2n mid /\w2n mid<=w2n j<=w2n right) /\(w2n k+w2n mid=w2n i+w2n j /\inside dst(w2n k*w2n e)) /\a<=h+Yzk m*w2n Lf+step_price m*(w2n k-w2n Lf).
Lemma placed_one m h l a b k:a<=h+Yzk m*l+step_price m*(k-l) ->l<=k ->b<=a+m+Y3t+90 ->b<=h+Yzk m*l+step_price m*(k+1-l).
Proof. intros A L B;replace(k+1-l)with(k-l+1)by lia;rewrite N.mul_add_distr_l,N.mul_1_r;unfold step_price in *;lia. Qed.
Lemma turn_cost m h l a k:a<=h+Yzk m*l+step_price m*(k-l) ->l<=k ->a<=h+Yzk m*k.
Proof.
intros A L;assert(step_price m*(k-l)<=Yzk m*(k-l))by(apply N.mul_le_mono_r;unfold Yzk;lia).
assert(Yzk m*k=Yzk m*l+Yzk m*(k-l))by(rewrite <-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Lemma turn_done m h l a b k:a<=h+Yzk m*l+step_price m*(k-l) ->l<k ->b<=a+10 ->h<=200 ->b<=20+Yzk m*k.
Proof.
intros A L B Hh;assert(Yzk m*(k-l)=step_price m*(k-l)+200*(k-l))by(unfold Yzk;lia).
assert(Yzk m*k=Yzk m*l+Yzk m*(k-l))by(rewrite <-N.mul_add_distr_l;f_equal;lia);lia.
Qed.
Ltac far_cost:=match goal with P:inside ?d(w2n ?k*w2n ?e),Pos:15<w2n ?e |- _=>
let U:=fresh in let V:=fresh in destruct(prefix_price d k e P Pos)as[U V];
try match goal with Pd:_<=_+Yzk _*w2n ?l+step_price _*(w2n k-w2n ?l) |- _=>let Q:=fresh in assert(Q:=turn_cost _ _ _ _ _ Pd ltac:(lia));clear Pd end;unfold after in *;unfold far_price,YjN,Y3t in *;lia end.
Ltac far_placed:=match goal with |- far_state _ _ ?d ?e _ _ _ _ _((_,panSem.Val(Word(?k+_)%w))::(_,panSem.Val(Word ?j'))::(_,panSem.Val(Word ?i'))::_)_ _=>
match goal with P:inside d(w2n k*w2n e),Pos:15<w2n e,In:copied _ _,Ek:w2n k+_=_+_ |- _=>
let Q:=fresh in let U:=fresh in assert(Q:=prefix_step d k e P Pos In);assert(U:=add_one k ltac:(unfold half,wrap in *;lia));
try match i' with(?c+_)%w=>up1 c end;try match j' with(?c+_)%w=>up1 c end;
exists i',j',(k+n2w 1)%w;split;[reflexivity|split;[split;lia|split;[rewrite U;split;[lia|exact Q]|rewrite U;eapply placed_one;[eassumption|lia|unfold after,Y3t in *;lia]]]]end end.
Ltac far_round:=walk;first[solve[far_cost]|far_placed].
Ltac far_loop base m dst e L lo mid right h:=
apply(YfE(far_state base m dst e L lo mid right h));
[first[eexists _,_,_;split;[reflexivity|split;[split;split;first[assumption|lia]|split;[split;[first[assumption|lia]|assumption]|first[unfold after in *;lia|rewrite N.sub_diag,N.mul_0_r;unfold after in *;lia]]]]]
|repeat match goal with H:_<=_+Yzk m*_+step_price m*_ |- _=>clear H end;
let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in let Co:=fresh "Paid" in
intros ? ? ? (i & j & k & -> & ((? & ?) & (? & ?)) & (? & ?) & Co);unfold YFT;reduce;split;[far_cost|split]].
Theorem far_goes(n W:word 64) (src:panSem.v 64) (dst e:word 64) (kind:panSem.v 64)w:w2n n<half ->0<w2n W<=half ->15<w2n e ->
goes Ycbh 40 Ycvh(YFT n W src(ValWord dst) (ValWord e)kind)w 0(fun k=>k<=far_price) (fun _ _ k=>k<=far_price) (fun l _ k=>k<=far_price /\l=YFT n(W*n2w 2)%w(ValWord dst)src(ValWord e)kind) (fun _ _ k=>k<=far_price).
Proof.
intros Small Wide Pos.
unfold YFT,Ycbh;cbv beta iota delta[Ycvh guestFn_sort_elems Yh panLang.body].
open_step;split;[unfold far_price;numbers;lia|].
apply(YfE(fun l _ a=>exists L:word 64,l=(strlit "left",ValWord L)::YFT n W src(ValWord dst) (ValWord e)kind /\w2n L<=w2n n /\inside dst(w2n L*w2n e) /\a<=20+Yzk(Yjg(w2n e))*w2n L)).
- exists(n2w 0);split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[lia|split;[left;reflexivity|numbers;lia]]].
- intros l w1 a(L & -> & Ln & InL & Co);unfold YFT;reduce.
split;[far_cost|split;intro G].
+ less_test.
walk.
all:try solve[far_cost].
all:assert(S1:=sum_value L W ltac:(unfold half,wrap in *;lia));assert(S2:=sum_value n W ltac:(unfold half,wrap in *;lia)).
all:try assert(S3:=sum_value(L+W)%w W ltac:(clamps;unfold half,wrap in *;lia)).
all:clamps.
all:match goal with |- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
assert(O1:w2n L<w2n mid)by lia;assert(O2:w2n mid<=w2n right)by lia;assert(O3:w2n right<=w2n n)by lia;
clear S1 S2;try clear S3;far_loop(YFT n W src(ValWord dst) (ValWord e)kind) (Yjg(w2n e))dst e L L mid right(20+60)end end.
all:idtac "A".
all:try(intro G2;apply Yeee in G2;destruct G2 as[G2 G3];rewrite Ya9F in G2,G3 by(unfold half in *;lia);apply N.ltb_lt in G2,G3).
all:lazymatch goal with |- _ ->_=>intros _| |- _=>far_round end.
all:idtac "B".
all:match goal with |- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
far_loop(YFT n W src(ValWord dst) (ValWord e)kind) (Yjg(w2n e))dst e L L mid right(20+60+20)end end.
all:lazymatch goal with |- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in *;lia]|unfold half in *;lia]end.
all:idtac "C".
all:match goal with |- goes _ _ _ ?l _ _ _ _ _ _=>lazymatch l with(_::_::_::(_,panSem.Val(Word ?right))::(_,panSem.Val(Word ?mid))::_)=>
far_loop(YFT n W src(ValWord dst) (ValWord e)kind) (Yjg(w2n e))dst e L mid mid right(20+60+20+20)end end.
all:lazymatch goal with |- _<>_ ->_=>intro;less_test;far_round| |- _=>let G4:=fresh in intro G4;apply signed_false in G4;[destruct G4 as[G4|G4];[|exfalso;unfold half in *;lia]|unfold half in *;lia]end.
all:idtac "D".
all:walk.
all:first[solve[far_cost]|match goal with |- exists L0:word 64,(_,panSem.Val(Word ?r))::_=_ /\_=>exists r;split;[reflexivity|split;[assumption|]]end;
match goal with Ek:w2n ?k+_=_+_,P:inside ?d(w2n ?k*_) |- inside ?d(w2n ?r*_) /\_=>assert(Er:w2n k=w2n r)by lia;rewrite <-Er;split;[exact P|eapply turn_done;[eassumption|lia|unfold after;lia|lia]]end].
+ walk;first[far_cost|reflexivity].
Qed.
End Qbym.

Module QbFc.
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
Import Qa5 QhQ QaH Qay Qdt QT QN.
Import Qiz Qsx Qi2 QoY.
Import Qa9a QbFC Qrp Qu6 QSI QbMW QbRL QbMX QayZ.
Import Qyy QDB QE5 QpT Qb6 Qb3 QL7 QaLB QMp QJ QxP QU QaP QbB2 Qb1K QaAZ QaRD Qib QdG Qdx QQ QbLQ Qbym QAL QaRs.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Section Far.
Context {F:Type}.
Theorem widths_far(s:state 64 F)n x(src dst e:word 64)kind:mapped s ->env_is s(YFT n(YW0 x) (ValWord src) (ValWord dst) (ValWord e)kind) ->w2n n<half ->x<=64 ->15<w2n e ->
Qdx.YbV s(QaAZ.Yz5 QaAZ.YuA) (YIY far_price).
Proof.
intros M En Small Ex Pos r t k E Nt K.
set(R:=far_price).
set(inv:=fun(st:state 64 F)d=>mapped st /\exists y(a b:word 64),y<=64 /\env_is st(YFT n(YW0 y) (ValWord a) (ValWord b) (ValWord e)kind) /\d=65-y).
eapply N.le_trans with(m:=QaRD.row_cost QaAZ.YuA R(65-x));[|unfold YIY,QaRD.row_cost;nia].
eapply(YnI YI(fst QaAZ.YuA) (snd QaAZ.YuA)inv R);
[|split;[exact M|exists x,src,dst;auto]|exact E|exact Nt|exact K].
intros st d bit res u(Map & y & a & b & Bound & Env & ->)G Nz Fuel Run Good.
destruct(YewR _ _ G)as[Dw Dn].
assert(Hw:=Ycl9 st _(strlit "width")_ Env eq_refl Dw);assert(Hn:=Ycl9 st _(strlit "n")_ Env eq_refl Dn).
destruct(N.eq_dec y 64)as[->|Ne].
{ change(YW0 64)with(n2w 0:word 64)in Hw.
exfalso;apply Good;exact(YdgH(dec_clock st)u n bit res Hw Hn G Nz Run). }
destruct(YaQ YI(snd QaAZ.YuA) (dec_clock st))as(h & Hh).
assert(Map':mapped(dec_clock st))by exact Map.
assert(W0:=YNF F(dec_clock st)).
pose proof(far_goes n(YW0 y) (ValWord a)b e kind {|wm:=memory(dec_clock st);wg:=FLOOKUP(globals(dec_clock st))|} Small(Yd5e y ltac:(lia))Pos)as Step;cbv zeta in Step.
pose proof(goes_sound _ _ table_ok _ _ _ _ _ _ _ _ _ Map' Env W0 Step res u h Run Good Hh)as Out;rewrite N.add_0_l in Out.
split.
- intros h' Hh';rewrite Hh in Hh';injection Hh' as <-;destruct res as[[]|];cbn[outcome]in Out;try exact Out;try contradiction.
+ destruct Out as(l' & w' & _ & _ & Q);exact Q.
+ destruct Out as(w' & _ & Q);exact Q.
+ destruct Out as(l' & w' & _ & _ & Q & _);exact Q.
- destruct res as[[]|];cbn[outcome]in Out;try contradiction;try lia.
destruct Out as(l' & w' & E' & _ & _ & ->).
exists(65-N.succ y);split;[lia|split;[exact(YP _ _ _ _ Run Map')|]].
exists(N.succ y),b,a;split;[lia|split;[rewrite <-YdHt;exact E'|reflexivity]].
Qed.
End Far.
Lemma far_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->
loop_price(fst QaAZ.YuA) (snd QaAZ.YuA)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w
(YIY far_price).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YFT n(YW0 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YFT;cbn[assoc].
destruct(YfA x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
exact(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos).
Qed.

Definition far_sort:N:=YIY far_price+Yjg YjN+1000.
Definition sort_need(vs:list(panSem.v 64)):Prop:=match vs with[_;_;panSem.Val(Word e);_;_]=>15<w2n e|_=>True end.
Definition sort_table_full:specs:=[(strlit "heap_mark",Ygt 100);(strlit "alloc",Ygt 100);(strlit "heap_release",Ygt 100);(strlit "bal_sort_gt",Ygt Y3t);
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yjg(w2n n)|_=>0 end)copied)].
Lemma sort_table_full_ok F:@specs_ok F sort_table_full.
Proof.
unfold sort_table_full;tables;[exact(YawN F)|exact(Y2G F)|exact(Yas7 F)| |exact(YaaL F)].
refine(YyI F(strlit "bal_sort_gt")_ _ _ _ _(Ye9p(F:=F)));vm_compute;reflexivity.
Qed.
Definition loop_env(width dst src aux mark:panSem.v 64) (p n e:word 64) (kind tmp:panSem.v 64):env:=
[(strlit "width",width);(strlit "dst",dst);(strlit "src",src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)].
Ltac free_loop:=match goal with |- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(YfE(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i & j & k & ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs /\priced(fun _=>far_sort) (fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
assert(Fs:exists C,C=YIY far_price)by(eexists;reflexivity);destruct Fs as(C & EC).
assert(Hc:forall c,Yjg c<=Yjg YjN)by(intro c;unfold Yjg;lia).
unfold far_sort in Hx,Hr;rewrite <-EC in Hx,Hr.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YcZI C(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+ rewrite EC;apply far_loop_price;assumption.
+ intros h Hk;apply Hx;unfold after in *;lia.
+ eexists _,_,_;reflexivity.
+ intros l w2 b(x & y & z & ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
* walk.
match goal with |- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YfE(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L & ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
* walk;repeat match goal with H:_<=Yjg ?c |- _=>lazymatch c with YjN=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
- apply(YfE(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp /\a<=800)).
+ split;[reflexivity|unfold after;lia].
+ intros l w2 a(-> & Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
* exfalso;apply Yv4 in G;rewrite YcaW in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
* walk;repeat match goal with H:_<=Yjg ?c |- _=>lazymatch c with YjN=>fail|_=>pose proof(Hc c);revert H end end;intros.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
Qed.
Definition skeys_price:N:=Y1j+far_sort+100.
Theorem sorted_keys_spec F:spec_ok F(strlit "sorted_keys32") (priced(fun _=>skeys_price) (fun _=>key_rows)).
Proof.
eapply(body_ok F[(strlit "htab_keys",_);(strlit "sort_elems",_)]20 _ _ _(Yh guestFn_sorted_keys32));[tables;[exact(YcTI F)|exact(sort_spec F)]|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[t]|?|? ?] [|tmp[|? ?]]];try discriminate Sh;clear Sh.
unfold guestFn_sorted_keys32;walk;try solve[apply Hx;unfold skeys_price,after;lia].
- exact(eq_refl:(15?=32)=Lt).
- apply Hr;[unfold skeys_price,after;lia|assumption].
Qed.
End QbFc.

Module Qb7y.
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
Import Qa5 QhQ QaH Qay Qdt QT QN.
Import Qiz Qsx Qi2 QoY.
Import Qa9a QbFC Qrp Qu6 QSI QbMW QbRL QbMX QayZ.
Import Qyy QDB QE5 QpT Qb6 Qb3 QL7 QaLB QMp QJ QxP QU QaP QbB2 Qb1K QaAZ QaRD Qib QdG Qdx QQ QbLQ Qbym QAL QaRs.
Open Scope N_scope.
Import QbFc QbLQ.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition sort_by(vs:list(panSem.v 64)):N:=match vs with
| [_;panSem.Val(Word n);panSem.Val(Word e);_;_]=>(if w2n n<?half then N.min(YIY far_price)(YIY(YTz(Yjg(w2n e))(w2n n)))else 0)+(if w2n n<?half then Yjg(w2n n*w2n e)else 0)+1000
| _=>0 end.
Lemma near_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->
loop_price(fst QaAZ.YuA) (snd QaAZ.YuA)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w
(N.min(YIY far_price)(YIY(YTz(Yjg(w2n e))(w2n n)))).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YFT n(YW0 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YFT;cbn[assoc].
destruct(YfA x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
intros r t k E Nt K.
pose proof(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos r t k E Nt K)as A.
pose proof(Yd5f(F:=G)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En' Small ltac:(discriminate)r t k E Nt K)as B.
change(Ybhp(ValWord e))with(Yjg(w2n e))in B;exact(N.min_glb _ _ _ A B).
Qed.
Ltac free_loop:=match goal with |- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(YfE(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i & j & k & ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_sized_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs /\priced sort_by(fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
cbn[sort_by]in Hx,Hr.
assert(Hc:Yjg(w2n(n*e)%w)<=Yjg(w2n n*w2n e)).
{ assert(w2n(n*e)%w<=w2n n*w2n e)by(rewrite <-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.Div0.mod_le);unfold Yjg;lia. }
set(L0:=if w2n n<?half then _ else 0)in Hx,Hr;set(Cp:=Yjg(w2n n*w2n e))in *.
assert(EC:w2n n<half ->L0=N.min(YIY far_price)(YIY(YTz(Yjg(w2n e))(w2n n))))by(intro Sm;unfold L0;rewrite(proj2(N.ltb_lt _ _)Sm);reflexivity).
set(C1:=if w2n n<?half then Cp else 0)in Hx,Hr.
assert(CS:w2n n<half ->C1=Cp)by(intro S;unfold C1;rewrite(proj2(N.ltb_lt _ _)S);reflexivity).
clearbody L0 Cp C1.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- specialize(CS Small);subst C1;apply(YcZI L0(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+ rewrite(EC Small);apply near_loop_price;assumption.
+ intros h Hk;apply Hx;unfold after in *;lia.
+ eexists _,_,_;reflexivity.
+ intros l w2 b(x & y & z & ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
* walk.
match goal with |- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YfE(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L & ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
* walk;repeat match goal with H:_<=Yjg(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
- apply(YfE(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp /\a<=800)).
+ split;[reflexivity|unfold after;lia].
+ intros l w2 a(-> & Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
* exfalso;apply Yv4 in G;rewrite YcaW in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
* walk.
all:try solve[first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia].
all:assert(Same:bool_decide(p=p)=true)by(apply bool_decide_spec;reflexivity).
all:match goal with H:context[word_cmp NotEqual ?px ?px] |- _=>cbn[word_cmp]in H;rewrite Same in H;exact(False_rect _(H eq_refl))end.
Qed.
Lemma sort_by_far vs:sort_by vs<=far_sort.
Proof.
destruct vs as[|p[|[[n]|?|? ?] [|[[e]|?|? ?] [|kd[|tm[|? ?]]]]]];try(unfold sort_by;apply N.le_0_l);cbn[sort_by].
unfold far_sort;assert(Yjg(w2n n*w2n e)<=Yjg YjN)by(unfold Yjg;lia).
destruct(_<?_);lia.
Qed.
 
Lemma sort_by_forty p n kd tm:sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=60000+300000*w2n n /\(half<=w2n n ->sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=1000).
Proof.
unfold panSem.ValWord;cbn[sort_by];change(w2n(n2w 40:word 64))with 40.
assert(C40:Yjg 40=1100)by(vm_compute;reflexivity).
assert(Cn:Yjg(w2n n*40)<=300+800*w2n n)by(unfold Yjg;lia).
split;[|intro Big;rewrite(proj2(N.ltb_ge _ _)Big);assert(Yjg(w2n n*40)<=Yjg YjN)by(unfold Yjg;lia);lia].
destruct(_<?_);[|lia];rewrite C40.
assert(W:YIY(YTz 1100(w2n n))<=50000+240000*w2n n).
{ unfold YIY,QaRD.row_cost,YTz,Yzk,step_price,Y3t.
assert(S:YI(QaAZ.Yz5 QaAZ.YuA)<=20)by(vm_compute;discriminate).
generalize dependent(YI(QaAZ.Yz5 QaAZ.YuA));intros c S;lia. }
lia.
Qed.
End Qb7y.

Module QbMs.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK.
Import Qaa QJ Qb7y Qbmv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=1000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=2200000000000000.
Definition account_cap:N:=account_base+account_rate*(YcQ+10000).
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<YcQ /\1<=w2n c /\w2n d+w2n c<=YcQ+50 /\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=384768330220924.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma sort_by_far_cost vs:sort_by vs<=far_sort_cost.
Proof. rewrite <-far_sort_literal;apply sort_by_far. Qed.
Lemma copy_affine n:Yjg n<=300+20*n.
Proof. unfold Yjg;lia. Qed.
Lemma string_affine n:Yr3 n<=800+20*n.
Proof. unfold Yr3;lia. Qed.
Lemma string_cap n:Yr3 n<=800+20*31104957928.
Proof. unfold Yr3,YjN;lia. Qed.
Import QbIx.
Definition read_limit:N:=3495251.
 
Definition member_spec:spec:=fun _ w kx kr=>(forall k,k<=get_price ->kx k) /\forall v w' k,k<=YaO1 ->kr v w' k.
Definition quick_members {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start(Yh guestFn_htab_has)s ->
evaluate(Yh guestFn_htab_has,s)=(Some(panSem.Return v),t) ->source_work YI(Yh guestFn_htab_has)s=Some k ->k<=YaO1.
Lemma member_spec_ok F root(start:state 64 F):quick_members root start ->Qa6f.spec_ok root start(strlit "htab_has")member_spec.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh(X & Y)r t k E Nt K.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_has"))=Some(Yh guestFn_htab_has))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(YdzO F ps _ sh Eq s w vs(fun k0=>k0<=get_price)(fun _ _ k0=>k0<=get_price)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1 & Wt & Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition local_rows:=YcWc read_limit.

Definition read_fee:N:=1255862677210.
Lemma get_low F:@Qi2.spec_ok F(strlit "htab_get") (Ygt read_fee).
Proof.
assert(D:exists ps sh,FLOOKUP Yi(strlit "htab_get")=Some(ps,(Yh guestFn_htab_get,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps & sh & D);eapply YyI;[exact D|].
exact(@QaJ5.YN6 F _ _ _ _ _ D Q1c.Ydxw).
Qed.
Definition Ycn3:spec:=fun _ w kx kr=>(forall k,k<=read_fee ->kx k) /\forall v w' k,k<=1000000000 ->kr v w' k.
Definition Yc3n {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start(Yh guestFn_htab_get)s ->
evaluate(Yh guestFn_htab_get,s)=(Some(panSem.Return v),t) ->source_work YI(Yh guestFn_htab_get)s=Some k ->k<=1000000000.
Lemma YiVV F root(start:state 64 F):Yc3n root start ->Qa6f.spec_ok root start(strlit "htab_get")Ycn3.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh(X & Y)r t k E Nt K.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_get"))=Some(Yh guestFn_htab_get))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(get_low F ps _ sh Eq s w vs(fun k0=>k0<=read_fee)(fun _ _ k0=>k0<=read_fee)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1 & Wt & Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yr3(w2n n)|_=>0 end)YNy);
(strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YHE vs)v));
(strlit "rlp_put_u256",priced(fun _=>YaxB) (fun vs v=>written 1 41(YHE vs)v));
(strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YGV 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YHE vs)v));
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yjg(w2n n)|_=>0 end)copied);
(strlit "heap_mark",Ygt 100);(strlit "heap_release",Ygt 100);
(strlit "sorted_keys32",priced(fun _=>skeys_price) (fun _=>key_rows));
(strlit "htab_keys",priced(fun _=>Y1j) (fun _=>local_rows));
(strlit "htab_get",Ycn3);(strlit "htab_has",member_spec);
(strlit "u256_from_be",priced YXE(fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced sort_by(fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F root(start:state 64 F):
Ybj9 root start(Yh guestFn_htab_keys)local_rows ->quick_members root start ->Yc3n root start ->
Qa6f.specs_ok root start encode_table.
Proof.
intros R Quick Gets;unfold encode_table;repeat refine(Qa6f.specs_cons root start _ _ _ _ _).
all:try exact(Qa6f.specs_nil root start).
all:try exact(Ye8q root start _ R).
all:try exact(member_spec_ok F root start Quick).
all:try exact(YiVV F root start Gets).
all:refine(Qa6f.lift_spec root start _ _ _).
exact(YaGX F). exact(YbYn F). exact(YcwT F). exact(Ybt3 F). exact(Ybej F). exact(YaaL F).
exact(YawN F). exact(Yas7 F). exact(sorted_keys_spec F). exact(YbZC F). exact(sort_sized_spec F).
Qed.
 
Definition near(x:word 64):Prop:=w2n x<=YcQ+100.
Lemma small_add(x:word 64)k:w2n x<=YcQ+1000 ->k<=1000 ->w2n(x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite Y1m;unfold wrap,YcQ in *;lia. Qed.
Lemma cursor_add(x y:word 64):w2n x<=YcQ+1000 ->w2n y<=YcQ+1000 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,YcQ in *;lia. Qed.
 
Lemma close_list(b c h:word 64):w2n b<YcQ ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=YcQ+1000 ->
let l:=(c-(b+n2w 9))%w in inside(b+h)%w(w2n l) ->
w2n l=w2n c-w2n b-9 /\w2n(b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n(b+(h+l))%w<=YcQ+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold YcQ in *;lia)ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9)by(unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n(b+h)%w=w2n b+w2n h)by(apply cursor_add;unfold YcQ in *;lia).
assert(Es:w2n(h+l)%w=w2n h+w2n l)by(apply cursor_add;unfold YcQ in *;lia).
assert(Et:w2n(b+(h+l))%w=w2n b+(w2n h+w2n l))by(rewrite <-Es;apply sum_value;rewrite Es;unfold wrap,YcQ in *;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as[Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b)].
Proof.
intro H;destruct v as[?|l|? ?];try discriminate H;cbn[shape_of]in H;injection H as H.
destruct l as[|x[|y[|? ?]]];try discriminate H;cbn[List.map MAP]in H;injection H as Hx Hy.
destruct x as[[a]|?|? ?];try discriminate Hx;destruct y as[[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with
| H:shape_of ?v=Comb[One;One] |- _=>is_var v;apply pair_shape in H;destruct H as(? & ? & ->)
| H:local_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as[|?l|];try contradiction
| H:local_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(w2n b<=read_limit)in H
| H:key_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as[|?l|];try contradiction
| H:key_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(few b)in H end.
Ltac picked:=match goal with |- context[EL 0(?x::?l)]=>change(EL 0(x::l))with x;cbv beta iota| |- context[EL 1(?x::?y::?l)]=>change(EL 1(x::y::l))with y;cbv beta iota end.
Ltac wstep:=first[exact I|picked|match goal with |- member_spec _ _ _ _=>unfold member_spec;cbv beta iota end|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=388768330221024.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with
| H:written _ _ _ ?v |- _=>is_var v;unfold written,YHE in H;destruct H as(? & _)
| H:written _ _ _ _ |- _=>unfold written,YHE,YGV,panSem.ValWord in H;destruct H as(? & ? & ?)
| H:YGV _ _ _ |- _=>unfold YGV,panSem.ValWord in H;destruct H as(? & ?)
| H:YNy _ _ |- _=>unfold YNy in H;destruct H as(? & ? & ? & ? & ?)
| H:_<=Yr3 ?x |- _=>pose proof(N.le_trans _ _ _ H(string_cap x));apply(fun G=>N.le_trans _ _ _ G(string_affine x))in H
| H:_<=sort_by ?x |- _=>apply(fun G=>N.le_trans _ _ _ G(sort_by_far_cost x))in H
| H:_<=Yjg ?x |- _=>apply(fun G=>N.le_trans _ _ _ G(copy_affine x))in H end.
Ltac numerals:=rewrite ?skeys_literal in *;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,YaxB,get_price,read_fee,Y1j,far_sort_cost,YcQ in *.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:Yr3(w2n(n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:YXE[x;ValWord(n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
 
Fixpoint whiles(p:prog 64):list(prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[]end.
Definition loop_at k p:=nth k(whiles p)panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k(Yh guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta[account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account Yh panLang.body].
Ltac sums:=repeat match goal with
| |- context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)by(sums;unfold YcQ in *;lia)
| |- context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)by(sums;unfold YcQ in *;lia)end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n(?c-(?b+n2w 9))%w |- _=>
let E:=fresh "Lp" in assert(E:w2n(c-(b+n2w 9))%w=w2n c-(w2n b+9))by(rewrite sub_value;sums;lia);rewrite E in H;clear E;
try match c with(_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_)by(sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in
destruct(close_list b c h ltac:(assumption)ltac:(lia)ltac:(sums;lia)ltac:(sums;unfold YcQ in *;lia)In)as(L1 & L2 & L3);
try match c with(_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_)by(sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with
| H:w2n(?x+n2w ?k)%w<_ |- _=>rewrite(small_add x k)in H by(sums;unfold YcQ in *;lia)
| H:w2n(?x+?y)%w<_ |- _=>rewrite(cursor_add x y)in H by(sums;unfold YcQ in *;lia)end.
Ltac norm_sum:=repeat match goal with H:?A<=YcQ+_ |- _=>match A with
| context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)in H by(sums;unfold YcQ in *;lia)
| context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)in H by(sums;unfold YcQ in *;lia)end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_ |- _=>unfold copied in In;closing b c h In;clear In end;
match goal with N:w2n ?x=_+_+_,T:w2n ?x<=YcQ+9 |- _=>generalize dependent x;intros end;try payload.
End QbMs.

Module QdVM.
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
Import Qa5 QhQ QaH Qay Qdt QT QN.
Import Qiz Qsx Qi2 QoY.
Import Qa9a QbFC Qrp Qu6 QSI QbMW QbRL QbMX QayZ.
Import Qyy QDB QE5 QpT Qb6 Qb3 QL7 QaLB QMp QJ QxP QU QaP QbB2 Qb1K QaAZ QaRD Qib QdG Qdx QQ QbLQ QaFc QAL QaRs.
Open Scope N_scope.
Import Qa4U QbLQ.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition sort_by(vs:list(panSem.v 64)):N:=match vs with
| [_;panSem.Val(Word n);panSem.Val(Word e);_;_]=>(if w2n n<?half then N.min(YIY far_price)(YIY(YTz(Yjg(w2n e))(w2n n)))else 0)+Yjg(w2n n*w2n e)+1000
| _=>0 end.
Lemma near_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->0<w2n e ->
loop_price(fst QaAZ.YuA) (snd QaAZ.YuA)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w
(N.min(YIY far_price)(YIY(YTz(Yjg(w2n e))(w2n n)))).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YFT n(YW0 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YFT;cbn[assoc].
destruct(YfA x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
intros r t k E Nt K.
pose proof(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos r t k E Nt K)as A.
pose proof(Yd5f(F:=G)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En' Small ltac:(discriminate)r t k E Nt K)as B.
change(Ybhp(ValWord e))with(Yjg(w2n e))in B;exact(N.min_glb _ _ _ A B).
Qed.
Ltac free_loop:=match goal with |- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(YfE(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i & j & k & ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_sized_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs /\priced sort_by(fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
cbn[sort_by]in Hx,Hr.
assert(Hc:Yjg(w2n(n*e)%w)<=Yjg(w2n n*w2n e)).
{ assert(w2n(n*e)%w<=w2n n*w2n e)by(rewrite <-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.Div0.mod_le);unfold Yjg;lia. }
set(L0:=if w2n n<?half then _ else 0)in Hx,Hr;set(Cp:=Yjg(w2n n*w2n e))in *.
assert(EC:w2n n<half ->L0=N.min(YIY far_price)(YIY(YTz(Yjg(w2n e))(w2n n))))by(intro Sm;unfold L0;rewrite(proj2(N.ltb_lt _ _)Sm);reflexivity).
clearbody L0 Cp.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YcZI L0(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+ rewrite(EC Small);apply near_loop_price;assumption.
+ intros h Hk;apply Hx;unfold after in *;lia.
+ eexists _,_,_;reflexivity.
+ intros l w2 b(x & y & z & ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
* walk.
match goal with |- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YfE(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L & ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
* walk;repeat match goal with H:_<=Yjg(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
- apply(YfE(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp /\a<=800)).
+ split;[reflexivity|unfold after;lia].
+ intros l w2 a(-> & Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
* exfalso;apply Yv4 in G;rewrite YcaW in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
* walk;repeat match goal with H:_<=Yjg(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
Qed.
Lemma sort_by_far vs:sort_by vs<=far_sort.
Proof.
destruct vs as[|p[|[[n]|?|? ?] [|[[e]|?|? ?] [|kd[|tm[|? ?]]]]]];try(unfold sort_by;apply N.le_0_l);cbn[sort_by].
unfold far_sort;assert(Yjg(w2n n*w2n e)<=Yjg YjN)by(unfold Yjg;lia).
destruct(_<?_);lia.
Qed.
 
Lemma sort_by_forty p n kd tm:sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=60000+300000*w2n n /\(half<=w2n n ->sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=Yjg YjN+1000).
Proof.
unfold panSem.ValWord;cbn[sort_by];change(w2n(n2w 40:word 64))with 40.
assert(C40:Yjg 40=1100)by(vm_compute;reflexivity).
assert(Cn:Yjg(w2n n*40)<=300+800*w2n n)by(unfold Yjg;lia).
split;[|intro Big;rewrite(proj2(N.ltb_ge _ _)Big);assert(Yjg(w2n n*40)<=Yjg YjN)by(unfold Yjg;lia);lia].
destruct(_<?_);[|lia];rewrite C40.
assert(W:YIY(YTz 1100(w2n n))<=50000+240000*w2n n).
{ unfold YIY,QaRD.row_cost,YTz,Yzk,step_price,Y3t.
assert(S:YI(QaAZ.Yz5 QaAZ.YuA)<=20)by(vm_compute;discriminate).
generalize dependent(YI(QaAZ.Yz5 QaAZ.YuA));intros c S;lia. }
lia.
Qed.
End QdVM.

Module QcoN.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K Qbhd.
Import QaVI Qb6y.
Import finite_map alist.
Import Qa6c Qbhd Qa7L Qav0 Qae Qag5.
Import QdVM.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Import Qa0E QbMs.
Definition account_spec:spec:=fun vs w kx kr=>(forall k,k<=account_base+account_rate*(YcQ+10000-w2n(YHE vs+n2w 9)%w) ->kx k) /\forall v w' k,account_out(YHE vs)v k ->kr v w' k.
Definition YeNM:N:=4852995536578124.
Lemma YjXa:Qa4U.far_sort=YeNM.
Proof. reflexivity. Qed.
Definition account_turn:N:=2210000000000000.
Definition count_table:specs:=(strlit "bal_encode_account",account_spec)::Qa0E.count_table.
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(0?=40)=Lt)|exact(eq_refl:(0?=32)=Lt)|exact(eq_refl:(0?=24)=Lt)|exact(eq_refl:(0?=16)=Lt)]end.
Ltac opened_specs:=match goal with |- alloc_keeps _ _ _ _=>unfold alloc_keeps;cbv beta iota | |- YbI3 _ _ _ _=>unfold YbI3;cbv beta iota end.
Ltac wstep:=first[exact I|opened_specs|picked|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac lwalk:=repeat first[third|match goal with |- Ybgm _ _ _ _=>unfold Ybgm;cbv beta iota | |- account_spec _ _ _ _=>unfold account_spec,YHE;cbv beta iota end|progress intros|titem|wstep].
Theorem slot_sizes_few n t(ad m:panSem.v 64)total(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "j",ValWord j)::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs)w k) ->
goes count_table(Nat.add 20 n) (inner 0(list_loop 2)) ((strlit "j",ValWord(n2w 0))::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::YvV va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 w0 a0=>w0=w /\exists j total':word 64,l0=(strlit "j",ValWord j)::(strlit "scap",ValWord(YgV w(t+n2w 24)%w))::(strlit "sc",ValWord t)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs /\
inside(YgV w(t+n2w 48)%w) (w2n j*w2n(n2w 8:word 64)) /\a0<=h+400*w2n j)).
- split;[reflexivity|eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[left;reflexivity|lia]]].
- intros l0 w2 a0(-> & j & total' & -> & In & Co);unfold count_table,Qa0E.count_table,list_table,YvV;reduce.
pose proof(YchP _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(QaFc.signed_true j _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Ei:=YahY j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:YaKz _ _ _ |- _=>destruct R as[R|R];[exfalso;lia|apply YcpM in R;pose proof(YbKA _ _ _ In R)as In']end.
all:first[reflexivity|eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
Theorem code_sizes_few n cp cnt(cl scap sc ad m:panSem.v 64)total j0(va vt vr vi vc vs:panSem.v 64)w a(kx:N ->Prop)kb kn kr h:a<=h ->
(forall k,k<=h+400*(rows_cap+1) ->kx k) ->
(forall j total' w' k,k<=h+10+400*(rows_cap+1) ->kn((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs)w' k) ->w2n j0=0 ->
goes count_table(Nat.add 20 n) (inner 1(list_loop 2)) ((strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j0)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total)::YvV va vt vr vi vc vs)w a kx kb kn kr.
Proof.
intros Ha Hx Hn J0;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists j total':word 64,l0=(strlit "cp",ValWord cp)::(strlit "cn",ValWord cnt)::(strlit "cl",cl)::(strlit "j",ValWord j)::(strlit "scap",scap)::(strlit "sc",sc)::(strlit "ad",ad)::(strlit "m",m)::(strlit "total",ValWord total')::YvV va vt vr vi vc vs /\
laid(cp+n2w 16)%w(w2n j) /\a0<=h+400*w2n j)).
- eexists _,_;split;[reflexivity|rewrite J0;split;[left;reflexivity|lia]].
- intros l0 w2 a0(j & total' & -> & In & Co);unfold count_table,Qa0E.count_table,list_table,YvV;reduce.
pose proof(YdCE _ _ In)as Rj.
split;[apply Hx;unfold after,rows_cap in *;lia|split;intro G].
+ destruct(QaFc.signed_true j _ ltac:(unfold rows_cap,half in *;lia)G)as[G1 G2].
assert(Ei:=YahY j ltac:(unfold rows_cap,half in *;lia)).
lwalk;try solve[apply Hx;unfold after,rows_cap in *;lia].
all:match goal with R:ordinaryDomain(?c+(_+_))%w |- _=>rewrite YduW in R;pose proof(YdCF _ _ In ltac:(unfold rows_cap in *;lia)R)as In' end.
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact In'|unfold after,rows_cap in *;lia]].
+ apply Hn;unfold after,rows_cap in *;lia.
Qed.
Definition YNl:N:=1966078.
Theorem sizes_few n x y total vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=YNl ->a<=h ->
(forall k,k<=h+YCW*(YNl+1) ->kx k) ->
(forall i total' w' k,k<=h+10+YCW*YNl ->kn((strlit "total",ValWord total')::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 2) ((strlit "total",ValWord total)::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i total':word 64,l0=(strlit "total",ValWord total')::YvV(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs /\w2n i<=YNl /\a0<=h+YCW*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold YNl;split;lia].
- intros l0 w2 a0(i & total' & -> & Ir & Co);unfold count_table,Qa0E.count_table,list_table,YvV;reduce.
split;[apply Hx;unfold after,YCW,YNl,rows_cap in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QaFc.signed_true i _ ltac:(unfold YNl,rows_cap,half in *;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=YNl)by lia.
assert(Ei:=YahY i ltac:(unfold YNl,rows_cap,half in *;lia)).
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,YNl,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply slot_sizes_few with(h:=a1);[lia|intros k9 Hk;apply Hx;unfold after,YCW,YNl,rows_cap,get_price in *;lia|]end.
intros j t2 k9 Ck;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,YNl,rows_cap,get_price in *;lia].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply code_sizes_few with(h:=a1);[lia|intros k8 Hk;apply Hx;unfold after,YCW,YNl,rows_cap,get_price in *;lia| |reflexivity]end.
intros j3 t3 w3 k8 Ck3;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;unfold after,YCW,YNl,rows_cap,get_price in *;lia].
eexists _,_;split;[reflexivity|rewrite Ei;unfold after,YCW,get_price,YNl,rows_cap in *;split;lia].
+ apply Hn;unfold after,YCW,YNl,rows_cap in *;lia.
Qed.
Definition few_encode_cap:N:=account_turn*YNl+account_cap+10000000000000.
Theorem encode_few n x y total buf p0 vt vr vc vs w a(kx:N ->Prop)kb kn kr h:w2n y<=YNl ->a<=h ->
(forall k,k<=h+few_encode_cap ->kx k) ->
(forall i p w' k,k<=h+few_encode_cap ->kn(YafP p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs)w' k) ->
goes count_table(Nat.add 60 n) (list_loop 3) (YafP p0 buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord(n2w 0))vc vs)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_list;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i p:word 64,l0=YafP p buf total(panSem.RStruct[ValWord x;ValWord y])vt vr(ValWord i)vc vs /\w2n i<=YNl /\
(p=p0 \/w2n p0<=w2n p<=YcQ+50) /\a0<=h+account_turn*w2n i+account_rate*(w2n p-w2n p0))).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;[unfold YNl;lia|split;[left;reflexivity|lia]]].
- intros l0 w2 a0(i & p & -> & Ir & Pp & Co);unfold count_table,Qa0E.count_table,list_table,YafP,YvV;reduce.
assert(Gap:w2n p-w2n p0<=YcQ+50)by(destruct Pp as[->|?];lia).
assert(Left:w2n p-w2n p0+(YcQ+10000-w2n(p+n2w 9)%w)<=YcQ+10000).
{ destruct Pp as[->|Pp];[lia|rewrite small_add by lia;lia]. }
assert(Turn:account_turn*w2n i<=account_turn*YNl)by(apply N.mul_le_mono_l;exact Ir).
split;[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word x);panSem.Val(Word y)])with(panSem.Val(Word y))in G;cbv beta iota in G.
destruct(QaFc.signed_true i _ ltac:(unfold YNl,rows_cap,half in *;lia)G)as[G1 G2].
assert(Ir2:w2n i+1<=YNl)by lia.
assert(Ei:=YahY i ltac:(unfold YNl,rows_cap,half in *;lia)).
lwalk.
all:repeat match goal with O:account_out _ ?v _ |- _=>unfold account_out,YHE in O;first[is_var v;destruct v as[[?]|?|? ?];try contradiction|destruct O as(? & ? & ? & ?)]end.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcQ in *;lia].
all:lwalk.
all:try solve[apply Hx;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,get_price,YcQ in *;lia].
all:eexists _,_;split;[reflexivity|rewrite Ei;split;[exact Ir2|]].
all:rewrite cursor_add by(unfold YcQ in *;lia);split;[right;destruct Pp as[->|?];lia|].
all:unfold after,account_turn,account_base,account_rate,slot_rate,get_price,YcQ in *;destruct Pp as[->|?];lia.
+ apply Hn;unfold after,few_encode_cap,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia.
Qed.
Definition few_tail_cap:N:=few_encode_cap+YCW*(YNl+1)+2*YeNM+10*Y1j.
Ltac few_sums:=unfold few_tail_cap,few_encode_cap,after,YeNM,YCW,YNl,rows_cap,get_price,Y1j,account_turn,account_cap,account_base,account_rate,slot_rate,YcQ in *;lia.
Theorem tail_few ar i cap sr w(kx:N ->Prop):(forall t:word 64,wg w(strlit "bal_accounts")=Some(ValWord t) ->w2n(YgV w(t+n2w 24)%w)<=YNl) ->
(forall k,k<=few_tail_cap ->kx k) ->
goes count_table 150 YPs[(strlit "ar",ar);(strlit "i",i);(strlit "cap",cap);(strlit "sr",sr)]w 0 kx(fun _ _=>kx) (fun _ _=>kx) (fun _ _=>kx).
Proof.
intros Count Hx;unfold count_table,Qa0E.count_table,list_table;rewrite ?YjXa.
cbv beta iota zeta delta[YPs guestFn_build_block_access_list_rlp Yh panLang.body].
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
all:try needs.
match goal with A:forall a,YgV ?v a=YgV w a,B:forall x,Yic x(strlit "heap_ptr")=false ->wg ?v x=wg w x,G:wg ?v(strlit "bal_accounts")=Some(panSem.Val(Word ?t)) |- _=>
assert(Few:w2n(YgV v(t+n2w 24)%w)<=YNl)by(rewrite A;apply Count;rewrite <-(B(strlit "bal_accounts")eq_refl);exact G)end.
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply sizes_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iA tA wA kA CA;unfold YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
match goal with |- goes _ _ _ _ _ ?a1 _ _ _ _=>eapply encode_few with(h:=a1);[assumption|lia|let H:=fresh in intros ? H;apply Hx;few_sums|]end.
intros iB pB wB kB CB;unfold YafP,YvV,panSem.ValWord;cbv beta iota.
repeat first[titem|opened|wstep].
all:try solve[apply Hx;few_sums].
Qed.

Eval vm_compute in few_tail_cap.
End QcoN.

Module Qdf3.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Import Qbx0 Qcm QbO Qcu Qax QfC Qf1 QT.


Import QbBk QaRq QbEC QKS Qah QJ Qbbj.



Import Qyy QDB QE5 QaLB Qbym QaRs QAL QbFc QaVK Qa6c Qa7K Qbhd Qa7L.
Import Qag5 Qu6 Qrp Qb3 Qay QaH QdG.

Local Opaque source_work.
Local Abbreviation YbV:=(Qdx.YbV).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import Qc4 Qx1 Qco QfL Qav0 QbiV Qbfi Qa0E.
Local Definition sourceBase:N:=2701131776.
Import Qbms QbIx QbQU QbMs QcoN.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,
reached YPs s(Yh guestFn_bal_encode_account)en ->
Ybj9(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows /\
quick_members(Yh guestFn_bal_encode_account)en /\ Yc3n(Yh guestFn_bal_encode_account)en.
Lemma directory_pairs {F}(s:state 64 F)hp tab segs recs zones:mapped s ->YcF s hp tab segs recs zones ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YWW s tab YNl.
Proof.
intros M(_ & Name & _ & _ & Index & _);split;[exact Name|].
destruct Index as[(ks & ns & ord & half & Lay & _)|((ks & ns & ord & half & pos & nx & _ & Ready & Range & Twice & _) & _)].
- exists(n2w 0);split;[apply Lay|vm_compute;discriminate].
- destruct Ready as((Lay & _) & _);exists pos;split;[apply Lay|].
pose proof(YbJc _ _ _ _ _ _ _ _ _ M Lay)as(L & _).
change(2*half<=3932157)in L;unfold YNl;lia.
Qed.
Lemma cataloged_pairs {F}(X Y:word 64->N->Prop)(u:state 64 F)hp acc R out s:cataloging X Y u hp acc R out s ->
exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YWW s tab YNl.
Proof. intros(M & _ & (h & rows & Q & parts & records & zones & _ & _ & (Dir & _)) & _);exists acc;exact(directory_pairs s h acc parts records zones M Dir). Qed.

Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->
Qa6f.spec_ok YPs s(strlit "bal_encode_account")QcoN.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->Qa6f.specs_ok YPs s count_table.
Proof. intros A;refine(Qa6f.specs_cons _ _ _ _ _(Accounts s A)_).
exact(Qa6f.YeE9 _ _ _(Qa0E.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YWW s tab YNl) ->
YbV s YPs few_tail_cap.
Proof.
intros Cap M(tab & Name & pos & Slot & Le).
destruct(YbAP F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs & L & En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QbQU.goes_work YPs s count_table 150 YPs s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm & Wg);destruct Slot as(_ & Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite <-Wg,Name in G;injection G as <-.
unfold YgV;rewrite <-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
Yrc X en hp acc rows R out Q ->YCv X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
Yj en bs 8=Word(Yv r8) ->Yj en bs 24=Word(Yv r24) ->
Yay en hp r8 ->Yay en hp r24 ->Yas r8=20 ->Yas r24=52 ->
(forall b n,YV r8 b n ->X b n /\Y b n) ->(forall b n,YV r24 b n ->X b n /\Y b n) ->
Yj en(Yv r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yv r24)24=Word c24 ->w2n c24<=scan_limit ->
YbV en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QaGL.Ybm0 in *;unfold QaGL.first_part in *.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply Ydfm.
apply Y7z;intros sr E1.
pose proof(QaGL.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yv r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QaGL.one_shape _ _ _ E1)))as At1.
apply Y7z;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QaGL.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yv r24)24)=ValWord c24);refine(YaWN _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y7z;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as <-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in *.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YY9 X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yv r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply Ys3;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(YbDK X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_ & _ & CBs & _).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QaGL.YbPv in *;apply Y7z;intros ar E5.
pose proof(QaGL.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YA.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx & _).
change(w2n(n2w 88:word 64))with 88 in *;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yv r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QaGL.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yv r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YV r8(Yv r8)88)by(unfold YV,YJE,Ytq;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YA.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx & _).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in *.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YY9 X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yv r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yv r8)24=Word c8)by exact Head.
clearbody s5;apply Ys3;[apply Ybbv|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply Ys3;[apply Ybbv|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YIl _ _ _ _ A6)as(c6 & E6 & ->);destruct(YIl _ _ _ _ A7)as(c7 & E7 & ->).
pose proof(YaWN _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as <-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in *.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YY9 X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yv r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply Ys3;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(YbDL X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite Ydcs;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.

End Priced.
Eval vm_compute in few_scanned_cap.
End Qdf3.

Module QdVN.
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
Import Qa5 QhQ QaH Qay Qdt QT QN.
Import Qiz Qsx Qi2 QoY.
Import Qa9a QbFC Qrp Qu6 QSI QbMW QbRL QbMX QayZ.
Import Qyy QDB QE5 QpT Qb6 Qb3 QL7 QaLB QMp QJ QxP QU QaP QbB2 Qb1K QaAZ QaRD Qib QdG Qdx QQ QbLQ Qbym QAL QaRs.
Open Scope N_scope.
Import QbFc QbLQ.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition sort_by(vs:list(panSem.v 64)):N:=match vs with
| [_;panSem.Val(Word n);panSem.Val(Word e);_;_]=>(if w2n n<?half then N.min(YIY far_price)(YIY(YTz(Yjg(w2n e))(w2n n)))else 0)+Yjg(w2n n*w2n e)+1000
| _=>0 end.
Lemma near_loop_price n(p src dst e:word 64)kind tmp aux mark w:w2n n<half ->15<w2n e ->
loop_price(fst QaAZ.YuA) (snd QaAZ.YuA)
[(strlit "width",ValWord(n2w 1));(strlit "dst",ValWord dst);(strlit "src",ValWord src);(strlit "aux",aux);(strlit "mark",mark);(strlit "p",ValWord p);(strlit "n",ValWord n);(strlit "esz",ValWord e);(strlit "kind",kind);(strlit "tmp",tmp)]w
(N.min(YIY far_price)(YIY(YTz(Yjg(w2n e))(w2n n)))).
Proof.
intros Small Pos G s M En _.
assert(En':env_is s(YFT n(YW0 0) (ValWord src) (ValWord dst) (ValWord e)kind)).
{ refine(fun x v u A U=>En x v u _ U);revert A;unfold YFT;cbn[assoc].
destruct(YfA x(strlit "width"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "n"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "src"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "dst"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "esz"))as[->|];[exact(fun H=>H)|].
destruct(YfA x(strlit "kind"))as[->|];[exact(fun H=>H)|discriminate]. }
intros r t k E Nt K.
pose proof(widths_far(F:=G)s n 0 src dst e kind M En' Small ltac:(discriminate)Pos r t k E Nt K)as A.
pose proof(Yd5f(F:=G)s n 0(ValWord src) (ValWord dst) (ValWord e)kind M En' Small ltac:(discriminate)r t k E Nt K)as B.
change(Ybhp(ValWord e))with(Yjg(w2n e))in B;exact(N.min_glb _ _ _ A B).
Qed.
Ltac free_loop:=match goal with |- goes _ _ _(_::_::_::?base)_ _ _ _ _ _=>apply(YfE(fun l _ _=>exists i j k,l=(strlit "k",ValWord k)::(strlit "j",ValWord j)::(strlit "i",ValWord i)::base));
[eexists _,_,_;reflexivity|let i:=fresh "i" in let j:=fresh "j" in let k:=fresh "k" in intros ? ? ? (i & j & k & ->);reduce;split;[exact I|split;intro]]end.
Theorem sort_sized_spec F:spec_ok F(strlit "sort_elems") (fun vs w kx kr=>sort_need vs /\priced sort_by(fun _ _=>True)vs w kx kr).
Proof.
eapply(body_ok F sort_table_full 40 _ _ _(Yh guestFn_sort_elems));[exact(sort_table_full_ok F)|found|reflexivity|].
intros vs w kx kr Sh[Pos[Hx Hr]].
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[e]|?|? ?] [|kind[|tmp[|? ?]]]]]];try discriminate Sh;cbn[sort_need]in Pos.
cbn[sort_by]in Hx,Hr.
assert(Hc:Yjg(w2n(n*e)%w)<=Yjg(w2n n*w2n e)).
{ assert(w2n(n*e)%w<=w2n n*w2n e)by(rewrite <-(n2w_w2n n),<-(n2w_w2n e),word_mul_n2w,!w2n_n2w,!(N.mod_small _ _(w2n_lt _));apply N.Div0.mod_le);unfold Yjg;lia. }
set(L0:=if w2n n<?half then _ else 0)in Hx,Hr;set(Cp:=Yjg(w2n n*w2n e))in *.
assert(EC:w2n n<half ->L0=N.min(YIY far_price)(YIY(YTz(Yjg(w2n e))(w2n n))))by(intro Sm;unfold L0;rewrite(proj2(N.ltb_lt _ _)Sm);reflexivity).
clearbody L0 Cp.
unfold sort_table_full,guestFn_sort_elems.
walk;try solve[apply Hx;unfold after;lia|apply Hr;[unfold after;lia|exact I]].
destruct(N.lt_ge_cases(w2n n)half)as[Small|Large].
- apply(YcZI L0(fun l _=>exists(x:word 64)y z,l=loop_env(ValWord x)y z(panSem.Val(Word w1)) (panSem.Val(Word w0))p n e kind tmp)).
+ rewrite(EC Small);apply near_loop_price;assumption.
+ intros h Hk;apply Hx;unfold after in *;lia.
+ eexists _,_,_;reflexivity.
+ intros l w2 b(x & y & z & ->).
unfold loop_env;reduce;split;[exact I|split;intro G].
* walk.
match goal with |- goes _ _ _(_::?base)_ _ _ _ _ _=>apply(YfE(fun l _ _=>exists L,l=(strlit "left",ValWord L)::base));[eexists;reflexivity|intros ? ? ? (L & ->);reduce;split;[exact I|split;intro]]end.
-- walk.
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m1".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m2".
all:free_loop.
all:walk;try solve[eexists _,_,_;reflexivity].
all:idtac "m3".
all:eexists;reflexivity.
-- walk;eexists _,_,_;reflexivity.
* walk;repeat match goal with H:_<=Yjg(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
- apply(YfE(fun l _ a=>l=loop_env(ValWord(n2w 1)) (ValWord w1) (ValWord p) (ValWord w1) (ValWord w0)p n e kind tmp /\a<=800)).
+ split;[reflexivity|unfold after;lia].
+ intros l w2 a(-> & Co);unfold loop_env;reduce;split;[apply Hx;unfold after;lia|split;intro G].
* exfalso;apply Yv4 in G;rewrite YcaW in G by(assumption||(change(w2n(n2w 1:word 64))with 1;unfold half;lia));discriminate G.
* walk;repeat match goal with H:_<=Yjg(w2n(n*e)%w) |- _=>apply(fun G=>N.le_trans _ _ _ G Hc)in H end.
all:first[apply Hx|apply Hr;[|exact I]];unfold after in *;lia.
Qed.
Lemma sort_by_far vs:sort_by vs<=far_sort.
Proof.
destruct vs as[|p[|[[n]|?|? ?] [|[[e]|?|? ?] [|kd[|tm[|? ?]]]]]];try(unfold sort_by;apply N.le_0_l);cbn[sort_by].
unfold far_sort;assert(Yjg(w2n n*w2n e)<=Yjg YjN)by(unfold Yjg;lia).
destruct(_<?_);lia.
Qed.
 
Lemma sort_by_forty p n kd tm:sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=60000+300000*w2n n /\(half<=w2n n ->sort_by[p;ValWord n;ValWord(n2w 40);kd;tm]<=Yjg YjN+1000).
Proof.
unfold panSem.ValWord;cbn[sort_by];change(w2n(n2w 40:word 64))with 40.
assert(C40:Yjg 40=1100)by(vm_compute;reflexivity).
assert(Cn:Yjg(w2n n*40)<=300+800*w2n n)by(unfold Yjg;lia).
split;[|intro Big;rewrite(proj2(N.ltb_ge _ _)Big);assert(Yjg(w2n n*40)<=Yjg YjN)by(unfold Yjg;lia);lia].
destruct(_<?_);[|lia];rewrite C40.
assert(W:YIY(YTz 1100(w2n n))<=50000+240000*w2n n).
{ unfold YIY,QaRD.row_cost,YTz,Yzk,step_price,Y3t.
assert(S:YI(QaAZ.Yz5 QaAZ.YuA)<=20)by(vm_compute;discriminate).
generalize dependent(YI(QaAZ.Yz5 QaAZ.YuA));intros c S;lia. }
lia.
Qed.
End QdVN.

Module QcAH.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK.
Import Qaa QJ QdVN Qbmv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition item_rate:N:=20000.
Definition slot_rate:N:=650000000000.
Definition list_rate:N:=slot_rate+100.
Definition account_rate:N:=slot_rate+200.
Definition account_base:N:=2200000000000000.
Definition account_cap:N:=account_base+account_rate*(YcQ+10000).
Definition account_out(d:word 64) (v:panSem.v 64) (k:N):Prop:=match v with panSem.Val(Word c)=>w2n d<YcQ /\1<=w2n c /\w2n d+w2n c<=YcQ+50 /\k<=account_base+account_rate*w2n c|_=>False end.
Definition far_sort_cost:N:=384768330220924.
Lemma far_sort_literal:far_sort=far_sort_cost.
Proof. vm_compute;reflexivity. Qed.
Lemma sort_by_far_cost vs:sort_by vs<=far_sort_cost.
Proof. rewrite <-far_sort_literal;apply sort_by_far. Qed.
Lemma copy_affine n:Yjg n<=300+20*n.
Proof. unfold Yjg;lia. Qed.
Lemma string_affine n:Yr3 n<=800+20*n.
Proof. unfold Yr3;lia. Qed.
Lemma string_cap n:Yr3 n<=800+20*31104957928.
Proof. unfold Yr3,YjN;lia. Qed.
Import QbIx.
Definition read_limit:N:=3495251.
 
Definition member_spec:spec:=fun _ w kx kr=>(forall k,k<=get_price ->kx k) /\forall v w' k,k<=YaO1 ->kr v w' k.
Definition quick_members {F}(root:prog 64)(start:state 64 F):Prop:=forall s t v k,reached root start(Yh guestFn_htab_has)s ->
evaluate(Yh guestFn_htab_has,s)=(Some(panSem.Return v),t) ->source_work YI(Yh guestFn_htab_has)s=Some k ->k<=YaO1.
Lemma member_spec_ok F root(start:state 64 F):quick_members root start ->Qa6f.spec_ok root start(strlit "htab_has")member_spec.
Proof.
intros Quick ps body sh Eq s w vs kx kr At M W L Sh(X & Y)r t k E Nt K.
assert(D:option_map(fun d=>fst(snd d))(FLOOKUP Yi(strlit "htab_has"))=Some(Yh guestFn_htab_has))by(vm_compute;reflexivity).
pose proof D as D2;rewrite Eq in D2;cbn in D2;injection D2 as ->.
pose proof(YdzO F ps _ sh Eq s w vs(fun k0=>k0<=get_price)(fun _ _ k0=>k0<=get_price)M W L Sh ltac:(split;[intros k0 H;exact H|intros v0 w0 k0 H _;exact H])r t k E Nt K)as G.
destruct r as[[]|];try exact(X k G).
destruct G as(w1 & Wt & Le);exists w1;split;[exact Wt|apply Y;exact(Quick s t _ k At E K)].
Qed.
Definition local_rows:=YcWc read_limit.

Definition read_fee:N:=1255862677210.
Lemma get_low F:@Qi2.spec_ok F(strlit "htab_get") (Ygt read_fee).
Proof.
assert(D:exists ps sh,FLOOKUP Yi(strlit "htab_get")=Some(ps,(Yh guestFn_htab_get,sh)))by(do 2 eexists;vm_compute;reflexivity).
destruct D as(ps & sh & D);eapply YyI;[exact D|].
exact(@QaJ5.YN6 F _ _ _ _ _ D Q1c.Ydxw).
Qed.
Definition encode_table:specs:=[
(strlit "rlp_encode_bytes",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yr3(w2n n)|_=>0 end)YNy);
(strlit "rlp_encode_word",priced(fun _=>380) (fun vs v=>written 1 9(YHE vs)v));
(strlit "rlp_put_u256",priced(fun _=>YaxB) (fun vs v=>written 1 41(YHE vs)v));
(strlit "rlp_list_header_len",priced(fun _=>128) (fun _=>YGV 1 9));
(strlit "rlp_encode_list_header",priced(fun _=>390) (fun vs v=>written 1 9(YHE vs)v));
(strlit "memcpy",priced(fun vs=>match vs with[_;_;panSem.Val(Word n)]=>Yjg(w2n n)|_=>0 end)copied);
(strlit "heap_mark",Ygt 100);(strlit "heap_release",Ygt 100);
(strlit "sorted_keys32",priced(fun _=>skeys_price) (fun _=>key_rows));
(strlit "htab_keys",priced(fun _=>Y1j) (fun _=>local_rows));
(strlit "htab_get",Ygt read_fee);(strlit "htab_has",member_spec);
(strlit "u256_from_be",priced YXE(fun _ _=>True));
(strlit "sort_elems",fun vs w kx kr=>sort_need vs /\priced sort_by(fun _ _=>True)vs w kx kr)].
Lemma encode_table_ok F root(start:state 64 F):
Ybj9 root start(Yh guestFn_htab_keys)local_rows ->quick_members root start ->
Qa6f.specs_ok root start encode_table.
Proof.
intros R Quick;unfold encode_table;repeat refine(Qa6f.specs_cons root start _ _ _ _ _).
all:try exact(Qa6f.specs_nil root start).
all:try exact(Ye8q root start _ R).
all:try exact(member_spec_ok F root start Quick).
all:refine(Qa6f.lift_spec root start _ _ _).
exact(YaGX F). exact(YbYn F). exact(YcwT F). exact(Ybt3 F). exact(Ybej F). exact(YaaL F).
exact(YawN F). exact(Yas7 F). exact(sorted_keys_spec F). exact(get_low F). exact(YbZC F). exact(sort_sized_spec F).
Qed.
 
Definition near(x:word 64):Prop:=w2n x<=YcQ+100.
Lemma small_add(x:word 64)k:w2n x<=YcQ+1000 ->k<=1000 ->w2n(x+n2w k)%w=w2n x+k.
Proof. intros H K;rewrite sum_value;rewrite Y1m;unfold wrap,YcQ in *;lia. Qed.
Lemma cursor_add(x y:word 64):w2n x<=YcQ+1000 ->w2n y<=YcQ+1000 ->w2n(x+y)%w=w2n x+w2n y.
Proof. intros H K;apply sum_value;unfold wrap,YcQ in *;lia. Qed.
 
Lemma close_list(b c h:word 64):w2n b<YcQ ->1<=w2n h<=9 ->w2n b+9<=w2n c ->w2n c<=YcQ+1000 ->
let l:=(c-(b+n2w 9))%w in inside(b+h)%w(w2n l) ->
w2n l=w2n c-w2n b-9 /\w2n(b+(h+l))%w=w2n b+w2n h+(w2n c-w2n b-9) /\w2n(b+(h+l))%w<=YcQ+9.
Proof.
intros B H L C l In;assert(E9:=small_add b 9 ltac:(unfold YcQ in *;lia)ltac:(lia)).
assert(El:w2n l=w2n c-w2n b-9)by(unfold l;rewrite sub_value;rewrite E9;lia).
assert(Eh:w2n(b+h)%w=w2n b+w2n h)by(apply cursor_add;unfold YcQ in *;lia).
assert(Es:w2n(h+l)%w=w2n h+w2n l)by(apply cursor_add;unfold YcQ in *;lia).
assert(Et:w2n(b+(h+l))%w=w2n b+(w2n h+w2n l))by(rewrite <-Es;apply sum_value;rewrite Es;unfold wrap,YcQ in *;lia).
split;[exact El|split;[rewrite Et,El;lia|]].
rewrite Et;destruct In as[Z|[_ Hi]];[rewrite Z;lia|rewrite Eh in Hi;lia].
Qed.
Lemma pair_shape(v:panSem.v 64):shape_of v=Comb[One;One] ->exists a b:word 64,v=panSem.RStruct[panSem.Val(Word a);panSem.Val(Word b)].
Proof.
intro H;destruct v as[?|l|? ?];try discriminate H;cbn[shape_of]in H;injection H as H.
destruct l as[|x[|y[|? ?]]];try discriminate H;cbn[List.map MAP]in H;injection H as Hx Hy.
destruct x as[[a]|?|? ?];try discriminate Hx;destruct y as[[b]|?|? ?];try discriminate Hy;exists a,b;reflexivity.
Qed.
Ltac opened:=match goal with
| H:shape_of ?v=Comb[One;One] |- _=>is_var v;apply pair_shape in H;destruct H as(? & ? & ->)
| H:local_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as[|?l|];try contradiction
| H:local_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(w2n b<=read_limit)in H
| H:key_rows ?v,G:shape_of ?v=_ |- _=>is_var v;clear G;destruct v as[|?l|];try contradiction
| H:key_rows(panSem.RStruct ?l) |- _=>is_var l;destruct l as[|[[?a]| |] [|[[?b]| |] [|? ?]]];try contradiction;change(few b)in H end.
Ltac picked:=match goal with |- context[EL 0(?x::?l)]=>change(EL 0(x::l))with x;cbv beta iota| |- context[EL 1(?x::?y::?l)]=>change(EL 1(x::y::l))with y;cbv beta iota end.
Ltac wstep:=first[exact I|picked|match goal with |- member_spec _ _ _ _=>unfold member_spec;cbv beta iota end|progress intros|progress opened|progress values|shifts|unknown|open_step|match goal with |- _ /\ _=>split end].
Ltac wwalk:=repeat wstep.
Lemma skeys_literal:skeys_price=388768330221024.
Proof. unfold skeys_price;rewrite far_sort_literal;reflexivity. Qed.
Ltac plain:=repeat match goal with
| H:written _ _ _ ?v |- _=>is_var v;unfold written,YHE in H;destruct H as(? & _)
| H:written _ _ _ _ |- _=>unfold written,YHE,YGV,panSem.ValWord in H;destruct H as(? & ? & ?)
| H:YGV _ _ _ |- _=>unfold YGV,panSem.ValWord in H;destruct H as(? & ?)
| H:YNy _ _ |- _=>unfold YNy in H;destruct H as(? & ? & ? & ? & ?)
| H:_<=Yr3 ?x |- _=>pose proof(N.le_trans _ _ _ H(string_cap x));apply(fun G=>N.le_trans _ _ _ G(string_affine x))in H
| H:_<=sort_by ?x |- _=>apply(fun G=>N.le_trans _ _ _ G(sort_by_far_cost x))in H
| H:_<=Yjg ?x |- _=>apply(fun G=>N.le_trans _ _ _ G(copy_affine x))in H end.
Ltac numerals:=rewrite ?skeys_literal in *;unfold after,account_cap,account_base,account_rate,list_rate,slot_rate,item_rate,YaxB,get_price,read_fee,Y1j,far_sort_cost,YcQ in *.
Ltac paid Hx:=apply Hx;plain;numerals;lia.
Lemma steps_20:Yr3(w2n(n2w 20:word 64))=1200.
Proof. vm_compute;reflexivity. Qed.
Lemma be_steps_32 x:YXE[x;ValWord(n2w 32)]=7400.
Proof. vm_compute;reflexivity. Qed.
 
Fixpoint whiles(p:prog 64):list(prog 64):=match p with While _ _=>[p]|Seq a b=>whiles a++whiles b|If _ a b=>whiles a++whiles b|Dec _ _ _ q=>whiles q|DecCall _ _ _ _ q=>whiles q|_=>[]end.
Definition loop_at k p:=nth k(whiles p)panLang.Skip.
Definition inner k p:=match p with While _ q=>loop_at k q|_=>panLang.Skip end.
Definition account_loop k:=loop_at k(Yh guestFn_bal_encode_account).
Ltac show_loop:=cbv beta iota zeta delta[account_loop inner loop_at whiles List.app List.nth guestFn_bal_encode_account Yh panLang.body].
Ltac sums:=repeat match goal with
| |- context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)by(sums;unfold YcQ in *;lia)
| |- context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)by(sums;unfold YcQ in *;lia)end.
Ltac payload:=repeat match goal with H:_<=300+20*w2n(?c-(?b+n2w 9))%w |- _=>
let E:=fresh "Lp" in assert(E:w2n(c-(b+n2w 9))%w=w2n c-(w2n b+9))by(rewrite sub_value;sums;lia);rewrite E in H;clear E;
try match c with(_+_)%w=>let E2:=fresh "Lc" in eassert(E2:w2n c=_)by(sums;reflexivity);rewrite E2 in H;clear E2 end end.
Ltac closing b c h In:=let L1:=fresh "Len" in let L2:=fresh "New" in let L3:=fresh "Top" in
destruct(close_list b c h ltac:(assumption)ltac:(lia)ltac:(sums;lia)ltac:(sums;unfold YcQ in *;lia)In)as(L1 & L2 & L3);
try match c with(_+_)%w=>let E:=fresh "Sum" in eassert(E:w2n c=_)by(sums;reflexivity);rewrite E in L2 end.
Ltac norm:=repeat match goal with
| H:w2n(?x+n2w ?k)%w<_ |- _=>rewrite(small_add x k)in H by(sums;unfold YcQ in *;lia)
| H:w2n(?x+?y)%w<_ |- _=>rewrite(cursor_add x y)in H by(sums;unfold YcQ in *;lia)end.
Ltac norm_sum:=repeat match goal with H:?A<=YcQ+_ |- _=>match A with
| context[w2n(?x+n2w ?k)%w]=>rewrite(small_add x k)in H by(sums;unfold YcQ in *;lia)
| context[w2n(?x+?y)%w]=>rewrite(cursor_add x y)in H by(sums;unfold YcQ in *;lia)end end.
Ltac close_one:=norm;norm_sum;match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_ |- _=>unfold copied in In;closing b c h In;clear In end;
match goal with N:w2n ?x=_+_+_,T:w2n ?x<=YcQ+9 |- _=>generalize dependent x;intros end;try payload.
End QcAH.

Module Qdf4.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Import Qbi Qax QJ Qb61 Qb62 Qbmv QbEX Qbvp Qi2 QcAH QgP.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Local Ltac member:=apply Ya9h;vm_compute;reflexivity.
Local Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qcn6 QbL6 Qcn7 QbL7 QbBA.
 
Definition YaQy(p:prog 64):=match p with DecCall x _ f _(Seq(If _(panLang.Return(panLang.Const _))_) (Dec y _ _ _))=>bool_decide(x=strlit "leaf" /\ f=strlit "htab_find_leaf" /\ y=strlit "klen")|_=>false end.
Definition YaYv(f:funname):=(List.existsb(fun k=>bool_decide(f=k))(List.map strlit["htab_keys";"sorted_keys32"]) || (YaH2 f && negb(bool_decide(f=strlit "htab_has"))))%bool.
Lemma YaxC:List.forallb(YaE YaQy YaYv)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YaxD {F}(s:state 64 F):Prop:=forall v t k,evaluate(Yh guestFn_htab_has,s)=(Some(panSem.Return v),t) ->
source_work YI(Yh guestFn_htab_has)s=Some k ->k<=YaO1.
Lemma Ykmn {F}(s0 s:state 64 F)hp r tab:mapped s0 ->mapped s ->memory s=memory s0 ->YaM s0 hp r ->Yas r=32 ->
Qar.Yv r=tab ->Ya s(strlit "t")tab ->YaxD s.
Proof.
intros M0 M Mem Row B <- L v t k E W.
pose proof(Ye3A s0 hp r {|wm:=memory s0;wg:=fun x=>FLOOKUP(globals s)x|} M0 eq_refl Row B F s M(conj Mem(fun x=>eq_refl)))as(nodes & root & live & tag & S0 & S40 & S56 & Tree).
destruct(Ygfs root)as(p & Price & Lp);refine(N.le_trans _ _ _ _ Lp).
exact(Yd3N s t _ nodes root live tag 32 _ k p M L S0 S40 S56 Tree ltac:(vm_compute;reflexivity)Price E W).
Qed.
Lemma quick_call {F}(s:state 64 F)hp r tab key ls b rt:mapped s ->YaM s hp r ->Yas r=32 ->
Qar.Yv r=tab ->lookup_code(code s)(strlit "htab_has")[ValWord tab;key]=Some(b,(ls,rt)) ->
forall u,reached b(set_locals ls(dec_clock s)) (Yh guestFn_htab_has)u ->YaxD u.
Proof.
intros M Row B Et Look u Path.
assert(D:FLOOKUP Yi(strlit "htab_has")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_has,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
set(e:=set_locals _ _)in Path.
assert(Me:mapped e)by exact M.
destruct(Ya5 _ _ _ _ Path)as[(_ & <-)|(q & y & C & Tail)].
- refine(Ykmn s e hp r tab M Me eq_refl Row B Et _);unfold Ya,e;cbn[locals set_locals];vm_compute;reflexivity.
- clearbody e;exfalso.
let k:=eval hnf in(Yh guestFn_htab_has)in change(Yh guestFn_htab_has)with k in C.
inversion C;subst.
+ lazymatch goal with En:QJ.entry_call _ _ _ _ ?ls0 _ |- _=>
pose proof(YaT _ _ YaxC _(set_locals ls0(dec_clock e))_ _(proj1 Me) (Yeh _ _ YaxC _ _ _ _ _ _(proj1 Me)En ltac:(vm_compute;reflexivity))Tail)as Bad;vm_compute in Bad;discriminate Bad end.
+ match type of Tail with reached ?a ?st _ _=>pose proof(YaT YaQy YaYv YaxC a st _ _ ltac:(match goal with B:evaluate _=(Some(panSem.Return _),_)|-_=>exact(proj1(YP _ _ _ _ B Me))end)ltac:(vm_compute;reflexivity)Tail)as Bad;vm_compute in Bad;discriminate Bad end.
Qed.
End Qdf4.

Module QdVO.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Import Qdf4.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Ltac member:=apply Ya9h;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qax Qbi QbBA.
Import QbL6 QbL7 Qav0 QbBy QbBz.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).


Local Abbreviation VisitCall:=(on_call s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD).

Local Abbreviation keys:=(Yh guestFn_htab_has).
Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0 keys YaxD).
Lemma follow_seq a b(s t:state 64 F):
mapped s ->excludes_site YaQy YaYv a=true -> reached(Seq a b)s keys t ->
exists u,evaluate(a,s)=(None,u) /\reached b u keys t.
Proof.
intros M A Rch;destruct(Ya5 _ _ _ _ Rch)as[(Bad & _)|(q & u & C & Tail)];[discriminate Bad|].
inversion C;subst;[pose proof(YaT _ _ YaxC _ _ _ _(proj1 M)A Tail)as Bad;discriminate Bad|eexists;split;eassumption].
Qed.
Definition write_end q hl N:=Assign Local q(Op asm.Add[Var Local q;Var Local hl;N]):prog 64.
Lemma Yk4D E hl q c k N rest:List.In(q,c)(drop hl E) ->high c=Some k ->k<=4000 ->q<>hl ->stable hl N ->
Visit((q,Hi 31)::drop q(drop hl E))rest ->
Visit E(DecCall hl One(strlit "rlp_list_header_len")[N](moved hl q N(Seq(write_end q hl N)rest))).
Proof.
intros Iq Hk K Ne St Next s S t Rch;pose proof(proj1(proj1 S))as M.
destruct(Ya5 _ _ _ _ Rch)as[(Bad & _)|(pp & ss & C & Tail)];[discriminate Bad|].
inversion C;subst.
- match goal with A:QJ.entry_call _ _ _ ?b ?ls _|-_=>
pose proof(Yeh _ _ YaxC _ _ _ _ _ _(proj1 M)A eq_refl)as Off;
pose proof(YaT _ _ YaxC b(set_locals ls(dec_clock s))_ _(proj1 M)Off Tail)as Bad;discriminate Bad end.
- match goal with A:QJ.entry_call _ _ _ _ _ _,B:evaluate _=(Some(panSem.Return _),_)|-_=>
destruct A as(vs & Args & Look & _);rename B into Body end.
pose proof(YP _ _ _ _ Body M)as Mz.
unfold moved,write_end in Tail.
match type of Tail with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mz eq_refl Tail)as(u1 & Run1 & Rem1)end.
match type of Run1 with evaluate(_,?st)=_=>pose proof(YP _ st _ _ Run1 Mz)as Mx end.
match type of Rem1 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _ Mx eq_refl Rem1)as(u2 & Run2 & Rem2)end.
match type of Rem2 with reached(Seq ?a ?b)?st _ _=>destruct(follow_seq a b st _(YP _ _ _ _ Run2 Mx)eq_refl Rem2)as(u3 & Run3 & Rem3)end.
refine(Next u3 _ t Rem3).
match type of Run1 with evaluate(_,?st)=_=>assert(Sub:evaluate(moved hl q N(Seq(write_end q hl N)panLang.Skip),st)=(None,u3))by
(unfold moved,write_end;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run1;
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run2;
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Run3;rewrite evaluate_eqn;reflexivity)end.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(YdDx s1 hp rows R out Q records zones d0 E[N]s vs b ls _ v z S Args Look Body)as(Ez & h & H & Ho & _);
pose proof(YbDD s1 hp rows R out Q records zones d0 E s z hl v None h Ez H Ho I eq_refl)as S1 end.
cbn[bind]in S1.
cbn[extra.OPT_MMAP]in Args;destruct(eval s N)as[x|]eqn:Ex in Args;[|discriminate Args];injection Args as <-.
match type of Body with evaluate(?b,set_locals ?ls _)=(Some(panSem.Return ?v),?z)=>destruct(YdDv s x b ls _ M Look)as(n & ->)end.
enter M Look "rlp_list_header_len" [(strlit "payload_len",One)](Yh guestFn_rlp_list_header_len)One.
match type of Body with evaluate(_,?u0)=(Some(panSem.Return ?v),?z)=>destruct(YdyN u0 z n v M eq_refl Body)as(w & -> & W9)end.
refine(proj1(YeKl s1 hp rows R out Q records zones d0 E hl q c k N(Seq(write_end q hl N)panLang.Skip)_(fun _=>True)_ u3 None w n Iq Hk K Ne _ S1 _ W9 _ _(or_introl eq_refl)Sub)eq_refl).
+ apply YbzZ;apply t_skip.
+ unfold Ya;rewrite look;destruct(decide _)as[_|Bad];[reflexivity|exfalso;exact(Bad eq_refl)].
+ rewrite<-Ex;apply St;intros y Ny;rewrite look;destruct(decide _)as[X0|_];[exfalso;exact(Ny(eq_sym X0))|reflexivity].
+ intros s' L;apply St;intros y _;rewrite L;reflexivity.
Qed.
End Encoding.
End QdVO.

Module QdVP.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Import Qbi Qax QJ Qb61 Qb62 Qbmv QbEX Qbvp Qi2 QcAH QgP.
Import Qdf4 QdVO.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Ltac member:=apply Ya9h;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qcn6 QbL6 Qcn7 QbL7 QbBA.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yccs s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac put_word_cell:=eapply(YbVt s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply YbSS].
Local Ltac u256_at:=eapply(YbVs s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(YbRs s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Ybzp;discriminate|eapply(YbzZ s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac YaWK k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YbVr;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.

Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(Ydef s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD YaQy YaYv eq_refl YaxC);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(YcE7 s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD YaQy YaYv eq_refl YaxC);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(YcTN s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD YaQy YaYv eq_refl YaxC);inside.
Lemma has_on E x a:List.In(x,Stor)E ->on_call s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD E(strlit "htab_has")[Var Local x;a].
Proof.
intros In s b ls rt S(vs & Args & Look & _)u Path;pose proof S as(En & h & H & Ho);destruct(Ho x _ In)as(xv & Lx & (p & r & Hr & ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local x))with(FLOOKUP(locals s)x)in Args;rewrite Lx in Args;destruct(eval s a)as[tv|]in Args;[|discriminate Args];injection Args as <-.
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_ & _ & (B32 & Row & _) & _).
refine(quick_call s hp r _ tv ls b rt M _ B32 eq_refl Look u Path).
refine(Yed s1 s hp r Row(Ybel s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a0 Seg C;exact(kept_region s1 hp R out records zones s c k a0 En(Ycz0 X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(Yil s1 hp r c k Row Seg)C).
Qed.
Lemma Yjmt I:List.In(strlit "sc",Stor)I ->visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD I YbIV.
Proof.
intro In;unfold YbIV.
eapply(YcE7 s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD YaQy YaYv eq_refl YaxC);[inside|apply has_on;exact In|apply YfzK|reflexivity|].
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD YaQy YaYv eq_refl YaxC);inside.
Qed.
Lemma YjmD E I rest:withinb I E=true ->List.In(strlit "rk",Keys 32)I ->List.In(strlit "sc",Stor)I ->drop(strlit "kept")I=I ->drop(strlit "i")I=I ->drop(strlit "hasw")I=I ->
excludes_site YaQy YaYv rest=true ->
visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD E(Dec(strlit "kept")One(panLang.Const(n2w 0))(Seq(Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While YcqA YbIV)rest))).
Proof.
intros Wi Ik Is Dk Di Dh Off s S0 t Path;pose proof(YaZ0 s1 hp rows R out Q records zones d0 I E s Wi S0)as S.
assert(Hit:YaQy(Yh guestFn_htab_has)=true)by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & u & C & T1)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;clear C Path;match goal with Ev:eval s _=Some _ |- _=>cbn[eval]in Ev;injection Ev as <- end.
pose proof(Ya9j s1 hp rows R out Q records zones d0 I s(strlit "kept")(ValWord(n2w 0))S)as S1;rewrite Dk in S1.
pose proof(Ya9j s1 hp rows R out Q records zones d0 I _(strlit "i")(ValWord(n2w 0))S1)as S2;rewrite Di in S2.
destruct(Ya9k s1 hp rows R out Q records zones d0 I s _ _ S Ik)as(kv & h & Lr & _ & (o & n & -> & _)).
assert(C0:counting s1 hp rows R out Q records zones d0 I(set_var(strlit "i")(ValWord(n2w 0))(set_var(strlit "kept")(ValWord(n2w 0))s))).
{ split;[exact S2|exists o,n,(n2w 0),(n2w 0);unfold Ya;looks;split;[exact Lr|split;[reflexivity|split;[reflexivity|change(w2n(n2w 0:word 64))with 0;lia]]]]. }
destruct(Ya5 _ _ _ _ T1)as[(Eq & _)|(q1 & u1 & C1 & T2)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C1;subst;clear C1 T1.
{ pose proof(YaT _ _ YaxC(Assign Local(strlit "i")(panLang.Const(n2w 0)))_ _ _(proj1(proj1(proj1 S1)))eq_refl T2)as Bad;congruence. }
match goal with A:evaluate(Assign _ _ _,_)=(None,_)|-_=>destruct(YIl _ _ _ _ A)as(v & Ev & ->);cbn[eval]in Ev;injection Ev as <-;clear A end.
set(e:=set_var(strlit "i")_ _)in *;clearbody e.
destruct(Ya5 _ _ _ _ T2)as[(Eq & _)|(q2 & u2 & C2 & T3)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C2;subst;clear C2 T2.
2:{ match goal with Run:evaluate _=(None,_)|-_=>pose proof(YP _ _ _ _ Run(proj1(proj1(proj1 C0))))as M end.
pose proof(YaT _ _ YaxC _ _ _ _(proj1 M)Off T3)as Bad;congruence. }
rename u2 into e;clear S S0 S1 S2 Lr s.
remember(clock e)as fuel eqn:Hf;revert e Hf C0 T3.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> S Tail.
assert(Sd:counting s1 hp rows R out Q records zones d0 I(dec_clock s))by(destruct S as(Sx & Rx);split;[exact(Yc8J s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl Sx)|exact Rx]).
destruct(Ya5 _ _ _ _ Tail)as[(Eq & _)|(q & u & C & Rest)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;[exact(Yjmt I Is _(proj1 Sd)_ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/ _|-_=>
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;
pose proof(YfQ YbIV eq_refl _ _ _ Run)as Fl;
destruct Alt as[->| ->];[|contradiction Fl];
refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);
match goal with G:eval s YcqA=Some _,Nz:_<>n2w 0|-_=>exact(YfIt s1 hp rows R out Q records zones d0 I(dec_clock s)z _ Ik Dk Di Dh Sd G Nz Run)end end.
Qed.
Theorem Ykmv:visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD[(strlit "dst",Dst);(strlit "ad",Acct)](Yh guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore)ltac:(eapply(YcKD s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yceb]).
eapply(YcE9 s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD YaQy YaYv eq_refl YaxC);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore)ltac:(apply(YdlO s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(vignore)ltac:(eapply YdlR;known).
vd plus_nine.
eapply(YcE8 s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD YaQy YaYv eq_refl YaxC);[inside|vt].
eapply(Yd4i s1 hp rows R out Q records zones d0(Yh guestFn_htab_has)YaxD YaQy YaYv eq_refl YaxC _((strlit "sc",Stor)::with_q));[inside|inside|inside|inside|inside| | |].
{  
dec0.
bind_with ltac:(eapply YcKF;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply YcKC).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with put_word_cell. add_width. put_with u256_at. add_width. close. next_index. }
{ inside. }
close. close. next_index. }
{ inside. }

eapply(Yk4D s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Ybzp;discriminate|vt].
vd ltac:(eapply Yemr;known).
vb ltac:(vignore)ltac:(eapply Yef1;known).
eapply(YjmD _((strlit "rk",Keys 32)::(strlit "sc",Stor)::base));[inside|member|member|inside|inside|inside|inside].
Qed.
End Encoding.
End QdVP.

Module QdVQ.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Import Qbi Qax QJ Qb61 Qb62 Qbmv QbEX Qbvp Qi2 QcAH QgP.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Local Ltac member:=apply Ya9h;vm_compute;reflexivity.
Local Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qcn6 QbL6 Qcn7 QbL7 QbBA.
 

Definition Ya4c(p:prog 64):=match p with DecCall _ _ _ _(Seq(If _(panLang.Return(panLang.Const _))_)_) =>false |DecCall x _ f _(Seq(If _(panLang.Return _)_) (Dec y _ _ _))=>bool_decide(x=strlit "leaf" /\ f=strlit "htab_find_leaf" /\ y=strlit "klen")|_=>false end.
Definition YbeF(f:funname):=(List.existsb(fun k=>bool_decide(f=k))(List.map strlit["htab_keys";"sorted_keys32"]) || (YaH2 f && negb(bool_decide(f=strlit "htab_get"))))%bool.
Lemma Ya4b:List.forallb(YaE Ya4c YbeF)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YaVm {F}(s:state 64 F):Prop:=forall v t k,evaluate(Yh guestFn_htab_get,s)=(Some(panSem.Return v),t) ->
source_work YI(Yh guestFn_htab_get)s=Some k ->k<=Qa1x.get_60.
Lemma YiI0 {F}(s0 s:state 64 F)hp r tab:mapped s0 ->mapped s ->memory s=memory s0 ->YaM s0 hp r ->Yas r=32 ->
Qar.Yv r=tab ->Ya s(strlit "t")tab ->YaVm s.
Proof.
intros M0 M Mem Row B <- L v t k E W.
pose proof(Ye3A s0 hp r {|wm:=memory s0;wg:=fun x=>FLOOKUP(globals s)x|} M0 eq_refl Row B F s M(conj Mem(fun x=>eq_refl)))as(nodes & root & live & tag & S0 & S40 & S56 & Tree).
destruct(Qa1x.Yewh 32 root ltac:(auto))as(p & Price & Lp);refine(N.le_trans _ _ _ _ Lp).
exact(Qa1x.YeM6 s t _ nodes root live tag 32 _ k p M L S0 S40 S56 Tree ltac:(vm_compute;reflexivity)Price E W).
Qed.
Lemma YiI1 {F}(s:state 64 F)hp r tab key ls b rt:mapped s ->YaM s hp r ->Yas r=32 ->
Qar.Yv r=tab ->lookup_code(code s)(strlit "htab_get")[ValWord tab;key]=Some(b,(ls,rt)) ->
forall u,reached b(set_locals ls(dec_clock s)) (Yh guestFn_htab_get)u ->YaVm u.
Proof.
intros M Row B Et Look u Path.
assert(D:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look;destruct(_ && _)%bool in Look;[|discriminate Look];injection Look as <- <- <-.
set(e:=set_locals _ _)in Path.
assert(Me:mapped e)by exact M.
destruct(Ya5 _ _ _ _ Path)as[(_ & <-)|(q & y & C & Tail)].
- refine(YiI0 s e hp r tab M Me eq_refl Row B Et _);unfold Ya,e;cbn[locals set_locals];vm_compute;reflexivity.
- clearbody e;exfalso.
let k:=eval hnf in(Yh guestFn_htab_get)in change(Yh guestFn_htab_get)with k in C.
inversion C;subst.
+ lazymatch goal with En:QJ.entry_call _ _ _ _ ?ls0 _ |- _=>
pose proof(YaT _ _ Ya4b _(set_locals ls0(dec_clock e))_ _(proj1 Me) (Yeh _ _ Ya4b _ _ _ _ _ _(proj1 Me)En ltac:(vm_compute;reflexivity))Tail)as Bad;vm_compute in Bad;discriminate Bad end.
+ match type of Tail with reached ?a ?st _ _=>pose proof(YaT Ya4c YbeF Ya4b a st _ _ ltac:(match goal with B:evaluate _=(Some(panSem.Return _),_)|-_=>exact(proj1(YP _ _ _ _ B Me))end)ltac:(vm_compute;reflexivity)Tail)as Bad;vm_compute in Bad;discriminate Bad end.
Qed.
End QdVQ.

Module QdVR.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Import Qbi Qax QJ Qb61 Qb62 Qbmv QbEX Qbvp Qi2 QcAH QgP.
Import QdVQ.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Ltac member:=apply Ya9h;vm_compute;reflexivity.
Ltac tidy:=lazymatch goal with |-triple _ _ _ _ _ _ _ _ _ ?E _ _ _=>let E':=eval vm_compute in E in change E with E' end.
Ltac bodies f:=let b:=eval hnf in(Yh f)in change(Yh f)with b.
Import Qcn6 QbL6 Qcn7 QbL7 QbBA.
Section Encoding.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).
Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yccs s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac put_word_cell:=eapply(YbVt s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply YbSS].
Local Ltac u256_at:=eapply(YbVs s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(YbRs s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Ybzp;discriminate|eapply(YbzZ s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac YaWK k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YbVr;known).
Local Ltac add_step:=add_width.
 
Definition base:env:=[(strlit "dst",Dst);(strlit "ad",Acct);(strlit "p",Hi 31);(strlit "mark",Mark)].
Definition with_q:env:=(strlit "q",Hi 40)::base.

Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vd T:=eapply(Ydef s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)YaVm Ya4c YbeF eq_refl Ya4b);[inside|T|reflexivity|vt].
Local Ltac vb U T:=eapply(YcE7 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)YaVm Ya4c YbeF eq_refl Ya4b);[inside|U|T|reflexivity|vt].
Local Ltac vignore:=eapply(YcTN s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)YaVm Ya4c YbeF eq_refl Ya4b);inside.
Lemma get_on E x a:List.In(x,Stor)E ->on_call s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)YaVm E(strlit "htab_get")[Var Local x;a].
Proof.
intros In s b ls rt S(vs & Args & Look & _)u Path;pose proof S as(En & h & H & Ho);destruct(Ho x _ In)as(xv & Lx & (p & r & Hr & ->));pose proof(proj1 En)as M.
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local x))with(FLOOKUP(locals s)x)in Args;rewrite Lx in Args;destruct(eval s a)as[tv|]in Args;[|discriminate Args];injection Args as <-.
pose proof(proj1(proj1(proj1(proj1 Rd)))p r Hr)as(_ & _ & (B32 & Row & _) & _).
refine(YiI1 s hp r _ tv ls b rt M _ B32 eq_refl Look u Path).
refine(Yed s1 s hp r Row(Ybel s1 hp R out records zones M1 s En)(proj1(proj2 En))_).
intros c k a0 Seg C;exact(kept_region s1 hp R out records zones s c k a0 En(Ycz0 X Y s1 hp acc rows R out Q parts records zones Rd Wc p r c k Hr Seg)(Yil s1 hp r c k Row Seg)C).
Qed.

Local Abbreviation Visit:=(visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)YaVm).
Lemma YlIP E I g p J rest:
withinb I E=true ->ordinary_with_bytes p=true ->
Triple I p J(fun _=>True) ->withinb I J=true ->Visit I p ->
excludes_site Ya4c YbeF rest=true ->Visit E(Seq(While g p)rest).
Proof.
intros Wi Flow Tp Wj V Off s S t Path.
assert(Hit:Ya4c(Yh guestFn_htab_get)=true)by(vm_compute;reflexivity).
destruct(Ya5 _ _ _ _ Path)as[(Eq & _)|(q & u & C & Tail)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;clear C Path.
2:{ match goal with Run:evaluate _=(None,_)|-_=>pose proof(YP _ _ _ _ Run(proj1(proj1 S)))as M end.
pose proof(YaT _ _ Ya4b _ _ _ _(proj1 M)Off Tail)as Bad;congruence. }
pose proof(YaZ0 s1 hp rows R out Q records zones d0 I E u Wi S)as Si;clear S.
remember(clock u)as fuel eqn:Hf;revert u Hf Si Tail.
induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0);intros s -> S Tail.
pose proof(Yc8J s1 hp rows R out Q records zones d0 I s(dec_clock s)eq_refl eq_refl eq_refl S)as Sd.
destruct(Ya5 _ _ _ _ Tail)as[(Eq & _)|(q & u & C & Rest)];[rewrite<-Eq in Hit;discriminate Hit|].
inversion C;subst;[exact(V _ Sd _ Rest)|].
match goal with Run:evaluate _=(?r,?z),Alt:?r=None \/ _|-_=>
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock z<=clock s-1)in Le;
pose proof(YfQ p Flow _ _ _ Run)as Fl;
destruct Alt as[->| ->];[|contradiction Fl];
refine(IH(clock z)ltac:(lia)z eq_refl _ Rest);
exact(YaZ0 s1 hp rows R out Q records zones d0 I J z Wj(proj1(Tp _ _ _ Sd Run)eq_refl))end.
Qed.
Theorem YiI2:visit s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)YaVm[(strlit "dst",Dst);(strlit "ad",Acct)](Yh guestFn_bal_encode_account).
Proof.
bodies guestFn_bal_encode_account.
vd plus_nine.
vb ltac:(vignore)ltac:(eapply(YcKD s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply Yceb]).
eapply(YcE9 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)YaVm Ya4c YbeF eq_refl Ya4b);[inside|inside|eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]|vt].
vb ltac:(vignore)ltac:(apply(YdlO s1 hp rows R out Q records zones d0)).
vd ltac:(eapply d_stor;known).
vb ltac:(vignore)ltac:(eapply YdlR;known).
vd plus_nine.
eapply(YcE8 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)YaVm Ya4c YbeF eq_refl Ya4b);[inside|vt].
eapply(YlIP _((strlit "sc",Stor)::with_q));[inside|inside| | | |inside].
{  
dec0.
bind_with ltac:(eapply YcKF;known).
dec ltac:(eapply d_got;known).
cnt.
dat.
sort_list.
dec plus_nine.
bind_with ltac:(apply YcKC).
put_with u256_at.
add_width.
dec plus_nine.
dec0.
loop((strlit "sc",Stor)::(strlit "r",Hi 31)::(strlit "cs",Hi 40)::with_q).
{ dec0. dec plus_nine. put_with put_word_cell. add_width. put_with u256_at. add_width. close. next_index. }
{ inside. }
close. close. next_index. }
{ inside. }

{ eapply(YcE8 s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)YaVm Ya4c YbeF eq_refl Ya4b);[inside|vt].
vb ltac:(apply get_on;member)ltac:(eapply YcKF;known).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_htab_get)YaVm Ya4c YbeF eq_refl Ya4b);inside. }
Qed.
End Encoding.
End QdVR.

Module QdVS.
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
Import Parameters.
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import Parameters SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Import QbEC Qdea QbMs Qdf3 QdVP QdVR.
Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Import Qbx0 Qcm QbO Qcu Qax QfC Qf1 QT.


Import Qbi QbBk Qb61 Qb62 QbL7 QbBA QbL5 QbIx QbL6.
Definition Yblb {F}(en:state 64 F):=(Ybj9(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows /\ quick_members(Yh guestFn_bal_encode_account)en /\ Yc3n(Yh guestFn_bal_encode_account)en).
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Lemma encode_on E p k a m t:List.In(p,Hi k)E ->k<=64 ->List.In(m,GotAcct)E ->
on_call s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Yblb E(strlit "bal_encode_account")[Var Local p;a;RField 1(Var Local m);t].
Proof.
intros Ip K Im s b ls rt S(vs & Args & Look & _)u Reach;pose proof S as(En & h & H & Ho).
destruct(Ho p _ Ip)as(pv & Lp & (d & -> & Bd));destruct(Ho m _ Im)as(mv & Lm & (f & l & -> & Al)).
assert(E0:eval s(Var Local p)=Some(ValWord d))by exact Lp.
assert(E2:eval s(RField 1(Var Local m))=Some(ValWord l))by(cbn[eval];rewrite Lm;reflexivity).
cbn[extra.OPT_MMAP]in Args;rewrite E0,E2 in Args;destruct(eval s a)as[av|]in Args;[|discriminate Args];destruct(eval s t)as[tv|]in Args;[|discriminate Args];injection Args as <-.
destruct(encode_args s _ _ _ _ _ _ _(proj1 En)Look)as(-> & Ld & La).
pose proof(YaAW s1 hp R out records zones s h En H)as Hh.
assert(S0:sem s1 hp rows R out Q records zones d[(strlit "dst",Dst);(strlit "ad",Acct)](set_locals ls(dec_clock s))).
{ split;[exact(Yaq3 s1 hp R out records zones s(set_locals ls(dec_clock s))eq_refl eq_refl En)|exists h;split;[exact H|]].
intros x c[Hd|[Hd|[]]];injection Hd as <- <-;eexists;(split;[eassumption|]);[split;[reflexivity|lia]|exists l;exact(conj eq_refl Al)]. }

destruct(Ya5 _ _ _ _ Reach)as[(_ & Eq)|(q & y & C & Tail)].
- subst u;split;[intros x z v At Run;exact(YfmK X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At z v Run)|split;intros x z v kq At Run Wq;[exact(Ykmv X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At v z kq Run Wq)|refine(N.le_trans _ _ _(YiI2 X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d _ S0 x At v z kq Run Wq)_);vm_compute;discriminate]].
- let k:=eval hnf in(Yh guestFn_bal_encode_account)in change(Yh guestFn_bal_encode_account)with k in C.
inversion C;subst.
match type of Tail with reached ?a ?st _ _=>pose proof(YaT account_mark YehA Ych3 a st _ _ ltac:(exact(proj1(proj1 En)))ltac:(vm_compute;reflexivity)Tail)as Bad;discriminate Bad end.
Qed.
End Tail.
Section Tail.
Context {F:Type}(X Y:word 64->N->Prop)(s1:state 64 F)(hp acc:word 64)(rows:word 64->table_instance->Prop)(R:word 64->N->Prop)(out:word 64)(Q:word 64->table_instance->Prop)
(parts:word 64->N->Prop)(records:word 64->Prop)(zones:YzA).
Hypothesis Rd:Yrc X s1 hp acc rows R out Q.
Hypothesis Wc:YCv X Y s1 hp acc rows R Q parts records zones.
Hypothesis M1:mapped s1.
Context(d0:word 64).



Local Abbreviation enc:=(encoding s1 hp R out records zones).
Local Abbreviation Sem:=(sem s1 hp rows R out Q records zones d0).
Local Abbreviation Den:=(den s1 hp rows R Q records d0).
Local Abbreviation Calls:=(calls s1 hp rows R out Q records zones d0).
Local Abbreviation Account:=(account rows Q records).
Local Abbreviation Islist:=(Yadg s1 R records).


Local Abbreviation Triple:=(triple s1 hp rows R out Q records zones d0).
Local Abbreviation Spared:=(spared s1 hp R out records zones).


Local Abbreviation Holds:=(holds s1 hp rows R Q records d0).

Local Ltac plus_nine:=eapply(d_plus s1 hp rows R out Q records zones d0);[member|reflexivity|reflexivity|reflexivity].
Local Ltac dec T:=eapply(t_dec s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac dec0:=eapply(t_dec0 s1 hp rows R out Q records zones d0);tidy.
Local Ltac bind_with T:=eapply(t_bind s1 hp rows R out Q records zones d0);[T|reflexivity|tidy].
Local Ltac seq T:=eapply(t_seq s1 hp rows R out Q records zones d0);[T|tidy].
Local Ltac add_width:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[eapply(d_step s1 hp rows R out Q records zones d0);[member|reflexivity|member]|reflexivity]).
Local Ltac set0:=seq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
Local Ltac set_nine:=seq ltac:(eapply(t_set s1 hp rows R out Q records zones d0);[plus_nine|reflexivity]).
Local Ltac put_with T:=seq ltac:(eapply(Yccs s1 hp rows R out Q records zones d0);[T|reflexivity]).
Local Ltac YgV:=eapply(YbVt s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|apply YbSS].
Local Ltac u256_at:=eapply(YbVs s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate].
Local Ltac close:=eapply(YbRs s1 hp rows R out Q records zones d0);[member|reflexivity|vm_compute;discriminate|discriminate|apply Ybzp;discriminate|eapply(YbzZ s1 hp rows R out Q records zones d0);tidy].
Local Ltac known:=first[exact Rd|exact Wc|exact M1|member].
Local Ltac loop I:=eapply(t_loop s1 hp rows R out Q records zones d0 _ I);[vm_compute;reflexivity|vm_compute;reflexivity|vm_compute;reflexivity| | |].
Local Ltac next_index:=eapply(t_set0 s1 hp rows R out Q records zones d0).
Local Ltac inside:=vm_compute;reflexivity.
Local Ltac YaWK k:=dec ltac:(eapply(d_list _ _ s1 hp acc rows R out Q _ records zones)with(kind:=k);known).
Local Ltac dat:=dec ltac:(eapply d_dat;known).
Local Ltac cnt:=dec ltac:(eapply d_cnt;known).
Local Ltac sort_list:=seq ltac:(eapply t_call;eapply YbVr;known).
Local Ltac add_step:=add_width.


Local Ltac vt:=lazymatch goal with |-visit _ _ _ _ _ _ _ _ _ _ _ ?E _=>let E':=eval vm_compute in E in change E with E' end.
Local Ltac vb U T:=eapply(YcE7 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Yblb account_mark YalS eq_refl YVq);[inside|U|T|reflexivity|vt].
Local Ltac vi:=eapply(YcTN s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Yblb account_mark YalS eq_refl YVq);inside.
Local Ltac vsq T:=eapply(YcE9 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Yblb account_mark YalS eq_refl YVq);[inside|inside|T|vt].
Lemma tail_visited:visit s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Yblb[]access_tail.
Proof.
unfold access_tail.
vb ltac:(vi)ltac:(eapply Ychv;first[apply Yceb|known]).
vb ltac:(vi)ltac:(eapply YefT;known).
vsq ltac:(eapply t_call;eapply Yef2;[split;[reflexivity|vm_compute;discriminate]|member]).
eapply(YcE8 s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Yblb account_mark YalS eq_refl YVq);[inside|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(Yd4i s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Yblb account_mark YalS eq_refl YVq _[(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply YbDH;known).
dec0. set0. set0. dec0. dec0. dec0.
loop([(strlit "addrs",Keys 24)]).
{ bind_with ltac:(apply YefX).
seq ltac:(apply(t_if s1 hp rows R out Q records zones d0 _ _ _ _ keysenv);
[refine(YcDi s1 hp rows R out Q records zones d0 _ keysenv _ keysenv(drop(strlit "total")keysenv)(fun _=>True)_ _ _);[inside|eapply t_set0|inside]
|refine(YcDi s1 hp rows R out Q records zones d0 _ keysenv _ keysenv keysenv(fun _=>True)_ _ _);[inside|eapply t_skip|inside]]).
next_index. }
{ inside. }
set0. set0. dec0. dec0. dec0. set0.
loop([(strlit "addrs",Keys 24)]).
{ set0. next_index. }
{ inside. }
next_index. }
{ inside. }

vb ltac:(vi)ltac:(eapply Ychv;first[apply Yfj9|known]).
eapply(Ydef s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Yblb account_mark YalS eq_refl YVq);[inside|plus_nine|reflexivity|vt].
vsq ltac:(eapply(t_set0 s1 hp rows R out Q records zones d0)).
eapply(Yggb s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Yblb account_mark YalS eq_refl YVq _[(strlit "p",Hi 31);(strlit "buf",Hi 0);(strlit "addrs",Keys 24)]);[inside|inside|inside|inside|inside| | |].
{ bind_with ltac:(eapply YbDH;known).
bind_with ltac:(eapply(YcKE X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
add_width. next_index. }
{ inside. }
vb ltac:(vi)ltac:(eapply YbDH;known).
vb ltac:(eapply(encode_on X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member])ltac:(eapply(YcKE X Y s1 hp acc rows R out Q parts records zones Rd Wc M1 d0);[member|vm_compute;discriminate|member]).
eapply(avoid s1 hp rows R out Q records zones d0(Yh guestFn_bal_encode_account)Yblb account_mark YalS eq_refl YVq);inside.
Qed.
End Tail.
Lemma catalog_keys {F} X Y(u:state 64 F)hp0 acc R out s:
cataloging X Y u hp0 acc R out s ->keys_at_accounts s.
Proof.
intros(M & _ & (hp & rows & Q & parts & records & zones & _ & Rd & Wc) & _).
refine(tail_visited X Y s hp acc rows R out Q parts records zones Rd Wc M(n2w 0)s _).
split;[exact(YcPk X s hp acc rows R out Q records zones Rd M)|exists hp;split;[pose proof(proj2(proj1 Rd))as(_ & _ & _ & _ & _ & H & _ & _);exact H|intros x c[]]].
Qed.
End QdVS.

Module QcoO.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK QbMs.
Import Qb7y.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
 
Definition items_env(j cs r w1 lp cnt:word 64) (sv l m slot i q slots sc mark p d ad acc tmp:panSem.v 64):env:=
[(strlit "j",ValWord j);(strlit "cs",ValWord cs);(strlit "sv",sv);(strlit "r",ValWord r);(strlit "lp",ValWord lp);(strlit "n",ValWord cnt);(strlit "l",l);(strlit "m",m);(strlit "slot",slot);(strlit "i",i);(strlit "q",q);
(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Theorem items_goes n lp cnt sv l m slot i q slots sc mark p d ad acc tmp cs0 r w0 w a(kx:N ->Prop)kb kn kr h:w2n r<=YcQ+60 ->
w2n cs0=w2n r+9 ->a<=h ->
(forall k,k<=h+item_rate*(YcQ+200) ->kx k) ->
(forall j cs w1 w' k,w2n r+9<=w2n cs<=YcQ+100 ->(w2n cnt<=w2n cs-(w2n r+9) \/half<=w2n cnt) ->k<=h+10+item_rate*(w2n cs-(w2n r+9)) ->
kn(items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (inner 0(account_loop 0)) (items_env(n2w 0)cs0 r w0 lp cnt sv l m slot i q slots sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hr0 Hc Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists j cs w1:word 64,l0=items_env j cs r w1 lp cnt sv l m slot i q slots sc mark p d ad acc tmp /\w2n r+9<=w2n cs<=YcQ+100 /\w2n j<=w2n cs-(w2n r+9) /\a0<=h+item_rate*(w2n cs-(w2n r+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hc;unfold YcQ in *;lia|split;[change(w2n(n2w 0:word 64))with 0;lia|rewrite Hc,N.sub_diag;lia]]].
- intros l0 w2 a0(j & cs & w1 & -> & Fc & Jc & Co);unfold items_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+item_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold item_rate,YcQ in *;lia).
split;[apply Hp;unfold after,item_rate;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hp;numerals;lia].
match goal with In:copied[panSem.Val(Word(?b+?h)%w);_;panSem.Val(Word(?c-_)%w)]_ |- _=>unfold copied in In;closing b c h In end.
eexists _,_,_;split;[reflexivity|split;[lia|split;[rewrite(add_one j)by(unfold wrap,YcQ in *;lia);lia|numerals;lia]]].
+ apply Hn;[exact Fc| |unfold after;lia].
assert(Jh:w2n j<half)by(unfold half,YcQ in *;lia).
destruct(Qbym.signed_false j cnt Jh G)as[Q|Q];[left;lia|right;exact Q].
Qed.
End QcoO.

Module QcAI.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK QbMs QcoO.
Import Qb7y.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
 
Definition slots_env(i q w1:word 64) (slots:panSem.v 64) (sc mark p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",ValWord sc);(strlit "mark",ValWord mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Lemma Yg8V k p n kd tm:k<=sort_by[p;ValWord n;ValWord(n2w 40);kd;tm] ->k<=60000+300000*w2n n /\(half<=w2n n ->k<=1000).
Proof.
intro S;destruct(sort_by_forty p n kd tm)as(A & B);split;[lia|intro Big;pose proof(B Big)as C].
lia.
Qed.
Theorem slots_goes n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200)+10000000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+10000000000000000 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcQ in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ repeat first[match goal with |- Ycn3 _ _ _ _=>unfold Ycn3;cbv beta iota end|wstep].
all:rewrite ?be_steps_32 in *.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(Yg8V _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with |- sort_need _=>exact(eq_refl:(15?=40)=Lt)end).
all:idtac "left".
all:norm.
match goal with S:?k9<=60000+300000*w2n _ /\_ |- _=>destruct S as(Sa & Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+2000000000+k9)_ _ _ _ _)end.
* sums;unfold YcQ in *;lia.
* sums;reflexivity.
* numerals;lia.
* intros k9 Hk;apply Hp;numerals;lia.
* idtac "after items";match goal with |- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=YcQ+41)by(sums;unfold YcQ in *;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QcAI.

Module QdVT.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK QbMs QcoO.
Import Qb7y.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
 
Import QcAI.
Theorem Yle8 n ks cnt sc mark p d ad acc tmp q0 w0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200-w2n p)+1400000000000000 ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 80 n) (account_loop 0) (slots_env(n2w 0)q0 w0(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=slots_env i q w1(panSem.RStruct[ValWord ks;ValWord cnt])sc mark p d ad acc tmp /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold slots_env,encode_table;rewrite ?far_sort_literal;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50+1400000000000000 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcQ in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ repeat first[match goal with |- Ycn3 _ _ _ _=>unfold Ycn3;cbv beta iota end|wstep].
all:rewrite ?be_steps_32 in *.
all:try match goal with S:?k9<=sort_by[_;panSem.Val(Word ?m9);_;_;_] |- _=>let P9:=fresh "Sorted" in pose proof(Yg8V _ _ _ _ _ S)as P9;generalize dependent P9;intro end.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:try(match goal with |- sort_need _=>exact(eq_refl:(15?=40)=Lt)end).
all:idtac "left".
all:norm.
match goal with S:?k9<=60000+300000*w2n _ /\_ |- _=>destruct S as(Sa & Sb);refine(items_goes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(a0+2000000000+k9)_ _ _ _ _)end.
* sums;unfold YcQ in *;lia.
* sums;reflexivity.
* numerals;lia.
* intros k9 Hk;apply Hp;numerals;lia.
* idtac "after items";match goal with |- context[items_env _ _ ?r1]=>assert(Fr:w2n q+10<=w2n r1<=YcQ+41)by(sums;unfold YcQ in *;lia);generalize r1 Fr end.
clear Hx Hq Ha w0 a w;intros r1 Fr1 j cs w4 w5 k9 Fs Out Ck;unfold items_env,panSem.ValWord;cbv beta iota.
wwalk.
all:plain.
all:norm.
all:try payload.
all:try solve[apply Hp;numerals;lia].
all:do 2(try close_one;try solve[apply Hp;numerals;lia]).
all:idtac "closed".
eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End QdVT.

Module Qdf5.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK QbMs QcoO QcAI.
Import Qb7y Qbmv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Local Opaque Yr3 YXE.
 
Definition tail_env(kept:word 64) (rk sr hl4:panSem.v 64) (i q:word 64) (slots sc mark:panSem.v 64) (w1 p:word 64) (d ad acc tmp:panSem.v 64):env:=
[(strlit "kept",ValWord kept);(strlit "rk",rk);(strlit "sr",sr);(strlit "hl4",hl4);(strlit "i",ValWord i);(strlit "q",ValWord q);(strlit "slots",slots);(strlit "sc",sc);(strlit "mark",mark);(strlit "w",ValWord w1);(strlit "p",ValWord p);(strlit "dst",d);(strlit "addr",ad);(strlit "ad",acc);(strlit "tmp",tmp)].
Definition read_rate:N:=20000.
Theorem reads_goes n ks cnt sr hl4 q slots sc mark w1 p d ad acc tmp w a(kx:N ->Prop)kb kn kr h:w2n cnt<=read_limit ->a<=h ->
(forall k,k<=h+read_rate*(read_limit+1)+get_price ->kx k) ->
(forall i kept w' k,w2n kept<=read_limit ->k<=h+10+read_rate*read_limit ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 1) (tail_env(n2w 0) (panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q slots(ValWord sc)mark w1 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Few Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i kept:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots(ValWord sc)mark w1 p d ad acc tmp /\w2n kept<=w2n i<=read_limit /\a0<=h+read_rate*w2n i)).
- eexists _,_;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;unfold read_limit;split;lia].
- intros l0 w2 a0(i & kept & -> & (Ki & Ic) & Co);unfold tail_env,encode_table;reduce.
split;[apply Hx;unfold after,read_rate,read_limit in *;lia|split;intro G].
+ change(EL 1[panSem.Val(Word ks);panSem.Val(Word cnt)])with(panSem.Val(Word cnt))in G;cbv beta iota in G.
apply signed_true in G;[destruct G as[G1 G2]|unfold read_limit,half in *;lia].
assert(Ci:w2n i+1<=read_limit)by(lia).
wwalk.
all:try solve[apply Hx;unfold after,read_rate,YaO1,get_price,read_limit in *;lia].
all:assert(Ei:=add_one i ltac:(unfold wrap,read_limit in *;lia));assert(Ek:=add_one kept ltac:(unfold wrap,read_limit in *;lia)).
all:eexists _,_;split;[reflexivity|rewrite ?Ei,?Ek;unfold after,read_rate,YaO1,get_price in *;split;lia].
+ apply Hn;[lia|unfold after,read_rate,read_limit in *;lia].
Qed.
Theorem kept_goes n ks cnt sr hl4 kept slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 2) (tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p d ad acc tmp /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*50 ->kx k)by(intros k Hk;apply Hx;unfold slot_rate,YcQ in *;lia).
split;[apply Hp;unfold after,slot_rate;lia|split;intro G].
+ wwalk.
all:rewrite ?be_steps_32 in *.
all:plain.
all:try solve[apply Hp;numerals;lia].
all:eexists _,_,_;split;[reflexivity|sums;split;[unfold YcQ in *;lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem balances_goes n lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 3) ((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp2",ValWord lp2)::(strlit "n2",ValWord n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "balances".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem nonces_goes n lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+200-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 4) ((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp3",ValWord lp3)::(strlit "n3",ValWord n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "nonces".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
Theorem codes_goes n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark w0 p d ad acc tmp q0 w a(kx:N ->Prop)kb kn kr h:w2n p<=YcQ+31 ->
w2n q0=w2n p+9 ->a<=h ->
(forall k,k<=h+slot_rate*(YcQ+3000-w2n p) ->kx k) ->
(forall i q w1 w' k,w2n p+9<=w2n q<=YcQ+50 ->k<=h+10+slot_rate*(w2n q-(w2n p+9)) ->
kn((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp)w' k) ->
goes encode_table(Nat.add 30 n) (account_loop 5) ((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4(n2w 0)q0 slots sc mark w0 p d ad acc tmp)w a kx kb kn kr.
Proof.
intros Hp0 Hq Ha Hx Hn;show_loop;cbn[Nat.add].
apply(YfE(fun l0 _ a0=>exists i q w1:word 64,l0=((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p d ad acc tmp) /\w2n p+9<=w2n q<=YcQ+50 /\a0<=h+slot_rate*(w2n q-(w2n p+9)))).
- eexists _,_,_;split;[reflexivity|split;[rewrite Hq;unfold YcQ in *;lia|rewrite Hq,N.sub_diag;lia]].
- intros l0 w2 a0(i & q & w1 & -> & Fc & Co);unfold tail_env,encode_table;reduce.
assert(Hp:forall k,k<=a0+slot_rate*(50+(w2n q-(w2n p+9)))+slot_rate ->True)by auto.
split;[apply Hx;unfold after,slot_rate,YcQ in *;lia|split;intro G].
+ wwalk.
all:plain.
all:try payload.
all:try solve[apply Hx;numerals;lia].
all:try close_one.
all:try solve[apply Hx;numerals;lia].
all:idtac "codes".
all:eexists _,_,_;split;[reflexivity|split;[lia|numerals;lia]].
+ apply Hn;[exact Fc|unfold after;lia].
Qed.
End Qdf5.

Module QdVU.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK QbMs QcoO QcAI Qdf5.
Import Qb7y Qbmv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Ltac needs:=match goal with |- sort_need _=>first[exact(eq_refl:(15?=40)=Lt)|exact(eq_refl:(15?=32)=Lt)|exact(eq_refl:(15?=24)=Lt)|exact(eq_refl:(15?=16)=Lt)]end.
Ltac runs Hx:=wwalk;try needs;rewrite ?be_steps_32 in *;plain;try payload;try solve[apply Hx;numerals;lia];try close_one;try solve[apply Hx;numerals;lia].
Lemma last_header(d np h st9:word 64):st9=(d+n2w 9)%w ->w2n d<YcQ ->1<=w2n h ->w2n h<=9 ->w2n st9+1<=w2n np ->w2n np<=YcQ+9 ->
inside(d+h)%w(w2n(np-(d+n2w 9))%w) ->
w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n st9) /\w2n d+w2n(h+(np-(d+n2w 9)))%w<=YcQ+9.
Proof.
intros -> D H1 H9 L T In;assert(E9:=small_add d 9 ltac:(unfold YcQ in *;lia)ltac:(lia)).
destruct(close_list d np h D(conj H1 H9)ltac:(lia)ltac:(unfold YcQ in *;lia)In)as(El & Et & Top).
cbv zeta in El,Et,Top.
assert(Eh:w2n(h+(np-(d+n2w 9)))%w=w2n h+(w2n np-w2n(d+n2w 9)%w))by(rewrite(cursor_add h(np-(d+n2w 9))%w)by(unfold YcQ in *;lia);lia).
split;[exact Eh|rewrite Et in Top;rewrite Eh;lia].
Qed.
Ltac ending_with d np h st9 Ep In D H1 H9 Hr:=
let E:=fresh "Eh" in let T:=fresh "Td" in unfold copied in In;
destruct(last_header d np h st9 eq_refl D H1 H9 ltac:(lia)ltac:(lia)In)as(E & T);apply Hr;unfold account_out;rewrite E in *.
Ltac ending Hr:=lazymatch goal with D:w2n ?d<YcQ,Ep:w2n(?np-(?d+n2w 9))%w=w2n ?np-w2n ?st9,In:copied[panSem.Val(Word(?d+?h)%w);_;_]_,H1:1<=w2n ?h,H9:w2n ?h<=9 |- _=>ending_with d np h st9 Ep In D H1 H9 Hr end.
Lemma vc_open T n p e0 w a kx kb kn kr:YbII p=false ->goes T(Datatypes.S n)p e0 w a kx kb kn kr ->Qi2.vc T(goes T n)p e0 w a kx kb kn kr.
Proof. destruct p;cbn[YbII];intros L H;try discriminate L;exact H. Qed.
Ltac old_costs:=repeat match goal with H:?k<=_ |- _=>is_var k;clear H end.
 
Ltac stage base p a HP HA:=match goal with st9:=_:word 64 |- _=>match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcQ+9 |- goes _ _ _ _ _ ?a0 _ _ _ _=>
assert(HP:w2n st9+1<=w2n np<=YcQ+9)by lia;assert(HA:a0<=base+list_rate*(w2n np-w2n st9))by(numerals;lia);
clear N T;old_costs;revert HP HA;generalize a0;generalize np;intros p a HP HA end end.
Ltac seg thm Hx:=match goal with |- goes _ _ _ _ _ ?a0 _ _ _ _=>eapply thm with(h:=a0)end;[lia|sums;reflexivity|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;numerals;lia|].
 
Fixpoint after_loops(n:nat) (p:prog 64):prog 64:=match p with
| Seq(While _ _)q=>match n with O=>q|S n=>after_loops n q end
| Seq _ q=>after_loops n q | Dec _ _ _ q=>after_loops n q | DecCall _ _ _ _ q=>after_loops n q | _=>panLang.Skip end.
Definition codes_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 5(Yh guestFn_bal_encode_account))in exact p).
Definition kept_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 2(Yh guestFn_bal_encode_account))in exact p).
Definition reads_rest:prog 64:=ltac:(let p:=eval cbv beta iota zeta delta[after_loops guestFn_bal_encode_account Yh panLang.body]in(after_loops 1(Yh guestFn_bal_encode_account))in exact p).
Ltac joins_with G:=cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,codes_rest,kept_rest,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;reduce in G;exact G.
Theorem codes_end n lp4 n4 l4 hl9 lp3 n3 l3 hl7 lp2 n2 l2 hl5 kept rk sr hl4 slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->w2n p+9<=w2n q<=YcQ+50 ->
a<=2110000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_base+account_rate*(YcQ+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 60 n)codes_rest((strlit "lp4",ValWord lp4)::(strlit "n4",ValWord n4)::(strlit "l4",l4)::(strlit "hl9",hl9)::(strlit "lp3",lp3)::(strlit "n3",n3)::(strlit "l3",l3)::(strlit "hl7",hl7)::(strlit "lp2",lp2)::(strlit "n2",n2)::(strlit "l2",l2)::(strlit "hl5",hl5)::tail_env kept rk sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PD FqV CkV Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
all:match goal with N:w2n ?np=_+_+_,T:w2n ?np<=YcQ+9 |- _=>
let Ep:=fresh "Ep" in assert(Ep:w2n(np-(d+n2w 9))%w=w2n np-w2n st9)by(apply sub_value;change(w2n st9<=w2n np);lia);rewrite ?Ep in * end.
all:try solve[apply Hx;numerals;lia].
all:ending Hr.
all:try(split;[assumption|split;[lia|split;[lia|numerals;lia]]]).
Qed.
 
Theorem kept_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->w2n p+9<=w2n q<=YcQ+50 ->
a<=850000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w)+10+slot_rate*(w2n q-(w2n p+9)) ->
(forall k,k<=account_base+account_rate*(YcQ+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 170 n)kept_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA FqS CkS Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold codes_rest,kept_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
stage 1270000000000000 pB aB PB HA2.
seg balances_goes Hx.
intros iT qT wT xT kT FqT CkT;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 1690000000000000 pC aC PC HA3.
seg nonces_goes Hx.
intros iU qU wU xU kU FqU CkU;unfold tail_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 2110000000000000 pD aD PD HA4.
seg codes_goes Hx.
intros iV qV wV xV kV FqV CkV;cbv beta iota.
epose proof(codes_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PD FqV _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
End QdVU.

Module QdVV.
Import QdVT.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK QbMs QcoO QcAI Qdf5.
Import QdVU.
Import Qb7y Qbmv.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
Theorem reads_end n ks cnt sr hl4 kept slots sc mark i q w1 p(d:word 64)ad acc tmp w a(kx:N ->Prop)kr:
w2n(d+n2w 9)%w<YcQ ->w2n(d+n2w 9)%w+1<=w2n p<=YcQ+9 ->
a<=445000000000000+list_rate*(w2n p-w2n(d+n2w 9)%w) ->
(forall k,k<=account_base+account_rate*(YcQ+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table(Nat.add 180 n)reads_rest(tail_env kept(panSem.RStruct[ValWord ks;ValWord cnt])sr hl4 i q slots sc mark w1 p(ValWord d)ad acc tmp)w a kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Dt PA HAR Hx Hr;unfold tail_env,panSem.ValWord;cbv beta iota;unfold reads_rest,encode_table;rewrite ?far_sort_literal;cbn[Nat.add].
set(st9:=(d+n2w 9)%w)in *.
runs Hx.
seg kept_goes Hx.
intros iS qS wS xS kS FqS CkS;cbv beta iota.
epose proof(kept_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA FqS _ Hx Hr)as G;joins_with G.
Unshelve. all:first[match goal with W:world |- world=>exact W end|change(d+n2w 9)%w with st9;numerals;lia].
Qed.
Theorem account_goes d ad acc tmp w(kx:N ->Prop) (kr:panSem.v 64 ->world ->N ->Prop):
(forall k,k<=account_base+account_rate*(YcQ+10000-w2n(d+n2w 9)%w) ->kx k) ->(forall v w' k,account_out d v k ->kr v w' k) ->
goes encode_table 200(Yh guestFn_bal_encode_account) [(strlit "dst",ValWord d);(strlit "addr",ValWord ad);(strlit "ad",ValWord acc);(strlit "tmp",ValWord tmp)]w 0 kx(fun _ _=>kx) (fun _ _=>kx)kr.
Proof.
intros Hx Hr;unfold encode_table;rewrite ?far_sort_literal;unfold guestFn_bal_encode_account.
wwalk.
all:rewrite ?steps_20 in *.
all:try solve[paid Hx].
set(st9:=(d+n2w 9)%w)in *.
match goal with P:YNy _ _ |- goes _ _ _((_,_)::(_,panSem.Val(Word(?p+_)%w))::(_,panSem.RStruct[panSem.Val(Word ?ks);panSem.Val(Word ?cnt)])::(_,panSem.Val(Word ?sc))::(_,panSem.Val(Word ?mark))::(_,panSem.Val(Word ?w0))::_) ?w' ?a _ _ _ _=>
assert(Fp:w2n st9<YcQ /\w2n st9+1<=w2n p<=YcQ+31)by
(plain;split;[assumption|rewrite cursor_add by(unfold YcQ in *;lia);lia]);
assert(Ha:a<=405000000000000+list_rate*(w2n p-w2n st9))by(plain;numerals;lia);
revert Fp Ha;generalize a;generalize p;generalize w0 sc mark w' end.
clear -Hx Hr;intros w0 sc mark w' p a0(Dt & Pt)Ha.
refine(Yle8 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a0 _ _ _ _ _).
- lia.
- sums;reflexivity.
- lia.
- intros k9 Hk;apply Hx;numerals;lia.
- intros i q w1 w2 k9 Fq Ck;unfold slots_env,panSem.ValWord;cbv beta iota.
runs Hx.
stage 425000000000000 pA aA PA HA1.
match goal with K:local_rows(panSem.RStruct[panSem.Val(Word ?x);panSem.Val(Word ?y)]) |- _=>assert(Few:w2n y<=read_limit)by exact K;clear K end.
eapply reads_goes with(h:=aA);[exact Few|lia|let Hk:=fresh "Hk" in intros ? Hk;apply Hx;clear Few;unfold read_rate,read_limit in *;numerals;lia|].
clear Fq;intros iR kept wR kR Kk CkR.
assert(HAR:kR<=445000000000000+list_rate*(w2n pA-w2n st9))by(clear Few;unfold read_rate,read_limit in *;lia).
clear CkR Kk Few HA1;unfold tail_env,panSem.ValWord;cbv beta iota;reduce.
epose proof(reads_end _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Dt PA HAR Hx Hr)as G;cbn[Nat.add]in G;apply vc_open in G;[|reflexivity];unfold encode_table,reads_rest,tail_env in G;rewrite ?far_sort_literal in G;revert G;reduce;intro G;exact G.
Unshelve. all:assumption.
Qed.
End QdVV.

Module QdVW.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml Qbym QaRs QAL QbFc QaVK Qa6c Qa7K Qbhd.
Import QaVI Qb6y.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Import Qa7L QbMs QdVV QcoN QbIx QbQU Qdf3 Qbfi.
Theorem account_ok {F}(s:state 64 F):keys_at_accounts s ->Qa6f.spec_ok YPs s(strlit "bal_encode_account")account_spec.
Proof.
intros Cap;eapply(QbQU.body_ok YPs s encode_table 200 _ _ _(Yh guestFn_bal_encode_account));[intros u R;exact(encode_table_ok F _ u(proj1(Cap u R)) (proj1(proj2(Cap u R))) (proj2(proj2(Cap u R))))|found|reflexivity|].
intros vs w kx kr Sh[Hx Hr].
destruct vs as[|[[d]|?|? ?] [|[[a]|?|? ?] [|[[b]|?|? ?] [|[[c]|?|? ?] [|? ?]]]]];try discriminate Sh;clear Sh.
exact(account_goes d a b c w kx kr Hx Hr).
Qed.
End QdVW.

Module QdVX.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ.
Import Qiz Qsx Qi2 QoY.
Import Qyy QDB QE5 QpT Qb6 Qb3 QaLB Qml.
Open Scope N_scope.
Local Opaque evaluate Yi source_work Yv9.
Local Abbreviation spec_ok F:=(@Qi2.spec_ok F).
 
Definition with_price(l:decname ->option N)f0 q:decname ->option N:=fun f=>if bool_decide(f=f0)then q else l f.
Definition body_of f:=match FLOOKUP Yi f with Some(_,(b,_))=>b|None=>panLang.Skip end.
Lemma with_price_sound {F} l f0 q:@Ydk F l ->(forall n,q=Some n ->@Ycm F YI(body_of f0)n) ->@Ydk F(with_price l f0 q).
Proof.
intros E H f ps p sh n D;unfold with_price;destruct(bool_decide _)eqn:B;[|exact(E _ _ _ _ _ D)].
apply bool_decide_spec in B;subst f;intro Q;pose proof(H n Q)as R;unfold body_of in R;rewrite D in R;exact R.
Qed.
Lemma set_body:body_of(strlit "htab_set")=Yh guestFn_htab_set.
Proof. vm_compute;reflexivity. Qed.

Definition set_literal:N:=6349299548827.
Lemma set_literal_sound {F}:@Ycm F YI(Yh guestFn_htab_set)set_literal.
Proof. exact(Qbyc.YbyW F). Qed.
Definition table_lookup:=with_price Ydek(strlit "htab_set") (Some set_literal).
Lemma table_lookup_sound {F}:@Ydk F table_lookup.
Proof. apply with_price_sound;[exact YfhG|intros n[= <-];rewrite set_body;exact set_literal_sound]. Qed.
Definition ensure_price:N:=11617701800581.
Lemma ensure_checked:Yl0 table_lookup 2(Yh guestFn_bal_ensure_account)=Some ensure_price.
Proof. vm_compute;reflexivity. Qed.
Definition ensure_lookup:=with_price table_lookup(strlit "bal_ensure_account") (Some ensure_price).
Lemma ensure_body:body_of(strlit "bal_ensure_account")=Yh guestFn_bal_ensure_account.
Proof. vm_compute;reflexivity. Qed.
Lemma ensure_lookup_sound {F}:@Ydk F ensure_lookup.
Proof. apply with_price_sound;[exact table_lookup_sound|intros n[= <-];rewrite ensure_body;exact(Yacr _ 2 table_lookup_sound _ _ ensure_checked)]. Qed.
Lemma counted_spec F f ps body sh k n:FLOOKUP Yi f=Some(ps,(body,sh)) ->Yl0 ensure_lookup 2 body=Some k ->k<=n ->spec_ok F f(Ygt n).
Proof.
intros D Q L;eapply YyI;[exact D|].
intros s r t j M E Nt W;exact(N.le_trans _ _ _(Yacr _ 2 ensure_lookup_sound _ _ Q s r t j M E Nt W)L).
Qed.

Definition YgKn p:=match Yl0 ensure_lookup 2(Yh p)with Some k=>k|None=>0 end.
Definition read_cost:=Eval vm_compute in YgKn guestFn_add_storage_read.
Definition touch_cost:=Eval vm_compute in YgKn guestFn_add_touched_account.
Print read_cost. Print touch_cost.
Theorem add_read_spec F:spec_ok F(strlit "add_storage_read") (Ygt read_cost).
Proof. eapply(counted_spec _ _ _(Yh guestFn_add_storage_read));[found|found|apply N.le_refl]. Qed.
Theorem add_touched_spec F:spec_ok F(strlit "add_touched_account") (Ygt touch_cost).
Proof. eapply(counted_spec _ _ _(Yh guestFn_add_touched_account));[found|found|apply N.le_refl]. Qed.
End QdVX.

Module QdVY.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Import Qbx0 Qcm QbO Qcu Qax QfC Qf1 QT.


Import QbBk QaRq QbEC QKS Qah QJ Qbbj.



Import Qyy QDB QE5 QaLB QaFc QaRs QAL Qa4U QaVK Qa6c Qa7K Qbhd Qa7L.
Import Qag5 Qu6 Qrp Qb3 Qay QaH QdG.

Local Opaque source_work.
Local Abbreviation YbV:=(Qdx.YbV).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import QdVX.
Definition list_table:Qi2.specs:=[
(strlit "htab_item",Ybgm);(strlit "add_storage_read",QoY.Ygt read_cost);
(strlit "add_touched_account",QoY.Ygt touch_cost)].
Lemma list_table_ok F:@Qi2.specs_ok F list_table.
Proof. unfold list_table;repeat apply Qi2.specs_cons;[exact(item_ok F)|exact(add_read_spec F)|exact(add_touched_spec F)|apply Qi2.specs_nil]. Qed.
Definition scan_rate:=Eval vm_compute in N.max read_cost touch_cost+1000.
Print scan_rate.
Definition scan_limit:N:=3932157.
Definition scan_cost:N:=10+scan_rate*(scan_limit+1).
Theorem short_scan n p src name(cap tab:word 64)w(kx:N ->Prop)kn:w2n cap<=scan_limit ->
(forall k,k<=scan_cost ->kx k) ->(forall l w' k,k<=scan_cost ->kn l w' k) ->
(p=list_loop 0 /\src=strlit "sr" /\name=strlit "s") \/(p=list_loop 1 /\src=strlit "ar" /\name=strlit "s2") ->
goes list_table(Nat.add 20 n)p[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)]w 0 kx(fun _ _=>kx)kn(fun _ _=>kx).
Proof.
intros Small Hx Hn[(-> & -> & ->)|(-> & -> & ->)];show_list;cbn[Nat.add].
1:apply(YfE(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "sr",ValWord tab)] /\w2n i<=w2n cap /\a0<=scan_rate*w2n i)).
3:apply(YfE(fun l0 _ a0=>exists i:word 64,l0=[(strlit "i",ValWord i);(strlit "cap",ValWord cap);(strlit "ar",ValWord tab)] /\w2n i<=w2n cap /\a0<=scan_rate*w2n i)).
1,3:eexists;split;[reflexivity|change(w2n(n2w 0:word 64))with 0;split;lia].
all:intros l0 w2 a0(i & -> & Ih & Co);unfold list_table;reduce;unfold scan_cost,scan_limit in *.
all:split;[apply Hx;unfold after,scan_rate in *;lia|split;intro G].
2,4:apply Hn;unfold after,scan_rate in *;lia.
all:destruct(QaFc.signed_true i _ ltac:(unfold half;lia)G)as[G1 G2];assert(Ei:=YahY i ltac:(unfold half;lia)).
all:lwalk;try solve[apply Hx;unfold after,scan_rate,read_cost,touch_cost,half in *;lia].
all:eexists;split;[reflexivity|rewrite Ei;unfold after,scan_rate,read_cost,touch_cost,half in *;split;lia].
Qed.
Lemma scan_env {F}(s:state 64 F)cap tab src:Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s src tab ->
Qi2.env_is s[(strlit "i",ValWord(n2w 0));(strlit "cap",ValWord cap);(src,ValWord tab)].
Proof.
intros A B C x v u;cbn[assoc];unfold Ya in *.
destruct(YfA x(strlit "i"))as[->|_];[congruence|destruct(YfA x(strlit "cap"))as[->|_];[congruence|destruct(YfA x src)as[->|_];[congruence|discriminate]]].
Qed.
Lemma read_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "sr")tab ->
w2n cap<=scan_limit ->YbV s read_loop scan_cost.
Proof.
intros M I C T L;change read_loop with(list_loop 0).
refine(QoY.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_introl(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
Lemma touched_loop_work {F}(s:state 64 F)cap tab:mapped s ->Ya s(strlit "i") (n2w 0) ->Ya s(strlit "cap")cap ->Ya s(strlit "ar")tab ->
w2n cap<=scan_limit ->YbV s touched_loop scan_cost.
Proof.
intros M I C T L;change touched_loop with(list_loop 1).
refine(QoY.goes_work F list_table 20 _ s _ _(list_table_ok F)M(scan_env s cap tab _ I C T) (fun w _=>_)).
refine(short_scan 0 _ _(strlit "s2")cap tab w _ _ L(fun _ H=>H) (fun _ _ _ H=>H) (or_intror(conj eq_refl(conj eq_refl eq_refl)))).
Qed.
End QdVY.

Module QdVZ.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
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
Import QN QT QU Qc2 QfZ QZ QaJ QaX QaB Qav QaF Qpi Qbc QbN.
Import Q5e QcE Qf2 QaY Q3T.
Import QY Qak QcJ QPi QdB.
Import Qah Qad Qae QaL Qaq QfB QDS QrA QakP.
Import QTJ QT4.
Import QUC Qals QrJ QTU.
Import alignment.
Import Qar Qcd QrC Q4D QF6 QXu Qjo QkQ QeE Qe0 Qa4 QFL QgP Qja.

Import QfB QrJ QQq.
Import Qti QDS QrA QwR Qea Qbd Q23 Qala QaiQ QbI.
Import QfL Qh6 Qe2 Qdk QlE Qmx QkA Qc9 QfJ.
Import QBA Qds QaI QajT Qaf QbJ QG.
Import Qg0 QiA Qzl QYj QakA.

Import Qim.

Import QN QT QU QY QZ Qae QQ Qad Qac QaF QaJ QaX.
Import Qat QaB Qfe QgM QJ QaL Qaq QbT Qs5 QUh QFe QcD.
Import QWF Qo0 Qco Qpi QTJ QakQ QTU QT4 QXE.
Import SourceSemantics.
Import extra.
Import Qim QcE QFe QgM QaB Qpi QUh Qs5.

Import Qe2.
Import QakB.
Import Qmy QhU QdK QaS Qoi QrC.



Import Q6e.

Import Qay QaH QuL Qme Qfi Qb6 QmE Qgn QgV QaC QmG Qa7.
Import Qap Qdl Qik Qk9 Qgk QkN Qid QlN QsR QuM Qd0 QnO.
Import QwW QHY QLC Qa0 Qex Q7t QajA QwH Qki Q2i QagC.
Import Q2w Qjd Qk3 Q0N Qak1 QxH Qdx QnG Qfu Qah6 QZa Qvx.
Import Q1D QHa Q1g QiL Q27 QIC Q2V Q4p Q4q Q5B.
Import QJ1 Q1h QlD QYM QYB Qaas Qmi QkU Qai8 Qah5 Q4T.
Import QHy Q8k Q3Z Qalq Qal5 QamO QwX Q54 Qami QamP QamE.
Import Qanx Qal4 QamT QQp Qanz Qaih QanA Q6L Qr4 Q8Y.
Import Qany QanB QQF QMs QsO QmM QPv QOV QPI.
Import Qtc QPJ QxJ QJ0 Qf4 QeQ QNv QPp QP0 Qra QPK QQz.
Import QaG QQo Qgr QaA Qa9 QNQ QQW QQb QAb Qahm.
Import QVm QabX QalM Qamk Qaml QahP Qaii Qam8 QVn Qam9 QalN.
Import Qabc Q66 QvE QDq QMh QX4 Q2H.
Import QTH QAu QamU Qfp Qli Qaoc Qani Qaec QGK QKv.
Import Qad1 QabT QOt QUH QanX Qal6 Qanh QTo QTp.
Import QQ7 QTG QT1 QTT QnD QBo QUQ Qbf Q7F QamJ.
Import QaaM Qco QaO.

Import Qag Qcv QaP QbL Qfw QdF Qc7 Qbl QcG QkH Qai QbG.
Import Qg7 QfO Qcg Qaa Qlf QlQ QlR Qlh Qh3 Qi5.
Import Qda QiE QhT QlS Qlx QlU Qhg QjT Qls QlW.
Import QlX Qlw Qdp QmB Qnd Qud Qbs Qlm QtH Qq8.
Import Qgt.
Import Q7T QNM.

Import QnP.

Import Q5m Qapy QaqI QI7.
Import QzT.

Import Base.
Import Qkr QiG Qqq QIJ QNn QSp QSB QO7 Qde Qe4 QarI QaW.
Import QcN QPj QRU QRf QS5 QUT Qao6 QOX QNq Qmo QfI.
Import Qfo Qei Qax QagD Qao Qch QDf QLZ QaZ QbB.
Import QarK QzT QnP Q7T.

Import SourceSemantics.
Import list.
Import finite_map alist.
Import Qasg Qab Qr1 QXW Qew QxM QbU Qbw ProtectedGlobal.
Import Qd3 Q94 Qam QcQ QadL.
Import Qag8 Q0O Qaad QafY Qo2 Qapl Q75 Qaqh QbD.
Import QpL QaaM.


Import QqR Qa8 Ql8 Qjm Qhj QZx QZJ Qbt QyS Qe7 QaM QaQ.
Import QBH QbF Qft Qkp QnN.
Import QnS Qac1 QiW Qei QhO.

Import Qalt QdS.
Import list.

Import Qakc.

Open Scope N_scope.
Local Opaque evaluate Yi.


Import QaD8 QjG Qx1 QgC Qc4 QG Qe4 Qar Qxe QdJ QaIK QaHs QaIL QvM QiI QQ Qfo Qew.

Import QaAu.
Import Qagu QaCt QauO QaBd.
Import QaVG.
Import QdP QaC Qt5 Qvy Qlw Qdp.
Import QiW Qac1.
Import QaD7 QaWr.
Import QaRq.

Import Qo0 Qs5 QFe QpL.
Import QmA.
Import Qa2m QnS Quo QzT QAQ QrA QfB QDS.
Import Qim QUC QTJ QTU QT4 QnP QNM Qaq.

Import Qa1u Qa0x Qa2n Qa6a Qgh Qln Qdf Qat QaP.

Import Qa7D Qa7E Qac QmM QhY QaU0 QfL Qco Qe0 Qiz Qae Qad.


Import Qa8X QMr QTg QgM Qgh.

Import Qbaj Qlt.

Import Qbbk QbcF.

Import Qbx0 Qcm QbO Qcu Qax QfC Qf1 QT.


Import QbBk QaRq QbEC QKS Qah QJ Qbbj.



Import Qyy QDB QE5 QaLB Qbym QaRs QAL QbFc QaVK Qa6c Qa7K Qbhd Qa7L.
Import Qag5 Qu6 Qrp Qb3 Qay QaH QdG.

Local Opaque source_work.
Local Abbreviation YbV:=(Qdx.YbV).
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Import Qc4 Qx1 Qco QfL Qav0 QbiV Qbfi Qa0E.
Local Definition sourceBase:N:=2701131776.
Import Qbms QbIx QbQU QbMs QcoN.
Definition keys_at_accounts {F}(s:state 64 F):Prop:=forall en,
reached YPs s(Yh guestFn_bal_encode_account)en ->
Ybj9(Yh guestFn_bal_encode_account)en(Yh guestFn_htab_keys)local_rows /\
quick_members(Yh guestFn_bal_encode_account)en /\ Yc3n(Yh guestFn_bal_encode_account)en.
Lemma directory_pairs {F}(s:state 64 F)hp tab segs recs zones:mapped s ->YcF s hp tab segs recs zones ->
FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YWW s tab YNl.
Proof.
intros M(_ & Name & _ & _ & Index & _);split;[exact Name|].
destruct Index as[(ks & ns & ord & half & Lay & _)|((ks & ns & ord & half & pos & nx & _ & Ready & Range & Twice & _) & _)].
- exists(n2w 0);split;[apply Lay|vm_compute;discriminate].
- destruct Ready as((Lay & _) & _);exists pos;split;[apply Lay|].
pose proof(YbJc _ _ _ _ _ _ _ _ _ M Lay)as(L & _).
change(2*half<=3932157)in L;unfold YNl;lia.
Qed.
Lemma cataloged_pairs {F}(X Y:word 64->N->Prop)(u:state 64 F)hp acc R out s:cataloging X Y u hp acc R out s ->
exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YWW s tab YNl.
Proof. intros(M & _ & (h & rows & Q & parts & records & zones & _ & _ & (Dir & _)) & _);exists acc;exact(directory_pairs s h acc parts records zones M Dir). Qed.

Section Priced.
Context {F:Type}.
Hypothesis Accounts:forall s:state 64 F,keys_at_accounts s ->
Qa6f.spec_ok YPs s(strlit "bal_encode_account")QcoN.account_spec.
Lemma count_ok(s:state 64 F):keys_at_accounts s ->Qa6f.specs_ok YPs s count_table.
Proof. intros A;refine(Qa6f.specs_cons _ _ _ _ _(Accounts s A)_).
exact(Qa6f.YeE9 _ _ _(Qa0E.count_table_ok F)).
Qed.
Lemma tail_short_work(s:state 64 F):keys_at_accounts s ->mapped s ->(exists tab,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\YWW s tab YNl) ->
YbV s YPs few_tail_cap.
Proof.
intros Cap M(tab & Name & pos & Slot & Le).
destruct(YbAP F s[strlit "ar";strlit "i";strlit "cap";strlit "sr"])as(vs & L & En).
destruct vs as[|ar[|i[|cap[|sr[|? ?]]]]];try discriminate L.
refine(QbQU.goes_work YPs s count_table 150 YPs s _ few_tail_cap(count_ok s Cap) (reached_root _ _)M En _);intros w(Wm & Wg);destruct Slot as(_ & Slot).
apply tail_few;[|intros k K;exact K].
intros t G;rewrite <-Wg,Name in G;injection G as <-.
unfold YgV;rewrite <-Wm;unfold Yj in Slot;rewrite Slot;exact Le.
Qed.
Import QdVY.
Definition few_scanned_cap:N:=2*scan_cost+few_tail_cap+28.
Theorem list_work_few(X Y:word 64->N->Prop)(start en:state 64 F)hp acc rows R out Q parts records zones bs r8 r24 c8 c24:
(forall s,cataloging X Y en hp acc R out s ->keys_at_accounts s) ->
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start listbody en ->
Yrc X en hp acc rows R out Q ->YCv X Y en hp acc rows R Q parts records zones ->
FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs) ->88<=w2n bs ->X(n2w 88)(w2n bs+80-88) ->
Yj en bs 8=Word(Yv r8) ->Yj en bs 24=Word(Yv r24) ->
Yay en hp r8 ->Yay en hp r24 ->Yas r8=20 ->Yas r24=52 ->
(forall b n,YV r8 b n ->X b n /\Y b n) ->(forall b n,YV r24 b n ->X b n /\Y b n) ->
Yj en(Yv r8)24=Word c8 ->w2n c8<=scan_limit ->Yj en(Yv r24)24=Word c24 ->w2n c24<=scan_limit ->
YbV en listbody few_scanned_cap.
Proof.
intros Keys Ms Bs At Rd Wc Gb Lb Xb C8 C24 I8 I24 B8 B24 S8 S24 V8 L8 V24 L24.
pose proof(path_mapped _ _ _ _ Ms At)as Men;rewrite QaGL.Ybm0 in *;unfold QaGL.first_part in *.
assert(Cat0:cataloging X Y en hp acc R out en).
{ split;[exact Men|split;[reflexivity|split;[exists hp,rows,Q,parts,records,zones;exact(conj(N.le_refl _)(conj Rd Wc))|reflexivity]]]. }
eapply Ydfm.
apply Y7z;intros sr E1.
pose proof(QaGL.field_word en bs 24 sr Gb E1)as Vsr;rewrite C24 in Vsr;change(sr=ValWord(Yv r24))in Vsr;subst sr.
pose proof(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ _ _ E1(QaGL.one_shape _ _ _ E1)))as At1.
apply Y7z;intros cp E2.
pose proof(reached_child _ _ _ _ _ _ At1(dec_run _ _ _ _ _ _ E2(QaGL.one_shape _ _ _ E2)))as At2.
assert(Vcp:cp=ValWord c24).
{ rewrite<-(f_equal Val V24:Val(Yj en(Yv r24)24)=ValWord c24);refine(YaWN _(strlit "sr")24 _ _ _ E2);unfold Ya;looks;reflexivity. }
subst cp;apply Y7z;intros iv E3.
assert(Vi:iv=ValWord(n2w 0))by(cbn[eval]in E3;injection E3 as <-;reflexivity);subst iv.
pose proof(reached_child _ _ _ _ _ _ At2(dec_run _ _ _ _ _ _ E3 eq_refl))as At3;clear At1 At2.
set(s3:=set_var(strlit "i")_ _)in *.
assert(Cat3:cataloging X Y en hp acc R out s3)by exact(YY9 X Y en en s3 hp acc R out eq_refl eq_refl Cat0).
assert(L3:Ya s3(strlit "sr")(Yv r24))by(unfold s3,Ya;looks;reflexivity).
assert(P3:Ya s3(strlit "cap")c24)by(unfold s3,Ya;looks;reflexivity).
assert(I3:Ya s3(strlit "i")(n2w 0))by(unfold s3,Ya;looks;reflexivity).
assert(G3:FLOOKUP(globals s3)(strlit "bs")=Some(ValWord bs))by exact Gb.
clearbody s3;clear E1 E2 E3.
apply Ys3;[exact(read_loop_work s3 c24 _(proj1 Cat3)I3 P3 L3 L24)|intros s4 Lp1].
pose proof(YbDK X Y start en hp hp acc R out r24 I24 B24 S24 Ms Bs s3 s4(reached_child _ _ _ _ _ _ At3(seq_left_run _ _ _))Cat3 L3 Lp1)as Cat4.
destruct location_keys_checked as(_ & _ & CBs & _).
pose proof(Yao _ _ CBs(read_loop,s3)(proj1(proj1 Cat3))ltac:(vm_compute;reflexivity)_ _ Lp1)as G4;cbn[snd]in G4;rewrite G3 in G4.
pose proof(reached_child _ _ _ _ _ _ At3(seq_right_run _ _ _ _ Lp1))as At4;clear At3.
unfold QaGL.YbPv in *;apply Y7z;intros ar E5.
pose proof(QaGL.field_word s4 bs 8 ar G4 E5)as Var8.
pose proof(w2n_lt bs)as Wb;change(dimword 64)with 18446744073709551616 in Wb.
assert(In8:Yj s4 bs 8=Yj en bs 8).
{ refine(proj2(proj2(proj2 Cat4))_ _ _ Xb _);unfold YA.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl Xb))))as(Bx & _).
change(w2n(n2w 88:word 64))with 88 in *;pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
rewrite In8,C8 in Var8;change(ar=ValWord(Yv r8))in Var8;subst ar.
pose proof(reached_child _ _ _ _ _ _ At4(dec_run _ _ _ _ _ _ E5(QaGL.one_shape _ _ _ E5)))as At5;clear At4.
assert(Head:Yj s4(Yv r8)24=Word c8).
{ rewrite<-V8;assert(Seg:YV r8(Yv r8)88)by(unfold YV,YJE,Ytq;auto 6).
refine(proj2(proj2(proj2 Cat4))_ _ _(proj1(S8 _ _ Seg))_);unfold YA.
pose proof(proj2(proj2(proj1(proj2(proj1(proj1 Rd)))_ _(or_introl(proj1(S8 _ _ Seg))))))as(Bx & _).
pose proof(w2n_lt hp)as Wh;change(dimword 64)with 18446744073709551616 in Wh.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
set(s5:=set_var(strlit "ar")_ s4)in *.
assert(Cat5:cataloging X Y en hp acc R out s5)by exact(YY9 X Y en s4 s5 hp acc R out eq_refl eq_refl Cat4).
assert(L5:Ya s5(strlit "ar")(Yv r8))by(unfold s5,Ya;looks;reflexivity).
assert(H5:Yj s5(Yv r8)24=Word c8)by exact Head.
clearbody s5;apply Ys3;[apply Ybbv|intros s6 A6].
pose proof(reached_child _ _ _ _ _ _ At5(seq_right_run _ _ _ _ A6))as At6.
apply Ys3;[apply Ybbv|intros s7 A7].
pose proof(reached_child _ _ _ _ _ _ At6(seq_right_run _ _ _ _ A7))as At7.
destruct(YIl _ _ _ _ A6)as(c6 & E6 & ->);destruct(YIl _ _ _ _ A7)as(c7 & E7 & ->).
pose proof(YaWN _(strlit "ar")24 _ _ L5 E6)as V6;rewrite H5 in V6;change(c6=ValWord c8)in V6;subst c6.
assert(V7:c7=ValWord(n2w 0))by(cbn[eval]in E7;injection E7 as <-;reflexivity);subst c7.
set(s7:=set_var(strlit "i")_ _)in *.
assert(Cat7:cataloging X Y en hp acc R out s7)by exact(YY9 X Y en s5 s7 hp acc R out eq_refl eq_refl Cat5).
assert(L7:Ya s7(strlit "ar")(Yv r8))by(unfold s7,Ya;looks;exact L5).
assert(P7:Ya s7(strlit "cap")c8)by(unfold s7,Ya;looks;reflexivity).
assert(I7:Ya s7(strlit "i")(n2w 0))by(unfold s7,Ya;looks;reflexivity).
clearbody s7;apply Ys3;[exact(touched_loop_work s7 c8 _(proj1 Cat7)I7 P7 L7 L8)|intros s8 Lp2].
pose proof(YbDL X Y start en hp hp acc R out r8 I8 B8 S8 Ms Bs s7 s8(reached_child _ _ _ _ _ _ At7(seq_left_run _ _ _))Cat7 L7 Lp2)as Cat8.
rewrite Ydcs;exact(tail_short_work s8(Keys s8 Cat8)(proj1 Cat8)(cataloged_pairs X Y en hp acc R out s8 Cat8)).
vm_compute;reflexivity.
Qed.

End Priced.
Eval vm_compute in few_scanned_cap.
End QdVZ.

Module QcRw.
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
Import Qdx Qa5 QhQ QU Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QjV Qgi Qgl QmQ QrN.
Import Qqf QhM QO1 QkJ QQe QQj Qav0 QbiV.
Import Qay QaH QJ QdG QaO Qag5 Qe0 Qk2 Qa9 QaI Qar QaG QMQ QaD QhU Qat QY.
Import QauO QaAu Qaud Qa7L Qbfi.
Import Qb7 QaBd Qbku Qcb QWV Qad Qau Qbb.


Open Scope N_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls source_work.
Local Definition sourceBase:N:=2701131776.
Local Abbreviation listbody:=(Yh guestFn_build_block_access_list_rlp).
Local Abbreviation St:=(state 64 HostMemory.HostMemory).
Local Abbreviation YbV:=(Qdx.YbV).
Import Qbms.
 
Import QdVS QdVW QdVZ.
Lemma nameless_few {F}(s:state 64 F)n:(forall bs,FLOOKUP(globals s)(strlit "bs")<>Some(ValWord bs)) ->10<=n ->YbV s listbody n.
Proof.
intros No Big r t k E Nt W.
refine(N.le_trans _((1+_)+0)_(Y7z _ _ _ _ s 0 _ r t k E Nt W)_).
- intros v V;exfalso;cbn[eval extra.OPT_MMAP]in V;destruct(FLOOKUP(globals s)(strlit "bs"))as[[[b]|?|? ?]|]eqn:B;try discriminate V;exact(No b eq_refl).
- cbn;lia.
Qed.
Theorem entry_few(start caller:St)ls bs bo arr pl rows n cell low:mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start listbody(set_locals ls(dec_clock caller)) ->mapped caller ->
YbO caller bo arr pl rows n bs cell ->YbTb caller bs low arr ->
YbV(set_locals ls(dec_clock caller))listbody few_scanned_cap.
Proof.
intros Ms Bs At Mc Cat Ready;set(en:=set_locals ls(dec_clock caller))in *.
destruct(YcJf caller bo arr pl rows n bs cell Mc Cat)as(Counts & _).
pose proof Cat as((Gb & Lp & Pb & _) & _ & (hq & lg & buf & items & rq & Hq & _ & _ & _ & _ & _ & All & (Fresh & _) & _) & _).
destruct Ready as(hr & acc & grows & R & out & Q & parts & records & zones & X & Y & Hr & Rd & Wc & Xb & Xl & Seg).
assert(E:hr=hq)by(unfold Yo in Hr,Hq;rewrite Hq in Hr;injection Hr as Eh;exact(eq_sym Eh));subst hr.
assert(Item:forall row,List.In row(block_rows++[YaC]) ->exists r,YaP caller bs row r /\Yay caller hq r /\forall b m,YV r b m ->X b m /\Y b m).
{ intros row In;destruct(YbCZ caller bs items row All In)as(r & Ir & Rr);pose proof(proj1(Fresh r Ir))as Fr.
exists r;split;[exact Rr|split;[exact Fr|exact(Seg r row In Rr(YaO caller hq r Fr))]]. }
assert(In8:List.In(Build_record_table 8 20 24 128)(block_rows++[YaC]))by(left;reflexivity).
assert(In24:List.In(Build_record_table 24 52 56 128)(block_rows++[YaC]))by(right;right;left;reflexivity).
destruct(Item _ In8)as(r8 & (S8 & B8 & _) & I8 & X8);destruct(Item _ In24)as(r24 & (S24 & B24 & _) & I24 & X24).
destruct(Counts _ In8)as(t8 & T8 & c8 & K8 & L8);destruct(Counts _ In24)as(t24 & T24 & c24 & K24 & L24).
assert(E8:t8=Qar.Yv r8)by(pose proof(eq_trans(eq_sym(proj2 T8))(proj2 S8))as Eq;injection Eq as Eq;exact Eq).
assert(E24:t24=Qar.Yv r24)by(pose proof(eq_trans(eq_sym(proj2 T24))(proj2 S24))as Eq;injection Eq as Eq;exact Eq).
subst t8 t24.
refine(list_work_few account_ok X Y start en hq acc grows R out Q parts records zones bs r8 r24 c8 c24(catalog_keys X Y en hq acc R out)Ms Bs At _ _ Gb ltac:(lia)Xb(proj2 S8)(proj2 S24)I8 I24 B8 B24 X8 X24(proj2 K8)_(proj2 K24)_).
- exact(YOV X caller en hq acc grows R out Q eq_refl Rd).
- exact(YapL X Y caller en hq acc grows R Q parts records zones eq_refl Wc).
- refine(N.le_trans _ _ _ L8 _);vm_compute;discriminate.
- refine(N.le_trans _ _ _ L24 _);vm_compute;discriminate.
Qed.
Definition few_list_literal:N:=Eval vm_compute in few_scanned_cap.
Print few_list_literal.
Lemma few_list_checked:few_scanned_cap=few_list_literal /\dead_cost listbody<=few_list_literal.
Proof. vm_compute;split;[reflexivity|discriminate]. Qed.
Theorem access_list_few:phase_ok AccessList few_list_literal.
Proof.
destruct few_list_checked as(Val & Dead).
refine(Yb9 _ _ _(YaI _ _ Yh1(YaI _ _ Ydh(YaI _ _ YbWP Yf7)))).
intros input ctxt s0 k(D & (_ & Sites & _) & Arch & Meter & Runs & _)en r t j At Me E Good Work.
set(start:=set_clock k s0)in *.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YQ guestAst _ s0 D)).
destruct(N.eq_dec(clock en)0)as[Z|Live].
{ rewrite Ybn in Work;exact(N.le_trans _ _ _(YaNp _ _ en j Z Work)Dead). }
rewrite<-Val.
destruct(classic(exists bs,FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)))as[(bs & Gb)|No].
2:{ refine(nameless_few en _(fun bs B=>No(ex_intro _ bs B))_ r t j E Good Work);rewrite Val;vm_compute;discriminate. }
destruct(YeFQ start en(proj1 M)At)as(caller & args & ls & rt & Enter & En);subst en.
change(clock caller-1<>0)in Live.
pose proof(QbQz.YbS9 input ctxt s0 k D Sites Meter Runs)as Lists.
destruct(Arch caller args ls rt bs At Enter ltac:(lia)Gb)as(bo & arr & pl & rows & n & cell & Cat & _).
pose proof Cat as(_ & (i & hj & key & lg & owner & tab & _ & _ & Jy & _ & _ & _ & LogBo & BoArr & (Bo & _ & _ & Fd) & _) & _).
set(low:=n2w(w2n lg+YH):word 64).
assert(Lw:w2n low=w2n lg+YH)by(unfold low;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt bo);lia).
pose proof(Lists caller args ls rt bs bo arr lg low At Enter ltac:(lia)Gb Bo(proj2(proj2(Fd 56 arr(or_introl eq_refl))))Jy Lw)as Ready.
exact(entry_few start caller ls bs bo arr pl rows n cell low M(Yad _ _ _ D)At Me Cat Ready r t j E Good Work).
Qed.
End QcRw.

Module Qbd6.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Definition Yd2L f:=if bool_decide(f=strlit "ceil_log2")then Some(YlO(Yh guestFn_ceil_log2)64)else YaZ(YtH Yavt(strlit "max"))f.
Definition YffA(g:exp 64)(b:prog 64):option N:=Some(34000000000000).


Definition tree_price:N:=82068190993137.
Lemma YlCI:normal_quote_using YffA Yd2L merkle=Some tree_price.
Proof. vm_compute;reflexivity. Qed.
Lemma YlCJ {F}:@Ydk F Yd2L.
Proof.
intros f args p sh n L;unfold Yd2L;destruct(bool_decide _)eqn:D.
- apply bool_decide_spec in D;subst f;intros[= <-].
assert(Q:option_map(fun x=>fst(snd x))(FLOOKUP Yi(strlit "ceil_log2"))=Some(Yh guestFn_ceil_log2))by(vm_compute;reflexivity).
rewrite L in Q;injection Q as <-.
refine(YcDI _ _ _ _ _ L _ _).
+ vm_compute in L;injection L as <- _ <-;reflexivity.
+ intros vs body ls rt E;apply Y9q;exact(YeFa _ _ YfBe vs _ _ _ E).
- exact(YIh _ _ Ybq6 _ _ _ _ _ L).
Qed.
Lemma priced_rows {F}:@loop_obligations YffA F merkle.
Proof.
repeat split;intros extra[= <-].
- intros s r t k M E G W;refine(N.le_trans _ _ _(YbAa YaXc YdT2 ltac:(vm_compute;reflexivity) (Y9q _ _ YgZC)s r t k M E G W)_);vm_compute;discriminate.
- intros s r t k M E G W;refine(N.le_trans _ _ _(YbAa extend_loop(Yj2 32*2)ltac:(vm_compute;reflexivity) (Y9q _ _ YfWr)s r t k M E G W)_);vm_compute;discriminate.
Qed.

Theorem Yhj7 {F}:@Ycm F YI merkle tree_price.
Proof. exact(YAk YffA Yd2L YlCJ merkle tree_price priced_rows YlCI). Qed.
End Qbd6.

Module Qbi5.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Definition YehT(f:mlstring):option N:=if bool_decide(f=strlit "merkleize")then Some Qbd6.tree_price else None.
Lemma Yh1Y {F}:@Ydk F YehT.
Proof.
intros f ps p sh n D;unfold YehT;destruct(bool_decide _)eqn:E;[|discriminate].
apply bool_decide_spec in E;subst f;intros[= <-].
rewrite merkle_decl in D;injection D as <- <- <-;exact Yhj7.
Qed.
Definition YcLl:=Eval vm_compute in match YdL YehT YP8 with Some n=>n|None=>0 end.
Print YcLl.
Lemma Yh1U {F}:@Ycm F YI YP8 YcLl.
Proof. refine(Ye7 _ Yh1Y _ _ _);vm_compute;reflexivity. Qed.
Definition walk_inv {F} w(s:state 64 F)j:=exists m,m+j=16 /\mapped s /\tree_state m s /\Ya s nkey w /\(m=16 ->w2n w<=offset 16).
Lemma YhQz {F} w(s:state 64 F):walk_inv w s 16 ->Qdx.YbV s YKs(YI YKs+(YI YKs+YcLl)*16).
Proof.
intros Inv r t k E Good W;refine(YnI YI outer_guard YP8(walk_inv w)YcLl _ 16 s r t Inv E Good k W).
intros x j v o u(m & Sum & M & St & N & End)G NZ Tick Step NT.
rewrite(guard_word m w x ltac:(lia)St N)in G.
destruct(N.ltb_spec(offset m)(w2n w))as[More|Done];[|injection G as <-;contradiction].
assert(L:m<=15)by(destruct(N.eq_dec m 16);[specialize(End e);rewrite e in More|];lia).
split;[intros i A;exact(Yh1U(dec_clock x)_ _ _ M Step NT A)|].
destruct o as[o|].
- pose proof(YfQ YP8 ltac:(vm_compute;reflexivity)_ _ _ Step)as Flow;destruct o;try contradiction Flow;lia.
- destruct(tree_step m w(dec_clock x)u M L St N More Step)as(T & H & B).
exists(j-1);split;[lia|exists(m+1);split;[lia|split;[exact(YP _ _ _ _ Step M)|]]].
split;[exact T|split;[exact H|intro;apply B;lia]].
Qed.
End Qbi5.

Module QbmC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Definition YdkU:=YI YKs+(YI YKs+YcLl)*16.
Definition YdvU:=segment_base YaHf+13580*(clear_price+(32+rest_price)).
Definition tail_fee:=declaration_work Yc2I(1+(YdkU+YdvU)).
Lemma YlCR {F}:@Ycm F YI Yc2I tail_fee.
Proof.
intros s r t k M E G W;refine(YVM Yc2I s(1+(YdkU+YdvU))_ r t k E G W).
rewrite(proj2 progressive_shape).
intros a[= <-]b[= <-]c[= <-].
set(u:=set_var szname(ValWord(n2w 1))(set_var off(ValWord(n2w 0))(set_var kname(ValWord(n2w 0))s))).
change(Qdx.YbV u(Seq YKs YaHf) (1+(YdkU+YdvU))).
assert(Mu:mapped u)by exact M.
assert(St:tree_state 0 u)by(unfold tree_state,Ya,u;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split).
clearbody u.
destruct(FLOOKUP(locals u)nkey)as[[[w]|?|? ?]|]eqn:N.
{ apply Yze.
- apply(YhQz w);exists 0;split;[reflexivity|split;[exact Mu|split;[exact St|split;[exact N|discriminate]]]].
- intros z Run x y j Ev Nt Work.
destruct(proj2(Yhj5 w 16%nat 0 u eq_refl Mu St N ltac:(discriminate))z Run)as(i & Le & Ki).
pose proof(YP _ _ _ _ Run Mu)as Mz.
pose proof(YfYk z i Mz Ki Le)as Bound.
pose proof(YbQu YaHf z j ltac:(vm_compute;reflexivity) (proj1 Mz)Work)as Cost.
unfold YdvU;lia. }
all:assert(Bad:eval u outer_guard=None)by(unfold outer_guard;cbn[eval];change(FLOOKUP(locals u)(strlit "n"))with(FLOOKUP(locals u)nkey);rewrite N;destruct(FLOOKUP(locals u)off)as[[[?]|?|? ?]|];reflexivity).
all:apply Yze;change YKs with(While outer_guard YP8).
all:try solve[intros z Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Bad in Run;discriminate].
all:intros x y j Ev Nt Work;rewrite Ybn in Work;cbn[work_layer]in Work;unfold Qa5.Yal in Work;rewrite Bad in Work;injection Work as <-;unfold YdkU;apply N.le_add_r.
Qed.
End QbmC.

Module Qbow.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Fixpoint prefix_fee(p:prog 64):N:=match p with
| DecCall _ _ f _ q=>YI p+(match YaZ Yavt f with Some n=>n|None=>0 end+prefix_fee q)
| _=>tail_fee end.
Lemma YkdQ {F} key sh f args q n:YaZ Yavt f=Some n ->
@Ycm F YI q(prefix_fee q) ->
@Ycm F YI(DecCall key sh f args q) (prefix_fee(DecCall key sh f args q)).
Proof.
intros P Tail s r t k M E G W;cbn[prefix_fee];rewrite P.
refine(YbYu _ _ _ _ _ _ _ _ M _ Tail r t k E G W).
intros body ls rt(vs & A & L & Tick).
unfold lookup_code in L;rewrite(proj1 M)in L;destruct(FLOOKUP Yi f)as[[ps[p sr]]|]eqn:D;[|discriminate].
destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
intros x y j;apply(Ybq6 _ _ _ _ _ D P);exact M.
Qed.
Definition YdNI:=Eval vm_compute in prefix_fee progressive.
Print YdNI.
Lemma Ykim {F}:@Ycm F YI progressive YdNI.
Proof.
assert(Q:prefix_fee progressive=YdNI)by(vm_compute;reflexivity);rewrite <- Q.
do 3(eapply YkdQ;[vm_compute;reflexivity|]).
exact YlCR.
Qed.
End Qbow.

Module Qbfs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Definition roots:=Yavt |+ (strlit "merkleize",Qbd6.tree_price) |+ (strlit "merkleize_progressive",YdNI).
Lemma Ybkh {F}:@Ydk F(YaZ roots).
Proof.
exact(YmI _ _ _ _ _ _(YmI _ _ _ _ _ _ Ybq6 merkle_decl Yhj7)progressive_decl Ykim).
Qed.
Definition YbUs:=map strlit["sha256_pair";"pack_bytes";"max";"htr_bytes_vector";"htr_u64_at";"st_le32";"st_le64";"mix_in_length";"htr_bytes_list";"htr_plist_chunks";"htr_pbytes";"htr_withdrawal";"htr_pcontainer";"htr_deposit";"htr_wdreq";"htr_cons";"htr_bdep";"htr_bexit"].
Definition leaves:=fold_left YtH YbUs roots.
Definition YaO4 {F}:@Ydk F(YaZ leaves):=
YaBb YtH(fun m=>@Ydk F(YaZ m))YbUs
(fun a b H _=>YIh a b H)YbUs roots(fun b H=>H)Ybkh.
Eval vm_compute in List.map(YaZ leaves)YbUs.
End Qbfs.

Module Qbqx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Definition Ycaj:=slot(Var Local YaDT)i_key 32.
Definition YaPz g b n:=YI(While g b)+(YI(While g b)+n)*Yj2 32.
Lemma Yb3Y {F} g b n(K:state 64 F->Prop):
(forall s,K s->K(dec_clock s)) -> no_loop_control b=true ->
(forall s,mapped s->K s->Qdx.YbV s b n) ->moves Ycaj 32 K b ->
forall s,mapped s->K s->Qdx.YbV s(While g b) (YaPz g b n).
Proof.
intros Tick Plain Cost Move s M Inv r t k E Good W.
unfold YaPz;refine(N.le_trans _ _ _(YnI YI g b(fun x j=>mapped x /\K x /\ j=1+Ya7K Ycaj 32 x)n _ _ s r t(conj M(conj Inv eq_refl))E Good k W)_).
- intros x j w z y(Mx & J & ->)G V L Step NT;split.
+ intros i A;exact(Cost(dec_clock x)Mx(Tick _ J)z y i Step NT A).
+ destruct z as[z|].
* destruct z;try lia;exfalso;exact(Ya6A b Plain _ _ Step).
* destruct(Move(dec_clock x)y Mx(Tick _ J)Step)as(Jy & a & A & In & A').
change(Ybbb Ycaj x=Some a)in A.
exists(1+Ya7K Ycaj 32 y);split.
-- unfold Ya7K;rewrite A,A';apply N.add_lt_mono_l;apply YesL;[lia|exact In].
-- exact(conj(YP _ _ _ _ Step Mx)(conj Jy eq_refl)).
- apply N.add_le_mono_l,N.mul_le_mono_l,YeVA;lia.
Qed.
End Qbqx.

Module QdV0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Definition rb:=dispatch YQY YTJ.
Definition rg:=YaCi request_loop.
Definition unlisted {F}(s:state 64 F):=forall w,Ya s YDp w->List.forallb(differs w)YTJ=true.
Lemma skipped {F}(s:state 64 F)i:unlisted s ->Ya s i_key i ->
evaluate(rb,s)=(None,set_var i_key(ValWord(i+n2w 1)%w)s) \/
(exists r t,evaluate(rb,s)=(Some r,t) /\r<>panSem.Continue /\clock t=clock s).
Proof.
intros U I;unfold rb;destruct(FLOOKUP(locals s)YDp)as[[[w]|?|? ?]|]eqn:H.
{ rewrite(Yepo YQY w _ s H(U w H));unfold step_i;rewrite evaluate_eqn;cbn[evaluate_body];rewrite(Ybc _ _ _(n2w 1)I);destruct(is_valid_value _ _ _ _);[left;reflexivity|right;do 2 eexists;repeat split;discriminate]. }
all:right;cbn[YTJ dispatch];rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _));cbn[evaluate_body eval];rewrite H;cbn;do 2 eexists;repeat split;discriminate.
Qed.
Definition no_kind_inv {F}(s:state 64 F)j:=mapped s /\unlisted s /\j<=dimword 64 /\
(forall i,Ya s i_key i ->dimword 64-YfG i<=j).
Lemma no_kind_work {F}(s:state 64 F):mapped s->unlisted s->
Qdx.YbV s request_loop(YI request_loop+(YI request_loop+1000)*dimword 64).
Proof.
intros M U r t k E Good W;refine(YnI YI rg rb no_kind_inv 1000 _(dimword 64)s r t _ E Good k W).
- intros a j v z y(Ma & A & Cap & Rank)G Nz Tick Step NT.
destruct(Yape a i_key(Var Local(strlit "n"))v G Nz)as(i & I & Low).
change(YfG i<dimword 64-1)in Low;specialize(Rank i I).
destruct(skipped(dec_clock a)i A I)as[Yes|(x & u & No & NC & Same)].
+ rewrite Yes in Step;injection Step as <- <-;split.
* intros h P;pose proof(YbQu rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite Yes in B;cbn[snd clock set_var set_locals]in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
* exists(j-1);split;[lia|split;[exact Ma|split]].
-- intros w Hw;unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;exact(A w Hw).
-- split;[lia|intros w Hw];unfold Ya in Hw;cbn[set_var set_locals locals]in Hw;rewrite FLOOKUP_UPDATE in Hw;injection Hw as <-.
rewrite(YTR i 1(dimword 64-1)Low ltac:(change(dimword 64)with 18446744073709551616;lia));lia.
+ rewrite No in Step;injection Step as <- <-;split.
* intros h P;pose proof(YbQu rb(dec_clock a)h ltac:(vm_compute;reflexivity) (proj1 Ma)P)as B;rewrite No in B;cbn[snd]in B;rewrite Same in B;assert(D:segment_base rb<=1000)by(vm_compute;discriminate);lia.
* destruct x;try contradiction;lia.
- split;[exact M|split;[exact U|split;[lia|intros;lia]]].
Qed.
End QdV0.

Module QcAJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Definition rb:=dispatch YQY YTJ.
Definition rg:=YaCi request_loop.
Definition YivX:N:=Eval vm_compute in match YdL(YaZ leaves)rb with Some n=>n|None=>0 end.
Print YivX.
End QcAJ.

Module QdV1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Definition leaf_loop_fee(g:exp 64)(b:prog 64):option N:=option_map(YaPz g b)(YdL(YaZ leaves)b).
Lemma root_loop {F} g f args j price:List.In(f,j)YQz ->List.nth_error args j=Some Ycaj ->
leaf_loop_fee g(counted_call f args i_key)=Some price ->
@Ycm F YI(While g(counted_call f args i_key)) (YI(While g(counted_call f args i_key))+price).
Proof.
intros In Arg;unfold leaf_loop_fee;destruct(YdL _ _)as[n|]eqn:Q;[|discriminate].
intros[= <-]s r t k M E G W;refine(N.le_trans _ _ _(Yb3Y g(counted_call f args i_key)n(fun _:state 64 F=>True) (fun _ _=>Logic.I)eq_refl _ _ s M Logic.I r t k E G W) (N.le_add_l _ _)).
- intros a Ma _ x y i;exact(Ye7 _ YaO4 _ _ Q a x y i Ma).
- apply(Ya3i YQz f args i_key(Var Local YaDT)32 j);[exact YaVU|exact In|exact Arg|reflexivity|].
intros a z _ _ Run;split;[exact Logic.I|refine(YbgS _ _ _ _ _ _ _ Run);vm_compute;reflexivity].
Qed.
Definition payload_fee:N:=Eval vm_compute in match normal_quote_using leaf_loop_fee(YaZ leaves)payload with Some n=>n|None=>0 end.
Print payload_fee.
End QdV1.

Module QcRx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Import QdV1.
Definition outer_prices r:=leaves |+ (strlit "htr_payload",payload_fee) |+ (strlit "htr_requests",r).
Definition merkle_cost r:=match YdL(YaZ(outer_prices r)) (Yh guestFn_htr_new_payload_request)with Some n=>n|None=>0 end.
Definition request_fee:=YlO requests requests_price.
Definition hash_fee:N:=Eval vm_compute in merkle_cost request_fee.
Print hash_fee.
End QcRx.

Module QcRy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Import QdG QcAJ.
Definition YbYR(fs:list(N*mlstring)):=10*N.of_nat(List.length fs).
Lemma Yg7Q {F} args w c g fs(s:state 64 F)j :
Ya s YDp w ->bool_decide(w=n2w c)=false ->
source_work YI(dispatch args fs)s=Some j ->
exists k,source_work YI(dispatch args((c,g)::fs))s=Some k /\ k<=10+j.
Proof.
intros K D W;cbn[dispatch];rewrite Ybn;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false;cbv iota;rewrite(evaluate_eqn panLang.Skip);cbn[evaluate_body].
rewrite <-Ybn,W.
eexists;split;[reflexivity|]. change(1+(5+j)<=10+j);lia.
Qed.
Lemma YjM4 {F} args w fs(s:state 64 F):
Ya s YDp w -> List.forallb(differs w)fs=true ->
exists k,source_work YI(dispatch args fs)s=Some k /\ k<=YbYR fs+10.
Proof.
intros K;induction fs as[|[c g]fs IH];intro D.
- exists 4;split;[rewrite Ybn;reflexivity|vm_compute;discriminate].
- apply andb_true_iff in D as[A B];apply negb_true_iff in A.
destruct(IH B)as(j&W&L).
destruct(Yg7Q args w c g fs s j K A W)as(k&T&H).
exists k;split;[exact T|unfold YbYR in *;cbn[List.length];lia].
Qed.

Lemma YdL5 {F} args w f fs(s:state 64 F)j :
Ya s YDp w -> pick w fs=Some f ->
source_work YI(Call(Some(None,None))f args)s=Some j ->
exists k,source_work YI(dispatch args fs)s=Some k /\ k<=YbYR fs+10+j.
Proof.
intros K;induction fs as[|[c g]fs IH];intros P W;[discriminate P|].
cbn[pick]in P;destruct(bool_decide(w=n2w c))eqn:D.
2:{destruct(IH P W)as(k&T&H);destruct(Yg7Q args w c g fs s k K D T)as(l&L&B).
exists l;split;[exact L|unfold YbYR in *;cbn[List.length];lia]. }
destruct(List.forallb(differs w)fs)eqn:R;[|discriminate P];injection P as ->.
cbn[dispatch];rewrite Ybn;cbn[work_layer].
rewrite(evaluate_eqn(If _ _ _));cbn[evaluate_body];rewrite(kind_guard s w c K),D;cbn[ValWord].
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true;cbv iota.
rewrite Ybn in W;cbn[work_layer]in W;rewrite W.
destruct(evaluate(Call _ f args,s))as[[o|]t]eqn:E.
- eexists;split;[reflexivity|change(1+(4+j)<=YbYR((c,f)::fs)+10+j);lia].
- assert(Kt:Ya t YDp w)by(unfold Ya;rewrite(Ybl YDp(Call(Some(None,None))f args)eq_refl _ _ _ E Logic.I);exact K).
destruct(YjM4 args w fs t Kt R)as(k&T&L);rewrite <-Ybn,T.
eexists;split;[reflexivity|change(1+(4+j+k)<=YbYR((c,f)::fs)+10+j);unfold YbYR in *;cbn[List.length];lia].
Qed.

Definition single_fee:N:=367000000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YQY.
Definition selected_price f:=YdL(YaZ leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:
pick w YTJ=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->Ya s YDp w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdL _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaQ YI(selected_call f)s)as(j&J).
destruct(YdL5 YQY w f YTJ s j K P J)as(l&T&H).
unfold rb in *;rewrite W in T;injection T as <-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YbqE YQY w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye7 _ YaO4 _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.
End QcRy.

Module QcRz.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Import QbL9 QbMa QbMb.
Import QbQW Qbyd.


Import QbVt QbQX QbVu QbVv QAL.

Local Transparent Yi guestAst.
Lemma Yj0x:YmF(strlit "pack_bytes") [(strlit "p",One);(strlit "n",One)] (Yh guestFn_pack_bytes) (Comb[One;One]).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition packed(vs:list(panSem.v 64)) (_:world) (kx:N->Prop) (kr:panSem.v 64->world->N->Prop):Prop:=
Yaws vs<=96 /\ (forall k,k<=103000 ->kx k) /\forall p c w k,k<=103000 ->w2n c<=3 ->kr(panSem.RStruct[ValWord p;ValWord c])w k.
Definition pack_table:specs:=[(strlit "alloc",Ygt 100);(strlit "memcpy",YaiQ);(strlit "memzero",YaiQ)].
Lemma Yj0y F:@specs_ok F pack_table.
Proof.
unfold pack_table;repeat apply specs_cons.
- exact(Y2G F).
- exact(YaID F _ 38 96 _(N.le_refl _) (N.le_refl _) (YaW3 F)).
- exact(YaID F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YaIw F)).
- apply specs_nil.
Qed.
Lemma Ygyp(n:word 64) (c:word 64): w2n n<=96 ->
wordLang.word_sh ast.Lsr(n+n2w 31)%w(w2n(n2w 5:word 64))=Some c ->
w2n c<=3 /\ w2n(c*n2w 32-n)%w<=4096.
Proof.
intros N E;change(Some(word_lsr(n+n2w 31)%w 5)=Some c)in E;injection E as <-;rewrite word_lsr_n2w_div.
change(2^5)with 32.
assert(A:w2n(n+n2w 31)%w=w2n n+31)by(unfold word_add;rewrite w2n_n2w;change(w2n(n2w 31:word 64))with 31;change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity).
rewrite A,word_mul_n2w,!small_word by(unfold wrap;lia).
split;[lia|rewrite sub_value,small_word by(rewrite ?small_word by(unfold wrap;lia);unfold wrap;lia);lia].
Qed.
Lemma YeOM F:@spec_ok F(strlit "pack_bytes")packed.
Proof.
apply(body_ok F pack_table 20 _ _ _ _ _(Yj0y F)Yj0x eq_refl).
intros vs w kx kr Sh(Few & X & R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|? ?]]];try discriminate Sh;clear Sh;change(w2n n<=96)in Few.
unfold guestFn_pack_bytes,pack_table,YaiQ;cbn[Yh body].
lwalk;try solve[apply X;unfold after in *;lia].
- change(w2n n<=4096);lia.
- exact(proj2(Ygyp n w0 Few Sh)).
- apply R;[unfold after in *;lia|exact(proj1(Ygyp n w0 Few Sh))].
Qed.
End QcRz.

Module QceT.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.



Import Qbmw Qbyd.

Import Qcn9 Qcek.
Import Qnj Qbve Qa4T.
Definition log_row:row:=(strlit "ceil_log2",([(0,8)],(200,(0,3)))).
Lemma YeGK F:row_fine F log_row.
Proof.
refine(YbOV F(strlit "ceil_log2") [(0,8)]200(0,3)_).
apply(body_ok F[]12 _ _ _ _ _ specs_nil log_decl eq_refl).
intros vs w kx kr Sh(Few & X & R).
destruct vs as[|[[n]|?|? ?] [|? ?]];try discriminate Sh.
inversion Few as[|? ? ? ? B _];clear Few;change(inside(0,8)(w2n n))in B;apply YaOM in B;[|lia].
unfold guestFn_ceil_log2;cbn[Yh body].
Ltac spend X:=try solve[apply X;unfold after in *;lia].
lwalk;spend X.
match goal with |- goes _ _(While _ _) ?l _ _ _ _ _ _=>apply(YfE(up_state l(strlit "d")3 30 180))end.
{ exists 0;split;[lia|split;[reflexivity|unfold after;lia]]. }
intros env1 u k(i & Le & -> & Pay).
apply kept_turn;[let c:=fresh in set(c:=pcost _);vm_compute in c;subst c;spend X|reduce].
match goal with |- match ?x with Some _=>_ |None=>_ end=>destruct x as[z|]eqn:Shf;[|exact I]end.
split;intro G.
- assert(L:i<3).
{ destruct(N.eq_dec i 3)as[->|];[|lia].
apply Yv4 in G;cbn[word_cmp]in G;rewrite YqS in G;apply N.ltb_lt in G.
vm_compute in Shf;injection Shf as <-;change(8<w2n n)in G;lia. }
lwalk;spend X.
exists(i+1);split;[lia|split;[rewrite plus_one;reflexivity|unfold after in *;lia]].
- lwalk;spend X;apply R;[unfold after in *;lia|apply inside_of;cbn[fst snd];rewrite small_word by(unfold wrap;lia);lia].
Qed.
End QceT.

Module QdV2.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy QNP QNp Qjl QSm Qu1.
Import Qb6 Qdn QaVP Qnj QazU Qtx Qb0r Qbve.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work YLs YaZ length_state.

Import Qbfs.
Import QceT.
Definition compact_tree:list step:=[
Row 8 "max" [(0,3);(0,3)];
Row 300 "memcpy" [top;top;(0,256)];Row 300 "memzero" [top;(0,256)];
Row 10 "alloc" [(0,256)];
Row 12 "merkleize" [top;(0,8);(0,8);top]].
Definition tree_state:state2:=List.fold_left(take[])compact_tree(leaves,[log_row]).
Lemma compact_good F:good F tree_state.
Proof.
unfold tree_state;apply(plan_good F[] (List.Forall_nil _)).
split;[apply YaO4|constructor;[apply YeGK|constructor]].
Qed.
Definition small_args:list rng:=[top;(0,8);(0,8);top].
Definition small_price:N:=2590459939903.
Lemma small_good F:@spec_ok F(strlit "merkleize") (row_spec small_args small_price(0,0)).
Proof.
apply Ydab.
pose proof(compact_good F)as[G T].
exact(known_ok F _ _ G T(strlit "merkleize")small_args(small_price,(0,0))ltac:(vm_compute;reflexivity)).
Qed.
End QdV2.

Module QcAK.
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
Import Qdx Qa5 QhQ QU QaH QdG Qay Qdt QT QN QQ Qb3.
Import Qiz Qsx Qi2 QoY.
Import QtJ QfX QeI Qa0 Qyy Qu1 QNP QNp Qjl.
Import QSm QUx QaNd QaSc Qa4V Qa6d Qa0D QaWv Qa7M.
Import QavZ QaZr Qbbp.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst source_work.
Import QbsZ Qbmw.

Import QbBB.

Import QbL9 QbMa QbMb.
Import QbQW Qbyd.


Import QbVt QbQX QbVu QbVv QAL.

Import Qbve Qnj QcRz QdV2.
Local Transparent Yi guestAst.
Lemma vector_decl:YmF(strlit "htr_bytes_vector") [(strlit "p",One);(strlit "n",One);(strlit "out",One)] (Yh guestFn_htr_bytes_vector)One.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi guestAst.
Definition tiny_table:specs:=[(strlit "heap_mark",Ygt 100);(strlit "heap_release",Ygt 100);(strlit "pack_bytes",packed);(strlit "merkleize",row_spec small_args small_price(0,0));(strlit "memcpy",YaiQ);(strlit "memzero",YaiQ)].
Lemma tiny_good F:@specs_ok F tiny_table.
Proof.
unfold tiny_table;repeat apply specs_cons.
- exact(YawN F).
- exact(Yas7 F).
- exact(YeOM F).
- exact(small_good F).
- exact(YaID F _ 38 96 _(N.le_refl _) (N.le_refl _) (YaW3 F)).
- exact(YaID F _ 36 65 _ ltac:(discriminate)ltac:(discriminate) (YaIw F)).
- apply specs_nil.
Qed.
Definition vector_row:row:=(strlit "htr_bytes_vector",([top;(0,96);top],(2590460100000,top))).
Lemma vector_good F:row_fine F vector_row.
Proof.
refine(YbOV F(strlit "htr_bytes_vector") [top;(0,96);top]2590460100000 top _).
apply(body_ok F tiny_table 30 _ _ _ _ _(tiny_good F)vector_decl eq_refl).
intros vs w kx kr Sh(Few & X & R).
destruct vs as[|[[p]|?|? ?] [|[[n]|?|? ?] [|[[out]|?|? ?] [|? ?]]]];try discriminate Sh;clear Sh.
inversion Few as[|? ? ? ? _ A];inversion A as[|? ? ? ? B _];clear Few A;change(inside(0,96)(w2n n))in B;apply YaOM in B;[|lia].
unfold guestFn_htr_bytes_vector,tiny_table,YaiQ;cbn[Yh body].
Ltac finish X R:=try solve[apply X;unfold small_price,after in *;lia|apply R;[unfold small_price,after in *;lia|apply top_all]].
repeat first[progress unfold packed|progress unfold row_spec|progress lwalk];finish X R.
- change(32<=4096);lia.
- change(w2n n<=4096);lia.
- change(w2n n<=96);lia.
- unfold small_args;repeat apply List.Forall2_cons;try apply List.Forall2_nil;try apply top_all;apply inside_of;cbn[fst snd];lia.
Qed.
Import Qb6 Qdn Qbfs Qtx QceT.
Definition cuts:list step:=[Sink 10 "htr_u64_at";Sink 10 "htr_withdrawal";Sink 10 "htr_deposit";Sink 10 "htr_wdreq";Sink 10 "htr_cons";Sink 10 "htr_bdep";Sink 10 "htr_bexit"].
Definition fast_leaves:=fst(List.fold_left(take[])cuts(leaves,vector_row::snd tree_state)).
Lemma fast_sound {F}:@Ydk F(YaZ fast_leaves).
Proof.
unfold fast_leaves;refine(proj1(plan_good F[] (List.Forall_nil _)cuts(leaves,vector_row::snd tree_state)_)).
split;[apply YaO4|constructor;[apply vector_good|exact(proj2(compact_good F))]].
Qed.
Eval vm_compute in List.map(YaZ fast_leaves)YbUs.
End QcAK.

Module QceU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import option.
Import string.
Import mlstring.
Import asm.

Import panLang.
Import panSem panProps.
Import SourceSemantics.
Import Ast.
Import QhQ QU Qdz QT QN QkY Qa0 Qdt QQ Qiz QpN QaP Qhj Qav Qex QaY QaX Qaa Qa2 Qa3D Qwm Qdf Qa7J Qa0C QJ Qab QaM QaXE Qaqf Qa2A Qwi Qa4T Qbbn Qa2u.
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
Import Qa0 QU QT Qb6 Qu6 Qdx Qay QQ QN Qdt Qdn QmE QA7 QAi Qb3 Qmq QkY QHs Qdz Qoy QdG QaH.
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
Import QG Qkx Qkq Qi1 QAT QMT.
Import QaH Qay Qtt QN QT QQ QJ Qaj QeI QBz QuJ QqE QN0 QNa QMd Qb0 Qyt Qod QLa QNb Qwv Qjw QkS QMj QsH QMM QqN Qpc Qbl Qbj QaQ.
Import Qyp QLY QMU QM1 Qa1 QpT QwN Qxn Qtk QhZ QcS QNf Qdn QEW Qx3 QNw QcY Qq4 QL7 Qbh Qq6 Qkz QMp Qam QkM Qqt QsE QkE Qaw QsZ.
Import QjV Qgi Qgl QmQ QrN.
Import QfX Qban Qbam.
Open Scope N_scope.
Open Scope hol_string_scope.
Local Opaque evaluate Yi guestAst panSem.evaluate evaluate_decls.

 
Import QhZ QeI QTR.
Import QbcP QpK.
Import Qbd6.
Import Qbi5 QM9.
Import QbmC QaIC.
Import QS9 Qbow QqD.
Import Qbfs Qbqx.
Import QdV0 QcAJ QcRx QcRy.
Import QcAK.
Definition single_fee:N:=20000000000000.
Definition selected_call f:prog 64:=Call(Some(None,None))f YQY.
Definition selected_price f:=YdL(YaZ fast_leaves)(selected_call f).
Lemma picked_fine {F} w f(s:state 64 F)r t k:
pick w YTJ=Some f ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
mapped s ->Ya s YDp w ->evaluate(rb,s)=(r,t)->r<>Some TimeOut->
source_work YI rb s=Some k->k<=single_fee.
Proof.
intros P;unfold selected_price;destruct(YdL _ _)as[n|]eqn:Q;[|contradiction].
intros L M K E G W.
destruct(YaQ YI(selected_call f)s)as(j&J).
destruct(YdL5 YQY w f YTJ s j K P J)as(l&T&H).
unfold rb in *;rewrite W in T;injection T as <-.
destruct(evaluate(selected_call f,s))as[x u]eqn:X.
assert(B:x<>Some TimeOut).
{intro Bad;subst x;unfold selected_call in X.
rewrite(YbqE YQY w f _ s K P)in E;unfold counted_call in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,X in E;inversion E;congruence. }
pose proof(Ye7 _ fast_sound _ _ Q s x u j M X B J)as C.
change(k<=50+10+j)in H;lia.
Qed.

Lemma one_kind {F} w f:pick w YTJ=Some f ->List.In(f,1%nat)YQz ->
(match selected_price f with Some n=>n+60<=single_fee|None=>False end) ->
forall s:state 64 F,mapped s->Ya s YDp w->Qdx.YbV s request_loop(YaPz rg rb single_fee).
Proof.
intros P In Bound;refine(Yb3Y rg rb single_fee(fun u:state 64 F=>Ya u YDp w) (fun _ H=>H)eq_refl _ _).
- intros a Ma Ka x t k;exact(picked_fine w f a x t k P Bound Ma Ka).
- intros a t Ma Ka E;unfold rb in E;rewrite(YbqE YQY w f _ a Ka P)in E.
refine(Ya3i YQz f YQY i_key(Var Local YaDT)32 1(fun u=>Ya u YDp w)YaVU In(proj2 Qa2u.request_shape)eq_refl _ a t Ma Ka E).
intros b u _ Kb G;split;[unfold Ya;rewrite(Ybl YDp(counted_call f YQY i_key)ltac:(vm_compute;reflexivity)_ _ _ G Logic.I);exact Kb|].
refine(YbgS _ _ _ _ _ _ _ G);vm_compute;reflexivity.
Qed.


Definition dispatch_loop_cost:=YaPz rg rb single_fee.
Lemma request_loop_work {F}:@Ycm F YI request_loop dispatch_loop_cost.
Proof.
intros s r t k M E G W.
destruct(classic(unlisted s))as[U|U].
- refine(N.le_trans _ _ _(no_kind_work s M U r t k E G W)_);vm_compute;discriminate.
- apply not_all_ex_not in U as(w & Not).
assert(K:Ya s YDp w)by(apply NNPP;intro No;apply Not;contradiction).
unfold YTJ in Not;cbn[List.forallb differs fst]in Not.
destruct(bool_decide(w=n2w 0))eqn:C0;[apply bool_decide_spec in C0;subst w;refine(one_kind(n2w 0) (strlit "htr_deposit")eq_refl Ydrx _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 1))eqn:C1;[apply bool_decide_spec in C1;subst w;refine(one_kind(n2w 1) (strlit "htr_wdreq")eq_refl Yd40 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 2))eqn:C2;[apply bool_decide_spec in C2;subst w;refine(one_kind(n2w 2) (strlit "htr_cons")eq_refl Ydn3 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 3))eqn:C3;[apply bool_decide_spec in C3;subst w;refine(one_kind(n2w 3) (strlit "htr_bdep")eq_refl Ydi4 _ s M K r t k E G W);vm_compute;discriminate|].
destruct(bool_decide(w=n2w 4))eqn:C4;[apply bool_decide_spec in C4;subst w;refine(one_kind(n2w 4) (strlit "htr_bexit")eq_refl Ydjz _ s M K r t k E G W);vm_compute;discriminate|].
apply False_ind;apply Not;intro;unfold differs;cbn[fst];rewrite C0,C1,C2,C3,C4;reflexivity.
Qed.
Definition list_fee:N:=Eval vm_compute in match normal_quote_using(fun _ _=>Some dispatch_loop_cost) (YaZ leaves)Yahr with Some n=>n|None=>0 end.
Lemma list_work {F}:@Ycm F YI Yahr list_fee.
Proof.
refine(YAk(fun _ _=>Some dispatch_loop_cost)_ YaO4 _ _ _ _).
- repeat split;intros price[= <-]s r t k M E G W;exact(N.le_trans _ _ _(request_loop_work s r t k M E G W)(N.le_add_l _ _)).
- vm_compute;reflexivity.
Qed.
Definition request_prices:=leaves |+ (strlit "htr_request_list",list_fee).
Definition total_requests:N:=Eval vm_compute in match YdL(YaZ request_prices)requests with Some n=>n|None=>0 end.
Lemma requests_work {F}:@Ycm F YI requests total_requests.
Proof. refine(Ye7 _(YmI _ _ _ _ _ _ YaO4 YdRT list_work)_ _ _);vm_compute;reflexivity. Qed.
Definition merkle_fee:N:=Eval vm_compute in merkle_cost total_requests.
Print merkle_fee.
End QceU.
