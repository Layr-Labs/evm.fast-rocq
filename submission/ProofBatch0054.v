From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0046 ProofBatch0040 ProofBatch0037 ProofBatch0011 ProofBatch0003 ProofBatch0002 ProofBatch0012 ProofBatch0006 ProofBatch0039 ProofBatch0038 ProofBatch0021 ProofBatch0029 ProofBatch0023 ProofBatch0036 ProofBatch0044 ProofBatch0034 ProofBatch0047 ProofBatch0024 ProofBatch0013 ProofBatch0049 ProofBatch0053 ProofBatch0032 ProofBatch0001 ProofBatch0026 ProofBatch0004 ProofBatch0008 ProofBatch0028 ProofBatch0014 ProofBatch0018 ProofBatch0005 ProofBatch0009 ProofBatch0030 ProofBatch0025 ProofBatch0031 ProofBatch0033 ProofBatch0035 ProofBatch0052 ProofBatch0042 ProofBatch0050 ProofBatch0043 ProofBatch0022 ProofBatch0020 ProofBatch0051 ProofBatch0010 ProofBatch0045 ProofBatch0019 ProofBatch0041.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.pancake Require panLang.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.coretypes Require option.
From Galette.HOL.src Require option.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.
From Galette.cakeml.semantics.ffi Require ffi.

Module QaZA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaNj Qio Qlb.
Theorem Ycys {F}(s t:state 64 F)cap bs tab(owns:word 64->N->Prop):
Yx4 s cap bs tab owns ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->memaddrs t=memaddrs s ->be t=be s ->
(forall b n,88<=w2n b ->24<=n ->w2n b+n<=w2n cap ->
(forall base bytes,owns base bytes ->YU base bytes b n) ->
forall a,YB b n a ->memory t a=memory s a) ->
Yx4 t cap bs tab owns.
Proof.
intros(Bs& (D&S) &Floor&Gap&Fit&Outside&Rows)Gl Dom Byte Keep.
assert(BLo:88<=w2n bs)by(assert(88<=w2n YG)by(vm_compute;discriminate);lia).
split;[rewrite Gl;exact Bs|split;[split;[rewrite Dom;exact D|unfold Yj in*;rewrite<-S;apply(Keep bs 80 BLo ltac:(lia)ltac:(lia)Outside);unfold YB;rewrite Yq by(pose proof(w2n_lt cap);lia);lia]|]].
split;[exact Floor|split;[exact Gap|split;[exact Fit|split;[exact Outside|]]]].
destruct Rows as[Empty|(ks&ns&ord&half&pos&next&Sep&Ready&Range&Count&Min&Ak&An&Ao&End)].
- left;pose proof Empty as(ks&ns&ord&half&_&_&_&_&_&_&_&_&Sep).
apply(YNo s t cap cap tab _ _ _ Empty(N.le_refl _)Dom);intros i I;unfold Yj;apply(Keep tab 88 ltac:(lia)ltac:(lia)Fit(fun base bytes Own=>proj1(Sep base bytes Own)));unfold YB;rewrite Yq by(pose proof(w2n_lt cap);lia);lia.
- right;exists ks,ns,ord,half,pos,next;split;[exact Sep|split;[|auto 8]].
apply(Yblm s t tab ks ns ord 20 24 3(2*half)pos next Ready(proj2 Range)Ak eq_refl ltac:(unfold Yky;lia)Dom Byte).
pose proof Ready as((Lay&_) &_);pose proof Lay as((NF&NE&_) &KF&KE&_).
intros b n a Member Cell;apply(Keep b n);try exact Cell.
+destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
+destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
+exact(table_segments_fit s tab ks ns ord pos 20 24(2*half)cap Lay End b n Member).
+intros base bytes Own;destruct(Sep base bytes Own)as(HT&HK&HN&HO);destruct Member as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];assumption.
Qed.
End QaZA.

Module QaZB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaf Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QcE QHj Qaj Qau QP4 QaNi QaY6 QaYL QaYM.
Import SourceSemantics.
Local Opaque guestAst.
Import Q4U QjY QaYN QbC QkZ Q85 QaNj QP4 QaYO QMt QaYX QaYK QaYZ QaNR Q2G QaYE Qq4 QMB QZ QY Qak Qaq QaZ9 QaZ8 QaZA QcG.
Theorem Ycyt {F}(s t:state 64 F)hp bo arr idx bs tab(owns:word 64->N->Prop)len rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "n")len ->
FLOOKUP(globals s)(strlit "bo")=Some(ValWord bo) ->Yan s bo 56 arr ->Yan s bo 64 idx ->
w2n bo+72<=w2n arr ->w2n arr+128<=w2n hp ->w2n idx<8 ->owns bo 72 ->owns arr 128 ->
Yx4 s hp bs tab owns ->evaluate(Yh guestFn_requests_append,s)=(Some(panSem.Return rv),t) ->
exists next,Yo t next/\w2n hp+w2n len+8<=w2n next<=w2n Yz/\
globals t=globals s|+(strlit "heap_ptr",ValWord next) /\Yan t bo 64(idx+n2w 1)%w/\
Yan t bo 56 arr/\Yx4 t next bs tab owns.
Proof.
intros M H Hi Len Bo A K Sp Fit Ix Out Arr Rows Run.
destruct(Ycyn s t hp len rv M H Hi Len Run)as(pub&fin&next&Publish&Mt&Gt&Gp&Dom&Byte&Blob&Nn&Room&Limit&Keep).
assert(Fields:forall off w,off+8<=72 ->Yan s bo off w ->Yan pub bo off w).
{ intros off w Inside(D&W);split;[rewrite Dom;exact D|unfold Yj;rewrite Keep;[exact W|rewrite Yq by(pose proof(w2n_lt hp);lia);lia]]. }
set(slot:=(arr+idx*n2w 16)%w).
assert(Slot:w2n slot=w2n arr+w2n idx*16).
{ unfold slot,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 16:word 64))with 16;change(dimword 64)with 18446744073709551616;pose proof(w2n_lt hp)as Max;change(dimword 64)with 18446744073709551616 in Max;repeat rewrite N.mod_small by lia;lia. }
assert(Off:forall x,x<=64 ->w2n(bo+n2w x)%w=w2n bo+x)by(intros;apply Yq;pose proof(w2n_lt hp);lia).
assert(S8:w2n(slot+n2w 8)%w=w2n slot+8)by(apply Yq;pose proof(w2n_lt hp);lia).
assert(Ne:(bo+n2w 56)%w<>slot)by(intro E;apply(f_equal w2n)in E;rewrite Off in E by lia;lia).
assert(Bp:FLOOKUP(globals pub)(strlit "bo")=Some(ValWord bo))by(rewrite Gp,FLOOKUP_UPDATE;exact Bo).
destruct(Ycyr pub fin bo arr idx hp len rv Bp(Fields 56 arr ltac:(lia)A)(Fields 64 idx ltac:(lia)K)Blob Nn Ne Publish)as(G&Count&Mem).
assert(Gl:globals t=globals s|+(strlit "heap_ptr",ValWord next))by(now rewrite Gt,G,Gp).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Prior:forall a,w2n a+8<=w2n hp ->a<>slot ->a<>(slot+n2w 8)%w ->a<>(bo+n2w 64)%w ->memory t a=memory s a).
{ intros a Low X Y Z;rewrite Mt,Mem by assumption;exact(Keep a Low). }
exists next;split;[unfold Yo;rewrite Gl,FLOOKUP_UPDATE;reflexivity|split;[lia|split;[exact Gl|split]]].
- split;[rewrite D;exact(proj1 K)|unfold Yj;rewrite Mt;exact Count].
- split.
+split;[rewrite D;exact(proj1 A)|unfold Yj;rewrite Prior;[exact(proj2 A)|rewrite Off by lia;lia|exact Ne| |]].
all:intro E;apply(f_equal w2n)in E;rewrite ?Off,?S8 in E by lia;lia.
+apply(Ycvo t hp next bs tab owns);[|lia].
apply(Ycys s t hp bs tab owns Rows ltac:(rewrite Gl,FLOOKUP_UPDATE;reflexivity)D B).
intros b n _ _ Stop Apart a[Lo End].
destruct(Apart bo 72 Out)as[O|O];destruct(Apart arr 128 Arr)as[Away|Away];apply Prior;try lia;
intro E;apply(f_equal w2n)in E;rewrite ?Off,?S8 in E by lia;lia.
Qed.
End QaZB.

Module QaZC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw.
Import panLang.
Import Qjp QaCw QrR Qbd QgN QbD QaEp QaEt QAN.
Import SourceSemantics.
Import Qam QY QcG Qby QaL QaYP QT1 QeL Qa9 QcB Qh8 Qt1 Qab QQj QwF Qdn Qai.

Import Qcw Qf7 QeK QaYU QaYV QaYT QzI Qah.

Local Opaque guestAst Yi.
Import Qj0 QHj Q2Q Q1w Qgg Qcq Qa9 Qc8.
Theorem Ycyu input ctxt s0 k sys en t base limit bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
Yo en base ->w2n base<=w2n Yz ->w2n limit<=w2n base ->YED en limit bs tab ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,Yo t stop/\w2n base<=w2n stop<=w2n Yz/\YED t limit bs tab.
Proof.
intros D start Sys Site Hp Hi Within L Prev Saved Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as Ce.
destruct(Ycwx input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&Bo&Nib&Older).
pose proof L as(B&Slot&Low&Gap&Fit&Status);rewrite B in Bo;injection Bo as<-.
destruct(Yho after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop&H&Bound).
exists stop;split;[exact H|split;[exact Bound|]].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YcvB en t limit bs tab L);[|exact Dom|exact Byte|].
- exact(Yap _ _(proj1 Qc8.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- intros a Above Below;apply(YjQ en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi ltac:(lia)Nib);try assumption;lia.
Qed.
End QaZC.

Module QaZD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qaw QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QnF QaZ Qim QbJ Qdo QbK QQ QT Qgh QaD QlM Qh6 Qj9 Qna QiQ QJ Qnj Qh1 QnC QlY Qk9 Qli Qei Qat QbW.
Local Opaque evaluate.
Import Qip Qay QeJ.
Import Ast.
Import QdU Qhu Qm3.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbL Qk7 QoE Qnb QaK QfR Qdl.
Import asm.
Import QnD Qak QaG Qap Qbc QpE Qp9 QfI Qa0 Qa1 Qj9 QdY QcX Ql8 Qag Qjm Qa6 QZ Qfu Qo5 QoZ Qn3.
Import Parameters.
Import Qoj QpY QpX QqI Qp0 Qp6.
Local Opaque Yi.
Import Qpr Qp2 QjG Qqq.
Local Opaque Yi.
Import Qpg QmB Qfw Qa3 Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao QaM Qcv Qcs QfQ QfM Qsh Qbv.
Import QN QJ QbX Qaf Qbu ProtectedGlobal.
Import string.
Open Scope N_scope.


Import Qah Qcv.
Import Parameters.
Import Qcs Qqh QaM Qor QqD Qao QbN Qla Qlm Qax Qaa Qad Qae QvE QMm QiO Qft QyH QqZ.
Import alignment.
Import Qql Qan Qj2 QcT Qcb QuX Qf8 Qwz QbE QaT Qaw.
Import panLang.
Import Qjp QaCw QrR Qbd QgN QbD QaEp QaEt QAN.
Import SourceSemantics.
Import Qam QY QcG Qby QaL QaYP QT1 QeL Qa9 QcB Qh8 Qt1 Qab QQj QwF Qdn Qai.

Import Qcw Qf7 QeK QaYU QaYV QaYT QzI Qah.

Local Opaque guestAst Yi.
Import Qj0 QHj Q2Q Q1w Qgg Qcq Qa9 Qc8 Qvp.
Theorem Ycyv input ctxt s0 k sys en t base bs tab lower rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->
Yo en base ->w2n base<=w2n Yz ->YED en base bs tab ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),t) ->lower<=clock t ->
exists stop,Yo t stop/\w2n base<=w2n stop<=w2n Yz/\YED t stop bs tab/\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a.
Proof.
intros D start Sys Site Hp Hi L Prev Saved Run Time;pose proof(Yn _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as Ce.
destruct(Ycwx input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&Bo&Nib&Older).
pose proof L as(B&Slot&Low&Gap&Fit&Status);rewrite B in Bo;injection Bo as<-.
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n base ->memory t a=memory en a).
{ intros a Above Below;apply(YjQ en t a rv Ce);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en t base nib a lower rv D At Hp Hi Below Nib);try assumption;lia. }
destruct(Yho after_block_read en t(w2n base)rv Ce eq_refl eq_refl eq_refl(ex_intro _ base(conj Hp(conj(N.le_refl _)Hi)))Run)as(stop&H&Bound).
exists stop;split;[exact H|split;[exact Bound|split]].
- apply(YcvC t base stop bs tab);[|lia].
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YcvB en t base bs tab L);[|exact Dom|exact Byte|exact Keep].
exact(Yap _ _(proj1 Qc8.block_pointer_after_init) (after_block_read,en)Ce eq_refl _ _ Run).
- split;[|exact Keep];exact(Yap _ _(proj1 message_transaction_pointer) (after_block_read,en)Ce eq_refl _ _ Run).
Qed.
End QaZD.

Module QaZE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Ast.
Import QG QN QT QJ QQ Qab Qae Qad QcF QbQ Qd2 QaQ QaW QaKQ Qc1 QPJ QaN5 Qay QaH Qbo Qn4 Qeb Qac QU Qaw Qdp Qdb QaB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QdS Qgb Qdz Qaa QcN QcC QaRC QiB Qdn QaRD Qu0 QaRE Qcw Qfk QaY QzI Qah Qve Qud QbH Qai QaM QaYG Qek QaYH Qxj QiL QaYI QaS QaYJ QeK Qi2 QcB Qan QrW QMt QLu Qby QaRX Q9F QaYA QHj Qau Qaj Qaf QaV Q1w.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import QZ QaZC Qgg Qj0 QQl Q7D QcE QkZ Q4K Q73 QMB QaNj QaZD QaYF QF0 Qa9 Qah Qnd QaYW.
Definition Ycyw(checked:bool):=if checked then Yh guestFn_process_checked_system_transaction else Yh guestFn_process_unchecked_system_transaction.
Theorem Ycyx(checked:bool)input ctxt s0 k sys st t key rv lower cap hp bs tab owns:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Ycyw checked)sys ->
reached(Ycyw checked)sys block_lookup_tail st ->
Ya sys(strlit "target")key ->Ya st(strlit "addr")key ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Yx4 st cap bs tab owns ->w2n cap+24<=w2n hp ->
Yo st hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
exists stop,Yo t stop/\w2n hp<=w2n stop<=w2n Yz/\Yx4 t stop bs tab owns/\
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals st)(strlit "ts") /\
forall a,w2n cap<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory st a.
Proof.
intros D start Root Site Target Key Run Cut U P Rows Room Hp Al Hi Bounds.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Root)Site)as Ms.
destruct(Yph block_lookup_tail st st t key rv(reached_root _ _) (proj1 Ms)Key Run)as[Frame|(en&fin&before&last&v&At&Frame&KeyE&Mark&Next&_&After&End&Exit)].
- exists hp;split;[change(Yo(Yl t)hp);rewrite Frame;exact Hp|split;[lia|split]].
+change(Yx4(Yl t)hp bs tab owns);rewrite Frame;exact(Ycvo st cap hp bs tab owns Rows ltac:(lia)).
+split;[change(FLOOKUP(globals(Yl t))(strlit "ts")=FLOOKUP(globals(Yl st))(strlit "ts"));rewrite Frame;reflexivity|intros a _ _;change(memory(Yl t)a=memory(Yl st)a);rewrite Frame;reflexivity].
- assert(Me:mapped en)by(change(mapped(Yl en));rewrite Frame;exact Ms).
assert(Re:Yx4 en cap bs tab owns)by(change(Yx4(Yl en)cap bs tab owns);rewrite Frame;exact Rows).
assert(He:Yo en hp)by(change(Yo(Yl en)hp);rewrite Frame;exact Hp).
pose proof Re as(Bs&Slot&Low&Gap&Fit&_).
assert(Before:exists owner,FLOOKUP(globals sys)(strlit "bs")=Some(ValWord owner) /\w2n key+24<=w2n owner).
{ destruct checked;[exact(Ycx1 input ctxt s0 k sys key D Root Target)|exact(Y7h input ctxt s0 k sys key D Root Target)]. }
destruct Before as(owner&Bo&Older).
pose proof(Yn _ _ _ _ _ _ Site At)as MarkSite.
assert(C:keeps_key(strlit "bs")Ydj(Ycyw checked)=true)by(destruct checked;vm_compute;reflexivity).
rewrite(proj2(Yak _ _(proj1 Qnd.block_pointer_after_init)_ _ _ _(YP _ _(proj1 M)_ _ Root)C MarkSite)),Bo in Bs;injection Bs as<-.
destruct(YcTN en fin hp owner tab key v owns Me(Ycvo en cap hp owner tab owns Re ltac:(lia))He Al Hi Bounds KeyE(YcTG en hp tab key ltac:(lia)ltac:(lia))Mark)as(markhp&Hm&Am&Span&Rm).
pose proof(proj1(Ycvn en fin cap owner tab hp v Me(YcTM _ _ _ _ _ Re)He Hi Room Mark))as KeepMark.
assert(Rb:Yx4 before markhp owner tab owns)by(change(Yx4(Yl before)markhp owner tab owns);rewrite Next;exact Rm).
assert(Hb:Yo before markhp)by(change(Yo(Yl before)markhp);rewrite Next;exact Hm).
pose proof(YaO _ _ _ _ After)as Time;rewrite Run,End in Time;cbn[snd]in Time.
destruct(ltac:(destruct checked;[exact(Ycx3 input ctxt s0 k sys before last markhp owner tab lower rv D Root(Yn _ _ _ _ _ _ Site After)Hb(proj2 Span) (YcTM _ _ _ _ _ Rb)U P End ltac:(lia))|exact(Ycyv input ctxt s0 k sys before last markhp owner tab lower rv D Root(Yn _ _ _ _ _ _ Site After)Hb(proj2 Span) (YcTM _ _ _ _ _ Rb)U P End ltac:(lia))]):exists stop,Yo last stop/\ w2n markhp<=w2n stop<=w2n Yz/\YED last stop owner tab/\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals before)(strlit "ts") /\ forall a,w2n owner<=w2n a ->w2n a+8<=w2n markhp ->memory last a=memory before a)as(stop&H&Lim&L&Ts&Keep).
destruct(evaluate_invariants _ _ _ _ End)as(Dom&_&Byte&_).
assert(Rl:Yx4 last markhp owner tab owns)by(apply(YcTS before last markhp owner tab owns Rb);[rewrite(proj1 L),(proj1 Rb);reflexivity|exact Dom|exact Byte|exact Keep]).
exists stop;split;[change(Yo(Yl t)stop);rewrite Exit;exact H|split;[lia|split]].
+change(Yx4(Yl t)stop owner tab owns);rewrite Exit;exact(Ycvo last markhp stop owner tab owns Rl(proj1 Lim)).
+split.
*change(FLOOKUP(globals(Yl t))(strlit "ts")=FLOOKUP(globals(Yl st))(strlit "ts"));rewrite Exit,<-Frame.
change(FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Ts.
change(FLOOKUP(globals(Yl before))(strlit "ts")=FLOOKUP(globals en)(strlit "ts"));rewrite Next.
exact(Yap(strlit "ts")setter_member(proj1(YcQz _(or_introl eq_refl))) (Yh guestFn_record_pre_state_read,en)(proj1 Me) (proj2(YcQz _(or_introl eq_refl)))_ _ Mark).
*intros a Lo Top;change(memory(Yl t)a=memory(Yl st)a);rewrite Exit,<-Frame.
change(memory last a=memory en a);rewrite Keep by lia;change(memory(Yl before)a=memory en a);rewrite Next;exact(KeepMark a Lo Top).
Qed.
End QaZE.

Module Qf3.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QLF QaNy QaO1 Qae Qad QaD Qa0 QaZ7 QaS2 QaB QZ Qq4 Q4K QMB QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE.
Local Abbreviation append_body:=(Yh guestFn_requests_append).
Definition YKd buf bo arr b n:=
Ycvk buf b n \/ (b=bo/\n=72) \/ (b=arr/\n=128).


Lemma Ycyy {F}(s t:state 64 F)rv:
evaluate(append_body,s)=(Some(panSem.Return rv),t) ->exists n,Ya s(strlit "n")n.
Proof.
intro Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&val&z&fin&Args&_).
change(extra.OPT_MMAP(eval s)[Ycyj]=Some vs)in Args.
cbn[extra.OPT_MMAP Ycyj loc eval]in Args.
destruct(FLOOKUP(locals s)(strlit "n"))as[[[n]| |]|]eqn:N in Args;try discriminate Args;exists n;exact N.
Qed.
End Qf3.

Module QaZF.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU.
Theorem Ycyz input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists b hdr bo arr,reached QG.entry_call start YaV b/\reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys/\YKr b hdr bo/\w2n bo+88<=w2n arr/\Yn9 b bo(w2n arr+128)[(56,arr);(64,n2w 0)].
Proof.
intros D start Sys Cut Prior Saved;destruct(YcvA input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&At&From&Bo&Low&Room&P&O&Tab&Zero).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YKr s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:Yn9 s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(YcxP s sys bo Ms F0 From)as(u&First&Ru&Fu).
destruct(YcxR u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v&arr&Second&Rv&Gap&Fv).
pose proof(Yn _ _ _ _ _ _ First Second)as Both.
destruct(YcxS v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb&Third&Rb&Fb).
pose proof(Yn _ _ _ _ _ _ Both Third)as ReachB.
destruct(Ycux _ s sys hdr bo Ms L From)as(b&B&Next&Kept).
pose proof(YcxU s b bb(proj1 Ms)B ReachB)as Eq;subst bb.
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Ycv7 start b lower M(Yae _ _ _ D)Prior Saved Full ltac:(pose proof(YaE _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YO0 _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YO0,_)=(None,_) |- _=>pose proof(Ycv8 _ _ hdr bo Mb A Kept H)as Layout;pose proof(YcxV _ _ bo _ _ Mb A Fb H)as AfterFields end.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfb _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo,arr;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap AfterFields)))].
Qed.
End QaZF.

Module Qou.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaY7 Qdw Qb5 Qgt Qev Qdq Qac Q2G QkZ QaNj QrW Qca Qaz Qf3 QaZF Qd6.
Definition YIH {F}(s:state 64 F)bo arr idx:=
exists hp buf bs tab,Yo s hp/\ FLOOKUP(globals s)sk_key=Some(ValWord buf) /\
88<=w2n buf/\w2n bo+88<=w2n arr/\Yn9 s bo(w2n arr+128)[(56,arr);(64,idx)] /\
Yx4 s hp bs tab(YKd buf bo arr).
End Qou.

Module QAx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QbV Qah Qax QaT QcG Qa9 Qbk QQ Qaf QJ Qaa QG Qby QcU QeL Qad.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.


Example output_init_after_tail:
forallb(cut_entry Yd3 YhT YMJ)(functions guestAst)=true/\
Ye7 Yd3 YhT YMJ QG.entry_call=true/\
Ye7 Yd3 YhT YMJ Yas=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Example output_init_observer:
forallb(YaG YhT QcG.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ycz0 {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yas s ->Yo s hp ->
exists key,w2n key+64<=w2n hp/\forall p u,reached Yas s p u ->FLOOKUP(globals u)sk_key=Some(ValWord key).
Proof.
intros M Base At H;destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Reach)as C.
destruct(YcSv start st M Base Reach)as(key&Buf&Floor).
destruct(Yo9 YhT Yem st s Yas(w2n key+64)
output_init_observer C(proj1(proj2 initialized_tail_checked))Floor Sub eq_refl)as(old&Ptr&Bound&Hi).
unfold Yo in H;rewrite H in Ptr;injection Ptr as<-.
exists key;split;[exact Bound|intros p u R];destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_).
rewrite(proj2(Yak _ _ Table _ _ _ _ C Stable(Yn _ _ _ _ _ _ Sub R)));exact Buf.
Qed.
End QAx.

Module QaC.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map alist.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QN Qae Qaw QaN QiZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qbd Qf2 QaNd Qcb Qby QQ Qad.
Definition YbE:N:=524288.
Definition YJ:N:=YbE*32.
Definition Ycz1 g(buf log stop:word 64):=
FLOOKUP g(strlit "sk_buf")=Some(ValWord buf) /\FLOOKUP g(strlit "journal")=Some(ValWord log) /\
FLOOKUP g(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\FLOOKUP g(strlit "heap_ptr")=Some(ValWord stop).
Lemma Ycz2 {F}(s t:state 64 F)buf ret:
mapped s ->Yo s buf ->w2n buf<=w2n Yz ->
evaluate(journal_tail,s)=(Some(panSem.Return ret),t) ->
exists log stop,Ycz1(globals t)buf log stop/\w2n buf+64<=w2n log/\w2n log+YJ<=w2n stop<=w2n Yz.
Proof.
intros M H Hi Run;destruct(YaD Ybnr YcPp s t ret eq_refl Run)as(a&Key&Rest).
set(log:=Yab buf(n2w 64));destruct(Ysj s a(strlit "sk_buf")64 buf(proj1 M)H Hi eq_refl Key)as(Gap&Limit&_&Ga);fold log in Gap,Limit,Ga.
destruct(YaD(Assign Global(strlit "journal_cap")(Const(n2w YbE)))_ a t ret eq_refl Rest)as(b&AssignCap&More).
change(evaluate(Assign Global(strlit "journal_cap")(Const(n2w YbE)),a)=(None,b))in AssignCap.
rewrite evaluate_eqn in AssignCap;cbn[evaluate_body eval]in AssignCap;destruct(is_valid_value _ _ _ _)in AssignCap;[injection AssignCap as<-|discriminate AssignCap].
set(b:=set_global(strlit "journal_cap")(ValWord(n2w YbE))a)in*.
destruct(YaD(Ybne "journal"(Panop panLang.Mul[Var Global(strlit "journal_cap");Const(n2w 32)]))_ b t ret eq_refl More)as(c&Alloc&End).
assert(Cap:FLOOKUP(globals b)(strlit "journal_cap")=Some(ValWord(n2w YbE)))by(unfold b;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Gl:globals b=(globals a|+ (strlit "journal_cap",ValWord(n2w YbE))))by reflexivity.
assert(Hb:FLOOKUP(globals b)(strlit "heap_ptr")=Some(ValWord log))by(rewrite Gl,Ga;repeat rewrite FLOOKUP_UPDATE;reflexivity).
assert(ConstAlloc:evaluate(Ylk(strlit "journal")YJ,b)=(None,c)).
{ unfold Ybne in Alloc;unfold Ylk;rewrite evaluate_eqn;rewrite evaluate_eqn in Alloc;cbn[evaluate_body extra.OPT_MMAP eval]in Alloc|-*;rewrite Cap in Alloc;exact Alloc. }
set(stop:=Yab log(n2w YJ));destruct(Ysj b c(strlit "journal")YJ log(eq_trans(evaluate_code_invariant _ _ _ _ Key)(proj1 M))Hb Limit eq_refl ConstAlloc)as(Span&Bound&_&Gc);fold stop in Span,Bound,Gc.
destruct(YaD(Assign Global(strlit "journal_n")(Const(n2w 0)))_ c t ret eq_refl End)as(d&N&Tail).
destruct(YaD(Assign Global(strlit "ts")(Const(n2w 0)))_ d t ret eq_refl Tail)as(e&T&Done).
rewrite evaluate_eqn in Done;cbn[evaluate_body eval]in Done;injection Done as _<-.
rewrite evaluate_eqn in T,N;cbn[evaluate_body eval]in T,N;destruct(is_valid_value _ _ _ _)in T;[injection T as<-|discriminate T];destruct(is_valid_value _ _ _ _)in N;[injection N as<-|discriminate N].
exists log,stop;split;[|exact(conj Gap(conj Span Bound))].
unfold Ycz1;cbn[empty_locals set_locals set_global set_globals globals];rewrite Gc,Gl,Ga;repeat rewrite FLOOKUP_UPDATE;repeat split;reflexivity.
Qed.
End QaC.

Module QaZG.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QG QT QN QJ QQ Qby QaEp QcG QaN Qe6 Qbd QlA Qae Qad QaS Qag Qah Qcv Qaf QgN Qab Qdt QaB QuX Qaw.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaC Qf2.
Theorem Ycz3 {F}(start s t:state 64 F)ret:
mapped start ->base_addr start=n2w sourceBase ->
reached QG.entry_call start(Yh guestFn_state_init)s ->
evaluate(Yh guestFn_state_init,s)=(Some(panSem.Return ret),t) ->
exists buf log stop,Ycz1(globals t)buf log stop/\w2n buf+64<=w2n log/\w2n log+YJ<=w2n stop<=w2n Yz.
Proof.
intros M Base Site Run.
destruct(YgF _ _ _ _ initializer_to_key _ _ _ _ _ Site Run)
as(u&last&Path&At&_&Body).
destruct(Yrs _ _ _ _ _ Path _ _ Body)as(final&E&Eq).
rewrite Run in E;injection E as<-;pose proof(f_equal snd Eq)as G;change(globals t=globals last)in G;rewrite G.
assert(Here:reached QG.entry_call start Ybnr u)by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YBN Ybns(proj1 sk_alloc_heap_observer)(proj2 sk_alloc_heap_observer)
eq_refl eq_refl eq_refl start u Ybnr M Base(Ybnk _ _)Here)
as(hp&H&_&Lim&_).
destruct(Ycz2 u last hp ret(path_mapped _ _ _ _ M At)H Lim Body)as(log&stop&Facts).
exists hp,log,stop;exact Facts.
Qed.
End QaZG.

Module QeE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbV QT Qah QaT Qa9 QaC Qbk QQ Qaf QJ QfC QaS QbH QaZG QbE Qaa QN QG QAx Qby QcU Qdb Qad Qam Qay Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.


Theorem YAH {F}(start st:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yem st ->
exists buf log stop,Ycz1(globals st)buf log stop/\w2n buf+64<=w2n log/\w2n log+YJ<=w2n stop<=w2n Yz.
Proof.
intros M Base Site.
destruct(Yki _ _ _ _ _ initialized_tail_parent(proj1 M)Site eq_refl)as(pre&P&Edge).
rewrite initialize_then_tail_shape in Edge;destruct(seq_child_cases _ _ _ _ _ Edge)as[[Bad _]|[_ Returned]].
{ assert(N:Yem<>Call(Some(None,None))(strlit "state_init")YGo)by(vm_compute;discriminate);congruence. }
destruct(YbC _ _ _ _ _ Returned Logic.I)as(vs&body&ls&sh&v&last&Args&Look&Run&_& ->).
assert(C:code pre=Yi)by exact(YP _ _(proj1 M)_ _ P).
assert(Fn:FLOOKUP Yi(strlit "state_init")=Some([(strlit "nodedb",One);(strlit "state_root",One);(strlit "codedb",One)],(Yh guestFn_state_init,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
assert(Tick:clock pre<>0).
{ exact(YkC _ _ _ _ Returned). }
assert(E:reached QG.entry_call start(Yh guestFn_state_init)(set_locals ls(dec_clock pre))).
{ eapply reached_child;[eapply reached_child;[exact P|rewrite initialize_then_tail_shape;apply seq_left_run]|].
apply called_run with(rt:=sh);exists vs;auto. }
exact(Ycz3 start _ last v M Base E Run).
Qed.
Definition Y46 key:=keeps_key key Ydj Yem=true/\
forallb(Qah.entry_ok key Ydj)(functions guestAst)=true.
Example journal_globals_fixed:Y46(strlit "journal") /\Y46(strlit "journal_cap").
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ycz4 {F}(start s:state 64 F)hp:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yas s ->Yo s hp ->
exists buf log,w2n buf+64<=w2n log/\w2n log+YJ<=w2n hp/\
forall p u,reached Yas s p u ->FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\FLOOKUP(globals u)sk_key=Some(ValWord buf).
Proof.
intros M Base At H;destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good Bad At)as(q&st&K&Reach&Sub).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Reach)as C.
destruct(YAH start st M Base Reach)as(buf&log&stop& (Sk&J&Cap&Ptr) &Gap&Low&Limit).
assert(Floor:YaJ(w2n log+YJ)(globals st))by(exists stop;auto).
destruct(Yo9 YhT Yem st s Yas(w2n log+YJ)
output_init_observer C(proj1(proj2 initialized_tail_checked))Floor Sub eq_refl)as(old&P&Bound&Hi).
unfold Yo in H;rewrite H in P;injection P as<-.
exists buf,log;split;[exact Gap|split;[exact Bound|]];intros p u R.
pose proof(Yn _ _ _ _ _ _ Sub R)as Here.
assert(Keep:forall key,Y46 key ->FLOOKUP(globals u)key=FLOOKUP(globals st)key).
{ intros key[Stable All];exact(proj2(Yak _ _ All _ _ _ _ C Stable Here)). }
destruct journal_globals_fixed as[J0 Cap0];rewrite(Keep _ J0),(Keep _ Cap0).
destruct initialized_tail_checked as(_&_&_&_&Stable&Table&_);rewrite(Keep sk_key(conj Stable Table));auto.
Qed.
End QeE.

Module QaZH.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaXy QaXz QbV Qho QLU Qcz Qai Qyu Qkh Qph QjW QQt Qdt Qa5o QB7 QZ Qae QaXF QaH.
Import alignment.


Import QAx Qg9 QrW.
Example output_tail_keeps_record:
forallb(Qah.entry_ok(strlit "bo")YcxT)(functions guestAst)=true/\
keeps_key(strlit "bo")YcxT Yr4=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ycz5 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists key bo bs,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n bo/\FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) /\w2n bs<=w2n bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycuy input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ eapply(YkR YhT start s Yas lower);try eassumption;try reflexivity;
try solve[exact(Yae _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq Ytp(Seq YpW Yr4))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)Ytp _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpW _ _ sys(Yfb _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(Ytp,_)=(None,_),B:evaluate(YpW,_)=(None,_) |- _=>destruct(Ycuz _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
destruct(Ycz0 start s bo M(Yae _ _ _ D)At(proj1 P))as(key&Order&Stable).
destruct Tab as(bs&tab&Bs&Slot&Lo&Fit&Top&Rest).
exists key,bo,bs;split;[exact(Stable _ _ R2)|].
assert(Ct:code t=Yi)by(exact(Yfb _ _ _ _(Yfb _ _ _ _(proj1 Ms)E3)E4)).
split;[|split;[exact Order|split;[|lia]]].
- rewrite(proj2(Yak _ _(proj1 output_tail_keeps_record)_ _ _ _ Ct(proj2 output_tail_keeps_record)R4));exact Bo.
- rewrite(proj2(Yak _ _(proj1 QrW.block_pointer_after_init)_ _ _ _ Ct(eq_refl:keeps_key(strlit "bs")Ydj Yr4=true)R4));exact Bs.
Qed.
End QaZH.

Module QaZI.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaXy QaXz QbV Qho QLU Qcz Qai Qyu Qkh Qph QjW QQt Qdt Qa5o QB7 QZ Qae QaXF QaH.
Import alignment.


Import QAx Qg9 QrW QeE QaC QaZH.
Theorem Ycz6 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists key log bo,FLOOKUP(globals sys)sk_key=Some(ValWord key) /\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals sys)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\FLOOKUP(globals sys)(strlit "bo")=Some(ValWord bo) /\w2n key+64<=w2n log/\w2n log+YJ<=w2n bo.
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycuy input ctxt s0 k sys lower D Sys Cut Prior Saved)as(en&hdr&Visit&Next&Floor&T).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&u&E1&R1)];[discriminate Bad|];inversion E1;subst.
destruct(Ya2 _ _ _ _ R1)as[(Bad&_)|(p&u&E2&R2)];[discriminate Bad|];inversion E2;subst.
lazymatch type of R2 with reached _ ?st _ _=>set(s:=st)in*end.
change(reached Yas s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
assert(At:reached QG.entry_call start Yas s)by(eapply reached_child;[eapply reached_child;[exact Visit|exact E1]|exact E2]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
assert(A:Y8 s).
{ eapply(YkR YhT start s Yas lower);try eassumption;try reflexivity;
try solve[exact(Yae _ _ _ D)|intros;reflexivity|vm_compute;reflexivity|pose proof(YaE _ _ _ _ R2);lia]. }
destruct A as(bo&fp&sp&P&O);destruct Floor as(old&Ptr&Low&High).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord old))in Ptr;rewrite(proj1 P)in Ptr;injection Ptr as<-.
change(reached(Seq Ytp(Seq YpW Yr4))s(Yh guestFn_process_unchecked_system_transaction)sys)in R2.
destruct(Ya2 _ _ _ _ R2)as[(Bad&_)|(p&a&E3&R3)];[discriminate Bad|];inversion E3;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)Ytp _ _ sys(proj1 Ms)eq_refl R3)as Bad;discriminate Bad. }
destruct(Ya2 _ _ _ _ R3)as[(Bad&_)|(p&t&E4&R4)];[discriminate Bad|];inversion E4;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YpW _ _ sys(Yfb _ _ _ _(proj1 Ms)E3)eq_refl R4)as Bad;discriminate Bad. }
match goal with A:evaluate(Ytp,_)=(None,_),B:evaluate(YpW,_)=(None,_) |- _=>destruct(Ycuz _ _ _ hdr bo fp sp Ms P O Low T A B)as(Bo&Room&Pa&Oa&Tab)end.
destruct(Ycz4 start s bo M(Yae _ _ _ D)At(proj1 P))as(key&log&Order&Bound&Stable).
destruct(Stable _ _ R2)as(J&Cap&Sk).
assert(Ct:code t=Yi)by(exact(Yfb _ _ _ _(Yfb _ _ _ _(proj1 Ms)E3)E4)).
exists key,log,bo;split;[exact Sk|split;[exact J|split;[exact Cap|split;[|exact(conj Order Bound)]]]].
rewrite(proj2(Yak _ _(proj1 output_tail_keeps_record)_ _ _ _ Ct(proj2 output_tail_keeps_record)R4));exact Bo.
Qed.
End QaZI.

Module Qcr.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD QaY7 Qdw Qb5 Qgt Qev Qdq Qac Q2G QkZ QaNj QrW Qca Qaz Qf3 QaZF Qd6 QaYa Qou QaZI QaC.
Definition journal_output_regions key log bo arr b n:=YKd key bo arr b n \/ (b=log/\n=YJ).
Definition YFj {F}(s:state 64 F)bo arr idx:=
exists hp key log bs tab,Yo s hp/\FLOOKUP(globals s)sk_key=Some(ValWord key) /\
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
88<=w2n key/\w2n key+64<=w2n log/\w2n log+YJ<=w2n bo/\w2n bo+88<=w2n arr/\
Yn9 s bo(w2n arr+128)[(56,arr);(64,idx)] /\Yx4 s hp bs tab(journal_output_regions key log bo arr).
Lemma Ycz7 {F}(s:state 64 F)bo arr idx:YFj s bo arr idx ->YIH s bo arr idx.
Proof.
intros(hp&key&log&bs&tab&H&Sk&J&Cap&Low&Before&End&Gap&Out&Rows).
exists hp,key,bs,tab;split;[exact H|split;[exact Sk|split;[exact Low|split;[exact Gap|split;[exact Out|]]]]].
exact(YcxB _ _ _ _ _ _(fun b n P=>or_introl P)Rows).
Qed.
Theorem Ycz8 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
forall b hdr bo arr,reached QG.entry_call start YaV b ->reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys ->
YKr b hdr bo ->w2n bo+88<=w2n arr ->Yn9 b bo(w2n arr+128)[(56,arr);(64,n2w 0)] ->
exists first,reached YaV b(Yh guestFn_process_unchecked_system_transaction)first/\
Yl first=Yl b/\(first=sys \/Y2l YkN b YoU first sys) /\YFj first bo arr(n2w 0).
Proof.
intros D start Cut U P b hdr bo arr Visit Next Layout Gap Out.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YcvM YkN YoU b sys(path_mapped _ _ _ _ M Visit)Next)as(first&At&Frame&Which).
pose proof(Yn _ _ _ _ _ _ Visit At)as Root.
assert(L:YKr first hdr bo)by(change(YKr(Yl first)hdr bo);rewrite Frame;exact Layout).
assert(O:Yn9 first bo(w2n arr+128)[(56,arr);(64,n2w 0)])by(change(Yn9(Yl first)bo(w2n arr+128)[(56,arr);(64,n2w 0)]);rewrite Frame;exact Out).
destruct L as(Bog&Low&Floor&Table).
destruct(Ymz input ctxt s0 k first _ first D Root(reached_root _ _))as(bs&B&K).
pose proof Table as(q&tab&G&Slot&Sp&TabGap&Fit&_&Tight&Empty);rewrite B in G;injection G as<-.
set(key:=YE bs)in*.
assert(Initial:Ycz first key)by(exists bs,tab;exact(conj B(conj Slot(conj Sp(conj TabGap(conj Tight(conj Empty(conj Tight Empty)))))))).
destruct(proj1(proj2(proj2 O)))as(hp&H&Fits&High).
destruct(Ycz6 input ctxt s0 k first lower D Root ltac:(destruct Which as[->|(v&m&u&R&_&Eq&_&Reach)];[exact Cut|pose proof(evaluate_clock _ _ _ _ R);pose proof(YaE _ _ _ _ Reach);lia])U P)as(key0&log&bo0&Sk&J&Cap&Bo0&Before&Past).
rewrite K in Sk;injection Sk as<-;rewrite Bog in Bo0;injection Bo0 as<-.
assert(Own:exists bs' tab',Yx4 first hp bs' tab'(journal_output_regions key log bo arr)).
{ destruct(N.le_ge_cases(w2n key)(w2n hdr))as[Le|Le].
- apply(YcTL first key hp _ Initial ltac:(lia));intros u n[[[->_]|[[->_]|[->_]]]|[->_]];lia.
- apply(YcTL first hdr hp _ Table ltac:(lia));intros u n[[[->_]|[[->_]|[->_]]]|[->_]];lia. }
destruct Own as(q&t&Rows);pose proof(proj1 Rows)as Bq;rewrite B in Bq;injection Bq as<-.
exists first;split;[exact At|split;[exact Frame|split;[exact Which|]]].
assert(KeyLow:88<=w2n key)by lia.
exists hp,key,log,bs,t;exact(conj H(conj K(conj J(conj Cap(conj KeyLow(conj Before(conj Past(conj Gap(conj O Rows))))))))).
Qed.
End Qcr.

Module QhK.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qfx Qaz.
Theorem Ycz9 input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists b hdr bo arr pl rows n bs,reached QG.entry_call start YaV b/\reached YaV b(Yh guestFn_process_unchecked_system_transaction)sys/\YKr b hdr bo/\w2n bo+88<=w2n arr/\Yn9 b bo(w2n arr+128)[(56,arr);(64,n2w 0)] /\withdrawal_inputs b pl rows n bs/\w2n(YE bs)+64<=w2n hdr/\Yr1 b bs/\YTc b(w2n arr+128).
Proof.
intros D start Sys Cut Prior Saved;destruct(Ycyf input ctxt s0 k sys lower D Sys Cut Prior Saved)as(s&hdr&bo&hp&fp&sp&pl&rows&n&bs&At&From&Bo&Low&Room&P&O&Tab&Below&W&Zero&KeyEnd&Group).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;assert(L:YKr s hdr bo).
{ split;[exact Bo|split;[exact Low|split;[exists hp;exact(conj(proj1 P)(conj Room(proj1(proj2 O))))|exact Tab]]]. }
assert(F0:Yn9 s bo(w2n bo+88)[(64,n2w 0)]).
{ split;[exact Bo|split;[lia|split;[exact(proj1(proj2(proj2 L)))|]]].
intros j x[E|[]];inversion E;subst;split;[lia|exact Zero]. }
destruct(YcxP s sys bo Ms F0 From)as(u&First&Ru&Fu).
destruct(YcxR u sys bo(path_mapped _ _ _ _ Ms First)Fu Ru)as(v&arr&Second&Rv&Gap&Fv).
pose proof(Yn _ _ _ _ _ _ First Second)as Both.
destruct(YcxS v sys bo arr(path_mapped _ _ _ _ Ms Both)Fv Rv)as(bb&Third&Rb&Fb).
pose proof(Yn _ _ _ _ _ _ Both Third)as ReachB.
destruct(Ycyc _ s sys hdr bo Ms L From)as(b&B&Next&Kept& (Pl&Bs&Keep)).
assert(Wb:withdrawal_inputs b pl rows n bs)by(apply(YcyV s b _ _ _ _ W Pl Bs);intros;apply Keep;lia).
assert(Gb:Yr1 b bs).
{ apply(Ycn7 s b bs Group);[rewrite(proj2(path_mapped _ _ _ _ Ms B));symmetry;exact(proj2 Ms)|intros;apply Keep;lia]. }
pose proof(YcxU s b bb(proj1 Ms)B ReachB)as Eq;subst bb.
pose proof(Yn _ _ _ _ _ _ At B)as Full;pose proof(path_mapped _ _ _ _ M Full)as Mb.
pose proof(Ycv7 start b lower M(Yae _ _ _ D)Prior Saved Full ltac:(pose proof(YaE _ _ _ _ Next);lia))as A.
rewrite bal_site_shape in Next.
destruct(Ya2 _ _ _ _ Next)as[(Bad&_)|(p&cal&E&R)];[discriminate Bad|];inversion E;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)YO0 _ _ _(proj1 Mb)eq_refl R)as Bad;discriminate Bad. }
match goal with H:evaluate(YO0,_)=(None,_) |- _=>pose proof(Ycv8 _ _ hdr bo Mb A Kept H)as Layout;pose proof(YcxV _ _ bo _ _ Mb A Fb H)as AfterFields;destruct(Ycyg _ _ _ Mb A(proj1(proj2(proj2 Fb)))H)as(Builder&lo&Limit&Pt&Bt&Kt);pose proof(proj1(evaluate_invariants _ _ _ _ H))as Dom end.
lazymatch type of Builder with YTc ?st _=>set(post:=st)in*end.
assert(Wt:withdrawal_inputs post pl rows n bs)by(apply(YcyV b post _ _ _ _ Wb Pt Bt);intros;apply Kt;lia).
assert(Gt:Yr1 post bs)by(apply(Ycn7 b post bs Gb Dom);intros;apply Kt;lia).
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&t&Sk&End)];[discriminate Bad|];inversion Sk;subst.
{ pose proof(YaT _ _(proj1 header_excludes_system)panLang.Skip _ _ _(Yfb _ _ _ _(proj1 Mb)E)eq_refl End)as Bad;discriminate Bad. }
match goal with H:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in H;injection H as<- end.
eexists _,hdr,bo,arr,pl,rows,n,bs;split;[eapply reached_child;[eapply reached_child;[exact Full|exact E]|exact Sk]|exact(conj End(conj Layout(conj Gap(conj AfterFields(conj Wt(conj KeyEnd(conj Gt Builder)))))))].
Qed.
End QhK.

Module Qfe.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx.
Theorem YczA input ctxt s0 k sys lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
exists b first(hdr:word 64)bo arr pl rows n bs,reached QG.entry_call start YaV b/\
reached YaV b(Yh guestFn_process_unchecked_system_transaction)first/\
Yl first=Yl b/\(first=sys \/Y2l YkN b YoU first sys) /\
YFj first bo arr(n2w 0) /\withdrawal_inputs b pl rows n bs/\w2n(YE bs)+64<=w2n hdr/\w2n hdr<=w2n bo/\Yr1 first bs/\YTc first(w2n arr+128).
Proof.
intros D start Sys Cut U P.
destruct(Ycz9 input ctxt s0 k sys lower D Sys Cut U P)as(b&hdr&bo&arr&pl&rows&n&bs&Visit&Next&Layout&Gap&Out&W&KeyEnd&Group&Builder).
destruct(Ycz8 input ctxt s0 k sys lower D Cut U P b hdr bo arr Visit Next Layout Gap Out)as(first&At&Frame&Which&J).
exists b,first,hdr,bo,arr,pl,rows,n,bs;split;[exact Visit|split;[exact At|split;[exact Frame|split;[exact Which|split;[exact J|split;[exact W|split;[exact KeyEnd|split;[exact(proj1(proj2 Layout))|]]]]]]]].
change(Yr1(Yl first)bs/\YTc(Yl first)(w2n arr+128));rewrite Frame;exact(conj Group Builder).
Qed.
End Qfe.

Module Qes.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QWO QWl Ql2 QJC Q3p.

Import QeT QcC.


Import QaY0 QaQ Qd2 QaW QbQ QkH Qav Qlb QlA.
Local Abbreviation builder_new_body:=(Yh guestFn_htab_new).
Import Qbd QaB QaZ Qhq QaY1 QaY2 Qah QfV QeR QaCE.
Lemma YczB {F}(s:state 64 F)rows buf:
forall lo,initialized_builder_tables s lo buf rows ->w2n lo<=w2n buf.
Proof. induction rows as[|a rs IH];intros lo H;[exact H|destruct H as(hi&_&R&_&H);specialize(IH hi H);lia]. Qed.
Lemma builder_table_at {F}(s:state 64 F)lo buf rows row:
initialized_builder_tables s lo buf rows ->List.In row rows ->
exists tab last,FLOOKUP(globals s)(builder_name row)=Some(ValWord tab) /\w2n lo<=w2n tab/\w2n tab+88<=w2n last<=w2n buf/\
Yzt s last tab(builder_size row)(builder_stride row)YzV.
Proof.
revert lo;induction rows as[|r rs IH];intros lo Init In;[contradiction|].
destruct Init as(hi&Root&Room&New&More).
destruct In as[<-|In].
- exists lo,hi;split;[exact Root|split;[lia|split;[pose proof(YczB s rs buf hi More);lia|exact New]]].
- destruct(IH hi More In)as(tab&last&R&L&Bound&E).
exists tab,last;split;[exact R|split;[lia|auto]].
Qed.
Definition Yum(regions:word 64->N->Prop)(buf b:word 64)n:=regions b n \/(b=buf/\n=64).


Lemma YczC regions buf size:
size<=60 ->aligned 3 buf ->w2n buf+64<=dimword 64 ->
forall a,Ycy buf size a ->exists b n,Yum regions buf b n/\YB b n a.
Proof.
intros Limit A Fits a(j&J& ->);exists buf,64;split;[right;auto|].
unfold YB;rewrite(Yns buf size j ltac:(lia)J).
apply aligned_w2n in A;change(w2n buf mod 8=0)in A.
pose proof(N.div_mod(w2n buf)8 ltac:(discriminate));lia.
Qed.
End Qes.

Module Qdc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaNj Qio Qlb.
Import alignment.
Import QdM QcN Qfj Qdj QaH Qa5 QhZ QkZ QaQ QcC Qas QbA.
Lemma YczD {F}(s:state 64 F)hp owns xs ys:
(forall r,List.In r ys ->List.In r xs) ->YdP s hp owns xs ->YdP s hp owns ys.
Proof. intros In(A&B);split;[intros r I;exact(A _(In _ I))|intros r q I J;exact(B _ _(In _ I)(In _ J))]. Qed.
Lemma Yw6 {F}(s t:state 64 F)hp stop owns rows:
YdP s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall r b n a,List.In r rows ->YZ r b n ->YB b n a ->memory t a=memory s a) ->
YdP t stop owns rows.
Proof.
intros(Items&Pairs)Grow Dom Byte W;split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base&Width&Wide&Rep) &Apart);split;[|exact Apart].
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
exact(YfF s t hp stop _ _ _(table_lanes r)_ Rep Grow Width eq_refl Dom Byte(fun b n a=>W r b n a In)).
Qed.
Lemma YczE {F}(s t:state 64 F)hp stop owns rows:
YdP s hp owns rows ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n a+8<=w2n hp ->(forall b n,owns b n ->~(w2n b<=w2n a<w2n b+n)) ->memory t a=memory s a) ->
YdP t stop owns rows.
Proof.
intros Gr Grow D B W;apply(Yw6 s t hp stop owns rows Gr Grow D B);intros r seg bytes a In S[Lo Hi].
destruct(proj1 Gr r In)as(Ready&Away);destruct(Yda s hp r seg bytes Ready S)as(_&End).
apply W;[lia|intros b n O;destruct(Away b n seg bytes O S);lia].
Qed.
End Qdc.

Module QFL.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5.
Lemma YczF {F}(s:state 64 F)hi items:forall lo,
ordered_instances s lo hi items ->List.NoDup(map Yx items).
Proof.
induction items as[|r rs IH];intros lo H;[constructor|];destruct H as(stop&Low&End&Ready&More).
constructor;[|exact(IH stop More)];intro InR;apply in_map_iff in InR as(q&Same&Q).
destruct(Y9Z _ _ _ _ q More Q)as(limit&Bound&_);rewrite Same in Bound;lia.
Qed.
Lemma YczG {F}(s t:state 64 F)hp stop owns old fresh:
YdP s hp owns old ->List.NoDup(map Yx old) ->
w2n hp<=w2n(Yab hp(n2w 72)) ->ordered_instances t(Yab hp(n2w 72))stop fresh ->
List.NoDup(map Yx(old++fresh)).
Proof.
intros G ND Next R;rewrite map_app;apply NoDup_app;repeat split;try exact ND;try exact(YczF _ _ _ _ R).
intros addr InO InN;apply in_map_iff in InO as(p& <- &P);apply in_map_iff in InN as(q&Eq&Q).
destruct(Y9Z _ _ _ _ q R Q)as(limit&Bound&_);rewrite Eq in Bound.
pose proof(proj1(proj1 G p P))as Ready.
assert(Seg:YZ p(Yx p)88)by(left;auto).
destruct(Yda s hp p _ _ Ready Seg);lia.
Qed.
End QFL.

Module Qar.
Import Base.
Import words.
Import lemmas.
Import QZ.
Open Scope N_scope.

Inductive builder_region:=
|BuilderArena(base:word 64)
|BuilderKeyBuffer(buf:word 64).

Coercion BuilderArena:word>->builder_region.

Definition Ypi region:=match region with BuilderArena base|BuilderKeyBuffer base=>base end.
Definition YpU region(tx:word 64):=match region with
|BuilderArena _=>tx|BuilderKeyBuffer buf=>(buf+n2w 64)%w end.
Definition YczH region(buf:word 64):=match region with
|BuilderArena base=>w2n base<=w2n buf|BuilderKeyBuffer key=>key=buf end.
Lemma YczI region tx buf:
YczH region buf ->w2n buf+64<=w2n tx ->
w2n(Ypi region)<=w2n buf/\w2n buf+64<=w2n(YpU region tx).
Proof.
destruct region as[base|key];cbn[YczH Ypi YpU];intros Bound End;[lia|subst key].
rewrite Yq by(pose proof(w2n_lt tx);lia);lia.
Qed.
End Qar.

Module Qbs.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QFL Qar.
Definition Ybq(bs pl rows n log bo arr:word 64)(region:builder_region)(hp b:word 64)(len:N):Prop:=
(b=bs/\len=80) \/(b=pl/\len=64) \/(b=rows/\len=44*w2n n/\0<w2n n) \/
journal_output_regions(YE bs)log bo arr b len \/(b=Ypi region/\len=w2n(YpU region hp)-w2n(Ypi region)) \/(b=n2w 88/\len=w2n bs+80-88).
Definition YFt {F}(s:state 64 F)bs pl rows n bo arr:=
exists hp log builder buf items,Yo s hp/\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "bal_key_buf")=Some(ValWord buf) /\
initialized_builder_tables s builder buf YvL/\w2n arr+128<=w2n builder/\w2n buf+64<=w2n hp/\
List.Forall2(YaR s bs)(block_rows++[YaF])items/\
YdP s hp(Ybq bs pl rows n log bo arr builder hp)items/\
List.NoDup(map Yx items) /\forall b len,Ybq bs pl rows n log bo arr builder hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Theorem YczJ {F}(caller s:state 64 F)(hdr:word 64)bs pl rows n bo arr:
Yl s=Yl caller ->withdrawal_inputs caller pl rows n bs ->Yr1 s bs ->
w2n(YE bs)+64<=w2n hdr ->w2n hdr<=w2n bo ->
Qca.installed_key_address s ->YFj s bo arr(n2w 0) ->YTc s(w2n arr+128) ->
YFt s bs pl rows n bo arr.
Proof.
intros Frame(_&Bs&Pl0&PlHi&Rows0&RowsHi&_) (Start&RecEnd&Records)Room Hdr
(owner&G&K) (hp&key&log&owner' &tab&H&Sk&J&Cap&KeyLow&KeyLog&LogBo&BoArr&Fields&Table)
(builder&buf&stop&ArrBuilder&Stop&Al&Space&Buf&Builders).
change(FLOOKUP(globals(Yl s))(strlit "bs")=Some(ValWord owner))in G;rewrite Frame in G;
change(FLOOKUP(globals caller)(strlit "bs")=Some(ValWord owner))in G;rewrite Bs in G;injection G as<-.
rewrite K in Sk;injection Sk as<-. unfold Yo in Stop;rewrite H in Stop;injection Stop as<-.
assert(Base:sourceBase<=w2n bs)by lia.
destruct(YcnB s bs(YE bs) (block_rows++[YaF]) (Yab bs(n2w 80))ltac:(lia)Ycn9 Records)
as(items&Rep&Layout).
pose proof(YczB s YvL buf builder Builders)as BuilderEnd.
exists hp,log,builder,buf,items;split;[exact H|split;[exact J|split;[exact Buf|split;[exact Builders|split;[exact ArrBuilder|split;[lia|split;[exact Rep|]]]]]]].
split.
- apply(YcnE s(Yab bs(n2w 80)) (YE bs)hp items _ Layout ltac:(lia)).
intros b len[(-> & ->)|[(-> & ->)|[(-> & -> &_)|[Region|[(-> & ->)|(-> & ->)]]]]];change(w2n(n2w 88:word 64))with 88 in*;cbn[Ypi YpU]in*;try(left;lia);try(right;lia).
destruct Region as[Out|(-> & ->)];[destruct Out as[(-> & ->)|[(-> & ->)|(-> & ->)]]|];unfold YJ,YbE in*;intuition lia.
- split;[exact(YczF _ _ _ _ Layout)|]. intros b len[(-> & ->)|[(-> & ->)|[(-> & -> &Pos)|[Region|[(-> & ->)|(-> & ->)]]]]];change(w2n(n2w 88:word 64))with 88 in*;cbn[Ypi YpU]in*;try(unfold sourceBase in*;lia).
destruct Region as[Out|(-> & ->)];[destruct Out as[(-> & ->)|[(-> & ->)|(-> & ->)]]|];unfold YJ,YbE in*;intuition lia.
Qed.
End Qbs.

Module Qcl.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5.
Lemma tx_row_compatible r:List.In r tx_rows ->YNT r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YNT,Yky;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Definition Ydi(owns:word 64->N->Prop) (tx b:word 64)(n:N):Prop:=owns b n \/(b=tx/\n=72).
Theorem YczK {F}(s t:state 64 F)hp stop owns old fresh:
YdP s hp owns old ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
w2n hp+72<=w2n(Yab hp(n2w 72)) ->w2n hp<=w2n stop ->
memaddrs t=memaddrs s ->be t=be s ->older_words s t hp ->
ordered_instances t(Yab hp(n2w 72))stop fresh ->
YdP t stop(Ydi owns hp)(old++fresh).
Proof.
intros G Limit Step Grow Dom Byte Mem Rows.
assert(Old:YdP t stop owns old).
{ apply(Yw6 s t hp stop owns old G Grow Dom Byte);intros r b n a InR Seg[A E].
destruct(proj1 G r InR)as(Ready&Sep);destruct Ready as(Base&W&Wide&Contents).
destruct(Yha _ _ _ _ _ _ Contents Base Wide b n Seg)as(Low&_&High);apply Mem;lia. }
assert(Span:forall r b n,List.In r old ->YZ r b n ->w2n b+n<=w2n hp).
{ intros r b n InR Seg;exact(proj2(Yda s hp r b n(proj1(proj1 G r InR))Seg)). }
assert(New:YdP t stop(Ydi owns hp)fresh).
{ apply(YcnE t(Yab hp(n2w 72))stop stop fresh _ Rows(N.le_refl _)).
intros b n[O|(-> & ->)];left;[specialize(Limit b n O);lia|exact Step]. }
assert(Cross:forall r q,List.In r old ->List.In q fresh ->Yav(YZ r)q).
{ intros r q I J b n c k X Y;specialize(Span r b n I X).
destruct(Y9Z _ _ _ _ q Rows J)as(top&Low&End&Ready);
pose proof(proj1(Yda t top q c k Ready Y));left;lia. }
split.
- intros r InR;apply in_app_or in InR as[I|J];[|exact(proj1 New r J)].
destruct(proj1 Old r I)as(Ready&Sep);split;[exact Ready|].
intros b n c k[O|(-> & ->)]Seg;[exact(Sep _ _ _ _ O Seg)|right;exact(Span r c k I Seg)].
- intros r q R Q Ne;apply in_app_or in R as[I|I];apply in_app_or in Q as[J|J].
+exact(proj2 Old r q I J Ne).
+exact(YDt r q(Cross r q I J)).
+exact(Cross q r J I).
+exact(proj2 New r q I J Ne).
Qed.
End Qcl.

Module QfZ.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Lemma middle_members {A}(p q:list A)r x:List.In x(p++r::q) <->List.In x(r::p++q).
Proof. rewrite in_app_iff;cbn[List.In];rewrite in_app_iff;tauto. Qed.
Theorem YczL {F}(s t:state 64 F)hp owns prefix r suffix key value ret:
YdP s hp owns(prefix++r::suffix) ->List.NoDup(map Yx(prefix++r::suffix)) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(forall cell,Ycy key(Yau r)cell ->exists b n,YmT owns(prefix++suffix)b n/\YB b n cell) ->
w2n key+Yau r<=dimword 64 ->Yo s hp ->aligned 3 hp ->w2n hp<=w2n Yz ->
mapped s ->Ya s(strlit "t")(Yx r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YdP t stop owns(prefix++YdA r new::suffix) /\
forall b n a,YmT owns(prefix++suffix)b n ->YB b n a ->memory t a=memory s a.
Proof.
intros G Unique Bounds Query Fit H Al High M T K V Run.
assert(Front:YdP s hp owns(r::prefix++suffix)).
{ apply(YczD s hp owns(prefix++r::suffix));[intros q X;apply middle_members;exact X|exact G]. }
assert(Ne:forall q,List.In q(prefix++suffix) ->Yx r<>Yx q).
{ intros q Q Eq;rewrite map_app in Unique;cbn[map]in Unique.
pose proof(List.NoDup_remove_2(map Yx prefix)(map Yx suffix)(Yx r)Unique)as N.
apply N;rewrite<-map_app,Eq;apply in_map;exact Q. }
destruct(YcTh s t hp owns r(prefix++suffix)key value ret Front Ne Bounds Query Fit H Al High M T K V Run)
as(stop&new&P&A&Span&Group&Frame).
exists stop,new;split;[exact P|split;[exact A|split;[exact Span|split;[|exact Frame]]]].
apply(YczD t stop owns(YdA r new::prefix++suffix));[intros q Q;apply middle_members;exact Q|exact Group].
Qed.
End QfZ.

Module Qbt.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb.
Definition YnA {F}(s t:state 64 F)base width:=
memaddrs t=memaddrs s/\forall a,YB base width a ->memory t a=memory s a.
Lemma transfer_table_bindings {F}(s t:state 64 F)base rows items width:
w2n base+width<=dimword 64 ->(forall row,List.In row rows ->record_offset row+8<=width) ->
YnA s t base width ->List.Forall2(YaR s base)rows items ->
List.Forall2(YaR t base)rows items.
Proof.
intros Fit Sizes(Dom&Keep)B;induction B as[|row item more tail Entry Rest IH];[constructor|constructor].
- destruct Entry as((D&W) &Len&Str);split;[split;[rewrite Dom;exact D|]|exact(conj Len Str)].
unfold Yj;rewrite Keep;[exact W|unfold YB;specialize(Sizes row(or_introl eq_refl));rewrite Yq;lia].
- apply IH;intros r I;apply Sizes;now right.
Qed.
Lemma Yxr bs pl rows n log bo arr builder tx key width:
96<=w2n key ->w2n key+width<=w2n bs ->w2n bs+80<=dimword 64 ->
forall a,Ycy key width a ->exists b len,Ydi(Ybq bs pl rows n log bo arr builder tx)tx b len/\YB b len a.
Proof.
intros Low End Fit cell(j&J& ->);exists(n2w 88),(w2n bs+80-88);split.
- left;unfold Ybq;right;right;right;right;right;auto.
- unfold YB;rewrite(Yns key width j)by lia;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
Lemma Ybl {F}(s:state 64 F)base specs items row:
List.Forall2(YaR s base)specs items ->List.In row specs ->
exists pre r post,items=pre++r::post/\YaR s base row r.
Proof.
intros H;induction H as[|q item rs tail B H IH];intros InR;[contradiction|].
destruct InR as[<-|InR];[exists[],item,tail;auto|].
destruct(IH InR)as(pre&r&post& -> &K);exists(item::pre),r,post;auto.
Qed.
Lemma YTY {F}(s:state 64 F)base specs pre r post a:
List.Forall2(YaR s base)specs(pre++r::post) ->
List.Forall2(YaR s base)specs(pre++YdA r a::post).
Proof.
revert specs;induction pre as[|item ps IH];intros specs B;inversion B;subst;constructor;auto.
Qed.
End Qbt.

Module QCb.
Import Qbf.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qpy QdL.
Import extra.
Import QaRY QbQ Qdp Qac Qbx.
Import alignment.
Import QaRZ QrM QaQ QaH Qad Qaw QgS QcC.
Definition warm_final_fields:=match YcbX with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition warm_final_steps:=spine_route YLS warm_final_fields.
Lemma storage_constructor_shape:YcbX=DecCall(strlit "ak")One(strlit "htab_new")(YGv 52 4)warm_final_fields/\YcbY=binding_tail::warm_final_steps.
Proof. split;reflexivity. Qed.

Import Qai QbH QaM.
Import SourceSemantics.
Import QSU QcC.
Lemma YczM {F}(s last:state 64 F)msg tab ak:
Ycbb s msg tab ak ->sourceBase<=w2n tab ->follows_route YcbY YcbX s Yhe last ->
exists u stop,YxE u ak stop 52 56/\Yzt u ak tab 20 24 YzV/\
Ya u(strlit "ak")ak/\Ya u(strlit "m")msg/\follows_route warm_final_steps warm_final_fields u Yhe last.
Proof.
intros Own Low Route;pose proof Own as(M&Msg&Field&Before&Heap&Al&Room&Empty).
rewrite(proj1 storage_constructor_shape),(proj2 storage_constructor_shape)in Route.
destruct Route as(q&u& [= <-] &Edge&Rest).
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
inversion Edge;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,_)=(Some(panSem.Return _),?fin) |- _=>
destruct E as(vs&Args&Look&_);cbn[YGv extra.OPT_MMAP eval]in Args;injection Args as<-;
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as Body Loc Shape;subst|discriminate Look];
lazymatch type of B with evaluate(_,?ent)=_=>destruct(Y1S ent fin ak 52 56 4 _ M Heap ltac:(lia) (proj2 Room)Al eq_refl eq_refl eq_refl B)as(-> &stop&H&Align&Range&New);
lazymatch type of Rest with follows_route _ _ ?u _ _=>exists u,stop;split;[exact(conj H(conj Align(conj Range New)))|split;[|split;[apply YaS|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg|exact Rest]]]];
apply(YNo s u ak ak tab 20 24 YzV Empty(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ B)));
intros off Fit;unfold Yj;exact(YbjH ent fin ak _(tab+n2w off)%w M Heap(proj2 Room)ltac:(pose proof(proj1 Room);rewrite Yq by(pose proof(w2n_lt ak);lia);lia)B)end end end.
Qed.
Lemma YczN {F}(s last:state 64 F)msg tab ak stop:
YxE s ak stop 52 56 ->Yzt s ak tab 20 24 YzV ->w2n msg+176<=w2n tab ->w2n tab+88<=w2n ak ->
Ya s(strlit "ak")ak ->Ya s(strlit "m")msg ->follows_route warm_final_steps warm_final_fields s Yhe last ->
YxE last ak stop 52 56/\Yzt last ak tab 20 24 YzV.
Proof.
intros(H&Al&Room&New)Old Low Gap Ak Msg Route.
rewrite(proj1 Ycbf),(proj2 Ycbf)in Route.
destruct Route as(q&u& [= <-] &E&q2&z& [= <-] &Sk&_& <-).
inversion Sk;subst;try discriminate.
match goal with S:evaluate(Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in S;injection S as<- end.
inversion E;subst;try discriminate.
match goal with S:evaluate(Store _ _,_)=(None,_) |- _=>rename S into W end.
destruct(Ybj _ _ _ _ W)as(L&G).
destruct(Yblo s _ _(Var Local(strlit "ak"))_(panSem.Word ak)(Ybd s _ msg(n2w 160)Msg)Ak W)as(Access&Written&Same).
assert(Keep:forall base,w2n msg+176<=w2n base ->w2n base+88<=w2n stop ->forall off,off<=80 ->Yj u base off=Yj s base off).
{ intros base BTop End off Size;unfold Yj;apply Same;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia. }
split;[split;[unfold Yo;rewrite G;exact H|split;[exact Al|split;[exact Room|]]]|].
- apply(YNo s u stop stop ak 52 56 YzV New(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ W)));apply Keep;lia.
- apply(YNo s u ak ak tab 20 24 YzV Old(N.le_refl _) (proj1(evaluate_invariants _ _ _ _ W)));apply Keep;lia.
Qed.
Theorem YczO input ctxt s0 k last msg lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yhe last ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock last ->Ya last(strlit "m")msg ->
exists tab ak stop,Yan last msg 152 tab/\Yan last msg 160 ak/\sourceBase<=w2n tab/\
w2n msg+176<=w2n tab/\w2n tab+88<=w2n ak/\Yzt last ak tab 20 24 YzV/\YxE last ak stop 52 56.
Proof.
intros D start Site U P Time Msg.
destruct(Ycba last msg(YcbW input ctxt s0 k last msg lower D Site U P Time Msg)Msg)
as(s&tab&ak&M&W&Slot&Base&Low&New&Route).
assert(Init:Ycbb s msg tab ak)by(exact(conj M(conj W(conj Slot(conj Low New))))).
destruct(YczM s last msg tab ak Init Base Route)as(z&stop&Storage&Old&Ak&Zmsg&Rest).
assert(Gap:w2n tab+88<=w2n ak)by exact(proj1(proj1(proj2(proj2 New)))).
destruct(YczN z last msg tab ak stop Storage Old Low Gap Ak Zmsg Rest)as(Final&Other).
destruct(Ycbd s last msg tab ak Init Base Route)as(u&bound&Own&Key&Ext&End).
destruct(Ycbg u last msg tab bound ak Own Key End)as((_&_&Field&_) &Pub).
exists tab,ak,stop;exact(conj Field(conj Pub(conj Base(conj Low(conj Gap(conj Other Final)))))).
Qed.
End QCb.

Module QbG.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5.
Lemma tx_row_compatible r:List.In r tx_rows ->YNT r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YNT,Yky;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFL Qcl Qbt.
Definition Yah(owns:word 64->N->Prop)(lo hi b:word 64)n:=owns b n \/(b=lo/\n=w2n hi-w2n lo).
Lemma YczP {F}(s t:state 64 F)hp first stop owns old fresh:
YdP s hp owns old ->List.NoDup(map Yx old) ->(forall b n,owns b n ->w2n b+n<=w2n hp) ->
w2n hp<=w2n first ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->ordered_instances t first stop fresh ->
YdP t stop(Yah owns hp first)(old++fresh) /\List.NoDup(map Yx(old++fresh)).
Proof.
intros G ND Bound Lo Dom Byte Mem Rows;pose proof(YcnC _ _ _ _ Rows)as End.
assert(Span:forall r b n,List.In r old ->YZ r b n ->w2n b+n<=w2n hp)
by(intros r b n I Sg;exact(proj2(Yda s hp r b n(proj1(proj1 G r I))Sg))).
assert(Old:YdP t stop owns old).
{ apply(Yw6 s t hp stop owns old G ltac:(lia)Dom Byte);intros r b n a I Seg[L E];specialize(Span r b n I Seg);apply Mem;lia. }
assert(New:YdP t stop(Yah owns hp first)fresh).
{ apply(YcnE t first stop stop fresh _ Rows(N.le_refl _)).
intros b n[O|(-> & ->)];left;[specialize(Bound b n O);lia|lia]. }
assert(Cross:forall r q,List.In r old ->List.In q fresh ->Yav(YZ r)q).
{ intros r q I J b n c k X Y;specialize(Span r b n I X).
destruct(Y9Z _ _ _ _ q Rows J)as(top&Low&E&Ready).
pose proof(proj1(Yda t top q c k Ready Y));left;lia. }
split.
- split.
+intros r R;apply in_app_or in R as[I|J];[|exact(proj1 New r J)].
destruct(proj1 Old r I)as(Ready&Apart);split;[exact Ready|].
intros b n c k[O|(-> & ->)]Seg;[exact(Apart _ _ _ _ O Seg)|right;exact(Span r c k I Seg)].
+intros r q R Q Ne;apply in_app_or in R as[I|I];apply in_app_or in Q as[J|J].
*exact(proj2 Old r q I J Ne).
*exact(YDt r q(Cross r q I J)).
*exact(Cross q r J I).
*exact(proj2 New r q I J Ne).
- rewrite map_app;apply NoDup_app;repeat split;try exact ND;try exact(YczF _ _ _ _ Rows).
intros addr InO InN;apply in_map_iff in InO as(p& <- &P);apply in_map_iff in InN as(q&Eq&Q).
destruct(Y9Z _ _ _ _ q Rows Q)as(limit&Lower&_);rewrite Eq in Lower.
specialize(Span p(Yx p)88 P ltac:(left;split;reflexivity));lia.
Qed.
End QbG.

Module QIk.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qbs Qcl QjY QdS Qa5 QcF.
Import alignment.
Import QFL.
Lemma YczQ {F}(s t:state 64 F)bs hp items:
88<=w2n bs ->w2n bs+80<=w2n hp ->memaddrs t=memaddrs s ->older_words s t hp ->
List.Forall2(YaR s bs)(block_rows++[YaF])items ->
List.Forall2(YaR t bs)(block_rows++[YaF])items.
Proof.
intros Low End Dom Cells H;set(rs:=block_rows++[YaF])in*.
assert(B:forall row,List.In row rs ->record_offset row+8<=80).
{ unfold rs;intros row InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity]. }
clearbody rs;induction H as[|r item rs items Pair Tail IH];[constructor|constructor].
- destruct Pair as((D&Slot) &Size&Str);split;[split;[rewrite Dom;exact D|]|exact(conj Size Str)].
specialize(B r(or_introl eq_refl));unfold Yj;rewrite Cells;[exact Slot| |];rewrite Yq;pose proof(w2n_lt hp);lia.
- apply IH;intros r' InR;apply B;now right.
Qed.
Theorem YczR {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->YFt s bs pl rows n bo arr ->
exists hp stop log builder old fresh,Yo s hp/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord hp) /\Yo t stop/\aligned 3 stop/\w2n stop<=w2n Yz/\
List.Forall2(YaR t bs)(block_rows++[YaF])old/\List.Forall2(YaR t hp)tx_rows fresh/\
List.NoDup(map Yx(old++fresh)) /\YdP t stop(Ydi(Ybq bs pl rows n log bo arr builder hp)hp)(old++fresh) /\
w2n bs+80<=w2n hp/\w2n hp+72<=w2n stop/\FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") /\
forall b len,Ydi(Ybq bs pl rows n log bo arr builder hp)hp b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n stop.
Proof.
intros M Base At Prior Saved Cut Run B0(hp&log&builder&buf&old&H&J&Buf&Builders&ArrBuilder&Space&Bind&Group&Unique&Bounds).
destruct(YtI start s t lower M Base At Prior Saved Cut Run)as(tx&Ptr&T& (Bg&Dom&Byte&Cells)).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YNr start s t M Base At Run)as(tx&stop&Lo&Next&T' &Q&Al&Span&Tables).
rewrite T in T';injection T' as<-.
assert(BsFit:w2n bs+80<=w2n hp)by(exact(proj2(proj2(Bounds bs 80(or_introl(conj eq_refl eq_refl)))))).
destruct(YcnB t hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)
as(fresh&Slots&Layout).
exists hp,stop,log,builder,old,fresh;split;[exact H|split;[exact T|split;[exact Q|split;[exact Al|split;[lia|split;[|split;[exact Slots|]]]]]]].
- apply(YczQ s t bs hp old ltac:(unfold sourceBase in B0;lia)BsFit Dom Cells Bind).
- split;[exact(YczG s t hp stop _ old fresh Group Unique ltac:(lia)Layout)|].
split.
+apply(YczK s t hp stop _ old fresh Group);[intros b len O;exact(proj2(proj2(Bounds b len O)))|lia|lia|exact Dom|exact Byte|exact Cells|exact Layout].
+split;[exact BsFit|split;[lia|split;[exact Bg|]]];intros b len[O|(-> & ->)];[specialize(Bounds b len O)|];lia.
Qed.
End QIk.

Module Qb1.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qbs Qcl QjY QdS Qa5 QcF.
Import alignment.
Import QFL QIk.
Definition YaZ {F}(s:state 64 F)bs pl rows n bo arr tx log builder:=
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
exists hp old fresh,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\w2n bs+80<=w2n tx/\w2n tx+72<=w2n hp/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\List.Forall2(YaR s tx)tx_rows fresh/\
List.NoDup(map Yx(old++fresh)) /\YdP s hp owns(old++fresh) /\
(forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp).
Theorem YczS {F}(start s t:state 64 F)lower bs pl rows n bo arr:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->sourceBase<=w2n bs ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->
YFt s bs pl rows n bo arr ->exists tx log builder,YaZ t bs pl rows n bo arr tx log builder.
Proof.
intros M Base At U P Cut Run Low Bs Init.
destruct(YczR start s t lower bs pl rows n bo arr M Base At U P Cut Run Low Init)
as(tx&hp&log&builder&old&fresh&_&Ts&Hp&Al&Hi&Block&Tx&Unique&Group&Bfit&Tfit&G&Bounds).
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite G;exact Bs).
exists tx,log,builder,hp,old,fresh;repeat first[exact Group|exact Bounds|split;[assumption|]|rewrite G;exact Bs].
Qed.
End Qb1.

Module QaA.
Import Qar QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5.
Lemma tx_row_compatible r:List.In r tx_rows ->YNT r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YNT,Yky;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFL Qcl Qbt QCb QbG Qbb Qb1.
Definition message_access_rows:=[Build_record_table 152 20 24 4;Build_record_table 160 52 56 4].
Definition YS bs pl rows n bo arr tx log builder fence first:=
Yah(Ydi(Ybq bs pl rows n log bo arr builder tx)tx)fence first.
Definition YcV {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
let owns:=YS bs pl rows n bo arr tx log builder fence first in
exists hp old fresh warm,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\List.Forall2(YaR s tx)tx_rows fresh/\
List.Forall2(YaR s msg)message_access_rows warm/\
YdP s hp owns((old++fresh)++warm) /\List.NoDup(map Yx((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Lemma YczT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ak stop:
YaZ s bs pl rows n bo arr tx log builder ->Yo s fence ->w2n fence<=w2n msg ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n fence ->memory t a=memory s a) ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
Yan t msg 152 first ->Yan t msg 160 ak ->sourceBase<=w2n first ->w2n msg+176<=w2n first ->
w2n first+88<=w2n ak ->Yzt t ak first 20 24 YzV ->YxE t ak stop 52 56 ->
YcV t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&H&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&ND&Gr&Bounds)Ptr Fence Dom Byte Keep BG TG One Two Low Msg Gap E1(Stop&An&Room&E2).
unfold Yo in H;rewrite Ptr in H;injection H as<-.
set(a:=Build_record_table 152 20 24 4);set(k:=Build_record_table 160 52 56 4).
assert(Ca:YNT a)by(unfold a,YNT,Yky;cbn;intuition(vm_compute;congruence)).
assert(Ck:YNT k)by(unfold k,YNT,Yky;cbn;intuition(vm_compute;congruence)).
destruct(YcnA t first ak a Low Ca E1)as(r&Ar&Sr&Wr&Ready).
destruct(YcnA t ak stop k ltac:(lia)Ck E2)as(q&Aq&Sq&Wq&Ready2).
assert(Ord:ordered_instances t first stop[r;q]).
{ exists ak;rewrite Ar;split;[lia|split;[exact Gap|split;[exact Ready|]]].
exists stop;rewrite Aq;split;[lia|split;[exact(proj1 Room)|split;[exact Ready2|apply N.le_refl]]]. }
destruct(YczP s t fence first stop _(old++fresh)[r;q]Gr ND(fun b len O=>proj2(proj2(Bounds b len O)))ltac:(lia)Dom Byte Keep Ord)as(Group&Unique).
exists stop,old,fresh,[r;q];split;[exact Stop|split;[exact An|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Fence|split;[exact Msg|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt fence);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt fence);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*change(List.Forall2(YaR t msg)[a;k][r;q]);constructor;[unfold YaR;rewrite Ar;auto|constructor;[unfold YaR;rewrite Aq;auto|constructor]].
*split;[exact Group|split;[exact Unique|]].
intros b len[O|(-> & ->)];[specialize(Bounds b len O);lia|].
assert(Base:88<=w2n bs)by(exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))));lia.
Qed.
End QaA.

Module QaI.
Import QcF Qbd.
Import alignment.
Import QbQ Qaz Qbs QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QFL Qcl Qbt QCb QbG Qbb Qb1 QaA Qfi.
Definition Ybe {F}(s:state 64 F)hp r:=
sourceBase<=w2n(Yx r) /\Yky(Yau r) /\8<=table_stride r/\
YYd s hp(Yx r)(Yau r)(table_stride r)(table_arrays_at r).
Definition YcY {F}(s:state 64 F)hp(owns:word 64->N->Prop)rows:=
(forall r,List.In r rows ->Ybe s hp r/\Yav owns r) /\
forall r q,List.In r rows ->List.In q rows ->Yx r<>Yx q ->Yav(YZ q)r.
Definition Yam {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=
let owns:=YS bs pl rows n bo arr tx log builder fence first in
exists hp old fresh warm,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\List.Forall2(YaR s tx)tx_rows fresh/\
List.Forall2(YaR s msg)message_access_rows warm/\
YcY s hp owns((old++fresh)++warm) /\List.NoDup(map Yx((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Theorem Y3Y {F}(s:state 64 F)hp owns rows:
YdP s hp owns rows ->YcY s hp owns rows.
Proof.
intros(Items&Pairs);split;[|exact Pairs].
intros r In;destruct(Items r In)as((Base&Width&Stride&Contents) &Apart).
split;[split;[exact Base|split;[exact Width|split;[exact Stride|now apply YJg]]]|exact Apart].
Qed.
Theorem YczU {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
YcV s bs pl rows n bo arr tx log builder msg fence first ->
Yam s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&B&T&W&Group&ND&Owned).
exists hp,old,fresh,warm;repeat first[assumption|apply Y3Y;exact Group|split].
Qed.
End QaI.

Module QaZJ.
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
Import QT QU QaK QaZ QN QbL Qbc Qt6 QqA Qdl Qa0 QZ Qay.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qo0 Qbc Qat QaE Qy7 Qc9 Qyo Qn8 QgM Qec Qak QY Qad Qae.
Record deposit_buffer_bounds(floor base used cap hp:word 64):Prop:={
deposit_base_above_floor:w2n floor<=w2n base;
deposit_used_within_capacity:w2n used<=w2n cap;
deposit_capacity_allocated:w2n base+w2n cap<=w2n hp;
deposit_heap_bounded:w2n hp<=w2n Yz
}.
Definition YczV(used:word 64):=(used+n2w 192)%w.
Definition YczW(cap:word 64):=(cap*n2w 2+n2w 1024)%w.
Lemma YczX floor base used cap hp:deposit_buffer_bounds floor base used cap hp ->
w2n(YczV used)=w2n used+192/\w2n(YczW cap)=2*w2n cap+1024.
Proof.
intros[F U C Top];change(w2n hp<=2952790016)in Top.
unfold YczV,YczW,word_add,word_mul;rewrite !w2n_n2w;change(w2n(n2w 192:word 64))with 192;change(w2n(n2w 2:word 64))with 2;change(w2n(n2w 1024:word 64))with 1024.
change(dimword 64)with 18446744073709551616;repeat rewrite N.mod_small by lia;lia.
Qed.
Lemma YczY floor base used cap hp next:
deposit_buffer_bounds floor base used cap hp ->w2n hp+w2n(YczW cap)<=w2n next ->w2n next<=w2n Yz ->
deposit_buffer_bounds floor hp used(YczW cap)next/\ w2n(YczV used)<=w2n(YczW cap).
Proof.
intros Inv Room Bound;destruct(YczX _ _ _ _ _ Inv)as(Sz&Capacity);destruct Inv;split;[constructor|];lia.
Qed.
Lemma YczZ floor base used cap hp:deposit_buffer_bounds floor base used cap hp ->
w2n(YczV used)<=w2n cap ->
let dst:=(base+used)%w in w2n dst=w2n base+w2n used/\w2n floor<=w2n dst/\w2n dst+192<=w2n hp/\
deposit_buffer_bounds floor base(YczV used)cap hp.
Proof.
intros Inv Room dst;destruct(YczX _ _ _ _ _ Inv)as(Sz&Capacity);destruct Inv.
assert(Addr:w2n dst=w2n base+w2n used)by(unfold dst,word_add;rewrite w2n_n2w,N.mod_small;[reflexivity|pose proof(w2n_lt hp);lia]).
split;[exact Addr|split;[lia|split;[lia|constructor;lia]]].
Qed.
End QaZJ.

Module QRF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ.
Lemma Ycza {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->88<=w2n bo ->YIH s bo arr idx ->YIH t bo arr idx.
Proof.
intros M B At U P Time Run BoLow(hp&buf&bs&tab&H&Sk&Low&Gap&Fields&Rows).
destruct(YtI start s t lower M B At U P Time Run)as(base&Ptr&Ts&Frame).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YcPc start s t M B At Run)as(owner&stop&Tx&Q&Al&Span&New).
rewrite Ts in Tx;injection Tx as<-.
destruct initialized_tail_checked as(_&_&_&_&_&Stable&_).
exists stop,buf,bs,tab;split;[exact Q|split;[rewrite(Yap _ _ Stable(_,s)(YP _ _(proj1 M)_ _ At)(eq_refl:keeps_key sk_key Ydj Qc1.fresh_tx_call=true)_ _ Run);exact Sk|split;[exact Low|split;[exact Gap|split]]]].
- destruct Fields as(Bo&Ends& (base&Pr&Fits&Hi) &Cells);rewrite H in Pr;injection Pr as<-.
split;[rewrite(Yap _ _(proj1 output_tail_keeps_record) (_,s)(YP _ _(proj1 M)_ _ At)(eq_refl:keeps_key(strlit "bo")YcxT Qc1.fresh_tx_call=true)_ _ Run);exact Bo|split;[exact Ends|split]].
+exists stop;split;[exact Q|lia].
+intros j v Member;destruct(Cells _ _ Member)as(Size&Dom&W);split;[exact Size|split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact Dom|]].
destruct Frame as(_&_&_&Keep);unfold Yj;rewrite Keep;[exact W| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(Ycvo t hp stop bs tab _);[exact(Ycw2 s t hp hp bs tab _ Frame(N.le_refl _)Rows)|lia].
Qed.
End QRF.

Module QaZK.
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
Import Qak Qaa QN QT QU QaB QQ Qbc QV0 QV1 Q2n Qfo QFu Qaw Qnu QZ Qc5 QbL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QLF QaNy QaO1 Qae Qad QaD Qa0 QaZ7 QaS2 QaB Qq4 Q4K QU Qam QaZ8 QaH QaZB QaYa QaYd QaNR QaYN QkZ Q2G QaYE QG QJ Qaf Qay Qdb Qab QaZE Qf3 Qou QaNj QaZJ QZ QY Qd6 QMB QRF Qc1 QaM Qai.
Import SourceSemantics Parameters.

Import lemmas.
Lemma Yczb {F}(s:state 64 F)bo arr idx:
mapped s ->YIH s bo arr idx ->88<=w2n bo.
Proof.
intros M(hp&buf&bs&tab&Pt&K&Low&Gap& (Bo&End& (h&P&Fits&Hi) &Cells) &Rows).
destruct(Cells 56 arr(or_introl eq_refl))as(_&D&W);rewrite(proj2 M)in D.
assert(Addr:w2n(bo+n2w 56)%w=w2n bo+56)by(apply Yq;pose proof(w2n_lt h);lia).
unfold ordinaryDomain in D;apply pan_globalsProof.in_addresses in D as(i&E&Range).
change(i<3888119741)in Range;change((bo+n2w 56)%w=(n2w 2701131776+n2w i*n2w 8)%w)in E.
apply(f_equal w2n)in E;rewrite Addr,word_mul_n2w,word_add_n2w,w2n_n2w,N.mod_small in E;[lia|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma Yczc {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->YIH s bo arr idx ->YIH t bo arr idx.
Proof. intros M B At U P Cut Run O;exact(Ycza start s t lower bo arr idx M B At U P Cut Run(Yczb _ _ _ _(path_mapped _ _ _ _ M At)O)O). Qed.
End QaZK.

Module QVj.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation get_body:=(Yh guestFn_htab_get).
Local Abbreviation find_body:=(Yh guestFn_htab_find_leaf).
Lemma Yczd {F}(s t:state 64 F)tab key ret:
code s=Yi ->FLOOKUP(locals s)(strlit "key")=Some key ->Ya s(strlit "t")tab ->
Yd6 s tab ->evaluate(get_body,s)=(Some(panSem.Return ret),t) ->
ret=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)].
Proof.
intros C K T Empty Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&v&z&u&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(find_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?x)=_=>set(en:=x)in*end.
pose proof(YaZH en z tab v eq_refl Empty Call)as ->.
lazymatch type of Tail with evaluate(_,?x)=_=>set(cont:=x)in*end.
assert(L:Ya cont(strlit "leaf")(n2w 0))by(unfold cont,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;
cbn[evaluate_body eval]in Tail;rewrite L in Tail.
change(evaluate(panLang.Return Ybm3,cont)=(Some(panSem.Return ret),u))in Tail||idtac.
rewrite(evaluate_eqn(panLang.Return _))in Tail.
change((Some(panSem.Return(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])),empty_locals cont)=(Some(panSem.Return ret),u))in Tail.
now injection Tail.
Qed.
Local Abbreviation destroy:=(Yh guestFn_destroy_storage).
Definition Y2N {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\Yan s ts 32 tab/\Yd6 s tab.
Lemma YO9 {F}(s t:state 64 F)ret:
mapped s ->Y2N s ->evaluate(destroy,s)=(Some(panSem.Return ret),t) ->Yy t=Yy s.
Proof.
intros M(ts&tab&Ts& (Slot&Stored) &Empty)Run.
change destroy with(Dec(strlit "outer")One(panLang.Load One(Op asm.Add[Var Global(strlit "ts");Const(n2w 32)]))
(match destroy with Dec _ _ _ q=>q|_=>Skip end))in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&LoadedValue&Tail& ->).
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Ts in LoadedValue.
change(mem_load One(ts+(n2w 32+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some v)in LoadedValue.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue];unfold Yj in Stored;rewrite Stored in LoadedValue;injection LoadedValue as<-.
set(entry:=set_var(strlit "outer")(ValWord tab)s)in*.
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&old&z&fin&A&L&Get&Rest& ->).
change(extra.OPT_MMAP(eval entry)[Var Local(strlit "outer");Var Local(strlit "addr")]=Some vs)in A.
cbn[extra.OPT_MMAP]in A;assert(T:eval entry(Var Local(strlit "outer"))=Some(ValWord tab))by(apply YaS);rewrite T in A.
destruct(eval entry(Var Local(strlit "addr")))as[a|]in A;[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_get")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_get,Comb[One;One])))by(vm_compute;reflexivity).
pose proof L as LL;change(lookup_code(code s)(strlit "htab_get")[ValWord tab;a]=Some(pc,(ls,rt)))in LL;rewrite(proj1 M)in LL;pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity) [ValWord tab;a]pc ls rt LL(set_locals ls(dec_clock entry))z _(proj1 M)Get)as Data.
unfold lookup_code in LL;rewrite Fn in LL;destruct(_&&_)%bool eqn:Shape in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Get with evaluate(_,?en)=_=>assert(Eq:old=panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)])by
(apply(Yczd en z tab a old(proj1 M));[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|exact Empty|exact Get])end;subst old.
lazymatch type of Rest with evaluate(_,?st)=_=>set(cont:=st)in*end.
assert(Miss:FLOOKUP(locals cont)(strlit "m")=Some(panSem.RStruct[ValWord(n2w 0);ValWord(n2w 0)]))by(unfold cont;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
rewrite(evaluate_eqn(If _ _ _))in Rest;cbn[evaluate_body eval]in Rest;rewrite Miss in Rest.
rewrite(evaluate_eqn(panLang.Return _))in Rest.
change((Some(panSem.Return(ValWord(n2w 0))),empty_locals cont)=(Some(panSem.Return ret),fin))in Rest.
injection Rest as _<-;exact Data.
Qed.
End QVj.

Module QaZL.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import QVj QaO QdS QaW Qc1 QJ QG Qd2 QaQ QbQ QcC.
Definition Ycze(ts tab:word 64):=YbBn
(YiB(ts+n2w 32)%w(Word tab)) (YiB(tab+n2w 56)%w(Word(n2w 0))).
Lemma Yczf {F}(start s t:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
exists ts tab,FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts) /\ memaddrs t(ts+n2w 32)%w/\ holds(Ycze ts tab)(memory t).
Proof.
intros M B At Run;destruct(YNr start s t M B At Run)as(ts&hp&Low&Step&Ts&H&A&Bound&Rows).
set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(YcQw _ _ _ _ _ row Member Rows)as(tab&stop&Gap& ((Dom&Val) &Size&ks&ns&ord&half&Layout&Head&Root&Rest) &Limit).
change(memory t(ts+n2w 32)%w=Word tab)in Val;change(memory t(tab+n2w 56)%w=Word(n2w 0))in Root.
exists ts,tab;split;[exact Ts|split;[exact Dom|]];split;[|exact(conj Val Root)].
intros a E1 E2;change(a=(ts+n2w 32)%w)in E1;change(a=(tab+n2w 56)%w)in E2;rewrite<-E1 in Val;rewrite<-E2 in Root;rewrite Val in Root;injection Root as Eq;rewrite Eq,Step in Gap;change(w2n ts+72<=0)in Gap;lia.
Qed.
End QaZL.

Module QaZM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO.
Definition Yczg {F}(s:state 64 F) (log hp ts tab:word 64):=
FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\memaddrs s(ts+n2w 32)%w/\holds(Ycze ts tab)(memory s) /\
w2n log+YJ<=w2n ts/\w2n ts+72<=w2n tab/\w2n tab+88<=w2n hp.
Theorem Yczh {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->YFj s bo arr idx ->
YFj t bo arr idx/\exists log hp ts storage,FLOOKUP(globals t)(strlit "journal")=Some(ValWord log) /\
Yo t hp/\Yczg t log hp ts storage.
Proof.
intros M B At U P Cut Run S;pose proof(Yczc start s t lower bo arr idx M B At U P Cut Run(Ycz7 _ _ _ _ S))as Weak.
destruct S as(hp&buf&log&bs&tab&H&Sk&J&Cap&Low&Before&Past&Gap&Fields&Rows).
destruct(YtI start s t lower M B At U P Cut Run)as(base&Ptr&Ts&Frame).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YNr start s t M B At Run)as(owner&stop&Lo&Step&Tx&Q&Al&Span&New).
rewrite Ts in Tx;injection Tx as<-.
destruct Weak as(old&key&b&bt&Oh&Ok&_&_&Out&_).
pose proof(proj1 Rows)as Bs.
assert(Stable:forall k,Y46 k ->keeps_key k Ydj Qc1.fresh_tx_call=true ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k(_&Closed)Check;exact(Yap _ _ Closed(_,s)(YP _ _(proj1 M)_ _ At)Check _ _ Run). }
destruct journal_globals_fixed as[J0 Cap0];assert(Jt:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite(Stable _ J0 eq_refl);exact J).
split.
- exists stop,buf,log,bs,tab;split;[exact Q|split;[|split;[exact Jt|split;[rewrite(Stable _ Cap0 eq_refl);exact Cap|split;[exact Low|split;[exact Before|split;[exact Past|split;[exact Gap|split;[exact Out|]]]]]]]]].
+destruct initialized_tail_checked as(_&_&_&_&_&Closed&_);rewrite(Yap _ _ Closed(_,s)(YP _ _(proj1 M)_ _ At)(eq_refl:keeps_key sk_key Ydj Qc1.fresh_tx_call=true)_ _ Run);exact Sk.
+apply(Ycvo t hp stop bs tab _);[exact(Ycw2 s t hp hp bs tab _ Frame(N.le_refl _)Rows)|lia].
- set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(YcQw _ _ _ _ _ row Member New)as(storage&sz&L& ((Dom&Read) &Size&ks&ns&ord&half&_&_&Root&_) &Limit).
destruct(Yczf start s t M B At Run)as(ts' &tab' &Ts' &_&Cells).
rewrite Ts in Ts';injection Ts' as<-;pose proof(proj1(proj2 Cells))as Val;change(memory t(hp+n2w 32)%w=Word tab')in Val;change(memory t(hp+n2w 32)%w=Word storage)in Read;rewrite Read in Val;injection Val as<-.
destruct Fields as(_&_& (h&P0&Fit&Hi) &_);rewrite H in P0;injection P0 as<-.
exists log,stop,hp,storage;split;[exact Jt|split;[exact Q|]];split;[exact Ts|split;[exact Dom|split;[exact Cells|lia]]].
Qed.
End QaZM.

Module QaZN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaNj Qio Qlb.
Import alignment.
Import QdM QcN Qfj Qdj QaH Qa5 QhZ Qas QkZ QaQ QcC QbA Qcr QaC Qf3 Q2G QdS Qd2 QaW.
Definition Yczi buf log bs bo arr ts storage b n:=
journal_output_regions buf log bo arr b n \/ (b=bs/\n=80) \/(b=ts/\n=72) \/(b=storage/\n=88) \/
(b=n2w sourceBase/\n=w2n bs-sourceBase).
Lemma Yczj {F}(s:state 64 F)buf log bs bt bo arr ts hp:
Yx4 s ts bs bt(journal_output_regions buf log bo arr) ->
w2n buf+64<=w2n log ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->
w2n(Yab ts(n2w 72))=w2n ts+72 ->records_in_order s ts(Yab ts(n2w 72))hp tx_rows ->
exists rd wr storage a d e,Yan s ts 8 rd/\Yan s ts 16 wr/\Yan s ts 32 storage/\
w2n ts+72<=w2n rd/\w2n rd+88<=w2n wr/\w2n wr+88<=w2n storage/\w2n storage+88<=w2n hp/\
YdP s hp(Yczi buf log bs bo arr ts storage)[Ymn bt a;Ymn rd d;Ymn wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct Rows as(rd&endr&Rlo&Read&Rtop&wr&endw&Wlo&Write&Wtop&More).
set(r:=Build_record_table 32 20 24 8).
assert(I:List.In r(List.tl(List.tl tx_rows)))by(unfold r;cbn[tx_rows List.In List.tl];tauto).
destruct(YcQw _ _ _ _ _ r I More)as(storage&ends&Slo& (Slot&Sl&_) &Stop).
destruct Read as(Rslot&Rsize&Rt);destruct Write as(Wslot&Wsize&Wt).
destruct(Ycn3 _ _ _ _ _ Block)as(a&A&AS).
pose proof Block as(_&_&BLow&BGap&BTop&_).
change(w2n YG)with 2701132496 in BLow.
assert(Lr:sourceBase<=w2n rd)by(unfold sourceBase;lia);assert(Lw:sourceBase<=w2n wr)by(unfold sourceBase;lia).
destruct(Ycn2 _ _ _ _ Rt Lr)as(d&R&_);destruct(Ycn2 _ _ _ _ Wt Lw)as(e&W&_).
set(block:=Ymn bt a)in*;set(read:=Ymn rd d)in*;set(write:=Ymn wr e)in*.
assert(Span:forall b n,YZ block b n ->w2n bt<=w2n b/\w2n b+n<=w2n ts)by(intros;apply(Yda _ _ _ _ _ A);assumption).
assert(Sr:forall b n,YZ read b n ->w2n rd<=w2n b/\w2n b+n<=w2n endr)by(intros;apply(Yda _ _ _ _ _ R);assumption).
assert(Sw:forall b n,YZ write b n ->w2n wr<=w2n b/\w2n b+n<=w2n endw)by(intros;apply(Yda _ _ _ _ _ W);assumption).
assert(Bbase:sourceBase<=w2n bs)by(unfold sourceBase;lia).
assert(Sbase:w2n(n2w sourceBase:word 64)=sourceBase)by reflexivity.
assert(Ab:Yav(Yczi buf log bs bo arr ts storage)block).
{ intros b n c k[J|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]C;[exact(AS _ _ _ _ J C)| | | |];destruct(Span c k C);unfold YU;lia. }
assert(Ar:Yav(Yczi buf log bs bo arr ts storage)read).
{ intros b n c k[[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]C;
destruct(Sr c k C);unfold YU;lia. }
assert(Aw:Yav(Yczi buf log bs bo arr ts storage)write).
{ intros b n c k[[[(-> & ->)|[(-> & ->)|(-> & ->)]]|(-> & ->)]|[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]]C;
destruct(Sw c k C);unfold YU;lia. }
assert(BR:Yav(YZ block)read)by(intros b n c k X Y;destruct(Span _ _ X);destruct(Sr _ _ Y);left;lia).
assert(BW:Yav(YZ block)write)by(intros b n c k X Y;destruct(Span _ _ X);destruct(Sw _ _ Y);left;lia).
assert(RW:Yav(YZ read)write)by(intros b n c k X Y;destruct(Sr _ _ X);destruct(Sw _ _ Y);left;lia).
exists rd,wr,storage,a,d,e;split;[exact Rslot|split;[exact Wslot|split;[exact Slot|split;[lia|split;[lia|split;[lia|split;[lia|]]]]]]].
split;[intros q[<-|[<-|[<-|[]]]];split;first[apply(Ycn1 s _ hp block A);lia|apply(Ycn1 s _ hp read R);lia|apply(Ycn1 s _ hp write W);lia|assumption]|].
intros p q[<-|[<-|[<-|[]]]][<-|[<-|[<-|[]]]]Ne;first[contradiction|assumption|apply YDt;assumption].
Qed.
End QaZN.

Module QDi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas.
Record withdrawal_addresses:= {w_buf:word 64;w_log:word 64;w_bs:word 64;w_bt:word 64;w_ts:word 64;w_rd:word 64;w_wr:word 64;w_storage:word 64}.
Definition YWQ w bo arr:=Yczi(w_buf w)(w_log w)(w_bs w)bo arr(w_ts w)(w_storage w).
Definition withdrawal_tables {F}(s:state 64 F)bo arr idx w:=
exists hp a d e,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
FLOOKUP(globals s)sk_key=Some(ValWord(w_buf w)) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord(w_log w)) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord(w_bs w)) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord(w_ts w)) /\
88<=w2n(w_buf w) /\w2n(w_buf w)+64<=w2n(w_log w) /\w2n(w_log w)+YJ<=w2n bo/\
w2n bo+88<=w2n arr/\w2n arr+128<=w2n(w_ts w) /\w2n YG<=w2n(w_bs w) /\
w2n(w_bs w)+80<=w2n(w_bt w) /\w2n(w_bt w)+88<=w2n(w_ts w) /\
w2n(w_ts w)+72<=w2n(w_rd w) /\w2n(w_rd w)+88<=w2n(w_wr w) /\
w2n(w_wr w)+88<=w2n(w_storage w) /\w2n(w_storage w)+88<=w2n hp/\
Yn9 s bo(w2n arr+128)[(56,arr);(64,idx)] /\Yan s(w_bs w)72(w_bt w) /\
Yan s(w_ts w)8(w_rd w) /\Yan s(w_ts w)16(w_wr w) /\
Yan s(w_ts w)32(w_storage w) /\(Yd6 s(w_storage w) /\Yj s(w_storage w)24=Word(n2w 0)) /\
(forall b n,journal_output_regions(w_buf w)(w_log w)bo arr b n ->YU b n(w_bs w)80) /\
YdP s hp(YWQ w bo arr)[Ymn(w_bt w)a;Ymn(w_rd w)d;Ymn(w_wr w)e].
Theorem Yczk {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->YFj s bo arr idx ->
exists w,withdrawal_tables t bo arr idx w.
Proof.
intros M B At U P Cut Run S;pose proof(Yczh start s t lower bo arr idx M B At U P Cut Run S)as(Post&_).
destruct S as(hp&buf&log&bs&bt&H&Sk&J&Cap&Low&Key&Past&Gap&Fields&Rows).
destruct(YtI start s t lower M B At U P Cut Run)as(base&Ptr&Ts&Frame).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YNr start s t M B At Run)as(owner&stop&Lo&Step&Tx&Q&Al&Span&New).
rewrite Ts in Tx;injection Tx as<-.
pose proof(Ycw2 s t hp hp bs bt _ Frame(N.le_refl _)Rows)as Old.
destruct Fields as(_&_& (h&Ph&Fit&Hi) &_);rewrite H in Ph;injection Ph as<-.
destruct(Yczj t buf log bs bt bo arr hp stop Old Key Past Gap Fit Step New)
as(rd&wr&storage&a&d&e&Sr&Sw&Ss&LR&LW&LS&Upper&Group).
destruct(Yczf start s t M B At Run)as(ts' &tab&T0&_&_&V0&Root).
rewrite Ts in T0;injection T0 as<-;change(Yj t hp 32=Word tab)in V0;rewrite(proj2 Ss)in V0;injection V0 as<-.
set(row:=Build_record_table 32 20 24 8).
assert(Member:List.In row tx_rows)by(unfold row;cbn[tx_rows List.In];tauto).
destruct(YcQw _ _ _ _ _ row Member New)as(tab0&frontier&Gap0& ((Dom&Slot) &Size&ks&ns&ord&half&Layout&Head&Empty&Rest) &Limit0).
change(Yj t hp 32=Word tab0)in Slot;rewrite(proj2 Ss)in Slot;injection Slot as<-.
destruct Layout as(_&_&_&_&_&_&_&_&_& (_&Count) &_).
assert(EmptyCount:Yd6 t storage/\Yj t storage 24=Word(n2w 0))by(exact(conj Root Count)).
destruct Post as(h' &k&j&b&tab&H' &Sk' &J' &Cap' &_&_&_&_&Out&_).
destruct initialized_tail_checked as(_&_&_&_&_&Closed&_).
assert(Sk1:FLOOKUP(globals t)sk_key=Some(ValWord buf))by(rewrite(Yap _ _ Closed(_,s)(YP _ _(proj1 M)_ _ At)(eq_refl:keeps_key sk_key Ydj Qc1.fresh_tx_call=true)_ _ Run);exact Sk).
destruct journal_globals_fixed as[(_&Fixed)_].
assert(J1:FLOOKUP(globals t)(strlit "journal")=Some(ValWord log))by(rewrite(Yap _ _ Fixed(_,s)(YP _ _(proj1 M)_ _ At)(eq_refl:keeps_key(strlit "journal")Ydj Qc1.fresh_tx_call=true)_ _ Run);exact J).
destruct Old as(Bs&Bslot&Floor&Bgap&BTend&Apart&_).
exists(Build_withdrawal_addresses buf log bs bt hp rd wr storage);exists stop,a,d,e.
cbn[w_buf w_log w_bs w_bt w_ts w_rd w_wr w_storage YWQ].
pose proof(proj2 Span)as Limit.
repeat first[exact Group|exact EmptyCount|exact Root|exact Apart|split;[assumption|]].
Qed.
End QDi.

Module Qgm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QG QQ Qeb QbQ QaQ QcC QeT Qad Qae Qac QaH QU Qaq Qfj QZ QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qdp QfK Qgf Qgb Qg0 Qi9 QBI Qdz QdM QcN Qgj Qc6 QaG Qqr QpF Qlt Qdj QfB.
Import lemmas.
Import Qbo QaB Qfl Qaw QvH Qlt.
Import panLang.
Import Qno Qfj Qb2 Qah Qve.
Import Parameters.
Import alignment.
Import Qfk QaY QiB Qcw QzI Qdn QaW.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import QeK Qaq Qek Qno Qgb Ql2 Qan QcE Q7D Q8B QHj Qb2 QfL Q73 QkZ Q4K Q8C QaYE Q2G QMB Q4U QjY Qc1 QaM Qai Qa9 Qby Qaf QG Qau Qbo Qq4 Qou QaZH Qd6 Qg9 QY QZ Qcr QeE QaC QaZK QaZL QdS QaQ QbQ QaW QaO QaZM QbA QaZN Qa5 Qas QDi Qdc Qf3 QqZ Qah.
Definition YwA:=List.map strlit["sk_buf";"journal";"journal_cap";"bs";"ts";"bo"].
Definition Y19 {F}(s t:state 64 F):=forall k,List.In k YwA ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Example setter_withdrawal_globals:forallb(fun k=>forallb(Qah.entry_ok k setter_family)(functions guestAst) &&keeps_key k setter_family(Yh guestFn_htab_set))YwA=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Yczl {F}(s t:state 64 F)rv:code s=Yi ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return rv),t) ->Y19 s t.
Proof. intros C Run k In;pose proof setter_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All k In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,s)C Check _ _ Run). Qed.
Definition header_segment w bo b n:=(b=w_bs w/\n=80) \/(b=w_ts w/\n=72) \/(b=bo/\n=72) \/(b=w_storage w/\n=88).
Definition Yczm {F}(s t:state 64 F)w bo:=forall b n a,header_segment w bo b n ->YB b n a ->memory t a=memory s a.
Lemma Yczn w bo arr b n:header_segment w bo b n ->YWQ w bo arr b n.
Proof. intros[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YWQ,Yczi,journal_output_regions,YKd;auto 8. Qed.
Definition Yczo w a d e:=[Ymn(w_bt w)a;Ymn(w_rd w)d;Ymn(w_wr w)e].
Lemma Yczp {F}(s t:state 64 F)bo arr idx w hp next:
withdrawal_tables s bo arr idx w ->Yo s hp ->Yo t next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->
Y19 s t ->memaddrs t=memaddrs s ->Yczm s t w bo ->
(exists a d e,YdP t next(YWQ w bo arr)(Yczo w a d e)) ->
withdrawal_tables t bo arr idx w.
Proof.
intros(old&aa&dd&ee&Hold&Al&Hi&Sk&J&Cap&Bs&Ts&Low&Key&Past&Gap&Fit&Floor&Bgap&Btend&Lr&Lw&Ls&End&Out&Bslot&Rd&Wr&St& (Root&Count) &Sep&Gr)Hp Ht At Span Gl D W(a&d&e&New).
unfold Yo in Hold,Hp;rewrite Hp in Hold;injection Hold as<-.
assert(Word:forall b n i,header_segment w bo b n ->i+8<=n ->w2n b+n<=w2n hp ->Yj t b i=Yj s b i).
{ intros b n i H Off Bound;unfold Yj;apply(W b n _ H);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Slot:forall b n i v,header_segment w bo b n ->i+8<=n ->w2n b+n<=w2n hp ->Yan s b i v ->Yan t b i v).
{ intros b n i v H Off Bound(Dom&V);split;[now rewrite D|rewrite(Word b n i H Off Bound);exact V]. }
assert(O:Yn9 t bo(w2n arr+128)[(56,arr);(64,idx)]).
{ destruct Out as(Bo&Limit&_&Fields);split;[rewrite(Gl(strlit "bo")ltac:(cbv[YwA List.map List.In];tauto));exact Bo|split;[exact Limit|split;[exists next;split;[exact Ht|lia]|]]].
intros i v In;destruct(Fields _ _ In)as(Sz&X);split;[exact Sz|apply(Slot bo 72 i v);[unfold header_segment;auto|destruct In as[[= <- <-]|[[= <- <-]|[]]];lia|lia|exact X]]. }
assert(B':Yan t(w_bs w)72(w_bt w))by(apply(Slot _ 80);[unfold header_segment;auto|lia|lia|exact Bslot]).
assert(R':Yan t(w_ts w)8(w_rd w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact Rd]).
assert(W':Yan t(w_ts w)16(w_wr w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact Wr]).
assert(S':Yan t(w_ts w)32(w_storage w))by(apply(Slot _ 72);[unfold header_segment;auto|lia|lia|exact St]).
assert(E':Yd6 t(w_storage w))by(unfold Yd6;rewrite(Word _ 88 56);[exact Root|unfold header_segment;auto|lia|lia]).
assert(C':Yj t(w_storage w)24=panSem.Word(n2w 0))by(rewrite(Word _ 88 24);[exact Count|unfold header_segment;auto|lia|lia]).
assert(EmptyCount:Yd6 t(w_storage w) /\Yj t(w_storage w)24=panSem.Word(n2w 0))by(exact(conj E' C')).
exists next,a,d,e;pose proof(proj2 Span)as Top;assert(Limit:w2n(w_storage w)+88<=w2n next)by lia.
repeat first[exact New|exact Sep|exact EmptyCount|exact E'|split;[assumption|]|split;[rewrite Gl by(cbv[YwA sk_key List.map List.In];tauto);assumption|]].
Qed.
End Qgm.

Module Qwm.
Import QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb.
Definition Yczq(r q:table_instance):=Yx r=Yx q/\Yau r=Yau q/\table_stride r=table_stride q.
Lemma Yczr pre r post a:
List.Forall2 Yczq(pre++r::post)(pre++YdA r a::post).
Proof.
induction pre as[|h ps IH];cbn[app];constructor;try(red;repeat split;reflexivity);try assumption.
induction post as[|h ps IH];constructor;[red;repeat split;reflexivity|exact IH].
Qed.
Lemma Yczs(xs ys:list table_instance):forall zs,List.Forall2 Yczq(xs++ys)zs ->
exists a b,zs=a++b/\List.Forall2 Yczq xs a/\List.Forall2 Yczq ys b.
Proof.
induction xs as[|h xs IH];intros zs H.
- exists[],zs;split;[reflexivity|split;[constructor|exact H]].
- inversion H as[|p q rest tail B More];subst;destruct(IH tail More)as(a&b& -> &X&Y).
exists(q::a),b;split;[reflexivity|split;[constructor;assumption|exact Y]].
Qed.
Lemma Yczt {F}(s:state 64 F)base specs items:
List.Forall2(YaR s base)specs items ->forall ys,List.Forall2 Yczq items ys ->
List.Forall2(YaR s base)specs ys.
Proof.
intros H;induction H as[|r p rs ps B More IH];intros ys Eq;inversion Eq;subst;constructor.
- match goal with S:Yczq _ _|- _=>destruct S as(A&L&W);unfold YaR in*;rewrite<-A,<-L,<-W;exact B end.
- apply IH;assumption.
Qed.
Lemma Yczu xs ys:List.Forall2 Yczq xs ys ->map Yx xs=map Yx ys.
Proof. induction 1 as[|p q ps qs(A&_)More IH];[reflexivity|cbn;now rewrite A,IH]. Qed.
End Qwm.

Module QcW.
Import QcF Qbd.
Import alignment.
Import Qbs QbQ Qaz QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5.
Lemma tx_row_compatible r:List.In r tx_rows ->YNT r.
Proof. cbn[tx_rows List.In];intros H;repeat destruct H as[<-|H];try contradiction;unfold YNT,Yky;cbn[record_key_size record_stride];intuition(vm_compute;congruence). Qed.
Import QFL Qcl Qbt QCb QbG Qbb Qb1 QaA.
Definition YaU {F}(s:state 64 F)(bs tx msg fence first:word 64)(owns:word 64->N->Prop):=
exists hp old fresh warm,Yo s hp/\aligned 3 hp/\w2n hp<=w2n Yz/\
w2n bs+80<=w2n tx/\w2n tx+72<=w2n fence/\w2n fence<=w2n msg/\w2n msg+176<=w2n first/\w2n first+88<=w2n hp/\
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) /\FLOOKUP(globals s)(strlit "ts")=Some(ValWord tx) /\
List.Forall2(YaR s bs)(block_rows++[YaF])old/\List.Forall2(YaR s tx)tx_rows fresh/\
List.Forall2(YaR s msg)message_access_rows warm/\
YdP s hp owns((old++fresh)++warm) /\List.NoDup(map Yx((old++fresh)++warm)) /\
forall b len,owns b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp.
Lemma Yczv {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
YaU s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp+24<=w2n stop<=w2n Yz ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->
YaU t bs tx msg fence first(Yah owns hp stop).
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*destruct(YczP s t hp stop stop owns((old++fresh)++warm) []Gr Unique(fun b n O=>proj2(proj2(Bounds b n O)))ltac:(lia)Dom Byte Keep ltac:(cbn;lia))as(G&_).
rewrite app_nil_r in G;split;[exact G|split;[exact Unique|]].
intros b l[O|(-> & ->)];[specialize(Bounds b l O);lia|lia].
Qed.
End QcW.

Module QlS.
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
Import QN QT QU QaD Qaw QQ Qag QcD QaP QaO Qae QbJ QaG QZ QgT Qfl QdT Qdd Qbf QaK Qad.

Open Scope N_scope.
Local Opaque evaluate Yi.

Import QJ Qaf Qbi QcU Qlf QbO QgV Qai QbH QG.

Import QgS QfW Qco Qaa QlC Qml Qmm Qi9 Qdz QcN Qdj QdM Qad QlE Qih Qjn Qac Qdp Qgf QiO QaS QhN QfK QfB.
Import alignment.
Import Qmj Qib Qdo QlV Qms QeT Qg0.

Import Qku QlO.

Import Qmu Qmv.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY QJn Qio Qfi Qa5 QsT.
Theorem Yly {F}(s t:state 64 F)hp stop tab size stride lanes a:
YYd s hp tab size stride a ->w2n hp<=w2n stop ->Yky size ->stride=8*lanes ->
memaddrs t=memaddrs s ->be t=be s ->
(forall b n cell,YJQ tab stride a b n ->YB b n cell ->memory t cell=memory s cell) ->
YYd t stop tab size stride a.
Proof.
intros(Min&Al&An&Ao&End&pos&next&live&slots&Layout&Head&Pool&Balance&Nx&Bound&Shape)Grow Width Step Dom Endian Same.
set(ks:=array_keys a)in*;set(ns:=array_nodes a)in*;set(ord:=array_order a)in*;set(cap:=YcZ a)in*.
change(forall b n cell,YtE tab ks ns ord cap stride b n ->YB b n cell ->memory t cell=memory s cell)in Same.
pose proof Layout as((Floor&NR&OR) &KF&KN&Pc&Small&Len&Str&Ks&Ns&Count&Ord).
assert(Slot:forall off v,off<=80 ->Yan s tab off v ->Yan t tab off v).
{ intros off v O[D V];split;[rewrite Dom;exact D|unfold Yj;rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact V|]].
unfold YB;rewrite Yq by(pose proof(w2n_lt ns);lia);lia. }
assert(AnyNode:forall i off,0<w2n i<w2n next ->off<32 ->memory t(YbO ns i(n2w off))=memory s(YbO ns i(n2w off))).
{ intros i off Valid O;apply(Same ns((cap+1)*32));[right;right;left;auto|].
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(off<18446744073709551616);lia]).
unfold YB;rewrite(Yq7 ns i(n2w off)cap ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),Of;lia. }
assert(Node:forall i off,live i ->off<32 ->memory t(YbO ns i(n2w off))=memory s(YbO ns i(n2w off)))by(intros;eapply AnyNode;auto).
split;[exact Min|split;[exact Al|split;[exact An|split;[exact Ao|split;[change(w2n ord+(cap+1)*8<=w2n stop);lia|]]]]].
exists pos,next,live,slots;split.
- pose proof(proj1 Layout)as Range;unfold YdE;repeat first[assumption|solve[eapply Slot;[lia|assumption]]|split;[apply Slot;[lia|assumption]|]|split;[assumption|]].
- split;[|].
+intros off v Cases;apply Slot;[destruct Cases as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]];lia|apply Head;exact Cases].
+split.
*destruct Pool as(H&U&All&Links);split;[apply Slot;[lia|exact H]|split;[exact U|split;[exact All|]]].
apply(YcTT s t ns slots Links);intros i I;apply AnyNode;[rewrite Forall_forall in All;exact(proj1(All i I))|lia].
*split;[exact Balance|split;[exact Nx|split;[exact Bound|]]].
destruct Shape as[(Zero&Empty&None)|(Pos&root&tag&Idx&Part&Prefix)].
{ left;split;[exact Zero|split;[|exact None]];unfold Yd6,Yj in*.
rewrite(Same tab 88 _(or_introl(conj eq_refl eq_refl)));[exact Empty|unfold YB;rewrite Yq by(pose proof(w2n_lt ns);lia);lia]. }
right;split;[exact Pos|exists root,tag].
{ change(YuM t tab ns ord root size pos cap live tag(fun i=>Qlj.slot_address ks i stride)).
pose proof Idx as(_&_&_&_&_&_&Root&Tree&Rows).
split.
+split;[exact(proj1 Layout)|split;[exact Pc|]].
repeat first[split;[apply Slot;[lia|assumption]|]|split;[apply(YZX s t ns ns root _ cap live tag Tree);
intros i off Alive O;split;[apply Node;assumption|rewrite Dom;auto]|]].
intros j In;destruct(Rows j In)as(i&Read&Alive);exists i;split;[|exact Alive].
rewrite(Same ord((cap+1)*8));[exact Read|right;right;right;auto|].
unfold YB;rewrite(YMy ord j cap OR ltac:(lia));lia.
+set(bits:=n2w(size*8):word 64)in*.
assert(Tree0:YqV s ns bits live tag)by(unfold bits;rewrite<-word_mul_n2w;exact(proj1 Tree)).
apply(Ybau s t ns ns bits live tag Tree0(fun i=>Qlj.slot_address ks i stride)(fun i=>Qlj.slot_address ks i stride));[| |exact Part|exact Prefix].
*intros i side Alive _;unfold Ykd;destruct side;rewrite Node by(assumption||lia);reflexivity.
*intros i q Alive Tag Cut;pose proof(Bound i Alive)as Valid.
assert(Fit:w2n ks+(cap+1)*stride<dimword 64)by(pose proof(w2n_lt ns);lia).
destruct(Yblk ks i size stride lanes cap Al Step Small ltac:(lia)Fit)as(_&Cells).
assert(A:Qlj.slot_address ks i stride=(ks+i*n2w stride)%w).
{ unfold Qlj.slot_address,byte_offset;rewrite<-(n2w_w2n i)at 2;rewrite word_mul_n2w;reflexivity. }
assert(J:w2n q/8<size).
{ unfold bits in Cut;rewrite w2n_n2w in Cut;apply N.Div0.div_lt_upper_bound;pose proof(N.mod_le(size*8)(dimword 64)ltac:(discriminate));lia. }
unfold YcT,Yhn,mem_load_byte;rewrite Dom,Endian,A.
rewrite(Same ks((cap+1)*stride));[reflexivity|right;left;auto|apply Cells;exists(w2n q/8);auto]. }
Qed.
End QlS.

Module QaZO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaN4 Qbz QaJj QaJk QaJl QaJe.
Definition YTu(m:YDc)tab leaf:=
let nodes:=Yaa m tab 40 in let pos:=theWord(m(YbO nodes leaf(n2w 16)))in
let last:=(Yaa m tab 24-n2w 1)%w in YPz(YcB5 m tab nodes pos last)(tab+n2w 24)%w last.
Lemma Yczw m tab leaf:
Yaa(YTu m tab leaf)tab 24=(Yaa m tab 24-n2w 1)%w.
Proof. unfold YTu,Yaa;rewrite put_at;reflexivity. Qed.


Lemma Yczx m tab nodes leaf:
(tab+n2w 24)%w<>YbO nodes leaf(n2w 0) ->Yaa(YV0 m tab nodes leaf)tab 24=Yaa m tab 24.
Proof. intro Away;unfold Yaa,YV0;rewrite YxM by frame_offsets;rewrite YxM by exact Away;reflexivity. Qed.


Lemma Yczy(w:word 64):0<w2n w ->w2n(w-n2w 1)%w<w2n w.
Proof. intro H;rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n w);lia);change(w2n w-1<w2n w);lia. Qed.
End QaZO.

Module QaZP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG.
Lemma Yczz m tab nodes parent grand sibling cap:
Yvc tab nodes cap ->w2n parent<=cap ->w2n grand<=cap ->w2n sibling<=cap ->
Yaa(YcAu m tab nodes parent grand sibling)tab 24=Yaa m tab 24.
Proof.
intros Sep P G S.
assert(Apart:forall i off,w2n i<=cap ->w2n off<32 ->(tab+n2w 24)%w<>YbO nodes i off).
{ intros i off B O;exact(Yy7 tab nodes cap i off 24 Sep B O ltac:(reflexivity)). }
unfold Yaa,YcAu;rewrite YxM by frame_offsets;rewrite YxM by(apply Apart;[exact P|reflexivity]).
rewrite YxM;[rewrite YxM by(apply Apart;[exact S|reflexivity]);reflexivity|].
unfold YcAr;destruct(bool_decide(grand=n2w 0));[frame_offsets|destruct(bool_decide _);apply Apart;[exact G|reflexivity|exact G|reflexivity]].
Qed.
Definition Yd00 m nodes leaf cap:=
let p:=YfS m nodes leaf 0 in let g:=YfS m nodes p 0 in
let l:=YfS m nodes p 8 in
let sib:=if bool_decide(l=leaf)then YfS m nodes p 16 else l in
w2n p<=cap/\w2n g<=cap/\w2n sib<=cap.
Theorem Yd01 m tab leaf cap:
let nodes:=Yaa m tab 40 in let ready:=YTu m tab leaf in
Yvc tab nodes cap ->w2n leaf<=cap ->
(leaf<>Yaa ready tab 56 ->Yd00 ready nodes leaf cap) ->
Yaa(YHn m tab leaf)tab 24=(Yaa m tab 24-n2w 1)%w.
Proof.
intros nodes ready Sep B Path.
assert(A:(tab+n2w 24)%w<>YbO nodes leaf(n2w 0))by
(apply(Yy7 tab nodes cap leaf(n2w 0)24 Sep B);reflexivity).
change(Yaa(YcB8 ready tab nodes leaf)tab 24=(Yaa m tab 24-n2w 1)%w).
unfold YcB8;destruct(bool_decide(leaf=Yaa ready tab 56))eqn:R.
- rewrite Yczx by exact A;unfold Yaa at 1;rewrite YxM by frame_offsets;apply Yczw.
- assert(D:leaf<>Yaa ready tab 56)by(intro Eq;assert(bool_decide(leaf=Yaa ready tab 56)=true)by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D)as(P&G&S);unfold YcAy;rewrite Yczx by exact A.
rewrite(Yczz _ _ _ _ _ _ cap Sep P G S);apply Yczw.
Qed.
End QaZP.

Module QQc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP.
Lemma Yd02 tab nodes order cap:
YlW tab nodes order cap ->Yvc tab nodes cap.
Proof. intros(A&B&C);unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]. Qed.
Lemma Yd03 m tab leaf cap i off:
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in
let pos:=YfS m nodes leaf 16 in let last:=(Yaa m tab 24-n2w 1)%w in
let moved:=theWord(m(Yfl order last))in
YlW tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n i<=cap ->off<32 ->
YfS(YTu m tab leaf)nodes i off=YfS m nodes i off \/
(off=16/\YfS(YTu m tab leaf)nodes i off=pos).
Proof.
intros nodes order pos last moved R P M I O.
assert(Of:w2n(n2w off:word 64)=off)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
pose proof(Yy7 tab nodes cap i(n2w off)24(Yd02 _ _ _ _ R)I ltac:(lia)ltac:(lia))as Away.
destruct(YbXE _ _ _ _ _ _ _ _ R I M P O)as(Order&Lane).
unfold YTu;fold nodes last;change(theWord(m(YbO nodes leaf(n2w 16))))with pos.
unfold YfS;rewrite YxM by congruence.
unfold YcB5;fold order moved;unfold YcB3;destruct(bool_decide(pos=last));[auto|].
destruct(classical_dec(YbO nodes i(n2w off)=YbO nodes moved(n2w 16)))as[Eq|Ne].
- right;assert(H:off=16)by(destruct(N.eq_dec off 16);[auto|exfalso;exact(Lane n Eq)]);split;[exact H|rewrite Eq,put_at;reflexivity].
- rewrite YxM by exact Ne;rewrite YxM by exact Order;auto.
Qed.
Theorem Yd04 m tab leaf cap:
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in
let pos:=YfS m nodes leaf 16 in let last:=(Yaa m tab 24-n2w 1)%w in
YlW tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(Yfl order last)))<=cap ->
w2n leaf<=cap ->Yd00 m nodes leaf cap ->
Yd00(YTu m tab leaf)nodes leaf cap.
Proof.
intros nodes order pos last R P M L Bound.
assert(V:forall i off,w2n i<=cap ->off<32 ->off<>16 ->
YfS(YTu m tab leaf)nodes i off=YfS m nodes i off).
{ intros i off I O Ne;destruct(Yd03 m tab leaf cap i off R P M I O)as[E|[E _]];[exact E|contradiction]. }
unfold Yd00 in*;cbv zeta in*;rewrite(V leaf 0 L ltac:(lia)ltac:(lia)).
set(p:=YfS m nodes leaf 0)in*;destruct Bound as(Parent&Grand&Sibling).
rewrite(V p 0 Parent ltac:(lia)ltac:(lia)),(V p 8 Parent ltac:(lia)ltac:(lia)).
split;[exact Parent|split;[exact Grand|]].
destruct(bool_decide(YfS m nodes p 8=leaf));[|exact Sibling].
destruct(Yd03 m tab leaf cap p 16 R P M Parent ltac:(lia))as[E|[_ E]];fold nodes in E;rewrite E;assumption.
Qed.
End QQc.

Module QaZQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ.
Lemma Yd05 m tab leaf cap:
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in
let pos:=YfS m nodes leaf 16 in let last:=(Yaa m tab 24-n2w 1)%w in
YlW tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(Yfl order last)))<=cap ->
Yaa(YTu m tab leaf)tab 56=Yaa m tab 56.
Proof.
intros nodes order pos last R P M.
set(moved:=theWord(m(Yfl order last)))in*.
pose proof(Yy7 tab nodes cap moved(n2w 16)56(Yd02 _ _ _ _ R)M ltac:(reflexivity)ltac:(lia))as A.
destruct R as(T&N&O).
assert(B:(tab+n2w 56)%w<>Yfl order pos).
{ intro E;apply(f_equal w2n)in E;rewrite(YMy _ _ _ O P),Yq in E;pose proof(w2n_lt order);lia. }
unfold YTu;fold nodes last;change(theWord(m(YbO nodes leaf(n2w 16))))with pos.
unfold Yaa at 1;rewrite YxM by frame_offsets;unfold YcB5;fold order moved;unfold YcB3;
destruct(bool_decide(pos=last));[reflexivity|rewrite YxM by exact A;rewrite YxM by exact B;reflexivity].
Qed.
Theorem Yd06 {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
YCz s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
Yaa(YHn(memory s)tab leaf)tab 24=(current-n2w 1)%w.
Proof.
intros(R&C&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] &Tree&Slots)L Tag Pos.
assert(N:Yaa(memory s)tab 40=nodes)by(unfold Yaa,Yj in*;rewrite Nodes;reflexivity).
assert(O:Yaa(memory s)tab 48=order)by(unfold Yaa,Yj in*;rewrite Ord;reflexivity).
assert(K:Yaa(memory s)tab 24=current)by(unfold Yaa,Yj in*;rewrite Count;reflexivity).
assert(H:Yaa(memory s)tab 56=root)by(unfold Yaa,Yj in*;rewrite Root;reflexivity).
pose proof Tree as(_&_&Idx&Leaves);destruct(Leaves leaf L Tag)as(P&_).
pose proof(Yczy current Pos)as Last.
destruct(Slots _ Last)as(moved&Cell&LiveMoved).
assert(M:w2n(theWord(memory s(Yfl order(current-n2w 1)%w)))<=cap)by(rewrite Cell;exact(Idx moved LiveMoved)).
assert(PP:w2n(YfS(memory s)nodes leaf 16)<=cap)by exact P.
rewrite<-K;eapply Yd01 with(cap:=cap);rewrite ?N.
- exact(Yd02 _ _ _ _ R).
- exact(Idx leaf L).
- intro Nonroot.
assert(A:Yaa(YTu(memory s)tab leaf)tab 56=root).
{ rewrite<-H;apply(Yd05 _ _ _ cap);rewrite ?N,?O,?K;assumption. }
rewrite A in Nonroot;rewrite<-N;apply(Yd04 _ _ _ cap);rewrite ?N,?O,?K;try assumption.
+exact(Idx leaf L).
+exact(YbXO s nodes root _ cap live tag leaf Tree L Tag Nonroot).
Qed.
End QaZQ.

Module QaZR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJi QaJe QaZO Qbz QaJj QaJk QaJl QaJm QaJp Qec.
Definition Yd07(m:YDc)tab nodes leaf:list(word 64):=
let p:=YcB0 m nodes leaf in let g:=YcB0 m nodes p in let sib:=YcB1 m nodes leaf p in
let addr:=YbO nodes sib(n2w 0)in
let branch:=if bool_decide(leaf=Yaa m tab 56)then[(tab+n2w 56)%w]else
[addr;YcAr(YPz m addr g)tab nodes p g;YbO nodes p(n2w 0);(tab+n2w 72)%w]in
YbO nodes leaf(n2w 0)::(tab+n2w 72)%w::branch.
Lemma Yd08 m tab nodes leaf cell:~List.In cell(Yd07 m tab nodes leaf) ->
YcB8 m tab nodes leaf cell=m cell.
Proof.
unfold Yd07,YcB8;cbv zeta;destruct(bool_decide(leaf=Yaa m tab 56));cbn[List.In];intro Apart.
- unfold YV0;repeat(rewrite YxM by(intuition congruence));reflexivity.
- unfold YcAy,YV0,YcAu,YcB0,YcB1 in*;
repeat(rewrite YxM by(intuition congruence));reflexivity.
Qed.
Definition Yd09(m:YDc)tab leaf:list(word 64):=
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in let last:=(Yaa m tab 24-n2w 1)%w in
let pos:=theWord(m(YbO nodes leaf(n2w 16)))in let moved:=theWord(m(Yfl order last))in
let shuffle:=if bool_decide(pos=last)then[]else[Yfl order pos;YbO nodes moved(n2w 16)]in
(tab+n2w 24)%w::(shuffle++Yd07(YTu m tab leaf)tab nodes leaf).
Lemma Yd0A m tab leaf cell:~List.In cell(Yd09 m tab leaf) ->YHn m tab leaf cell=m cell.
Proof.
set(nodes:=Yaa m tab 40);set(order:=Yaa m tab 48);set(last:=(Yaa m tab 24-n2w 1)%w);
set(pos:=theWord(m(YbO nodes leaf(n2w 16))));set(moved:=theWord(m(Yfl order last))).
set(ready:=YTu m tab leaf).
unfold Yd09;fold nodes order last pos moved ready;cbn[List.In];rewrite List.in_app_iff;intro Apart.
change(YcB8 ready tab nodes leaf cell=m cell);rewrite Yd08 by tauto.
change(YPz(YcB3 m nodes order pos last moved)(tab+n2w 24)%w last cell=m cell).
rewrite YxM by(intuition congruence).
unfold YcB3;destruct(bool_decide(pos=last));[reflexivity|].
cbn[List.In]in Apart;repeat(rewrite YxM by(intuition congruence));reflexivity.
Qed.
End QaZR.

Module QX4.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO.
Definition Yd0B tab nodes order cap(a:word 64):Prop:=
(exists off, (off=24 \/off=56 \/off=72) /\a=(tab+n2w off)%w) \/
(exists(i:word 64)off,w2n i<=cap/\(off=0 \/off=8 \/off=16) /\a=YbO nodes i(n2w off)) \/
(exists i,w2n i<=cap/\a=Yfl order i).
Lemma journal_header tab nodes order cap off:off=24 \/off=56 \/off=72 ->Yd0B tab nodes order cap(tab+n2w off)%w.
Proof. intro H;left;exists off;auto. Qed.
Lemma Yd0C tab nodes order cap i off:w2n i<=cap ->off=0 \/off=8 \/off=16 ->Yd0B tab nodes order cap(YbO nodes i(n2w off)).
Proof. intros I O;right;left;exists i,off;auto. Qed.
Lemma Yd0D m tab nodes order leaf cap:
w2n leaf<=cap ->(leaf<>Yaa m tab 56 ->Yd00 m nodes leaf cap) ->
List.Forall(Yd0B tab nodes order cap)(Yd07 m tab nodes leaf).
Proof.
intros L Path;unfold Yd07;cbv zeta.
constructor;[apply Yd0C;auto|constructor;[apply journal_header;auto|]].
destruct(bool_decide(leaf=Yaa m tab 56))eqn:E.
- constructor;[apply journal_header;auto|constructor].
- assert(D:leaf<>Yaa m tab 56)by(intro Eq;assert(bool_decide(leaf=Yaa m tab 56)=true)by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D)as(P&G&S).
constructor;[apply Yd0C;[exact S|auto]|].
constructor.
+unfold YcAr;lazymatch goal with|- Yd0B _ _ _ _(if ?g then _ else _)=>destruct g end;[apply journal_header;auto|].
lazymatch goal with|- Yd0B _ _ _ _(if ?b then _ else _)=>destruct b end;apply Yd0C;first[exact G|auto].
+constructor;[apply Yd0C;[exact P|auto]|constructor;[apply journal_header;auto|constructor]].
Qed.
Theorem Yd0E m tab leaf cap:
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in
let pos:=YfS m nodes leaf 16 in let last:=(Yaa m tab 24-n2w 1)%w in
YlW tab nodes order cap ->w2n pos<=cap ->w2n(theWord(m(Yfl order last)))<=cap ->
w2n leaf<=cap ->(leaf<>Yaa m tab 56 ->Yd00 m nodes leaf cap) ->
YvJ(Yd0B tab nodes order cap)m(YHn m tab leaf).
Proof.
intros nodes order pos last R P M L Path.
assert(H:Yaa(YTu m tab leaf)tab 56=Yaa m tab 56)by(exact(Yd05 _ _ _ cap R P M)).
assert(B:forall cell,List.In cell(Yd09 m tab leaf) ->Yd0B tab nodes order cap cell).
{ apply List.Forall_forall;unfold Yd09;fold nodes order last;change(theWord(m(YbO nodes leaf(n2w 16))))with pos.
constructor;[apply journal_header;auto|];apply List.Forall_app;split.
- destruct(bool_decide(pos=last));[constructor|constructor].
+right;right;exists pos;auto.
+constructor;[apply Yd0C;[exact M|auto]|constructor].
- apply Yd0D;[exact L|rewrite H;intro D;exact(Yd04 _ _ _ cap R P M L(Path D))]. }
intros a Away;apply Yd0A;intro In;exact(Away(B a In)).
Qed.
Theorem Yd0F {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf(frame:heap_assertion):
YCz s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
Yij(cells frame)(Yd0B tab nodes order cap) ->holds frame(memory s) ->
holds frame(YHn(memory s)tab leaf).
Proof.
intros T L Tag Pos Sep Held;eapply(Y2Y frame(Yd0B tab nodes order cap) (memory s));[|exact Sep|exact Held].
pose proof T as(R&_&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] &Tree&Slots).
assert(N:Yaa(memory s)tab 40=nodes)by(unfold Yaa,Yj in*;rewrite Nodes;reflexivity).
assert(O:Yaa(memory s)tab 48=order)by(unfold Yaa,Yj in*;rewrite Ord;reflexivity).
assert(K:Yaa(memory s)tab 24=current)by(unfold Yaa,Yj in*;rewrite Count;reflexivity).
assert(H:Yaa(memory s)tab 56=root)by(unfold Yaa,Yj in*;rewrite Root;reflexivity).
pose proof Tree as(_&_&Idx&Leaves);destruct(Leaves leaf L Tag)as(P&_).
destruct(Slots _(Yczy current Pos))as(moved&Cell&LiveMoved).
rewrite<-N,<-O;apply Yd0E;rewrite ?N,?O,?H,?K;try assumption.
- rewrite Cell;exact(Idx moved LiveMoved).
- exact(Idx leaf L).
- exact(YbXO s nodes root _ cap live tag leaf Tree L Tag).
Qed.
End QX4.

Module QaZS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo.
Fixpoint covered_lookup_leaves(depth:nat)(m:YDc)nodes bits(accept:word 64->Prop)i:Prop:=
if bool_decide(i=n2w 0)then True else
if bool_decide(YfS m nodes i 24=bits)then accept i else
match depth with O=>False|S d=>
covered_lookup_leaves d m nodes bits accept(YfS m nodes i 8) /\
covered_lookup_leaves d m nodes bits accept(YfS m nodes i 16)end.
Lemma Yd0G depth m nodes bits(accept:word 64->Prop)(visit:word 64->option nat)budget:
forall i,covered_lookup_leaves depth m nodes bits accept i ->
(forall leaf,accept leaf ->exists n,visit leaf=Some n/\(n<=budget)%nat) ->
exists n,lookup_max depth m nodes bits visit i=Some n/\(n<=budget)%nat.
Proof.
induction depth as[|d IH];intros i Cover Pay;cbn[covered_lookup_leaves]in Cover;cbn[lookup_max];
destruct(bool_decide(i=n2w 0));try(exists O;split;[reflexivity|lia]);
destruct(bool_decide(YfS m nodes i 24=bits));try exact(Pay i Cover);try contradiction.
destruct Cover as(L&R);destruct(IH _ L Pay)as(a&A&LA);destruct(IH _ R Pay)as(b&B&LB).
rewrite A,B;exists(Nat.max a b);split;[reflexivity|lia].
Qed.
Theorem Yd0H depth tab saved(Inv:YDc->Prop):
(forall m,Inv m ->w2n saved<w2n(Yaa m tab 24) ->
covered_lookup_leaves depth m(Yaa m tab 40)((Yaa m tab 0)*n2w 8)%w
(fun leaf=>Inv(YHn m tab leaf) /\ w2n(Yaa(YHn m tab leaf)tab 24)<w2n(Yaa m tab 24))
(Yaa m tab 56)) ->
forall fuel m,Inv m ->(N.to_nat(w2n(Yaa m tab 24)-w2n saved)<=fuel)%nat ->
exists n,rollback_pass_bound fuel depth m tab saved=Some n/\N.of_nat n<=w2n(Yaa m tab 24)-w2n saved.
Proof.
intros Preserve;induction fuel as[|fuel IH];intros m Good Fit;cbn[rollback_pass_bound].
all:destruct(w2n(Yaa m tab 24)<=?w2n saved)eqn:Stop;[exists O;split;[reflexivity|lia]|apply N.leb_gt in Stop].
- lia.
- destruct(Yd0G depth m(Yaa m tab 40)((Yaa m tab 0)*n2w 8)%w _(fun leaf=>rollback_pass_bound fuel depth(YHn m tab leaf)tab saved)
(N.to_nat(w2n(Yaa m tab 24)-w2n saved)-1)%nat _(Preserve m Good Stop))
as(n&Run&Bound).
+intros leaf(New&Drop);destruct(IH(YHn m tab leaf)New ltac:(lia))as(k&R&K).
exists k;split;[exact R|lia].
+rewrite Run;exists(S n);split;[reflexivity|lia].
Qed.
End QaZS.

Module QaZT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaZS QgP.
Lemma Y1I {F} (s:state 64 F)nodes i off w:
YkI s nodes i off w ->YfS(memory s)nodes i off=w.
Proof. intros[H _];unfold YfS,Yfq in*;rewrite H;reflexivity. Qed.
Theorem Yd0I {F} (s:state 64 F)nodes bits live tag(accept:word 64->Prop):
YqV s nodes bits live tag ->
(forall i,live i ->tag i=bits ->accept i) ->
forall depth i,live i ->w2n bits-w2n(tag i)<=N.of_nat depth ->
covered_lookup_leaves depth(memory s)nodes bits accept i.
Proof.
intros Ordered Pay;induction depth as[|d IH];intros i L Room;
destruct(Ordered i L)as(T&Le&Branch);cbn[covered_lookup_leaves];
destruct(bool_decide(i=n2w 0));try exact I;
rewrite(Y1I _ _ _ _ _ T);
destruct(bool_decide(tag i=bits))eqn:E;try solve[exact(Pay i L(proj1(bool_decide_spec _)E))].
all:assert(D:tag i<>bits)by(intro Eq;assert(bool_decide(tag i=bits)=true)by(apply bool_decide_spec;exact Eq);congruence).
all:destruct(Branch D)as(l&h&A&B&LL&HH&U&V).
- destruct(Ordered l LL)as(_&Bound&_);lia.
- rewrite(Y1I _ _ _ _ _ A),(Y1I _ _ _ _ _ B);
split;apply IH;auto;lia.
Qed.
End QaZT.

Module QaZU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS.
Lemma Yd0J depth m nodes bits test i:
covered_lookup_leaves depth m nodes bits(fun leaf=>test leaf=true)i ->
check_lookup_tree depth m nodes bits test i=true.
Proof.
revert i;induction depth as[|d IH];intro i;cbn[covered_lookup_leaves check_lookup_tree];
destruct(bool_decide(i=n2w 0));try reflexivity;destruct(bool_decide(YfS m nodes i 24=bits));try tauto.
intros[A B];apply Bool.andb_true_iff;auto.
Qed.
Theorem Yd0K {F}(s t:state 64 F)tab nodes order root bytes current cap live tag:
YCz s tab nodes order root bytes current cap live tag ->
code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,live leaf/\tag leaf=(bytes*n2w 8)%w/\leaf<>n2w 0/\memory t=YHn(memory s)tab leaf.
Proof.
intros T C Table Run;destruct(YcBG s t tab C Table Run)as(u&v&leaf&Tab&Frame&NZ&Find&Effect).
assert(M:memory u=memory s)by exact(f_equal(@memory 64 F)Frame).
pose proof T as(_&_& [_ Bytes] &_& [_ Nodes] &_& [_ Root] & (Ord&Live&_) &_).
set(bits:=(bytes*n2w 8)%w).
set(test:=fun i:word 64=>if classical_dec(live i/\tag i=bits)then true else false).
assert(Chk:YcBN(N.to_nat(w2n bits))(memory u)tab test=true).
{ rewrite M;unfold YcBN,Yaa;unfold Yj in Bytes,Nodes,Root;rewrite Bytes,Nodes,Root.
apply Yd0J;eapply(Yd0I s nodes bits live tag(fun leaf=>test leaf=true)Ord);[|exact Live|lia].
intros i L H;unfold test;destruct(classical_dec _);tauto. }
destruct(YcBO u v tab _ _ test Tab Chk Find)as(i&V& [Z|Test]);injection V as<-;[contradiction|].
unfold test in Test;destruct(classical_dec(live leaf/\tag leaf=bits))as[[L T']|Bad];[exists leaf;auto|discriminate].
Qed.
Theorem Yd0L {F}(s t:state 64 F)tab nodes order root bytes current cap live tag(p:heap_assertion):
YCz s tab nodes order root bytes current cap live tag ->0<w2n current ->
code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
Yij(cells p)(Yd0B tab nodes order cap) ->holds p(memory s) ->holds p(memory t).
Proof.
intros T Positive Code Tab Run Sep H;destruct(Yd0K _ _ _ _ _ _ _ _ _ _ _ T Code Tab Run)as(i&L&Leaf&_& ->).
exact(Yd0F s tab nodes order root bytes current cap live tag i p T L Leaf Positive Sep H).
Qed.
End QaZU.

Module QiM.
Import Qar QaV Qgo Qai QfD QZ Qg5 QgX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qeq Qah QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QU QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Open Scope N_scope.

Import Parameters.
Import Qa9 Qbk Qf2 QbE QbH QfC Qay Qam Qa1 Qag Qak QQ Qaa QbC QaT Qdb Qfs Qf1 Qdi QeB Qbx QaY QG Qa7 Qad Qae Qao QbN.
Import SourceSemantics.
Import Qab Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QZ Qbl QG Qc6 QdS QeK QcC.
Local Opaque guestAst Yi.
Import Qek.
Import lemmas.
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 QfL QhZ Qb2 Qaq.
Import alignment.
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF Qwm.
Theorem Yd0M {F}(s t:state 64 F)bs pl rows n bo arr tx log builder(in_block:bool)row tab key value ret:
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaZ t bs pl rows n bo arr tx log builder/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof.
intros owns(hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds)
Member Slot M T K V Fit Query Run.
set(specs:=if in_block then block_rows++[YaF]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaR s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Group.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).
destruct(YczL s t hp owns pre item post key value ret Group Unique Bounds
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit M Arg K V Run)as(stop&a&P&Align&Span&Kept&Keep).
assert(W:forall b len x,owns b len ->YB b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
split;[|exact W].
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(Yczl s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YwA;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YwA;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[right;auto|exact C]]. }
assert(High:w2n stop<=w2n Yz)by lia;assert(Next:w2n tx+72<=w2n stop)by lia.
pose proof(Yczr pre item post a)as Same;rewrite<-ListEq in Same.
destruct(Yczs old fresh _ Same)as(old' &fresh' &NewList&OldSame&TxSame).
exists stop,old',fresh';split;[exact P|split;[exact Align|split;[exact High|split;[exact BsFit|split;[exact Next|split;[exact Bt|split;[exact Tt|]]]]]]].
split.
- refine(Yczt t bs _ old _ old' OldSame).
apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|exact Bframe|exact Block].
intros r InR;apply in_app_or in InR as[Old|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ Old)|reflexivity].
- split.
+refine(Yczt t tx _ fresh _ fresh' TxSame).
apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|exact Tframe|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+rewrite<-NewList;split;[rewrite map_app in Unique|-*;exact Unique|split;[exact Kept|]].
intros b len O;specialize(Bounds b len O);lia.
Qed.
Theorem Yd0N {F}(s t:state 64 F)bs pl rows n bo arr tx log builder row tab key value ret:
let owns:=Ydi(Ybq bs pl rows n log bo arr builder tx)tx in
YaZ s bs pl rows n bo arr tx log builder ->List.In row tx_rows ->
Yj s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
YaZ t bs pl rows n bo arr tx log builder/\
forall b len a,owns b len ->YB b len a ->memory t a=memory s a.
Proof. exact(Yd0M s t bs pl rows n bo arr tx log builder false row tab key value ret). Qed.
End QiM.

Module QaZV.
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
Import QaB QU Qbf QdI Qgv QQ Qaw QJ Qac Qfd QN QiZ Qad Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yd0O:=copy_call(Var Local(strlit "kc"))(Var Local(strlit "key"))(Var Local(strlit "klen")).
Definition Yd0P Yd0Q:=DecCall(strlit "kc")One(strlit "alloc")[Var Local(strlit "klen")](Seq Yd0O Yd0Q).
Lemma Yd0R {F} Yd0Q root(start s t:state 64 F)hp bytes ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "klen")bytes ->
reached root start(Yd0P Yd0Q)s ->evaluate(Yd0P Yd0Q,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start Yd0Q z/\evaluate(Yd0Q,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\locals z=locals s|+(strlit "kc",ValWord hp) /\
(globals z=globals s|+(strlit "heap_ptr",ValWord(Yab hp bytes)) /\forall a,w2n a+8<=w2n hp \/w2n hp+w2n bytes<=w2n a ->memory z a=memory s a) /\memaddrs z=memaddrs s/\be z=be s/\
w2n hp+w2n bytes<=w2n(Yab hp bytes)<=w2n Yz.
Proof.
intros M Hp Fit Size At Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&fin&Args&L&Enter&Alloc&Next&Body&Frame&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "klen")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite Size in Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),Yew in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Alloc with evaluate(_,?st)=_=>destruct(YdT st mid bytes v(proj1 M)eq_refl Alloc)as(base&Ptr&Room&Limit& -> &Mem&G)end.
change(Yo s base)in Ptr;unfold Yo in Hp,Ptr;rewrite Hp in Ptr;injection Ptr as<-;specialize(Room Fit).
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
change(evaluate(Seq Yd0O Yd0Q,en)=(Some(panSem.Return ret),fin))in Body.
destruct(YaD Yd0O Yd0Q en fin ret eq_refl Body)as(z&Copy&Tail).
assert(Dst:Ya en(strlit "kc")hp)by(apply YaS).
assert(N:Ya en(strlit "klen")bytes)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Size).
assert(C:code en=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)(proj1 M))).
destruct(Qgv.copy_call_range en z(Var Local(strlit "kc")) (Var Local(strlit "key")) (Var Local(strlit "klen"))hp(w2n bytes)C Dst ltac:(rewrite n2w_w2n;exact N)
ltac:(change(w2n Yz)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt(Yab hp bytes));lia)Copy)as(Lz&W).
assert(Gz:globals z=globals en)by(exact(globals_check_sound _ YAF Yd0O eq_refl en z _ C Copy)).
destruct(evaluate_invariants _ _ _ _ Alloc)as(Dm&_&Bm&_);destruct(evaluate_invariants _ _ _ _ Copy)as(Dz&_&Bz&_).
exists z,fin;split;[eapply reached_child;[exact Next|apply seq_right_run;exact Copy]|split;[exact Tail|split;[exact Frame|split;[exact Cl|split;[exact Lz|]]]]].
split;[split;[rewrite Gz;exact G|intros a Outside;rewrite(W a Outside);change(memory mid a=memory s a);now rewrite Mem]|split;[rewrite Dz;exact Dm|split;[rewrite Bz;exact Bm|auto]]].
Qed.
End QaZV.

Module QaZW.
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
Import QQ Qak QaH QcN QXl Qaf QaZ Qaw QZ Qag Qbg QfI QT QN QF2 Qbf QU QY.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV.
Section ReturningInvariant.
Context {F}(start:state 64 F) (lower:N)(output:state 64 F->Prop).
Local Abbreviation root:=QG.entry_call.
Hypothesis same_data:forall(s t:state 64 F),memory t=memory s ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->output s ->output t.


Lemma inv_frame(s t:state 64 F):Yl t=Yl s ->output s ->output t.
Proof. intros E H;apply(same_data s t);try exact H;[exact(f_equal memory E)|exact(f_equal globals E)|exact(f_equal memaddrs E)|exact(f_equal be E)]. Qed.










End ReturningInvariant.
End QaZW.

Module Q0t.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QU QJ Qaf QG QbE QmA QbH QDm QaD0 QYB Qky QY QDC QaNa QbO Qe0 Qbv QaP Qam.
Import Parameters.
Import QN QQ QU QJ Qaf Qao Qcs QcY Qdx Ql3 Qax Qq2 Qft Qeq Qfh Qe0 Qbv QdN Qdu QzJ QDm QEd QDC QmA QbH Qai QG QY Qab QaDk QbO QaD0 Qky QaP QaNa QaNc QaNb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qac Qdn QY8 QbD QZ.
Import extra.
Example actual_system_out_bind:YbfG=Yhe/\YbfG=DecCall(strlit "out")One(strlit "process_message_call")[Var Local(strlit "m")]YbfF.
Proof. split;reflexivity. Qed.
Theorem Yd0S {F}(start before:state 64 F)out:
code start=Yi ->reached QG.entry_call start Yfc before ->Ya before(strlit "out")out ->
exists caller entry returned msg,
reached QG.entry_call start Yhe caller/\Ya caller(strlit "m")msg/\
reached QG.entry_call start Ybf entry/\Ya entry(strlit "msg")msg/\
evaluate(Ybf,entry)=(Some(panSem.Return(ValWord out)),returned) /\
Yl entry=Yl caller/\memory before=memory returned/\clock before=clock returned/\clock entry<clock caller.
Proof.
intros C P0 Out;destruct system_output_ancestry as(_&SeqC&Bind).
destruct(Yki _ _ _ _ _ SeqC C P0 eq_refl)as(cont&P1&X1).
destruct(Yki _ _ _ _ _ Bind C P1 eq_refl)as(call&P2&X2).
rewrite system_tail_shape in X1;destruct(seq_child_cases _ _ _ _ _ X1)as[[Bad _]|[_ Skip]].
{ rewrite system_incorporate_shape in Bad;discriminate Bad. }
rewrite evaluate_eqn in Skip;injection Skip as<-.
rewrite(proj2 actual_system_out_bind)in X2.
pose proof(YP _ _ C _ _ P2)as Cc.
destruct(YcSh _ _ _ _ _ _ _ _ X2)as[(ls&rt&Entry&_)|(body&ls&rt&value&returned&Entry&Exec&_& ->)].
{ destruct Entry as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl L)as Eq;exact(False_rect _(system_tail_distinct_from_wrapper Eq)). }
pose proof Entry as(vs&Args&Look&Tick);pose proof(Yai _ _ _ _ _ _ _ _ _ Cc output_wrapper_decl Look)as ->.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(locals call)(strlit "m"))as[v|]eqn:M in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite Cc,output_wrapper_decl in Look;destruct(_&&_)%bool eqn:Ok in Look;[injection Look as Loc Shape|discriminate Look].
apply andb_true_iff in Ok as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|a a' b b' Eq Rem];subst.
destruct(Ye9 v(eq_sym Eq))as[msg ->].
unfold Ya in Out;cbn[set_var set_locals locals]in Out;rewrite FLOOKUP_UPDATE in Out;injection Out as<-.
lazymatch type of Exec with evaluate(_,?st)=_=>exists call,st,returned,msg end.
split;[rewrite<-(proj1 actual_system_out_bind);exact P2|split;[exact M|split]].
- rewrite(proj2 actual_system_out_bind)in P2;eapply reached_child;[exact P2|eapply bound_run;exact Entry].
- repeat split;try reflexivity;try exact Exec;cbn[set_locals clock dec_clock set_clock];lia.
Qed.
End Q0t.

Module Qpx.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QiS QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw.
Definition system_fields:=match YbSK with DecCall _ _ _ _ body=>body|_=>panLang.Skip end.
Definition system_field_steps:=spine_route YLS system_fields.
Import QaM Qpy QAo QpM QpH QqF QiB Qbx QvI Qai QbH Qud Qaa Qab QbC.
Theorem YH7 {F}(start last:state 64 F)msg lower:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Yhe last ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock last ->Ya last(strlit "m")msg ->
exists ptr,sourceBase<=w2n ptr/\Ypq last msg/\Yj last msg 24=panSem.Word ptr.
Proof.
intros Map0 B Site U P Time M;pose proof(proj1 Map0)as C.
destruct(YcQy start last C Site)as(sys&mid&ex&ef&ptr&ev&mark&after&Root&Route&_&_&_&Target&_).
destruct(YcRP start sys ptr C Root Target)as(key&Member&Actual).
destruct(YcRS start sys key Map0 B Root Member)as(other&G&Low&Floor);rewrite Actual in G;injection G as<-.
assert(Last:Ya last(strlit "target")ptr).
{ unfold Ya;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_prefix_to_out ltac:(vm_compute;reflexivity) (YP _ _ C _ _ Root)Route);exact Target. }
destruct(YeF _ _ _ _ _ _ system_constructor_route C Site)as(en&At&Steps).
pose proof(YdO _ _ _ _ _ Steps)as Reach.
pose proof(YaE _ _ _ _ Reach)as Order.
pose proof(YLH start lower Map0 B U P _ en(or_introl eq_refl)At ltac:(lia))as Arena.
pose proof(path_mapped _ _ _ _ Map0 At)as Map.
assert(T:Ya en(strlit "target")ptr).
{ unfold Ya in Last|-*;rewrite(Yl6 _ _ _ _(strlit "target")_ _ system_constructor_route ltac:(vm_compute;reflexivity) (proj1 Map)Steps)in Last;exact Last. }
rewrite(proj1 YbSW),(proj2 YbSW)in Steps.
destruct Steps as(q&u& [= <-] &New&Rest).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
inversion New;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&_&L&_);
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Bad;discriminate Bad end.
- lazymatch goal with E:QJ.entry_call _ _ _ _ _ _,B:evaluate(_,?st)=(Some(panSem.Return _),_) |- _=>
destruct E as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Map)Fn L)as Eq;rewrite Eq in B;
pose proof(YQ _ _ _ _ B Map)as Mu;
destruct(YbSA st _ _(proj1 Map)Arena B)as(m& -> &Region)end.
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(entry:=st)in Rest end.
assert(W:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Tb:Ya entry(strlit "target")ptr)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Fact:target_fact ptr false entry m)by(split;[exact Mu|split;[exact W|split;[exact Region|split;[exact Tb|discriminate]]]]).
destruct(YcR4 ptr entry last m Fact Rest)as(_&Ml&R&_&Cell).
unfold Ya in Ml,M;rewrite M in Ml;injection Ml as<-;exists ptr;auto.
Qed.
End Qpx.

Module QuJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qi1 Qdi Qhu Qe6.
Lemma Y4E {F} mark goal(u:state 64 F)p s:
caller_path mark goal u p s ->follows_route(spine_route mark p)p s goal u.
Proof.
intro Path;induction Path.
- destruct goal;cbn[spine_route];rewrite H;split;reflexivity.
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply dec_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply seq_right_run;eassumption|exact IHPath]].
- cbn[spine_route];rewrite H;do 2 eexists;split;[reflexivity|split;[eapply continuation_run;eassumption|exact IHPath]].
Qed.
Local Opaque YdI evaluate guestAst Yi.
Lemma YQK {F}(s t:state 64 F)q msg ptr:
code s=Yi ->Ya s(strlit "msg")msg ->Ypq s msg ->Yj s msg 24=panSem.Word ptr ->
follows_route YoZ Yhm s q t ->q=YdI/\Ya t(strlit "msg")msg/\Yj t msg 24=panSem.Word ptr/\
exists out,Ya t(strlit "out")out/\w2n out+96<=w2n Yz.
Proof.
intros C Msg(hp&fp&sp&P&O&End)Gas H;rewrite YbS6 in H.
destruct H as(p&a& [= <-] &Skip&b&v& [= <-] &Alloc&c&z& [= <-] &Clear&f&last& [= <-] &Decl&Q&T);subst q t.
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
unfold YbS5 in Alloc;inversion Alloc;subst.
- match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);injection Args as<-;
unfold lookup_code in L;rewrite C,Yew in L;destruct(_&&_)%bool in L;discriminate L end.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _,Body:evaluate(_,_)=(Some(panSem.Return _),_) |- _=>
destruct Enter as(vs&A&L&_);injection A as<-;rewrite C in L;
destruct(YAw _ _ _ _(dec_clock s)_ hp fp sp _ C P O L Body)as(-> &Room&New&Order&Mem)end.
change(w2n hp+96<=w2n(Yab hp(n2w 96)))in Room.
unfold YbS4 in Clear;inversion Clear;subst.
assert(Cu:code u=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ H7)C).
lazymatch goal with E:evaluate(YbS2,?st)=(None,?u) |- _=>
assert(AtOut:eval st(loc "out")=Some(ValWord hp))by(unfold loc;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity);
pose proof(YPd st u(loc "out")(Const(n2w 96))hp 96
Cu AtOut eq_refl ltac:(vm_compute;reflexivity)
ltac:(pose proof(w2n_lt(Yab hp(n2w 96)));lia)E)as(Loc&Glob&Clean)end.
unfold YbS3 in Decl;inversion Decl;subst;split;[reflexivity|split].
+unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Msg.
+split.
*unfold Yj in Gas|-*;cbn[set_var set_locals memory];rewrite Clean.
-- cbn[set_var set_locals memory]in*;rewrite Mem;exact Gas.
-- left;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
*exists hp;split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Loc;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
change(w2n hp+96<=scratchStart);unfold YbI in Order;lia.
Qed.
End QuJ.

Module QEg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU Qak QaG QaK QaD QbL QaZ QfU QcX Qgs Qa6 QY.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qaw Qay Qa7 Qc5 QmW QjW Qhu QZy QsP QaP QZK Qam Qag QcD Qbv Qzo Qe6 Qaa QaN QQ QaL QJ Qfu.
Local Opaque Ybf YdI YkP evaluate Yi guestAst.
Import Qzr QbF QcK QD9 Qa0 Qo9.
Local Opaque create_branch YCq YsT evaluate Yi.
Import QPA QaF1 QaF0 Qae QaF2 QaO QgV QG QMm QbI Qaj QgS QfW.
Import SourceSemantics Parameters.
Import alignment.
Import QcI Qac Qaf Qad Qsh Qau QaO.
Import ffi.
Import Qfk QaY Qdn Qi2 QuJ Qi1 QmI Qdi Qky.
Definition YZt:exp 64:=panLang.Load One(Op Add[Var Local(strlit "msg");Const(n2w 24)]).
Lemma Yd0T {F}(s t:state 64 F)msg ptr ret:
Ya s(strlit "msg")msg ->Yj s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(YdI,s)=(Some(panSem.Return ret),t) ->eval s YK3=Some(ValWord(n2w 0)).
Proof.
intros Msg Cell Low Run;rewrite(proj2 YqO),evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
set(sel:=If YK3 create_branch YJt)in Run.
assert(G:exists w,eval s YK3=Some(ValWord w))by(unfold sel in Run;rewrite(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;destruct(eval s YK3)as[[[w]| |]|]eqn:R;try discriminate Run;exists w;reflexivity).
destruct G as(w&G);rewrite G;enough(w=n2w 0)by congruence.
change(eval s(Cmp Equal YZt(Const(n2w 0)))=Some(ValWord w))in G;cbn[eval]in G.
destruct(eval s YZt)as[[[v]| |]|]eqn:V;try discriminate G.
destruct(YIq s _ 24 v V)as(m&Ptr&Read);unfold Ya in Ptr,Msg;rewrite Msg in Ptr;injection Ptr as<-;rewrite Cell in Read;injection Read as<-.
change(Some(ValWord(if bool_decide(ptr=n2w 0)then n2w 1 else n2w 0))=Some(ValWord w))in G.
destruct(bool_decide(ptr=n2w 0))eqn:Z;[apply bool_decide_spec in Z;subst ptr;change(w2n(n2w 0:word 64))with 0 in Low;unfold sourceBase in Low;lia|now injection G].
Qed.
Theorem Yd0U {F}(s t:state 64 F)msg ptr out:
code s=Yi ->Ya s(strlit "msg")msg ->Ypq s msg ->
Yj s msg 24=panSem.Word ptr ->sourceBase<=w2n ptr ->
evaluate(Ybf,s)=(Some(panSem.Return(ValWord out)),t) ->
(forall en mid frame,reached Ybf s Ych en ->
evaluate(Ych,en)=(Some(panSem.Return(ValWord frame)),mid) ->clock t<=clock mid ->returned_frame_marks mid frame) ->
YcSK t out.
Proof.
intros C Msg Region Cell Bound Run Child.
destruct(YgF _ _ _ _(proj1 YqO)_ _ _ _ _(reached_root Ybf s)Run)as(route&last&Path&Visit&_&R).
pose proof(Y4E _ _ _ _ _ Path)as Steps;change(follows_route YoZ Yhm s YdI route)in Steps.
destruct(YQK s route YdI msg ptr C Msg Region Cell Steps)as(_&Arg&Read&base&Out&Fit).
destruct(Ybpq route last _(YP _ _ C _ _ Visit) (Yd0T route last msg ptr _ Arg Read Bound R)R)
as(en&mid&base' &frame&Out' &Sub&Call&Fields);unfold Ya in Out,Out';rewrite Out in Out';injection Out' as<-.
pose proof(Yn _ _ _ _ _ _ Visit Sub)as RR;pose proof(YA5 _ _ _ _ RR)as Time;rewrite Run,Call in Time.
destruct(Child en mid frame RR Call Time)as(Low&End&sp&fp&X&Y&Top&Al&Safe).
destruct(Fields sp fp X Y(Ybpr _ _ Fit Low End)Al Safe)as(E&S&published&Fm&Ordered);injection E as<-.
destruct(Yrs _ _ _ _ _ Path _ _ R)as(fin&Entire&Memory);rewrite Run in Entire;injection Entire as<-.
exists sp,published;split;[|auto];lazymatch goal with|- holds(YYe ?b _ _)_=>apply(proj2(Ybis t b sp published ltac:(pose proof(w2n_lt Yz);lia)))end.
unfold Yj in*;pose proof(f_equal fst Memory)as Same;change(memory t=memory last)in Same;rewrite Same;auto.
Qed.
End QEg.

Module Qi3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qe3 QdQ QZ Qap QY QaO QN QT QaL Qg7 Qdk QbX Qbu Qat QaE Qag QJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yd0V child sp fp:heap_assertion:=
YbBn(YiB(child+n2w 208)%w(Word sp))
(YiB(child+n2w 224)%w(Word fp)).
Lemma Yd0W {F}(s:state 64 F)child sp fp:YH child ->
holds(Yd0V child sp fp)(memory s) <->
Yj s child 208=Word sp/\ Yj s child 224=Word fp.
Proof.
intros(_&Fit&_);change(w2n child+280<=2965299200)in Fit.
cbn[Yd0V YbBn YiB holds cells];split;[tauto|].
intros H;split;[|exact H];intros a ->Eq;apply(f_equal w2n)in Eq.
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qi3.

Module QaF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ QU QZ Qap QY Qi3 QdQ Qd3 Qc0 Qbn Qak QaO Qa3 Qg7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YF {F}(s:state 64 F)child:=FLOOKUP(globals s)(strlit "ev")=Some(ValWord child).
Lemma Yd0X child sp fp a i:
YH child ->cells(Yd0V child sp fp)a ->i<=200 ->a<>(child+n2w i)%w.
Proof.
intros(_&Fit&_) [->| ->]Small Eq;change(w2n child+280<=2965299200)in Fit;
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YCi {F}(s:state 64 F)child i:
mapped s ->YH child ->YF s child ->i<280 ->i mod 8=0 ->
exists w,eval s(Yba(strlit "ev")i)=Some(ValWord w).
Proof.
intros M Fr Ev Bound Al;destruct(Yj s child i)as[w]eqn:V;exists w.
exact(YeI s child i w Ev(Ycf s child i M Fr Bound Al)V).
Qed.
Theorem Yd0Y {F}(s t:state 64 F)child ret:
mapped s ->YH child ->YF s child ->YlX s child ->
evaluate(Yh guestFn_refill_frame_state_gas,s)=(Some(panSem.Return ret),t) ->
YF t child/\YlX t child.
Proof.
intros M Fr Ev(sp&fp&X&Y&Bound&Al&Safe)Run.
destruct(YCi s child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YCi s child 192 M Fr Ev ltac:(lia)eq_refl)as(spill&S).
assert(Check:call_global_check(strlit "ev")(enabled(YFd(strlit "ev")))(Yh guestFn_refill_frame_state_gas)=true)by reflexivity.
split;[unfold YF;rewrite(YbG _ _(@YmP F _)_ Check s t _(proj1 M)Run);exact Ev|].
assert(H:holds(Yd0V child sp fp)(memory t)).
{ apply(holds_local _(memory s) (memory t));[|apply(proj2(Yd0W s child sp fp Fr));auto].
intros a In;apply(Yay9 s t child left spill ret Ev L S Run).
intros i I;apply(Yd0X child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(Yd0W t child sp fp Fr))in H as(P&Q);exists sp,fp;auto.
Qed.
Theorem Yd0Z {F}(s t:state 64 F)child err ret:
mapped s ->YH child ->YF s child ->Ya s(strlit "err")err ->YlX s child ->
evaluate(Yh guestFn_frame_halt,s)=(Some(panSem.Return ret),t) ->YlX t child.
Proof.
intros M Fr Ev Err(sp&fp&X&Y&Bound&Al&Safe)Run.
destruct(YCi s child 64 M Fr Ev ltac:(lia)eq_refl)as(left&L).
destruct(YCi s child 184 M Fr Ev ltac:(lia)eq_refl)as(spent&S).
assert(H:holds(Yd0V child sp fp)(memory t)).
{ apply(holds_local _(memory s) (memory t));[|apply(proj2(Yd0W s child sp fp Fr));auto].
intros a In;apply(YayA s t child spent left err ret Ev Err S L Run).
intros i I;apply(Yd0X child sp fp a i Fr In);destruct I as[<-|[<-|[<-|[]]]];lia. }
apply(proj1(Yd0W t child sp fp Fr))in H as(P&Q);exists sp,fp;auto.
Qed.
End QaF.

Module QkT.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QU.
Open Scope N_scope.
Import Qvg QaP QbN.
Import asm.
Import Qph Qpe Qdy QLa Qcv QK5 QG Qah QlN QdG.
Example closed_active_frame:forallb(entry_ok(strlit "ev")Yb6B)(functions guestAst)=true/\forallb(entry_ok(strlit "cur_cont")Yb6B)(functions guestAst)=true.
Proof. vm_compute;split;reflexivity. Qed.
Example prologue_keeps_active:keeps_key(strlit "ev")Yb6B prologue=true/\keeps_key(strlit "cur_cont")Yb6B prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Yd0a {F}(s t:state 64 F)r:code s=Yi ->evaluate(prologue,s)=(r,t) ->
FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev") /\FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont").
Proof.
intros C E;split;[exact(Yap _ _(proj1 closed_active_frame)(prologue,s)C(proj1 prologue_keeps_active)r t E)|exact(Yap _ _(proj2 closed_active_frame)(prologue,s)C(proj2 prologue_keeps_active)r t E)].
Qed.
End QkT.

Module QnO.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import lemmas.
Import Qvf QBu QbU Qfa Qwr.
Open Scope N_scope.
Import Qd9 Qsg QxS Qak QY QN QT QU Qb4 Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qa6 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ QIs QzB Qxi QdG QeZ QaJ Qag Qac QbI Qt7 QqN.
Local Opaque evaluate.
Import QcP QqR QaL Qb7 Qay QdO Qbi Qaf QG.
Import SourceSemantics.
Import Qaj Qam Qah Qce Qbu QbX Qbw Qao QaU Qcy QwJ QqR QbI QcP QDY QnV QjH QMH QbZ QkT QdP Qbq Qbg QcD QGe.




Definition Yd0b {F}(s:state 64 F)ev rec a(w:word_lab 64):=
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\memory s a=w.
Lemma Yd0c {F}(s t:state 64 F)ev rec a w:Yy t=Yy s ->Yd0b s ev rec a w ->Yd0b t ev rec a w.
Proof. intro Eq;unfold Yd0b;rewrite(f_equal fst Eq:memory t=memory s),(f_equal snd Eq:globals t=globals s);auto. Qed.
Lemma Yd0d {F}(s t:state 64 F)ev rec err ret a w:
mapped s ->Ybh s ->Yd0b s ev rec a w ->w2n rec+104<=w2n ev ->YdS ev ->
YeC ev rec a ->Ya s(strlit "err")err ->evaluate(Ymy,s)=(Some(panSem.Return ret),t) ->Yd0b t ev rec a w.
Proof.
intros M[empty Empty] (Ev&Rec&Tag)Sep(Room&Access)Outside Err Run.
pose proof(proj1 M)as C.
assert(Dom:forall i,List.In i[64;184;192] ->memaddrs s(ev+n2w i)%w).
{ intros i J;rewrite(proj2 M);apply Access;destruct J as[<-|[<-|[<-|[]]]];try lia;reflexivity. }
destruct(Yj s ev 64)as[reg]eqn:R;destruct(Yj s ev 192)as[spill]eqn:S;destruct(Yj s ev 184)as[spent]eqn:P.
pose proof(YeI s ev 64 reg Ev(Dom 64 ltac:(cbn;auto))R)as Left.
pose proof(YeI s ev 192 spill Ev(Dom 192 ltac:(cbn;auto))S)as Debt.
pose proof(YayC s t ev rec empty err reg spill spent ret C Ev Rec Empty Sep Room Err Left Debt P(Dom 64 ltac:(cbn;auto)) (Dom 184 ltac:(cbn;auto))Run)as Safe.
destruct(YKF s t ev rec ret C Ev Rec Run)as(Et&Ct&Off).
split;[exact Et|split;[exact Ct|rewrite Safe;assumption]].
Qed.
End QnO.

Module Qjq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Yd0e(a child:word 64):=a=(child+n2w 208)%w \/a=(child+n2w 224)%w.
End Qjq.

Module Qeh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qbn Qba QaAI QV8 QUJ QeZ QaAJ QaRI QaRJ QGe Qap Q8d Qjq Qe3.



Import Qi2 Qr6 QdQ QY.
Definition YjL {F}(s:state 64 F)child:=exists msg addr,
Yj s child 112=panSem.Word msg/\Yj s msg 136=panSem.Word(n2w 0) /\
Yj s msg 104=panSem.Word addr/\
(addr=n2w 0 \/YQw s addr \/Yj s msg 168=panSem.Word(n2w 1)).


Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QT QN QQ Qap QZ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe QaX Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU.
End Qeh.

Module QaZX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QT QN QU Qk2 QqA QQ QIT QFQ Qa0 Qa1 Qmg Qp8 Qeg.
Import asm.
Import panLang.
Open Scope N_scope.

Import QLz QnN QfG Qzn QpB Qqb QtC QbK.

Import Qt3 QbW Qqt QoW QcV Qat QaE QbS QaZ Qaw Qe5 Qak QaG QaK Qa6 QjK.
Local Opaque evaluate.
Import QpO.


Import QhR.

Import QY QZ Qim Qav Qhq Qig QaP QfU.
Import alignment.
Local Opaque Yi.

Import Qap.

Import QcZ QX0 Qk4 QQ Qnu QQt QFo QbZ Qgp Qda QbF QX3 QbK Qaw QaD.
Theorem Yd0f {F} (s t:state 64 F)msg ret:mapped s ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\Yd7(w2n child) (globals t) /\ YdS child/\Yj t child 112=panSem.Word msg.
Proof.
intros Map Msg Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&m&u&last&_&_&Mark&Next& ->).
assert(Mu:mapped u)by exact(YQ _ _ _ _ Mark Map).
destruct(Ya8 _ _ _ _ _ _ _ _ Next)as(vs' &pc' &ls' &rt' &m' &v&last' &_&_&Mark' &Next' & ->).
assert(Mv:mapped v)by exact(YQ _ _ _ _ Mark' Mu).
destruct(Ya8 _ _ _ _ _ _ _ _ Next')as(args&b&locals' &sh&child&z&last'' &Args&Look&Alloc&Rest& ->).
injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code v)in Look;rewrite(proj1 Mv),YzF in Look.
destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(YQ _ _ _ _ Alloc Mv)as Mz.
lazymatch type of Alloc with evaluate(_,?a)=_=>set(alloc_entry:=a)in Alloc end.
destruct(YyT(n2w 280)alloc_entry _ _(proj1 Mv)eq_refl Alloc)as(p&low&_&Fl&Above&_& -> &_&G).
set(child:=Yp4(n2w 280)p)in*.
assert(Order:Yd7(w2n child)(globals z)).
{ exists low,child;rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity. }
lazymatch type of Rest with evaluate(_,?a)=_=>set(en:=a)in Rest end.
assert(Base:Ya en(strlit "e")child)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(K:Ya en(strlit "msg")msg).
{ unfold en,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Msg. }
assert(Cells:YdS child).
{ apply YkJ.
+exact(YbPX _ _ _(proj1 constructor_required_stores)en last'' child ret Mz Base Rest).
+exact(YbPX _ _ _(proj2 constructor_required_stores)en last'' child ret Mz Base Rest). }
exists child;split.
- eapply(YYc _ _ frame_constructor_returns_allocation);[|exact Rest].
exact Base.
- split;[exact(YbPd(w2n child)en last'' _ Mz Order Rest Logic.I)|split;[exact Cells|]].
exact(YcMx en last'' child msg ret Mz Order Base K(proj1 Cells)Rest).
Qed.
Theorem Yd0g {F} (s t:state 64 F)parent kind msg ret:
mapped s ->FLOOKUP(globals s) (strlit "ev")=Some(ValWord parent) ->Yqb s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child rec,ret=ValWord child/\ FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\ YdS child/\Yj t child 112=panSem.Word msg.
Proof.
intros Map Ev Cont K Msg E.
destruct(YaXd s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(Yd0f entry u msg val Map eq_refl New)as(child& -> &Arena&Cells&Field).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YYc _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a ->memory z a=memory u a)).
{ apply(Yawi v z child parent kind msg ret Cv Arena(YaXb _ _ _ _(Cont:Yqb entry)New));try exact Ch;try exact Tail;
unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(Position&Keep).
destruct Position as(ptr&Cur&Gap);exists child,ptr;split;[exact Result|split;[exact Global|split;[exact Cur|split;[exact Gap|split;[exact Cells|]]]]].
change(memory z(child+n2w 112)%w=panSem.Word msg);rewrite Keep;[exact Field|rewrite Yq by(pose proof(proj1 Cells);lia);lia].
Qed.
End QaZX.

Module Q2a.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU Qaw QaZ Qnu Q0P QOF QQ Qdd Qag QcD QdY Qqg Qak Qap QaK QiS QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QTe QaG QY QiG QbD QdU QbF Q2W QX3.
Definition Yd0h {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->
word_locals keys s ->(w2n e<=w2n a/\ a=(e+n2w 136)%w) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma Yd0i {F} keys off rhs p:off<>n2w 136 ->scalar_field keys rhs ->@Yd0h F keys p ->
@Yd0h F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Store&Tail).
destruct(YtD _ _ _ _ Store)as(v&V).
destruct(YawW _ _ _ _ K Empty Field V)as(w& ->).
destruct(YbH _ _ _ _ _ _(Ybd s _ _ off Ptr)V Store)as(_&_&Other).
destruct(Ybj _ _ _ _ Store)as(L&G).
rewrite(Next u t fp e a ret(YQ _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold Ybh;rewrite G;exact Empty)
ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;rewrite(proj2 Sep);intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;congruence.
Qed.

Lemma Yd0j {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v:
k<>strlit "e" ->@YawR F f args ->@Yd0h F(k::keys)p ->
mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->
word_locals keys s ->(w2n e<=w2n a/\ a=(e+n2w 136)%w) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(lia)V L B)as(Au&Eu&Mem&w& ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in*.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YQ _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma Yd0k {F} keys k f args p:k<>strlit "e" ->@YawR F f args ->
@Yd0h F(k::keys)p ->@Yd0h F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
exact(Yd0j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma Yd0l {F} keys k f args p:k<>strlit "e" ->@YawR F f args ->
@Yd0h F(k::keys)p ->@Yd0h F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(Ymh c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
exact(Yd0j _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Definition Yd0m:=QX3.pointer_suffix 2 YcN6.
Definition Yd0n:=match Yd0m with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Theorem Yd0o {F}:@Yd0h F[strlit "msg"]Yd0n.
Proof.
do 2(apply Yd0i;[vm_compute;discriminate|cbn;auto 10|]).
apply(Yd0k _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawV F _)).
apply Yd0i;[vm_compute;discriminate|cbn;auto 10|].
apply(Yd0l _(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawV F _)).
do 4(apply Yd0i;[vm_compute;discriminate|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YK1 in Run;subst;reflexivity.
Qed.
Theorem Yd0p {F}:@YcN1 F 96 Yd0n.
Proof.
do 2(apply YcN2;[split;vm_compute;congruence|]).
apply(YcN4(strlit "acc_n")_ _ _ ltac:(discriminate) (@YawB F _)).
apply YcN2;[split;vm_compute;congruence|].
apply YcN5;[discriminate|].
do 4(apply YcN2;[split;vm_compute;congruence|]).
apply YcN3.
Qed.
End Q2a.

Module QcA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QFo Q2a QQ QY QaG Qak Qaw QgM Qap QdG QaK Qbz.
Import extra.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition account_snapshot:=match Yd0n with Seq _(Seq _ p)=>p|_=>Skip end.
Definition Yd0q:=match account_snapshot with DecCall _ _ _ _(Seq _ p)=>p|_=>Skip end.

Lemma Yd0r {F}(s:state 64 F)key msg off v:
Ya s key msg ->
eval s(panLang.Load One(QU.increment key(n2w off)))=Some v ->
v=ValWord(Yaa(memory s)msg off).
Proof.
intros M;cbn[eval];rewrite(Ybd _ _ _ _ M).
cbn[ValWord mem_load mem_load_f is_wf_shape];destruct(classical_dec _);[|discriminate].
destruct(memory s(msg+n2w off)%w)as[w]eqn:Read;intros[= <-];unfold Yaa;rewrite Read;reflexivity.
Qed.

Lemma Yd0s {F}(s:state 64 F)msg off v:
Ya s(strlit "msg")msg ->
eval s(panLang.Load One(source_slot off))=Some v ->
v=ValWord(Yaa(memory s)msg off).
Proof. apply Yd0r. Qed.

Lemma Yd0t {F}(s z:state 64 F)tab p ls sh ret:
code s=Yi ->
lookup_code(code s)(strlit "htab_count")[ValWord tab]=Some(p,(ls,sh)) ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return ret),z) ->
ret=ValWord(Yaa(memory s)tab 24) /\ memory z=memory s/\globals z=globals s/\memaddrs s(tab+n2w 24)%w.
Proof.
intros Code Lookup Run.
assert(Fn:FLOOKUP Yi(strlit "htab_count")=Some([(strlit "t",One)],(Yh guestFn_htab_count,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite Code,Fn in Lookup;destruct(_&&_)%bool in Lookup;[|discriminate Lookup];injection Lookup as<- <- <-.
change(Yh guestFn_htab_count)with(panLang.Return(Yez 24))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[set_locals ?ls(dec_clock s)]=>set(entry:=set_locals ls(dec_clock s))in Run end.
assert(T:Ya entry(strlit "t")tab)by reflexivity.
lazymatch type of Run with context[eval ?en ?x]=>destruct(eval en x)as[v|]eqn:V in Run end;[|discriminate Run].
assert(Accessible:memaddrs s(tab+n2w 24)%w).
{ destruct(classical_dec(memaddrs s(tab+n2w 24)%w))as[Yes|No];[exact Yes|].
pose proof(Yayr entry _ _(Ybd entry _ _(n2w 24)T)No)as Absent.
change(eval entry(Yez 24)=None)in Absent;change(eval entry(Yez 24)=Some v)in V;congruence. }
pose proof(Yd0r entry _ tab 24 v T V)as Value;subst v.
destruct(_<=?_)in Run;[|discriminate Run];injection Run as<- <-;repeat split;assumption||reflexivity.
Qed.

Theorem Yd0u {F}(s t:state 64 F)e msg ret:
mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) ->
memaddrs s(Yaa(memory s)msg 152+n2w 24)%w/\exists u last:state 64 F,Yj u e 264=panSem.Word(Yaa(memory s)(Yaa(memory s)msg 152)24) /\
(forall a,a<>(e+n2w 264)%w ->memory u a=memory s a) /\
mapped u/\globals u=globals s/\Ya u(strlit "msg")msg/\Ya u(strlit "e")e/\
evaluate(Yd0q,u)=(Some(panSem.Return ret),last) /\ memory t=memory last.
Proof.
intros Map E M Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&mid&last&Args&Look&Count&Next& ->).
change(extra.OPT_MMAP(eval s)[panLang.Load One(source_slot 152)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 152)))as[val|]eqn:Read;[|discriminate].
injection Args as<-;rewrite(Yd0s s msg _ _ M Read)in Look.
destruct(Yd0t s mid _ _ _ _ v(proj1 Map)Look Count)as(-> &Mem&G&Dom).
destruct(YcO _ _ _ _ _ _ Next)as(u&Write&Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:Ya entry(strlit "e")e)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ Ptr) (eq_refl:eval entry(Var Local(strlit "acc_n"))=Some(ValWord _))Write)as(_&Field&Keep).
destruct(Ybj _ _ _ _ Write)as(L&Gu).
split;[exact Dom|exists u,last];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[apply(YQ _ _ _ _ Write);exact(YQ _ _ _ _ Count Map)|].
split;[exact(eq_trans Gu G)|].
split;[unfold Ya;rewrite L;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact M|].
split;[unfold Ya;rewrite L;exact Ptr|auto].
Qed.

Import Qfu Qay QcZ.
Definition Yd0v:=match Yd0q with Seq _(Seq _ q)=>q|_=>Skip end.
Theorem Yd0w {F}(s t:state 64 F)e msg ret:
mapped s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
evaluate(Yd0q,s)=(Some(panSem.Return ret),t) ->
memaddrs s(Yaa(memory s)msg 160+n2w 24)%w/\exists u,Yj u e 272=panSem.Word(Yaa(memory s)(Yaa(memory s)msg 160)24) /\
(forall a,a<>(e+n2w 272)%w ->memory u a=memory s a) /\
Ya u(strlit "e")e/\globals u=globals s/\
evaluate(Yd0v,u)=(Some(panSem.Return ret),t).
Proof.
intros Map E M Run.
lazymatch type of Run with _=>change(Yd0q)with
(Seq(Call(Some(Some(Local,strlit "acc_n"),None))(strlit "htab_count")[panLang.Load One(source_slot 160)])
(Seq(Store(YavA 272)(Var Local(strlit "acc_n")))Yd0v))in Run end.
lazymatch type of Run with evaluate(Seq ?p ?q,s)=_=>destruct(Ydq p q s t ret(Ymh p eq_refl)Run)as(v&Call&Next)end.
destruct(Yq6 _ _ _ _ _ Call)as(vs&b&ls&sh&w&mid&Args&Look&Count& ->).
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 160)))as[val|]eqn:Read;[|discriminate].
injection Args as<-;rewrite(Yd0s s msg _ _ M Read)in Look.
destruct(Yd0t s mid _ _ _ _ w(proj1 Map)Look Count)as(-> &Mem&G&Dom).
destruct(YcO _ _ _ _ _ _ Next)as(u&Write&Tail).
lazymatch type of Write with evaluate(_,?en)=_=>set(entry:=en)in Write end.
assert(Ptr:Ya entry(strlit "e")e)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact E).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ Ptr) (eq_refl:eval entry(Var Local(strlit "acc_n"))=Some(ValWord _))Write)as(_&Field&Keep).
destruct(Ybj _ _ _ _ Write)as(L&G').
split;[exact Dom|exists u];split;[exact Field|split;[intros a Apart;rewrite(Keep a Apart);exact(f_equal(fun m=>m a)Mem)|]].
split;[unfold Ya;rewrite L;exact Ptr|split;[exact(eq_trans G' G)|exact Tail]].
Qed.

Import QbF QiS.
Lemma Yd0x {F}(s t:state 64 F)e off rhs:
Ya s(strlit "e")e ->Ybh s ->scalar_field[]rhs ->
evaluate(Store(YavA off)rhs,s)=(None,t) ->
Ya t(strlit "e")e/\ Ybh t/\
(forall x,x<>(e+n2w off)%w ->memory t x=memory s x).
Proof.
intros E Empty Scalar Put.
destruct(YtD _ _ _ _ Put)as(v&V).
destruct(YawW[]s rhs v ltac:(intros k Bad;inversion Bad)Empty Scalar V)as(w& ->).
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ E)V Put)as(_&_&Keep).
destruct(Ybj _ _ _ _ Put)as(L&G).
split;[unfold Ya;rewrite L;exact E|split;[unfold Ybh;rewrite G;exact Empty|exact Keep]].
Qed.
Lemma Yd0y {F}(s t:state 64 F)e a ret:
Ya s(strlit "e")e ->Ybh s ->
a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->
evaluate(Yd0v,s)=(Some(panSem.Return ret),t) ->memory t a=memory s a.
Proof.
intros E Empty A B C Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&P&R).
destruct(Yd0x _ _ e 120(Var Global(strlit "evm_empty"))E Empty eq_refl P)as(Eu&Hu&Ku).
destruct(YcO _ _ _ _ _ _ R)as(v&Q&T).
destruct(Yd0x _ _ e 144(Var Global(strlit "evm_empty"))Eu Hu eq_refl Q)as(Ev&Hv&Kv).
destruct(YcO _ _ _ _ _ _ T)as(z&W&End).
destruct(Yd0x _ _ e 216(panLang.Const(n2w 0))Ev Hv Logic.I W)as(_&_&Kz).
apply YK1 in End;subst t;change(memory z a=memory s a);rewrite Kz,Kv,Ku by assumption;reflexivity.
Qed.

Import QjK.
Theorem Yd0z {F}(s t:state 64 F)e msg ret:
mapped s ->Ybh s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
(msg+n2w 160)%w<>(e+n2w 264)%w ->
(Yaa(memory s)msg 160+n2w 24)%w<>(e+n2w 264)%w ->
evaluate(account_snapshot,s)=(Some(panSem.Return ret),t) ->
(forall i,i=152 \/i=160 ->memaddrs t(Yaa(memory s)msg i+n2w 24)%w) /\
Yj t e 264=panSem.Word(Yaa(memory s)(Yaa(memory s)msg 152)24) /\
Yj t e 272=panSem.Word(Yaa(memory s)(Yaa(memory s)msg 160)24) /\
(forall a,a<>(e+n2w 264)%w ->a<>(e+n2w 272)%w ->a<>(e+n2w 120)%w ->
a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory s a).
Proof.
intros Map Empty E Msg Sm St Run.
destruct(Yd0u s t e msg ret Map E Msg Run)
as(D1&u&last&Acc&K1&Mu&Gu&Ms&Eu&R1&Mem).
destruct(Yd0w u last e msg ret Mu Eu Ms R1)
as(D2&v&Stor&K2&Ev&Gv&R2).
assert(EmptyV:Ybh v)by(unfold Ybh in*;rewrite Gv,Gu;exact Empty).
assert(Final:forall a,a<>(e+n2w 120)%w ->a<>(e+n2w 144)%w ->a<>(e+n2w 216)%w ->memory t a=memory v a).
{ intros a X Y Z;rewrite Mem;exact(Yd0y v last e a ret Ev EmptyV X Y Z R2). }
assert(Handle:Yaa(memory u)msg 160=Yaa(memory s)msg 160)by(unfold Yaa;rewrite K1 by exact Sm;reflexivity).
split.
{ intros i[->| ->];[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D1|].
rewrite<-Handle;change(memaddrs t((Yaa(memory u)msg 160)+n2w 24)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Run)),(proj2 Map);rewrite(proj2 Mu)in D2;exact D2. }
unfold Yj in*;split.
- rewrite Final,K2 by frame_offsets;exact Acc.
- split;[rewrite Final by frame_offsets|intros a A B C D H;rewrite Final,K2,K1 by assumption;reflexivity].
rewrite Handle in Stor;rewrite Stor;unfold Yaa at 1;rewrite K1 by exact St;reflexivity.
Qed.

Import QaO.
Definition Yd10(e a:word 64):=forall off,List.In off[168;176;264;272;120;144;216] ->
a<>(e+n2w off)%w.
Lemma Yd11 {F}(s t:state 64 F)e msg dst src:
Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
evaluate(Store(YavA dst)(panLang.Load One(source_slot src)),s)=(None,t) ->
Yj t e dst=panSem.Word(Yaa(memory s)msg src) /\
(forall a,a<>(e+n2w dst)%w ->memory t a=memory s a).
Proof.
intros E Msg Run;destruct(YtD _ _ _ _ Run)as(v&V).
rewrite(Yd0s s msg src v Msg V)in V.
destruct(YbH _ _ _ _ _ _(Ybd _ _ _ _ E)V Run)as(_&Eq&Keep);auto.
Qed.
Lemma Ybp {F}(s:state 64 F)tab off:Yj s tab off=panSem.Word(Yaa(memory s)tab off).
Proof. unfold Yaa,Yj;destruct(memory s _);reflexivity. Qed.
Definition Yd12 {F}(s:state 64 F)msg(t:state 64 F)e:=
Yaa(memory t)e 168=Yaa(memory s)msg 152/\
Yaa(memory t)e 176=Yaa(memory s)msg 160.
Theorem Yd13 {F}(s t:state 64 F)e msg ret:
mapped s ->Ybh s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
(forall i,i=152 \/i=160 ->
Yd10 e(msg+n2w i)%w/\
Yd10 e(Yaa(memory s)msg i+n2w 24)%w) ->
evaluate(Yd0n,s)=(Some(panSem.Return ret),t) ->
(forall frame:heap_assertion,(forall a,cells frame a ->Yd10 e a) ->holds frame(memory s) ->holds frame(memory t)) /\
Yd12 s msg t e/\ YPI t e 168 264/\ YPI t e 176 272.
Proof.
intros Map Empty E Msg Sep Run;pose proof Run as Whole.
change Yd0n with
(Seq(Store(YavA 168)(panLang.Load One(source_slot 152)))
(Seq(Store(YavA 176)(panLang.Load One(source_slot 160)))account_snapshot))in Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&U&R).
destruct(YcO _ _ _ _ _ _ R)as(v&V&Tail).
destruct(Ybj _ _ _ _ U)as(Lu&Gu).
destruct(Ybj _ _ _ _ V)as(Lv&Gv).
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite Lu;exact E).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite Lu;exact Msg).
destruct(Yd11 s u e msg 168 152 E Msg U)as(A&K1).
destruct(Yd11 u v e msg 176 160 Eu Mu V)as(B&K2).
assert(Pre:forall a,Yd10 e a ->memory v a=memory s a).
{ intros a Out;rewrite K2,K1;[reflexivity|apply Out;cbn;tauto|apply Out;cbn;tauto]. }
assert(Msv:forall i,i=152 \/i=160 ->Yaa(memory v)msg i=Yaa(memory s)msg i).
{ intros i I;unfold Yaa;rewrite Pre by exact(proj1(Sep i I));reflexivity. }
assert(S160:=Sep 160(or_intror eq_refl)).
assert(Ev:Ya v(strlit "e")e)by(unfold Ya;rewrite Lv;exact Eu).
assert(Mv:Ya v(strlit "msg")msg)by(unfold Ya;rewrite Lv;exact Mu).
assert(SM:Yaa(memory u)msg 160=Yaa(memory s)msg 160).
{ unfold Yaa;rewrite K1 by(apply(proj1 S160);cbn;tauto);reflexivity. }
rewrite SM in B.
destruct(Yd0z v t e msg ret(YQ _ _ _ _ V(YQ _ _ _ _ U Map))
ltac:(unfold Ybh;rewrite Gv,Gu;exact Empty)Ev Mv
ltac:(apply(proj1 S160);cbn;tauto)
ltac:(rewrite Msv by auto;apply(proj2 S160);cbn;tauto)Tail)as(Accessible&C&D&Keep).
rewrite !Msv in C,D by auto.
assert(Final:forall i,i=152 \/i=160 ->
Yaa(memory t)(Yaa(memory s)msg i)24=Yaa(memory v)(Yaa(memory s)msg i)24).
{ intros i I;pose proof(proj2(Sep i I))as Off;unfold Yaa at 1 3;rewrite Keep by(apply Off;cbn;tauto);reflexivity. }
assert(Dom:forall i,i=152 \/i=160 ->memaddrs t(Yaa(memory s)msg i+n2w 24)%w).
{ intros i I;rewrite<-(Msv i I);exact(Accessible i I). }
split.
{ intros frame SepF;apply(holds_local frame(memory s)(memory t));intros a Cell;pose proof(SepF a Cell)as Out.
rewrite Keep by(apply Out;cbn;tauto);apply Pre;exact Out. }
split.
{ unfold Yd12;split;unfold Yaa at 1.
- rewrite Keep,K2 by frame_offsets;unfold Yj in A;rewrite A;reflexivity.
- rewrite Keep by frame_offsets;unfold Yj in B;rewrite B;reflexivity. }
split.
- exists(Yaa(memory s)msg 152),(Yaa(memory v)(Yaa(memory s)msg 152)24),(Yaa(memory t)(Yaa(memory s)msg 152)24).
split;[unfold Yj;rewrite Keep,K2 by frame_offsets;exact A|split;[exact C|]].
split;[apply Ybp|split;[apply Dom;auto|rewrite Final by auto;lia]].
- exists(Yaa(memory s)msg 160),(Yaa(memory v)(Yaa(memory s)msg 160)24),(Yaa(memory t)(Yaa(memory s)msg 160)24).
split;[unfold Yj;rewrite Keep by frame_offsets;exact B|split;[exact D|]].
split;[apply Ybp|split;[apply Dom;auto|rewrite Final by auto;lia]].
Qed.

Lemma Yd14 {F}(s t:state 64 F)e msg ret:
mapped s ->Ybh s ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
evaluate(Yd0n,s)=(Some(panSem.Return ret),t) ->
forall a,Yd10 e a ->memory t a=memory s a.
Proof.
intros Map Empty E Msg Run a Out.
destruct(YcO _ _ _ _ _ _ Run)as(u&First&Rest).
destruct(YcO _ _ _ _ _ _ Rest)as(v&Second&Tail).
destruct(Ybj _ _ _ _ First)as(L&G).
destruct(Ybj _ _ _ _ Second)as(L' &G').
assert(Eu:Ya u(strlit "e")e)by(unfold Ya;rewrite L;exact E).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite L;exact Msg).
destruct(Yd11 s u e msg 168 152 E Msg First)as(_&K1).
destruct(Yd11 u v e msg 176 160 Eu Mu Second)as(_&K2).
destruct(Yd0u v t e msg ret(YQ _ _ _ _ Second(YQ _ _ _ _ First Map))
ltac:(unfold Ya;rewrite L';exact Eu)ltac:(unfold Ya;rewrite L';exact Mu)Tail)
as(_&q&last&_&K3&Mq&Gq&Mmsg&Eq&Body&End).
destruct(Yd0w q last e msg ret Mq Eq Mmsg Body)as(_&z&_&K4&Ez&Gz&Done).
assert(EmptyZ:Ybh z)by(unfold Ybh;rewrite Gz,Gq,G',G;exact Empty).
rewrite End,(Yd0y z last e a ret Ez EmptyZ),K4,K3,K2,K1 by(exact Done|| (apply Out;cbn;tauto));reflexivity.
Qed.
End QcA.

Module QaZY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU QaZ Qak Qaw Qig Qay QbD QdU Qdt Qgw QcK QY Qbm.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsK QoV QaP QcZ QkY QaK QaG QjK Qt6 Qe5 QiS Qap Qa6 Qzt QeY Qvk.
Import MessageFields Qim QZ QaD.
Import alignment.
Import QNk Qll QFo QvU Qa5u Qa5r Qa5t.
Definition after_bitmap:=match Y0u with DecCall _ _ _ _(Seq _ tail)=>tail|_=>panLang.Skip end.
Import QQ.
Theorem Yd15 {F} (s t:state 64 F)e msg fp sp len gas bank ret:
code s=Yi ->Ya s(strlit "e")e ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord fp) ->
FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n e ->w2n e+280<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s e 64=panSem.Word gas ->Yj s e 72=panSem.Word bank ->
evaluate(Y0u,s)=(Some(panSem.Return ret),t) ->
exists(u last:state 64 F)bm,(forall a,w2n a<w2n fp ->memory u a=memory s a) /\Yj u e 64=panSem.Word gas/\ Yj u e 72=panSem.Word bank/\
Yj u e 80=panSem.Word bm/\ Ya u(strlit "e")e/\ Ya u(strlit "msg")msg/\
w2n fp<=w2n bm/\ w2n bm+YM6 len<=w2n sp/\
globals u=globals s|+ (strlit "scratch_ptr",ValWord bm) /\
(mapped s ->mapped u) /\ memory t=memory last/\ globals t=globals last/\ evaluate(after_bitmap,u)=(Some(panSem.Return ret),last).
Proof.
intros C De Sr Fp Sp Order Below Room Len Fit G B E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&last&Args&L&Call&Tail& ->).
change(extra.OPT_MMAP(eval s) [panLang.Load One(source_slot 112);panLang.Load One(source_slot 120)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(panLang.Load One(source_slot 112)))as[codeval|]in Args;try discriminate Args.
cbn[eval]in Args;unfold source_slot in Args;rewrite(Ybd s _ _(n2w 120)Sr)in Args;cbn[ValWord mem_load mem_load_f is_wf_shape]in Args.
destruct(classical_dec _)as[Accessible|]in Args;try discriminate Args;unfold Yj in Len;rewrite Len in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "compute_jumpdests")=Some([(strlit "code",One);(strlit "n",One)],(Yh guestFn_compute_jumpdests,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(Y2z entry z len fp sp rv C ltac:(reflexivity)Fit Fp Sp Order Call)
as(bm& -> &Low&Size&Gl&Mem).
lazymatch type of Tail with evaluate(_,?st)=_=>set(next:=st)in Tail end.
assert(Ptrs:Ya next(strlit "e")e/\ Ya next(strlit "msg")msg/\ Ya next(strlit "jd")bm)
by(unfold next,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat split;auto).
destruct Ptrs as[En[Mn Jd]];destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbH next u _(local_arg "jd")_ bm(Ybd next _ _(n2w 80)En)Jd Put)as(_&New&Other).
destruct(Ybj _ _ _ _ Put)as(Lu&Gu).
assert(Transfer:forall i,i<80 ->Yj u e i=Yj s e i).
{ intros i Small;unfold Yj;rewrite Other;[change(memory z(e+n2w i)%w=memory s(e+n2w i)%w);apply Mem;right;rewrite Yq by lia;lia|].
intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by lia;lia. }
assert(MapU:mapped s ->mapped u)by(intro Map;apply(YQ _ _ _ _ Put);exact(YQ _ _ _ _ Call Map)).
assert(Far:forall a,w2n a<w2n fp ->memory u a=memory s a).
{ intros a Above;rewrite Other;[change(memory z a=memory s a);apply Mem;left;lia|intro Eq;subst a;rewrite Yq in Above by lia;lia]. }
exists u,last,bm;repeat first[assumption|reflexivity|split];try solve[unfold Ya;rewrite Lu;assumption].
- rewrite Transfer by lia;exact G.
- rewrite Transfer by lia;exact B.
- rewrite Gu;exact Gl.
Qed.
End QaZY.

Module QaZZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import asm.
Import panLang.
Import QT QN QU Qaw QaZ Qnu Q0P QOF QQ Qdd Qag QcD QdY Qqg Qak Qap QaK QiS QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QZ QTe QaG QY QiG QbD QdU QbF.
Definition Yd16 {F} f args:=forall(s t:state 64 F)vs pc ls sh fp e a v,
mapped s ->scratch_below s fp e ->Ybh s ->w2n a<w2n fp ->
extra.OPT_MMAP(eval s)args=Some vs ->lookup_code(code s)f vs=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
scratch_below t fp e/\Ybh t/\memory t a=memory s a/\exists w,v=ValWord w.
Lemma Yd17 {F} (s t:state 64 F)fp sp e bytes a v:
w2n sp<=w2n e ->w2n a<w2n fp ->Yavw s t fp sp bytes v ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->Ybh s ->
scratch_below t fp e/\Ybh t/\memory t a=memory s a/\exists w,v=ValWord w.
Proof.
intros Below Above Post Fp(w&Empty);destruct Post as(base&low&R&Order&Alloc&End&Gl&Same).
split;[exists low;rewrite Gl,!FLOOKUP_UPDATE;repeat split;auto;lia|].
split;[exists w;rewrite Gl,FLOOKUP_UPDATE;exact Empty|split;[apply Same;left;lia|exists base;exact R]].
Qed.
Lemma Yd18 {F} : @Yd16 F(strlit "lst_new_scratch") [panLang.Const(n2w 8);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp&Fp&Sp&Order&Below)Empty Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "lst_new_scratch")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(Yd17 entry t fp sp e 24 a ret Below Hi
(Yavy entry t fp sp(n2w 4)ret(proj1 M)eq_refl Fp Sp Order B)Fp Empty).
Qed.
Lemma Yd19 {F} : @Yd16 F(strlit "htab_new_scratch") [panLang.Const(n2w 20);panLang.Const(n2w 4)].
Proof.
intros s t vs pc ls sh fp e a ret M(sp&Fp&Sp&Order&Below)Empty Hi[= <-]L B.
assert(Fn:FLOOKUP Yi(strlit "htab_new_scratch")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new_scratch,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of B with evaluate(_,?st)=_=>set(entry:=st)in B end.
exact(Yd17 entry t fp sp e 88 a ret Below Hi
(Yaw1 entry t fp sp(n2w 20) (n2w 4)ret(proj1 M)eq_refl eq_refl Fp Sp Order B)Fp Empty).
Qed.

Lemma Yd1A {F} args:@Yd16 F(strlit "htab_count")args.
Proof.
intros s t vs pc ls sh fp e a v M A Empty Hi Args Lookup Run.
assert(D:FLOOKUP Yi(strlit "htab_count")=Some([(strlit "t",One)],(Yh guestFn_htab_count,One)))by(vm_compute;reflexivity).
pose proof(Lookup)as L;unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(YtR _ _ _ _ Run)as R;destruct(YQU _ _ _ R)as([w] & ->).
rewrite evaluate_eqn in Run;cbn[Yh guestFn_htab_count body evaluate_body]in Run;cbv[Yh guestFn_htab_count body]in R;rewrite R in Run.
destruct(_<=?_)in Run;[injection Run as<-|discriminate Run].
split;[exact A|split;[exact Empty|split;[reflexivity|exists w;reflexivity]]].
Qed.
Definition Yd1B {F} keys(p:prog 64):=forall(s t:state 64 F)fp e a ret,
mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->
word_locals keys s ->(w2n e+280<=dimword 64/\w2n a<w2n fp) ->evaluate(p,s)=(Some(panSem.Return ret),t) ->
memory t a=memory s a.
Lemma Yd1C {F} keys off rhs p:w2n off<280 ->scalar_field keys rhs ->@Yd1B F keys p ->
@Yd1B F keys(Seq(Store(QU.increment(strlit "e")off)rhs)p).
Proof.
intros Off Field Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Store&Tail).
destruct(YtD _ _ _ _ Store)as(v&V).
destruct(YawW _ _ _ _ K Empty Field V)as(w& ->).
destruct(YbH _ _ _ _ _ _(Ybd s _ _ off Ptr)V Store)as(_&_&Other).
destruct(Ybj _ _ _ _ Store)as(L&G).
rewrite(Next u t fp e a ret(YQ _ _ _ _ Store M)
ltac:(unfold scratch_below;rewrite G;exact Ar)ltac:(unfold Ybh;rewrite G;exact Empty)
ltac:(unfold Ya;rewrite L;exact Ptr)ltac:(unfold word_locals,Ya;rewrite L;exact K)Sep Tail).
apply Other;intro Eq;subst a;destruct Ar as(sp&_&_&Ord&Below);destruct Sep as(Room&Sep);unfold word_add in Sep;rewrite w2n_n2w in Sep;rewrite N.mod_small in Sep by lia;lia.
Qed.

Lemma Yd1D {F} keys k f args p(s u last:state 64 F)vs pc ls sh fp e a ret v:
k<>strlit "e" ->@Yd16 F f args ->@Yd1B F(k::keys)p ->
mapped s ->scratch_below s fp e ->Ybh s ->Ya s(strlit "e")e ->
word_locals keys s ->(w2n e+280<=dimword 64/\w2n a<w2n fp) ->extra.OPT_MMAP(eval s)args=Some vs ->
lookup_code(code s)f vs=Some(pc,(ls,sh)) ->evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(p,set_var k v(set_locals(locals s)u))=(Some(panSem.Return ret),last) ->memory last a=memory s a.
Proof.
intros Diff Call Next M Ar Empty Ptr K Sep V L B Tail.
destruct(Call s u vs pc ls sh fp e a v M Ar Empty ltac:(tauto)V L B)as(Au&Eu&Mem&w& ->).
set(st:=set_var k(ValWord w)(set_locals(locals s)u))in*.
assert(Ke:Ya st(strlit "e")e)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||exact Ptr).
assert(Kw:word_locals(k::keys)st).
{ intros key H;unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|D];[exists w;reflexivity|destruct H as[Eq|In];[congruence|exact(K key In)]]. }
exact(eq_trans(Next st last fp e a ret(YQ _ _ _ _ B M)Au Eu Ke Kw Sep Tail)Mem).
Qed.
Lemma Yd1E {F} keys k f args p:k<>strlit "e" ->@Yd16 F f args ->
@Yd1B F(k::keys)p ->@Yd1B F keys(DecCall k One f args p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&u&last&V&L&B&Tail& ->).
exact(Yd1D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Tail).
Qed.
Lemma Yd1F {F} keys k f args p:k<>strlit "e" ->@Yd16 F f args ->
@Yd1B F(k::keys)p ->@Yd1B F keys(Seq(Call(Some(Some(Local,k),None))f args)p).
Proof.
intros Diff Call Next s t fp e a ret M Ar Empty Ptr K Sep Run.
set(c:=panLang.Call(Some(Some(Local,k),None))f args:prog 64)in*.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(c,s))as[[r|]u]eqn:A;[injection Run as -> ->;exfalso;exact(Ymh c eq_refl _ _ _ A)|].
unfold c in A;rewrite evaluate_eqn in A;cbn[evaluate_body]in A.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:V in A;[|discriminate A].
destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L in A;[|discriminate A].
destruct(clock s=?0)in A;[discriminate A|];rewrite fix_clock_evaluate in A.
destruct(evaluate(pc,set_locals ls(dec_clock s)))as[[r|]mid]eqn:B in A;try destruct r;try discriminate A.
destruct(negb _)in A;[discriminate A|];destruct(is_valid_value _ _ _ _)in A;[injection A as<-|discriminate A].
exact(Yd1D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Diff Call Next M Ar Empty Ptr K Sep V L B Run).
Qed.
Theorem Yd1G {F}:@Yd1B F[strlit "msg"]after_bitmap.
Proof.
apply(Yd1E _(strlit "logs")_ _ _ ltac:(discriminate) (@Yd18 F)).
do 3(apply Yd1C;[vm_compute;reflexivity|cbn;auto 10|]).
apply(Yd1E _(strlit "del")_ _ _ ltac:(discriminate) (@Yd19 F)).
do 3(apply Yd1C;[vm_compute;reflexivity|cbn;auto 10|]).
apply(Yd1E _(strlit "acc_n")_ _ _ ltac:(discriminate) (@Yd1A F _)).
apply Yd1C;[vm_compute;reflexivity|cbn;auto|].
apply(Yd1F _(strlit "acc_n")_ _ _ ltac:(discriminate) (@Yd1A F _)).
do 4(apply Yd1C;[vm_compute;reflexivity|cbn;auto 10|]).
intros s t fp e a ret M Ar Empty Ptr K Sep Run;apply YK1 in Run;subst;reflexivity.
Qed.
End QaZZ.

Module QaZa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import asm.
Import panLang.
Import QT QN QU QY QTe Q0P Qnu QQ QZ Qap Qk4 QFo.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa5v QbF QX0 QaZY QaZZ Qav QaAB QbK.
Theorem Yd1H {F} (s t:state 64 F)msg fp sp len gas bank ret:
mapped s ->Y8 s ->Ybh s ->Ya s(strlit "msg")msg ->
FLOOKUP(globals s)YAf=Some(ValWord fp) ->FLOOKUP(globals s)scratch_key=Some(ValWord sp) ->
w2n fp<=w2n sp ->(w2n msg+176<=w2n fp \/w2n sp<=w2n msg) ->w2n msg+176<=dimword 64 ->
Yj s msg 120=panSem.Word len ->w2n len+63<dimword 64 ->
Yj s msg 40=panSem.Word gas ->Yj s msg 48=panSem.Word bank ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros Map Arena Empty Msg Fp Sp Ord Sep Room Len Fit G B E.
pose proof(YbQo s t _ Map Arena E Logic.I)as Final.
destruct Arena as(h0&f0&s0& (_&F0&_) & (_&_&Floor0&_)).
change(FLOOKUP(globals s)YAf=Some(ValWord f0))in F0;rewrite Fp in F0;injection F0 as<-.
destruct Final as(h1&f1&s1& (_&F1&_) & (_&_&Floor1&_)).
destruct(YawO s t msg fp sp gas bank ret(proj1 Map)Msg Fp Sp Ord Sep Room G B E)
as(u&last&e&Key&R&LowFrame&Gap&Eu&Mu&Gas&Bank&Mt&Gt&MapU& (lo&hi&Low&High&Order&Below) &Far&Run).
assert(Lu:Yj u msg 120=panSem.Word len)by(unfold Yj;rewrite Far by(rewrite Yq by lia;lia);exact Len).
destruct(Yawd u last e msg lo hi len gas bank ret(MapU Map)Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia)Lu Fit Gas Bank Run)as(_&_&_&_&spare&LastFloor&_).
change(FLOOKUP(globals last)(strlit "frame_mem_ptr")=Some(ValWord lo))in LastFloor.
rewrite Gt,LastFloor in F1;injection F1 as<-.
destruct(Yd15 u last e msg lo hi len gas bank ret(proj1(MapU Map))Eu Mu Low High Order Below ltac:(pose proof(w2n_lt sp);lia)Lu Fit Gas Bank Run)
as(v&endstate&bm&Far' &_&_&_&Ev&Mv&Base&Size&Globals&MapV&Mt' &_&Tail).
assert(Ar:scratch_below v lo e)by(exists bm;rewrite Globals,!FLOOKUP_UPDATE;repeat split;try reflexivity;try exact Low;lia).
assert(EmptyV:Ybh v)by(unfold Ybh;rewrite Globals,FLOOKUP_UPDATE,Key;exact Empty).
assert(K:word_locals[strlit "msg"]v)by(intros k[<-|[]];exists msg;exact Mv).
intros a Above;rewrite Mt,Mt',(Yd1G v endstate lo e a ret(MapV(MapU Map))Ar EmptyV Ev K ltac:(pose proof(w2n_lt sp);lia)Tail),Far',Far by lia;reflexivity.
Qed.
End QaZa.

Module QjP.
Import Base Classical.
Import words.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QaN QJ Qag Qac.
Open Scope N_scope.
Local Opaque evaluate.
Lemma YjO {F} mark target(u:state 64 F)p s:
caller_path mark target u p s ->forall r last,evaluate(target,u)=(r,last) ->
exists t,evaluate(p,s)=(r,t) /\Yl t=Yl last.
Proof.
induction 1;intros result last End.
- eauto.
- destruct(IHcaller_path _ _ End)as(t&Tail&Mem).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite H0;destruct(bool_decide _)eqn:S;
[unfold set_var,upd_locals in Tail;rewrite Tail;eexists;split;[reflexivity|exact Mem]|match type of S with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end].
- destruct(IHcaller_path _ _ End)as(t&Tail&Mem).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,H0,Tail;eauto.
- destruct(IHcaller_path _ _ End)as(t&Tail&Mem).
destruct H0 as(vs&Args&Look&Cl).
rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look.
destruct(clock s=?0)eqn:C;[apply N.eqb_eq in C;contradiction|];rewrite fix_clock_evaluate,H1.
destruct(_&&_)%bool eqn:Shapes.
+lazymatch goal with|- context[evaluate(q,?st)] =>change(evaluate(q,st)=(result,t))in Tail end;rewrite Tail;eexists;split;[reflexivity|exact Mem].
+apply Bool.andb_false_iff in Shapes;destruct Shapes as[Bad|Bad];match type of Bad with bool_decide ?P=false=>assert(Q:bool_decide P=true)by(apply bool_decide_spec;congruence);congruence end.
Qed.
End QjP.

Module QC4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QFo Q2a QcA QgM QQ QaN QJ Qac QjP Qap Qak QbI QG Qab QaO Qbz Qaj Qow.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition access_publication_mark(p:prog 64):=match p with
|Seq(Store a _)_=>match Yyi(strlit "e")a with Some n=>n=?168|None=>false end|_=>false end.
Example frame_new_publication_path:
prefix_target access_publication_mark[strlit "msg"](Yh guestFn_frame_new)=Some Yd0n.
Proof. vm_compute;reflexivity. Qed.
Lemma Yd1I {F}(s t:state 64 F)ret:
evaluate(Yd0n,s)=(Some(panSem.Return ret),t) ->
exists child,Ya s(strlit "e")child/\ret=ValWord child.
Proof.
intro Run;destruct(YcO _ _ _ _ _ _ Run)as(u&Put&_).
change(evaluate(Store(YavA 168)(panLang.Load One(source_slot 152)),s)=(None,u))in Put.
rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put.
unfold YavA,QU.increment in Put;cbn[eval extra.OPT_MMAP]in Put.
destruct(FLOOKUP(locals s)(strlit "e"))as[[[child]| | ]|]eqn:E;try discriminate Put.
exists child;split;[exact E|exact(YYc(strlit "e")Yd0n eq_refl s t child ret E Run)].
Qed.

Local Transparent Yi.
Theorem Yd1J input ctxt s0 k s t msg ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_frame_new)s ->
Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
exists u child,reached QG.entry_call start Yd0n u/\ret=ValWord child/\
Ya u(strlit "e")child/\Ya u(strlit "msg")msg/\
(forall a,Yd10 child a ->memory t a=memory u a) /\
((forall i,i=152 \/i=160 ->Yd10 child(msg+n2w i)%w/\
Yd10 child(Yaa(memory u)msg i+n2w 24)%w) ->
(forall frame:heap_assertion,(forall a,cells frame a ->Yd10 child a) ->holds frame(memory u) ->holds frame(memory t)) /\
Yd12 u msg t child/\YPI t child 168 264/\ YPI t child 176 272).
Proof.
intros D start Site Msg Whole.
destruct(YgF _ _ _ _ frame_new_publication_path _ _ _ _ _ Site Whole)
as(u&last&Path&At&Slots&Run).
destruct(Yd1I u last ret Run)as(e&E&Ret).
assert(Mu:Ya u(strlit "msg")msg)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Msg).
exists u,e;split;[exact At|split;[exact Ret|split;[exact E|split;[exact Mu|]]]].
assert(Code:code s0=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact Code|exact(YR guestAst _ s0 D)]).
pose proof(YeE input ctxt s0 k _ _ u(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
destruct(YjO _ _ _ _ _ Path _ _ Run)as(z&End&Same);rewrite Whole in End;injection End as<-.
assert(Mem:memory t=memory last)by exact(f_equal(@memory 64 _)Same).
assert(Dom:memaddrs t=memaddrs last)by exact(f_equal(@memaddrs 64 _)Same).
split;[rewrite Mem;exact(Yd14 u last e msg ret(path_mapped _ _ _ _ Map At)Empty E Mu Run)|].
intro Sep.
destruct(Yd13 u last e msg ret(path_mapped _ _ _ _ Map At)Empty E Mu Sep Run)as(Frame&Handles&A&B).
split;[rewrite Mem;exact Frame|split;[unfold Yd12 in*;rewrite Mem;exact Handles|split;apply(YaXi last t);assumption]].
Qed.

Import Parameters.
Import QZ Qav Qaf QX0 QY.
Lemma Yd1K e a:w2n e+280<=dimword 64 ->
(w2n a<w2n e \/w2n e+280<=w2n a) ->Yd10 e a.
Proof.
intros Room Sep off I Eq;subst a.
assert(Small:off<280)by(cbn in I;intuition lia).
rewrite(Yq e off ltac:(lia))in Sep;lia.
Qed.

Theorem Yd1L input ctxt s0 k s t msg ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_new)s ->
Ya s(strlit "msg")msg ->YaL s hp fp sp ->YbI hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->
evaluate(Yh guestFn_frame_new,s)=(Some(panSem.Return ret),t) ->
w2n(Yaa(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(Yaa(memory s)msg i)+32<=scratchStart) ->
exists child,ret=ValWord child/\Yd12 s msg t child/\YPI t child 168 264/\YPI t child 176 272.
Proof.
intros D start At Msg(_&Fp&Sp) (_&_&Floor&Order&Upper&_)Older Room Run FitCode Tables.
destruct(Yd1J input ctxt s0 k s t msg ret D At Msg Run)
as(u&e&Site&R&_&_&Suffix&Publish).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Cs:code s=Yi)by exact(YP _ _ C _ _ At).
destruct(YaMf s t fp sp ret Cs Fp Sp Floor Order Upper Run)
as(child&R' & (Low&Fit&_) &Gap);rewrite R in R';injection R' as<-.
exists e;split;[exact R|].
assert(Map:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(YeE input ctxt s0 k _ _ s(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
pose proof(Yawg s t msg fp sp _ _ _ ret(path_mapped _ _ _ _ Map At)Empty Msg Fp Sp Order Older Room
(Ybp s msg 120)FitCode(Ybp s msg 40)(Ybp s msg 48)Run)as Preserved.
assert(Size:scratchEnd<=dimword 64)by(vm_compute;discriminate||reflexivity).
assert(MsgAbove:forall i,i<=160 ->w2n e+280<=w2n(msg+n2w i)%w)by(intros i I;rewrite Yq by lia;lia).
assert(Stable:forall i,i<=160 ->Yaa(memory u)msg i=Yaa(memory s)msg i).
{ intros i I;unfold Yaa;rewrite<-(Suffix _(Yd1K e(msg+n2w i)%w ltac:(lia) (or_intror(MsgAbove i I)))).
rewrite Preserved by(rewrite Yq by lia;lia);reflexivity. }
assert(Sep:forall i,i=152 \/i=160 ->Yd10 e(msg+n2w i)%w/\Yd10 e(Yaa(memory u)msg i+n2w 24)%w).
{ intros i I;assert(i<=160)by lia;split;apply Yd1K;try lia.
- right;apply MsgAbove;lia.
- rewrite Stable by lia;pose proof(Tables i I)as T;left;rewrite Yq by
(unfold scratchStart in T;change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(Publish Sep)as(_&Handles&Pair);split;[unfold Yd12 in*;destruct Handles as(A&B);rewrite Stable in A,B by lia;auto|exact Pair].
Qed.
End QC4.

Module QCK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QT QN QU QFo Q2a QcA QgM QQ QaN QJ Qac QjP Qap Qak QbI QG Qab QaO Qbz Qaj Qow.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import alignment.
Import lemmas.
Import Parameters.
Import QC4 Qgp Qk4 QcZ QY Qdt Qaw QaZ Qim Qnu QQt QZ Qap Qig Qav QaK QjK QaG QbD Qa6 QX0 QaD.
Theorem Yd1M {F} (s t:state 64 F)child parent kind msg ret:
code s=Yi ->child_arena s child ->Yqb s ->
Ya s(strlit "parent")parent ->Ya s(strlit "child")child ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->
evaluate(YaMh,s)=(Some(panSem.Return ret),t) ->
exists rec,FLOOKUP(globals t) (strlit "cur_cont")=Some(ValWord rec) /\ w2n rec+104<=w2n child/\
(forall a,w2n a<w2n rec \/w2n rec+104<=w2n a ->memory t a=memory s a).
Proof.
intros C(fp&sp&Fp&Sp&Order&Below)Prev P Ch K M E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&pc&ls&sh&rec&u&z&Args&L&Alloc&Tail& ->).
injection Args as<-.
unfold lookup_code in L;rewrite C,YzF in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
pose proof(evaluate_code_invariant _ _ _ _ Alloc)as Cu.
apply(YyT(n2w 104)_ _ _)in Alloc;[|exact C|reflexivity].
destruct Alloc as(p&lo&Hi&Low&_&Room& -> &Mem&Gl).
change(FLOOKUP(globals s) (strlit "scratch_ptr")=Some(ValWord p))in Hi;rewrite Sp in Hi;injection Hi as<-.
change(FLOOKUP(globals s) (strlit "frame_mem_ptr")=Some(ValWord lo))in Low;rewrite Fp in Low;injection Low as<-.
specialize(Room Order);set(rec:=Yp4(n2w 104)sp)in*.
change(w2n rec+104<=w2n sp)in Room.
assert(Al:aligned 3 rec=true)by(unfold rec,Yp4;change(n2w 0-n2w 8:word 64)%w with((UINT_MAXw:word 64)<<3)%w;rewrite<-align_bitwise_and;apply aligned_align).
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(R:Ya v(strlit "rec")rec)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yql _ _ _ _ _ _ Tail)as(vs&pc&ls&sh&rv&w&Args&L&Zero&Finish).
cbn[extra.OPT_MMAP eval]in Args;rewrite R in Args;injection Args as<-.
destruct(Y4L v w 104 rec _ _ _ _ ltac:(vm_compute;reflexivity)eq_refl(eq_trans Cu C)L Al ltac:(pose proof(w2n_lt sp);lia)Zero)as(Gw&Clean).
lazymatch type of Finish with evaluate(_,?st)=_=>set(entry:=st)in Finish end.
destruct Prev as(prev&Prev).
assert(Now:FLOOKUP(globals entry) (strlit "cur_cont")=Some(ValWord prev)).
{ change(FLOOKUP(globals w) (strlit "cur_cont")=Some(ValWord prev));rewrite Gw;change(FLOOKUP(globals u) (strlit "cur_cont")=Some(ValWord prev));rewrite Gl,FLOOKUP_UPDATE;exact Prev. }
destruct(Yawh entry z rec parent prev child kind msg ret)as(_&_&Cur&_&Other);try exact Now;try exact Finish;
try solve[unfold entry,v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption||reflexivity].
exists rec;split;[exact Cur|split;[lia|intros a Above]].
change(memory z a=memory s a);rewrite Other.
- change(memory w a=memory s a);rewrite Clean by(destruct Above;[left|right];lia);exact(f_equal(fun m=>m a)Mem).
- intros off Off Eq;subst a;assert(off<=40)by(cbn in Off;intuition lia).
rewrite Yq in Above by(pose proof(w2n_lt sp);lia);lia.
Qed.

Lemma Yd1N {F}(s t:state 64 F)(e rec tab:word 64)field saved:
w2n e+280<=dimword 64 ->w2n rec+104<=w2n e ->scratchStart<=w2n rec ->
field<280 ->saved<280 ->w2n tab+32<=scratchStart ->
Yaa(memory s)e field=tab ->YPI s e field saved ->memaddrs t=memaddrs s ->
(forall a,w2n a<w2n rec \/w2n rec+104<=w2n a ->memory t a=memory s a) ->
Yaa(memory t)e field=tab/\ YPI t e field saved.
Proof.
intros Room Gap Floor Fld Saved Low Handle(ptr&n&current&P&N&Count&Dom&Le)Domain Keep.
assert(Ptr:ptr=tab)by(unfold Yaa in Handle;unfold Yj in P;rewrite P in Handle;exact Handle);subst ptr.
assert(H:forall i,i<280 ->Yj t e i=Yj s e i).
{ intros i I;unfold Yj;apply Keep;right;rewrite Yq by lia;lia. }
assert(C:Yj t tab 24=Yj s tab 24).
{ unfold Yj;apply Keep;left;rewrite Yq by
(unfold scratchStart in Low;change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold Yaa;change(theWord(Yj t e field)=tab);rewrite H,P by exact Fld;reflexivity|].
exists tab,n,current;rewrite !H,C,Domain by assumption;auto.
Qed.

Import QaAB QbF Qaf Qda QdU Qdu QY QbK QbI QcZ.
Local Transparent Yi.
Theorem Yd1O input ctxt s0 k s t msg kind ret hp fp sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_frame_open)s ->
Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->YaL s hp fp sp ->YbI hp fp sp ->
w2n sp<=w2n msg ->w2n msg+176<=dimword 64 ->w2n(Yaa(memory s)msg 120)+63<dimword 64 ->
(forall i,i=152 \/i=160 ->w2n(Yaa(memory s)msg i)+32<=scratchStart) ->
evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->
exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\
Yd12 s msg t child/\YPI t child 168 264/\YPI t child 176 272.
Proof.
intros D start Site Kind Msg Pointers Ordered Older Room Len Tabs Run.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Map:mapped start)by(split;[exact C|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ Map Site)as Ms.
destruct(YeE input ctxt s0 k _ _ _(strlit "ev")D Site ltac:(cbn;auto))as(parent&Ev).
assert(Prev:Yqb s)by exact(YeE input ctxt s0 k _ _ _(strlit "cur_cont")D Site ltac:(cbn;auto)).
destruct(YaXd s t parent kind msg ret Ev Prev Kind Msg Run)as(active&record&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s)(strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
assert(Tick:=YZU _ _ _ _ _ _ _ _ Body).
destruct(Ya8 _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Look&New&Tail& ->).
assert(Arg:vs=[ValWord msg])by(cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity).
subst vs.
assert(NewSite:reached QG.entry_call start pc(set_locals ls(dec_clock(set_var(strlit "parent")(ValWord parent)s)))).
{ eapply reached_child;[eapply reached_child;[exact Site|eapply dec_run;[exact Ev|reflexivity]]|].
eapply bound_run;exists[ValWord msg];split;[exact Args|split;[exact Look|cbn[set_var set_locals clock]in*;lia]]. }
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;cbn[set_var set_locals code]in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of New with evaluate(_,?a)=_=>set(entry:=a)in New end.
destruct(Yd1L input ctxt s0 k entry u msg val hp fp sp D NewSite eq_refl Pointers Ordered Older Room New Len Tabs)
as(e& -> &Handles&A&B).
destruct(YbPe entry u _ Ms New)as(e' & [= <-] &Arena&Cells).
lazymatch type of Tail with evaluate(_,?a)=_=>set(v:=a)in Tail end.
assert(Ch:Ya v(strlit "child")e)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(RetE:=YYc _ _ checked_open_return v z e ret Ch Tail).
rewrite RetE in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New)(proj1 Ms)).
assert(Av:Y8 v)by exact(YbQo entry u _ Ms(ex_intro _ hp(ex_intro _ fp(ex_intro _ sp(conj Pointers Ordered))))New Logic.I).
assert(Pv:Yqb v)by exact(YaXb _ entry u _ Prev New).
assert(P:Ya v(strlit "parent")parent/\Ya v(strlit "kind")kind/\Ya v(strlit "msg")msg)
by(unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct P as(P&K&M).
destruct(Yd1M v z e parent kind msg ret Cv Arena Pv P Ch K M Tail)as(rec&Cur&Gap&Keep).
destruct(YbQp v z e parent kind msg ret Cv Av Arena Pv P Ch K M Tail)as(rec' &Cur' &Floor);rewrite Cur in Cur';injection Cur' as<-.
destruct Handles as(Addr&Stor).
change(Yaa(memory v)e 168=Yaa(memory s)msg 152)in Addr.
change(Yaa(memory v)e 176=Yaa(memory s)msg 160)in Stor.
assert(Dom:memaddrs z=memaddrs v)by exact(proj1(evaluate_invariants _ _ _ _ Tail)).
destruct(Yd1N v z e rec _ 168 264(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_introl eq_refl))Addr A Dom Keep)as(Addr' &A').
destruct(Yd1N v z e rec _ 176 272(proj1 Cells)Gap Floor ltac:(lia)ltac:(lia) (Tabs _(or_intror eq_refl))Stor B Dom Keep)as(Stor' &B').
exists e;exact(conj RetE(conj Global(conj(conj Addr' Stor')(conj A' B')))).
Qed.

Import Qag Qat QaE.
End QCK.

Module QaZb.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS.
Definition Y81(p sibling child:word 64):=if bool_decide(child=p)then sibling else child.
Definition YUe(live:word 64->Prop)p leaf i:=live i/\i<>p/\i<>leaf.
Definition Yd1P(m:YDc)nodes bits(live:word 64->Prop)(tag:word 64->word 64):=
forall i off,live i ->tag i<>bits ->(off=8 \/off=16) ->
YfS m nodes(YfS m nodes i off)0=i.
Theorem Yd1Q {F}(s:state 64 F) (after:YDc)nodes bits live tag parent sibling leaf:
YqV s nodes bits live tag ->
Yd1P(memory s)nodes bits live tag ->YfS(memory s)nodes leaf 0=parent ->
YUe live parent leaf sibling ->w2n(tag parent)<w2n(tag sibling) ->
(forall i,live i ->YfS after nodes i 24=tag i) ->
(forall i off,YUe live parent leaf i ->tag i<>bits ->(off=8 \/off=16) ->
YfS after nodes i off=Y81 parent sibling(YfS(memory s)nodes i off)) ->
YqV(set_memory after s)nodes bits(YUe live parent leaf)tag.
Proof.
intros Ordered Parents Back Sib Strict Tags Kids i Keep.
destruct Keep as(L&NP&NL);pose proof(Ordered i L)as(T&Bound&Branch).
assert(Valid:forall j off value,YkI s nodes i off j ->YfS after nodes i off=value ->
YkI(set_memory after s)nodes i off value).
{ intros j off v[_ Dom]Eq;split;[|exact Dom];unfold Yfq;change(after(YbO nodes i(n2w off))=Word v).
rewrite<-(Eq);apply loaded_word. }
split;[exact(Valid _ _ _ T(Tags i L))|split;[exact Bound|]].
intro Internal;destruct(Branch Internal)as(l&h&LL&HH&VL&VH&SL&SH).
assert(Next:forall j off,YkI s nodes i off j ->(off=8 \/off=16) ->live j ->w2n(tag i)<w2n(tag j) ->
YkI(set_memory after s)nodes i off(Y81 parent sibling j) /\
YUe live parent leaf(Y81 parent sibling j) /\w2n(tag i)<w2n(tag(Y81 parent sibling j))).
{ intros j off Slot Lane LJ SJ;pose proof(Y1I _ _ _ _ _ Slot)as Read.
split;[apply(Valid _ _ _ Slot);rewrite(Kids i off(conj L(conj NP NL))Internal Lane),Read;reflexivity|].
assert(NotLeaf:j<>leaf)by(intro Eq;pose proof(Parents i off L Internal Lane)as P;rewrite Read,Eq,Back in P;congruence).
unfold Y81;destruct(bool_decide(j=parent))eqn:E.
- apply bool_decide_spec in E;rewrite E in SJ;split;[exact Sib|exact(N.lt_trans _ _ _ SJ Strict)].
- assert(D:j<>parent)by(intro X;assert(bool_decide(j=parent)=true)by(apply bool_decide_spec;assumption);congruence).
split;[repeat split;assumption|exact SJ]. }
destruct(Next l 8 LL(or_introl eq_refl)VL SL)as(A&B&C).
destruct(Next h 16 HH(or_intror eq_refl)VH SH)as(D&E&G).
exists(Y81 parent sibling l),(Y81 parent sibling h);auto 7.
Qed.
End QaZb.

Module QaZc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS.
Lemma Yd1R tab nodes order cap(j:word 64)off:
YlW tab nodes order cap ->w2n j<=cap ->off<88 ->Yfl order j<>(tab+n2w off)%w.
Proof. intros(A&B&C)J O E;apply(f_equal w2n)in E;rewrite(YMy _ _ _ C J),Yq in E;pose proof(w2n_lt order);lia. Qed.
Lemma Yd1S tab nodes order cap(i j:word 64)off:
YlW tab nodes order cap ->w2n i<=cap ->w2n j<=cap ->off<32 ->
Yfl order j<>YbO nodes i(n2w off).
Proof. intros R I J O Eq;exact(proj1(YbXE _ _ _ _ i i j off R I I J O)(eq_sym Eq)). Qed.
Lemma Yd1T m tab nodes order leaf cap j:
YlW tab nodes order cap ->w2n j<=cap ->w2n leaf<=cap ->
(leaf<>Yaa m tab 56 ->Yd00 m nodes leaf cap) ->
YcB8 m tab nodes leaf(Yfl order j)=m(Yfl order j).
Proof.
intros R J L Path.
assert(H:forall off,off<88 ->Yfl order j<>(tab+n2w off)%w)by(exact(fun off=>Yd1R _ _ _ _ _ _ R J)).
assert(N:forall i off,w2n i<=cap ->off<32 ->Yfl order j<>YbO nodes i(n2w off))
by(intros i off I O;exact(Yd1S _ _ _ _ _ _ _ R I J O)).
unfold YcB8;destruct(bool_decide(leaf=Yaa m tab 56))eqn:E.
- unfold YV0;rewrite YxM by(apply H;lia);rewrite YxM by(apply N;lia);rewrite YxM by(apply H;lia);reflexivity.
- assert(D:leaf<>Yaa m tab 56)by(intro Eq;assert(bool_decide(leaf=Yaa m tab 56)=true)by(apply bool_decide_spec;exact Eq);congruence).
destruct(Path D)as(P&G&S);unfold YcAy,YV0,YcAu.
rewrite YxM by(apply H;lia);rewrite YxM by(apply N;[exact L|lia]).
rewrite YxM by(apply H;lia);rewrite YxM by(apply N;[exact P|lia]).
rewrite YxM;[rewrite YxM by(apply N;[exact S|lia]);reflexivity|].
unfold YcAr;lazymatch goal with|- _<>(if ?g then _ else _)=>destruct g end;[apply H;lia|].
lazymatch goal with|- _<>(if ?g then _ else _)=>destruct g end;apply N;[exact G|lia|exact G|lia].
Qed.
Theorem Yd1U m tab leaf cap j:
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in
let pos:=YfS m nodes leaf 16 in let last:=(Yaa m tab 24-n2w 1)%w in
let moved:=theWord(m(Yfl order last))in
YlW tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n j<=cap ->
w2n leaf<=cap ->(leaf<>Yaa m tab 56 ->Yd00 m nodes leaf cap) ->
YHn m tab leaf(Yfl order j)=
if bool_decide(pos=last)then m(Yfl order j)else
if bool_decide(j=pos)then Word moved else m(Yfl order j).
Proof.
intros nodes order pos last moved R P M J L Path;set(ready:=YTu m tab leaf).
assert(Head:Yaa ready tab 56=Yaa m tab 56)by(exact(Yd05 _ _ _ cap R P M)).
lazymatch goal with|- _= ?rhs=>change(YcB8 ready tab nodes leaf(Yfl order j)=rhs)end.
rewrite(Yd1T ready tab nodes order leaf cap j R J L ltac:(rewrite Head;intro Ne;exact(Yd04 _ _ _ cap R P M L(Path Ne)))).
unfold ready,YTu;fold nodes last;change(theWord(m(YbO nodes leaf(n2w 16))))with pos.
rewrite YxM by(exact(Yd1R tab nodes order cap j 24 R J ltac:(lia))).
unfold YcB5;fold order moved;unfold YcB3;destruct(bool_decide(pos=last));[reflexivity|].
rewrite YxM by(exact(Yd1S tab nodes order cap moved j 16 R M J ltac:(lia))).
destruct(bool_decide(j=pos))eqn:E.
- apply bool_decide_spec in E;subst j;apply put_at.
- apply YxM;intro Same;apply(f_equal w2n)in Same;destruct R as(_&_&OR).
rewrite(YMy _ _ _ OR J),(YMy _ _ _ OR P)in Same.
assert(Eq:j=pos)by(apply w2n_11;lia);assert(bool_decide(j=pos)=true)by(apply bool_decide_spec;exact Eq);congruence.
Qed.
End QaZc.

Module QaZd.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZc.
Lemma Yd1V nodes cap(i j:word 64)x y:
w2n nodes+(cap+1)*32<=dimword 64 ->w2n i<=cap ->w2n j<=cap ->x<32 ->y<32 ->
YbO nodes i(n2w x)=YbO nodes j(n2w y) ->i=j/\x=y.
Proof.
intros Room I J X Y Eq;apply(f_equal w2n)in Eq.
assert(Small:forall n,n<32 ->w2n(n2w n:word 64)=n)by(intros n N;rewrite w2n_n2w,N.mod_small;[reflexivity|change(dimword 64)with 18446744073709551616;lia]).
rewrite(Yq7 nodes i(n2w x)cap Room I ltac:(rewrite Small by exact X;exact X)),
(Yq7 nodes j(n2w y)cap Room J ltac:(rewrite Small by exact Y;exact Y)),!Small in Eq by assumption.
destruct(N.lt_trichotomy(w2n i)(w2n j))as[Less|[Same|More]];try lia;split;[apply w2n_11;exact Same|lia].
Qed.
Definition Yd1W off:=off=8 \/off=16.
Theorem Yd1X m tab nodes p g sib leaf cap i off:
Yvc tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->Yd1W off ->
let changed:=if bool_decide(g=n2w 0)then false else
if bool_decide(theWord(m(YbO nodes g(n2w 8)))=p)then
bool_decide(i=g) &&bool_decide(off=8)else bool_decide(i=g) &&bool_decide(off=16)in
YfS(YV0(YcAu m tab nodes p g sib)tab nodes leaf)nodes i off=
if changed then sib else YfS m nodes i off.
Proof.
intros Sep P G S L I Lane changed;destruct Sep as(T&Safe&R).
assert(O:off<32)by(destruct Lane;lia).
assert(Off:w2n(n2w off:word 64)<32)by(destruct Lane as[->| ->];reflexivity).
assert(H:forall field,field<88 ->YbO nodes i(n2w off)<>(tab+n2w field)%w)
by(intros field B Eq;exact(Yy7 tab nodes cap i(n2w off)field(conj T(conj Safe R))I Off B(eq_sym Eq))).
assert(A:forall j,w2n j<=cap ->YbO nodes i(n2w off)<>YbO nodes j(n2w 0))
by(intros j J Eq;destruct(Yd1V nodes cap i j off 0 Safe I J O ltac:(lia)Eq);unfold Yd1W in Lane;lia).
assert(Left:theWord(YPz m(YbO nodes sib(n2w 0))g(YbO nodes g(n2w 8)))=theWord(m(YbO nodes g(n2w 8)))).
{ rewrite YxM;[reflexivity|intro Eq;destruct(Yd1V nodes cap g sib 8 0 Safe G S ltac:(lia)ltac:(lia)Eq);lia]. }
unfold YfS,YV0,YcAu;rewrite YxM by(apply H;lia);rewrite YxM by(apply A;exact L);
rewrite YxM by(apply H;lia);rewrite YxM by(apply A;exact P).
unfold changed,YcAr;destruct(bool_decide(g=n2w 0)).
- rewrite YxM by(apply H;lia);rewrite YxM by(apply A;exact S);reflexivity.
- rewrite Left;destruct(bool_decide(theWord(m(YbO nodes g(n2w 8)))=p)).
all:lazymatch goal with|- context[bool_decide(?a= ?b) &&bool_decide(?o= ?x)]=>destruct(bool_decide(a=b))eqn:Ei;destruct(bool_decide(o=x))eqn:Eo end.
all:cbn[andb];try solve[apply bool_decide_spec in Ei,Eo;subst;rewrite put_at;reflexivity].
all:rewrite YxM;[rewrite YxM by(apply A;exact S);reflexivity|].
all:intro Eq;lazymatch type of Eq with _=YbO ?ns ?gr(n2w ?x) =>destruct(Yd1V nodes cap i g off x Safe I G O ltac:(lia)Eq)as[Di Do]end;
assert(bool_decide(i=g)=true)by(apply bool_decide_spec;assumption);
match type of Do with ?o= ?x=>assert(bool_decide(off=x)=true)by(apply bool_decide_spec;assumption)end;congruence.
Qed.
End QaZd.

Module QaZe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZc.
Definition Yd1Y(m:YDc)nodes order(current:word 64) (live:word 64->Prop) (tag:word 64->word 64)bits:=
forall j,w2n j<w2n current ->exists i,m(Yfl order j)=Word i/\live i/\tag i=bits/\YfS m nodes i 16=j.
Theorem Yd1Z m tab leaf cap current live tag bits(parent:word 64):
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in let pos:=YfS m nodes leaf 16 in
Yaa m tab 24=current ->0<w2n current ->w2n current<=cap ->
YlW tab nodes order cap ->w2n leaf<=cap ->w2n pos<=cap ->
(forall i,live i ->w2n i<=cap) ->tag parent<>bits ->
Yd1Y m nodes order current live tag bits ->
(leaf<>Yaa m tab 56 ->Yd00 m nodes leaf cap) ->
forall j,w2n j<w2n(current-n2w 1)%w ->exists k,
YHn m tab leaf(Yfl order j)=Word k/\live k/\tag k=bits/\k<>parent/\k<>leaf.
Proof.
intros nodes order pos Count Positive Cap R L P Bounds Internal Entries Path j J.
set(last:=(current-n2w 1)%w)in*.
assert(Small:w2n last<w2n current)by exact(Yczy current Positive).
destruct(Entries last Small)as(moved&Last&ML&MT&MP).
destruct(Entries j ltac:(lia))as(old&Old&OL&OT&OP).
assert(M:w2n(theWord(m(Yfl order(Yaa m tab 24-n2w 1)%w)))<=cap)by(rewrite Count;fold last;rewrite Last;exact(Bounds moved ML)).
pose proof(Yd1U m tab leaf cap j R P M ltac:(lia)L Path)as Result.
fold nodes order in Result;fold pos in Result;rewrite Count in Result;fold last in Result;rewrite Last in Result.
destruct(bool_decide(pos=last))eqn:Same.
- apply bool_decide_spec in Same;exists old;rewrite Result,Old;split;[reflexivity|split;[exact OL|split;[exact OT|split]]].
+intro Eq;subst old;contradiction.
+intro Eq;subst old;change(pos=j)in OP;assert(j=last)by congruence;rewrite H in J;lia.
- destruct(bool_decide(j=pos))eqn:At.
+apply bool_decide_spec in At;exists moved;rewrite Result;repeat split;try assumption;try reflexivity;intro Eq;subst moved;try congruence.
change(pos=last)in MP;assert(j=last)by congruence;rewrite H in J;lia.
+exists old;rewrite Result,Old;repeat split;try assumption;try reflexivity;intro Eq;subst old;try congruence.
assert(j=pos)by(symmetry;exact OP);assert(bool_decide(j=pos)=true)by(apply bool_decide_spec;assumption);congruence.
Qed.
End QaZe.

Module QaZf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZc QaZd QaZe.
Lemma Yd1a m tab leaf cap i off:
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in let pos:=YfS m nodes leaf 16 in
let last:=(Yaa m tab 24-n2w 1)%w in let moved:=theWord(m(Yfl order last))in
YlW tab nodes order cap ->w2n pos<=cap ->w2n moved<=cap ->w2n i<=cap ->off<32 ->
(i<>moved \/off<>16) ->YfS(YTu m tab leaf)nodes i off=YfS m nodes i off.
Proof.
intros nodes order pos last moved R P M I O Dist.
pose proof(Yd02 _ _ _ _ R)as Sep.
assert(Width:w2n(n2w off:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64)with 18446744073709551616;lia]).
pose proof(Yy7 tab nodes cap i(n2w off)24 Sep I Width ltac:(lia))as Head.
unfold YTu;fold nodes last;change(theWord(m(YbO nodes leaf(n2w 16))))with pos.
unfold YfS;rewrite YxM by congruence;unfold YcB5;fold order moved;unfold YcB3.
destruct(bool_decide(pos=last));[reflexivity|].
rewrite YxM;[rewrite YxM by(exact(proj1(YbXE _ _ _ _ _ _ _ _ R I M P O)));reflexivity|].
intro Eq;destruct(Yd1V nodes cap i moved off 16(proj1(proj2 Sep))I M O ltac:(lia)Eq);tauto.
Qed.
Theorem Yd1b m tab leaf cap current bits live tag i:
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in let pos:=YfS m nodes leaf 16 in
Yaa m tab 24=current ->0<w2n current ->
YlW tab nodes order cap ->w2n pos<=cap ->w2n i<=cap ->tag i<>bits ->
(forall j,live j ->w2n j<=cap) ->Yd1Y m nodes order current live tag bits ->
forall off,Yd1W off ->
YfS(YTu m tab leaf)nodes i off=YfS m nodes i off.
Proof.
intros nodes order pos Count Positive R P I Internal Bound Slots off Lane.
destruct(Slots _(Yczy current Positive))as(moved&Cell&L&Tag&_).
apply(Yd1a m tab leaf cap i off);fold nodes order pos;rewrite ?Count,?Cell;try assumption.
- exact(Bound moved L).
- destruct Lane;lia.
- left;change(i<>moved);intro E;subst i;contradiction.
Qed.
End QaZf.

Module QaZg.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZc QaZd.
Definition Yd1c(m:YDc)nodes p g i off:=
if bool_decide(g=n2w 0)then false else
if bool_decide(YfS m nodes g 8=p)then bool_decide(i=g) &&bool_decide(off=8)
else bool_decide(i=g) &&bool_decide(off=16).
Lemma Yd1d m nodes p g i off:
Yd1W off ->i<>n2w 0 ->
(YfS m nodes i off=p ->i=g) ->
(g<>n2w 0 ->YfS m nodes g 8<>YfS m nodes g 16/\
(YfS m nodes g 8=p \/YfS m nodes g 16=p)) ->
Yd1c m nodes p g i off=bool_decide(YfS m nodes i off=p).
Proof.
intros Lane NZ Back Edges;unfold Yd1c;destruct(bool_decide(g=n2w 0))eqn:G.
- symmetry;destruct(bool_decide(YfS m nodes i off=p))eqn:Found;[|reflexivity].
apply bool_decide_spec in Found,G;specialize(Back Found);congruence.
- assert(Live:g<>n2w 0)by(intro Eq;assert(bool_decide(g=n2w 0)=true)by(apply bool_decide_spec;assumption);congruence).
destruct(Edges Live)as(Dist&Edge).
destruct(bool_decide(i=g))eqn:I.
+apply bool_decide_spec in I;subst i;destruct Lane as[->| ->];
destruct(bool_decide(YfS m nodes g 8=p))eqn:A;
destruct(bool_decide(YfS m nodes g 16=p))eqn:B;try reflexivity;
try(apply bool_decide_spec in A);try(apply bool_decide_spec in B);try congruence.
all:destruct Edge as[H|H];match type of H with ?P=>assert(bool_decide P=true)by(apply bool_decide_spec;exact H)end;congruence.
+destruct(bool_decide(YfS m nodes i off=p))eqn:Found.
*apply bool_decide_spec in Found;assert(bool_decide(i=g)=true)by(apply bool_decide_spec;auto);congruence.
*destruct(bool_decide(YfS m nodes g 8=p));reflexivity.
Qed.
End QaZg.

Module QaZh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4.
Lemma Yd1e tab nodes order cap i:
YlW tab nodes order cap ->w2n i<=cap ->
~Yd0B tab nodes order cap(YbO nodes i(n2w 24)).
Proof.
intros R I[(off&F&E)|[(j&off&J&F&E)|(j&J&E)]].
- apply(Yy7 tab nodes cap i(n2w 24)off(Yd02 _ _ _ _ R)I ltac:(reflexivity)ltac:(destruct F as[->|[->| ->]];lia));symmetry;exact E.
- destruct R as(T&N&O);assert(Safe:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
apply(f_equal w2n)in E;rewrite(Yq7 nodes i(n2w 24)cap Safe I ltac:(reflexivity))in E.
assert(S:w2n(n2w off:word 64)<24)by(destruct F as[->|[->| ->]];reflexivity).
rewrite(Yq7 nodes j(n2w off)cap Safe J ltac:(lia))in E;change(w2n(n2w 24:word 64))with 24 in E.
destruct(N.lt_trichotomy(w2n i)(w2n j))as[Less|[Same|More]];lia.
- exact(proj1(YbXE _ _ _ _ i i j 24 R I I J ltac:(lia))E).
Qed.
Theorem Yd1f {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf i:
YCz s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->w2n i<=cap ->
YHn(memory s)tab leaf(YbO nodes i(n2w 24))=memory s(YbO nodes i(n2w 24)).
Proof.
intros Table L T Positive I.
set(a:=YbO nodes i(n2w 24)).
apply(Yd0F s tab nodes order root bytes current cap live tag leaf
(YiB a(memory s a))Table L T Positive).
- intros b Eq W;change(b=a)in Eq;subst b;exact(Yd1e _ _ _ _ _(proj1 Table)I W).
- reflexivity.
Qed.
End QaZh.

Module QaZi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZb QaZf QaZg QaZh QaZd.
Record journal_parent_links(m:YDc)nodes root bits(live:word 64->Prop)(tag:word 64->word 64):Prop:={
journal_live_nonzero:forall i,live i ->i<>n2w 0;
journal_root_parent:YfS m nodes root 0=n2w 0;
journal_children_back:Yd1P m nodes bits live tag;
journal_children_distinct:forall i,live i ->tag i<>bits ->YfS m nodes i 8<>YfS m nodes i 16;
journal_parent_edge:forall i,live i ->i<>root ->let p:=YfS m nodes i 0 in
live p/\tag p<>bits/\(YfS m nodes p 8=i \/YfS m nodes p 16=i)
}.
Lemma Yd1g {F}(s:state 64 F)nodes root bits live tag leaf:
YqV s nodes bits live tag ->
journal_parent_links(memory s)nodes root bits live tag ->live leaf ->leaf<>root ->
let p:=YfS(memory s)nodes leaf 0 in let sibling:=YcB1(memory s)nodes leaf p in
live p/\tag p<>bits/\YUe live p leaf sibling/\w2n(tag p)<w2n(tag sibling).
Proof.
intros Ord Links L Nonroot p sib;destruct Links as[NZ RP Back Dist Parent].
destruct(Parent leaf L Nonroot)as(P&Internal&Edge);fold p in P,Internal,Edge.
split;[exact P|split;[exact Internal|]].
destruct(Ord p P)as(_&_&Kids);destruct(Kids Internal)as(l&h&A&B&LL&HH&SL&SH).
pose proof(Y1I _ _ _ _ _ A)as Left;pose proof(Y1I _ _ _ _ _ B)as Right.
specialize(Dist p P Internal);rewrite Left,Right in Dist,Edge.
unfold sib,YcB1;change(theWord(memory s(YbO nodes p(n2w 8))))with(YfS(memory s)nodes p 8);
change(theWord(memory s(YbO nodes p(n2w 16))))with(YfS(memory s)nodes p 16);rewrite Left,Right.
destruct(bool_decide(l=leaf))eqn:Hit.
- apply bool_decide_spec in Hit;split;[split;[exact HH|split;[intro E;rewrite E in SH;lia|congruence]]|exact SH].
- assert(D:l<>leaf)by(intro X;assert(bool_decide(l=leaf)=true)by(apply bool_decide_spec;assumption);congruence).
split;[split;[exact LL|split;[intro E;rewrite E in SL;lia|exact D]]|exact SL].
Qed.
End QaZi.

Module QaZj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZc QaZd.
Lemma Yd1h m tab nodes p g sib leaf cap i off:
Yvc tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
off<32 ->(i<>p \/off<>0) ->(i<>leaf \/off<>0) ->
(g=n2w 0 \/i<>g \/(off<>8/\off<>16)) ->
YfS(YV0(YcAu m tab nodes p g sib)tab nodes leaf)nodes i off=
YfS(YPz m(YbO nodes sib(n2w 0))g)nodes i off.
Proof.
intros Sep P G S L I O NP NL NG;pose proof(proj1(proj2 Sep))as Safe.
assert(W:w2n(n2w off:word 64)<32)by(rewrite w2n_n2w,N.mod_small;[exact O|change(dimword 64)with 18446744073709551616;lia]).
assert(H:forall field,field<88 ->YbO nodes i(n2w off)<>(tab+n2w field)%w)
by(intros f F Eq;exact(Yy7 tab nodes cap i(n2w off)f Sep I W F(eq_sym Eq))).
assert(N:forall j y,w2n j<=cap ->y<32 ->(i<>j \/off<>y) ->
YbO nodes i(n2w off)<>YbO nodes j(n2w y))
by(intros j y J Y Ne Eq;destruct(Yd1V nodes cap i j off y Safe I J O Y Eq);tauto).
unfold YfS,YV0,YcAu.
rewrite YxM by(apply H;lia);rewrite YxM by(apply N;[exact L|lia|exact NL]).
rewrite YxM by(apply H;lia);rewrite YxM by(apply N;[exact P|lia|exact NP]).
rewrite YxM;[reflexivity|];unfold YcAr;destruct(bool_decide(g=n2w 0))eqn:E;[apply H;lia|].
assert(NZ:g<>n2w 0)by(intro X;assert(bool_decide(g=n2w 0)=true)by(apply bool_decide_spec;assumption);congruence).
lazymatch goal with|- _<>(if ?g then _ else _)=>destruct g end;apply N;first[exact G|lia|tauto].
Qed.
Theorem Yd1i m tab nodes p g sib leaf cap i:
Yvc tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
i<>p ->i<>leaf ->
YfS(YV0(YcAu m tab nodes p g sib)tab nodes leaf)nodes i 0=
if bool_decide(i=sib)then g else YfS m nodes i 0.
Proof.
intros Sep P G S L I DP DL;rewrite(Yd1h _ _ _ _ _ _ _ cap i 0 Sep P G S L I ltac:(lia) (or_introl DP)(or_introl DL)ltac:(right;right;split;discriminate)).
unfold YfS;destruct(bool_decide(i=sib))eqn:E;[apply bool_decide_spec in E;subst i;rewrite put_at;reflexivity|].
rewrite YxM;[reflexivity|intro Eq;destruct(Yd1V nodes cap i sib 0 0(proj1(proj2 Sep))I S ltac:(lia)ltac:(lia)Eq)as[D _];
assert(bool_decide(i=sib)=true)by(apply bool_decide_spec;assumption);congruence].
Qed.
Theorem Yd1j m tab nodes p g sib leaf cap i:
Yvc tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->w2n i<=cap ->
(g=n2w 0 \/i<>g) ->
YfS(YV0(YcAu m tab nodes p g sib)tab nodes leaf)nodes i 16=YfS m nodes i 16.
Proof.
intros Sep P G S L I DG;rewrite(Yd1h _ _ _ _ _ _ _ cap i 16 Sep P G S L I ltac:(lia)ltac:(right;discriminate)ltac:(right;discriminate)ltac:(tauto)).
unfold YfS;rewrite YxM;[reflexivity|intro Eq;destruct(Yd1V nodes cap i sib 16 0(proj1(proj2 Sep))I S ltac:(lia)ltac:(lia)Eq);lia].
Qed.
End QaZj.

Module QaZk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZc QaZd.
Theorem Yd1k m tab nodes p g sib leaf cap:
Yvc tab nodes cap ->w2n p<=cap ->w2n g<=cap ->w2n sib<=cap ->w2n leaf<=cap ->
Yaa(YV0(YcAu m tab nodes p g sib)tab nodes leaf)tab 56=
if bool_decide(g=n2w 0)then sib else Yaa m tab 56.
Proof.
intros Sep P G S L;assert(A:forall i off,w2n i<=cap ->w2n off<32 ->
(tab+n2w 56)%w<>YbO nodes i off)
by(intros i off I O;exact(Yy7 tab nodes cap i off 56 Sep I O ltac:(lia))).
unfold Yaa,YV0,YcAu.
rewrite YxM by frame_offsets;rewrite YxM by(apply A;[exact L|reflexivity]);
rewrite YxM by frame_offsets;rewrite YxM by(apply A;[exact P|reflexivity]).
unfold YcAr;destruct(bool_decide(g=n2w 0));[rewrite put_at;reflexivity|].
lazymatch goal with|- context[YPz _(if ?e then _ else _)_ _]=>destruct e end;
rewrite YxM by(apply A;[exact G|reflexivity]);rewrite YxM by(apply A;[exact S|reflexivity]);reflexivity.
Qed.
Theorem Yd1l m tab nodes leaf cap:
Yvc tab nodes cap ->w2n leaf<=cap ->
Yaa(YV0(YPz m(tab+n2w 56)%w(n2w 0))tab nodes leaf)tab 56=n2w 0.
Proof. intros S B;unfold Yaa,YV0;rewrite YxM by frame_offsets;
rewrite YxM by(exact(Yy7 tab nodes cap leaf(n2w 0)56 S B ltac:(reflexivity)ltac:(lia)));
rewrite put_at;reflexivity. Qed.
End QaZk.

Module QaZl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZb QaZf QaZg QaZh QaZd QaZi.
Definition Yd1m(root p sibling:word 64):=if bool_decide(root=p)then sibling else root.
Definition Yd1n(sibling grand i old:word 64):=if bool_decide(i=sibling)then grand else old.
Lemma Yd1o p sibling:Y81 p sibling p=sibling.
Proof. unfold Y81;destruct(bool_decide(p=p))eqn:E;[reflexivity|assert(bool_decide(p=p)=true)by(apply bool_decide_spec;reflexivity);congruence]. Qed.
Lemma Yd1p p sibling c:c<>p ->Y81 p sibling c=c.
Proof. intro D;unfold Y81;destruct(bool_decide(c=p))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. Qed.
Theorem Yd1q m after nodes root bits live tag leaf p sib g:
journal_parent_links m nodes root bits live tag ->live root ->live leaf ->leaf<>root ->tag leaf=bits ->
YfS m nodes leaf 0=p ->YfS m nodes p 0=g ->
YUe live p leaf sib ->YfS m nodes sib 0=p ->
((YfS m nodes p 8=leaf/\YfS m nodes p 16=sib) \/
(YfS m nodes p 8=sib/\YfS m nodes p 16=leaf)) ->
(forall i off,live i ->tag i<>bits ->Yd1W off ->live(YfS m nodes i off)) ->
(forall i,YUe live p leaf i ->YfS after nodes i 0=Yd1n sib g i(YfS m nodes i 0)) ->
(forall i off,YUe live p leaf i ->tag i<>bits ->Yd1W off ->
YfS after nodes i off=Y81 p sib(YfS m nodes i off)) ->
journal_parent_links after nodes(Yd1m root p sib)bits(YUe live p leaf)tag.
Proof.
intros Links Root L NR Leaf Pl Pg Sib Ps Pair ChildLive Par Ch.
destruct Links as[NZ Rp Back Dist Parent].
destruct(Parent leaf L NR)as(P&PI&AtParent);rewrite Pl in P,PI,AtParent.
pose proof Sib as(SL&SP&SD).
assert(Grole:p<>root ->YUe live p leaf g/\tag g<>bits/\(YfS m nodes g 8=p \/YfS m nodes g 16=p)).
{ intro Ne;destruct(Parent p P Ne)as(GL&GI&E);rewrite Pg in GL,GI,E.
assert(GP:g<>p).
{ intro Eq;subst g;destruct E as[E|E];assert(B:=Dist p P PI);
destruct Pair as[(A&B')|(A&B')];congruence. }
split;[split;[exact GL|split;[exact GP|congruence]]|auto]. }
assert(NonLeaf:forall i off,YUe live p leaf i ->tag i<>bits ->Yd1W off ->
YfS m nodes i off<>leaf/\YfS m nodes i off<>sib).
{ intros i off(V&Ne&_)Internal Lane;pose proof(Back i off V Internal Lane)as B;split;intro Eq;rewrite Eq in B;congruence. }
assert(Changed:forall i off,YUe live p leaf i ->tag i<>bits ->Yd1W off ->
let c:=YfS m nodes i off in
YUe live p leaf(Y81 p sib c) /\ YfS after nodes(Y81 p sib c)0=i).
{ intros i off Keep Internal Lane c;destruct(NonLeaf i off Keep Internal Lane)as(NL&NS).
pose proof(Back i off(proj1 Keep)Internal Lane)as B;fold c in B,NL,NS.
destruct(classical_dec(c=p))as[Eq|D].
- rewrite Eq,Yd1o in*;split;[exact Sib|rewrite(Par sib Sib);unfold Yd1n;destruct(bool_decide(sib=sib))eqn:S].
+congruence.
+assert(bool_decide(sib=sib)=true)by(apply bool_decide_spec;reflexivity);congruence.
- rewrite Yd1p by exact D;assert(K:YUe live p leaf c)by(split;[exact(ChildLive i off(proj1 Keep)Internal Lane)|auto]).
split;[exact K|rewrite(Par c K);unfold Yd1n;destruct(bool_decide(c=sib))eqn:E;[apply bool_decide_spec in E;contradiction|exact B]]. }
constructor.
- intros i K;exact(NZ i(proj1 K)).
- unfold Yd1m;destruct(bool_decide(root=p))eqn:E.
+apply bool_decide_spec in E;rewrite(Par sib Sib);unfold Yd1n;destruct(bool_decide(sib=sib))eqn:D;[congruence|assert(bool_decide(sib=sib)=true)by(apply bool_decide_spec;reflexivity);congruence].
+assert(K:YUe live p leaf root)by(split;[exact Root|split;[intro X;assert(bool_decide(root=p)=true)by(apply bool_decide_spec;assumption);congruence|congruence]]).
rewrite(Par root K);unfold Yd1n;destruct(bool_decide(root=sib))eqn:D;[apply bool_decide_spec in D;exfalso;apply(NZ p P);congruence|exact Rp].
- intros i off K Internal Lane;rewrite(Ch i off K Internal Lane);exact(proj2(Changed i off K Internal Lane)).
- intros i K Internal;rewrite(Ch i 8 K Internal(or_introl eq_refl)),(Ch i 16 K Internal(or_intror eq_refl)).
destruct(NonLeaf i 8 K Internal(or_introl eq_refl))as(_&A);destruct(NonLeaf i 16 K Internal(or_intror eq_refl))as(_&B).
pose proof(Dist i(proj1 K)Internal);unfold Y81;destruct(bool_decide(YfS m nodes i 8=p))eqn:X;destruct(bool_decide(YfS m nodes i 16=p))eqn:Y;try(apply bool_decide_spec in X);try(apply bool_decide_spec in Y);congruence.
- intros i K NotRoot;pose proof K as(V&NP&NL);rewrite(Par i K);unfold Yd1n.
destruct(bool_decide(i=sib))eqn:E.
+apply bool_decide_spec in E;assert(D:p<>root)by(intro X;unfold Yd1m in NotRoot;assert(bool_decide(root=p)=true)as Q by(apply bool_decide_spec;congruence);rewrite Q in NotRoot;contradiction).
destruct(Grole D)as(GK&GI&GE);split;[exact GK|split;[exact GI|]].
rewrite(Ch g 8 GK GI(or_introl eq_refl)),(Ch g 16 GK GI(or_intror eq_refl));destruct GE as[->| ->];rewrite Yd1o;auto.
+assert(NS:i<>sib)by(intro X;assert(bool_decide(i=sib)=true)by(apply bool_decide_spec;assumption);congruence).
assert(IR:i<>root).
{ intro X;unfold Yd1m in NotRoot;destruct(bool_decide(root=p))eqn:B;[apply bool_decide_spec in B|];congruence. }
destruct(Parent i V IR)as(Q&QI&Edge);set(q:=YfS m nodes i 0)in*.
assert(QP:q<>p)by(intro X;rewrite X in Edge;destruct Pair as[(A&B)|(A&B)];destruct Edge;congruence).
assert(QK:YUe live p leaf q)by(split;[exact Q|split;congruence]).
split;[exact QK|split;[exact QI|]];rewrite(Ch q 8 QK QI(or_introl eq_refl)),(Ch q 16 QK QI(or_intror eq_refl)).
destruct Edge as[Eleft|Eright];[left;rewrite Eleft|right;rewrite Eright];apply Yd1p;exact NP.
Qed.
End QaZl.

Module QaZm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZb QaZf QaZg QaZh QaZd QaZi QaZe QaZj QaZk QaZl.
Theorem Yd1r {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=YfS m nodes leaf 0 in let sib:=YcB1 m nodes leaf p in
YCz s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->Yd1Y m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
let g:=YfS m nodes p 0 in let after:=YHn m tab leaf in
Yaa after tab 56=Yd1m root p sib/\
(forall i,YUe live p leaf i ->YfS after nodes i 0=Yd1n sib g i(YfS m nodes i 0)) /\
(forall i,live i ->tag i=bits ->YfS after nodes i 16=YfS(YTu m tab leaf)nodes i 16) /\
(forall i off,YUe live p leaf i ->tag i<>bits ->Yd1W off ->
YfS after nodes i off=Y81 p sib(YfS m nodes i off)).
Proof.
intros m bits p sib Table Links Entries Pos L Leaf Nonroot.
pose proof Table as(R&Cap&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] &Tree&Slots).
pose proof Tree as(Order&RootLive&Idx&Leaves).
assert(N:Yaa m tab 40=nodes)by(unfold m,Yaa,Yj in*;rewrite Nodes;reflexivity).
assert(O:Yaa m tab 48=order)by(unfold m,Yaa,Yj in*;rewrite Ord;reflexivity).
assert(K:Yaa m tab 24=current)by(unfold m,Yaa,Yj in*;rewrite Count;reflexivity).
assert(H:Yaa m tab 56=root)by(unfold m,Yaa,Yj in*;rewrite Root;reflexivity).
destruct(Yd1g s nodes root bits live tag leaf Order Links L Nonroot)as(P&IP&Sib&Strict);fold m p sib in P,IP,Sib,Strict.
pose proof Links as LinksCopy;destruct LinksCopy as[NZ RootPar Back Dist Parent].
set(g:=YfS m nodes p 0).
set(ready:=YTu m tab leaf).
destruct(Leaves leaf L Leaf)as(PB&_);change(w2n(YfS m nodes leaf 16)<=cap)in PB.
destruct(Entries _(Yczy current Pos))as(moved&Cell&ML&MT&MP).
assert(M:w2n(theWord(m(Yfl order(current-n2w 1)%w)))<=cap)by(rewrite Cell;exact(Idx _ ML)).
assert(Head:Yaa ready tab 56=root)by(rewrite<-H;apply(Yd05 _ _ _ cap);rewrite ?N,?O,?K;assumption).
assert(Pr:forall i,w2n i<=cap ->YfS ready nodes i 0=YfS m nodes i 0).
{ intros i I;rewrite<-N;apply(Yd1a _ _ _ cap);rewrite ?N,?O,?K;try assumption;[lia|right;discriminate]. }
assert(Kid:forall i off,live i ->tag i<>bits ->Yd1W off ->YfS ready nodes i off=YfS m nodes i off).
{ intros i off V Internal Lane;rewrite<-N;apply(Yd1b _ _ _ cap current bits live tag);rewrite ?N,?O,?K;first[assumption|reflexivity|apply Idx;assumption]. }
assert(SibReady:YcB1 ready nodes leaf p=sib).
{ unfold sib,YcB1;change(theWord(ready(YbO nodes p(n2w 8))))with(YfS ready nodes p 8);
change(theWord(ready(YbO nodes p(n2w 16))))with(YfS ready nodes p 16);
rewrite(Kid _ 8 P IP(or_introl eq_refl)),(Kid _ 16 P IP(or_intror eq_refl));reflexivity. }
assert(Grole:g<>n2w 0 ->live g/\tag g<>bits/\(YfS m nodes g 8=p \/YfS m nodes g 16=p)).
{ intro G;apply(Parent p P);intro Eq;unfold g in G;rewrite Eq,RootPar in G;contradiction. }
assert(GB:w2n g<=cap)by(destruct(classical_dec(g=n2w 0))as[->|D];[apply N.le_0_l|exact(Idx _(proj1(Grole D)))]).
assert(Final:YHn m tab leaf=YV0(YcAu ready tab nodes p g sib)tab nodes leaf).
{ lazymatch goal with|- _= ?rhs=>change(YcB8 ready tab(Yaa m tab 40)leaf=rhs)end;rewrite N;unfold YcB8;rewrite Head.
destruct(bool_decide(leaf=root))eqn:E;[apply bool_decide_spec in E;contradiction|].
unfold YcAy;fold(YfS ready nodes leaf 0);rewrite(Pr leaf(Idx _ L));
fold p;fold(YfS ready nodes p 0);rewrite(Pr p(Idx _ P));fold g.
lazymatch goal with|- _= ?rhs=>change(YV0(YcAu ready tab nodes p g(YcB1 ready nodes leaf p))tab nodes leaf=rhs)end;rewrite SibReady;reflexivity. }
cbv zeta;split.
- rewrite Final,(Yd1k _ _ _ _ _ _ _ cap(Yd02 _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib)) (Idx _ L)),Head.
unfold Yd1m;destruct(bool_decide(root=p))eqn:B;destruct(bool_decide(g=n2w 0))eqn:E;try reflexivity.
+apply bool_decide_spec in B;assert(Q:g=n2w 0)by(unfold g;rewrite<-B;exact RootPar).
assert(bool_decide(g=n2w 0)=true)by(apply bool_decide_spec;exact Q);congruence.
+apply bool_decide_spec in E;assert(D:p<>root)by(intro X;assert(bool_decide(root=p)=true)by(apply bool_decide_spec;congruence);congruence).
destruct(Parent p P D)as(GV&_);exfalso;apply(NZ g GV);exact E.
- split.
+intros i(V&NP&NL);rewrite Final,(Yd1i _ _ _ _ _ _ _ cap i(Yd02 _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib))(Idx _ L)(Idx _ V)NP NL),(Pr i(Idx _ V));reflexivity.
+split.
*intros i V It;rewrite Final;apply(Yd1j _ _ _ _ _ _ _ cap i(Yd02 _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib)) (Idx _ L) (Idx _ V)).
destruct(classical_dec(g=n2w 0));[auto|right;intro Eq;destruct(Grole n)as(_&GI&_);congruence].
*intros i off(V&_&_)Internal Lane;rewrite Final.
rewrite(Yd1X ready tab nodes p g sib leaf cap i off(Yd02 _ _ _ _ R) (Idx _ P)GB(Idx _(proj1 Sib)) (Idx _ L) (Idx _ V)Lane).
change((if Yd1c ready nodes p g i off then sib else YfS ready nodes i off)=Y81 p sib(YfS m nodes i off));rewrite(Yd1d ready nodes p g i off Lane(NZ _ V)).
-- rewrite(Kid i off V Internal Lane);reflexivity.
-- rewrite(Kid i off V Internal Lane);intro Child;pose proof(Back i off V Internal Lane)as B;rewrite Child in B;symmetry;exact B.
-- intro G;destruct(Grole G)as(GV&GI&Edge);rewrite(Kid g 8 GV GI(or_introl eq_refl)),(Kid g 16 GV GI(or_intror eq_refl));auto.
Qed.
Theorem Yd1s {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=YfS m nodes leaf 0 in let sib:=YcB1 m nodes leaf p in
YCz s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->Yd1Y m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
YqV(set_memory(YHn m tab leaf)s)nodes bits(YUe live p leaf)tag.
Proof.
intros m bits p sib T Links Entries Pos L Tag D.
pose proof T as(_&_&_&_&_&_&_& (Order&_&Bounds&_) &_).
destruct(Yd1g s nodes root bits live tag leaf Order Links L D)as(_&_&S&Strict).
destruct(Yd1r s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D)as(_&_&_&Kids).
apply(Yd1Q s _ nodes bits live tag p sib leaf Order(journal_children_back _ _ _ _ _ _ Links)eq_refl S Strict).
- intros i V;unfold YfS,m;rewrite(Yd1f s tab nodes order root bytes current cap live tag leaf i T L Tag Pos(Bounds i V)).
exact(Y1I _ _ _ _ _(proj1(Order i V))).
- exact Kids.
Qed.
End QaZm.

Module QaZn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZc Qa6.
Lemma Yd1t tab nodes order cap f:
YlW tab nodes order cap ->f<88 ->f<>24 ->f<>56 ->f<>72 ->
~Yd0B tab nodes order cap(tab+n2w f)%w.
Proof.
intros R F A B C[(off&D&E)|[(j&off&J&D&E)|(j&J&E)]].
- destruct D as[->|[->| ->]];apply Ydn in E;try congruence;change(dimword 64)with 18446744073709551616;lia.
- exact(Yy7 tab nodes cap j(n2w off)f(Yd02 _ _ _ _ R)J ltac:(destruct D as[->|[->| ->]];reflexivity)F E).
- exact(Yd1R tab nodes order cap j f R J F(eq_sym E)).
Qed.
Theorem Yd1u {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf f:
YCz s tab nodes order root bytes current cap live tag ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->0<w2n current ->
f<88 ->f<>24 ->f<>56 ->f<>72 ->
YHn(memory s)tab leaf(tab+n2w f)%w=memory s(tab+n2w f)%w.
Proof.
intros T L Tag Pos F0 A B C;set(a:=(tab+n2w f)%w).
apply(Yd0F s tab nodes order root bytes current cap live tag leaf(YiB a(memory s a))T L Tag Pos).
- intros b Eq Inside;change(b=a)in Eq;subst b;exact(Yd1t tab nodes order cap f(proj1 T)F0 A B C Inside).
- reflexivity.
Qed.
End QaZn.

Module QaZo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS.

Import QaZd QaZe QaZf QaZc.
Lemma Yd1v m tab leaf cap:
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in let pos:=YfS m nodes leaf 16 in
let last:=(Yaa m tab 24-n2w 1)%w in let moved:=theWord(m(Yfl order last))in
YlW tab nodes order cap ->w2n moved<=cap ->pos<>last ->
YfS(YTu m tab leaf)nodes moved 16=pos.
Proof.
intros nodes order pos last moved R M Ne.
pose proof(Yy7 tab nodes cap moved(n2w 16)24(Yd02 _ _ _ _ R)M ltac:(reflexivity)ltac:(lia))as H.
unfold YTu;fold nodes last;change(theWord(m(YbO nodes leaf(n2w 16))))with pos.
unfold YfS;rewrite YxM by congruence;unfold YcB5;fold order moved;unfold YcB3.
destruct(bool_decide(pos=last))eqn:E;[apply bool_decide_spec in E;contradiction|rewrite put_at;reflexivity].
Qed.
Theorem Yd1w m tab leaf current cap live tag bits j k:
let nodes:=Yaa m tab 40 in let order:=Yaa m tab 48 in let pos:=YfS m nodes leaf 16 in
Yaa m tab 24=current ->0<w2n current ->w2n current<=cap ->YlW tab nodes order cap ->
w2n leaf<=cap ->w2n pos<=cap ->(forall i,live i ->w2n i<=cap) ->
Yd1Y m nodes order current live tag bits ->
(leaf<>Yaa m tab 56 ->Yd00 m nodes leaf cap) ->
w2n j<w2n(current-n2w 1)%w ->YHn m tab leaf(Yfl order j)=Word k ->
YfS(YTu m tab leaf)nodes k 16=j.
Proof.
intros nodes order pos C Pos Size R L P Bound Entries Path J Read;set(last:=(current-n2w 1)%w)in*.
pose proof(Yczy current Pos)as Last;fold last in Last.
destruct(Entries last Last)as(moved&End&ML&MT&MP).
destruct(Entries j ltac:(lia))as(old&Pre&OL&OT&OP).
assert(M:w2n(theWord(m(Yfl order(Yaa m tab 24-n2w 1)%w)))<=cap)by(rewrite C;fold last;rewrite End;exact(Bound _ ML)).
assert(Other:old<>moved)by(intro E;rewrite E,MP in OP;rewrite<-OP in J;lia).
pose proof(Yd1U m tab leaf cap j R P M ltac:(lia)L Path)as View.
fold nodes order in View;fold pos in View;rewrite C in View;fold last in View;rewrite End in View.
assert(OldPos:YfS(YTu m tab leaf)nodes old 16=j).
{ rewrite<-OP;unfold nodes;apply(Yd1a _ _ _ cap);fold nodes order pos;try assumption.
- exact(Bound _ OL).
- lia.
- left;rewrite C;fold last;rewrite End;exact Other. }
destruct(bool_decide(pos=last))eqn:Same.
- rewrite Read,Pre in View;injection View as ->;exact OldPos.
- destruct(bool_decide(j=pos))eqn:At.
+apply bool_decide_spec in At;rewrite Read in View;injection View as ->;rewrite At;pose proof(Yd1v m tab leaf cap R M)as Move;fold nodes order pos in Move;rewrite C in Move;fold last in Move;rewrite End in Move;apply Move;intro E;assert(bool_decide(pos=last)=true)by(apply bool_decide_spec;exact E);congruence.
+rewrite Read,Pre in View;injection View as ->;exact OldPos.
Qed.
End QaZo.

Module QaZp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZb QaZf QaZg QaZh QaZd QaZi QaZe QaZj QaZk QaZl QaZm.
Theorem Yd1x {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=YfS m nodes leaf 0 in
YCz s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->Yd1Y m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
journal_parent_links(YHn m tab leaf)nodes(Yaa(YHn m tab leaf)tab 56)
bits(YUe live p leaf)tag.
Proof.
intros m bits p T Links Entries Pos L Tag D.
destruct(Yd1r s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D)as(R&Par&_&Ch);fold m p in R,Par,Ch;rewrite R.
set(sib:=YcB1 m nodes leaf p);set(g:=YfS m nodes p 0).
pose proof T as(_&_&_&_&_&_&_& (Ord&Root&_) &_).
destruct(Yd1g s nodes root bits live tag leaf Ord Links L D)as(P&PI&S&_).
fold m p sib in P,PI,S,Par,Ch.
pose proof Links as K;destruct K as[NZ RP Back Dist Parent].
destruct(Parent leaf L D)as(_&_&E);fold p in E.
assert(Pair:(YfS m nodes p 8=leaf/\YfS m nodes p 16=sib) \/
(YfS m nodes p 8=sib/\YfS m nodes p 16=leaf)).
{ unfold sib,YcB1;change(theWord(m(YbO nodes p(n2w 8))))with(YfS m nodes p 8).
destruct(bool_decide(YfS m nodes p 8=leaf))eqn:Hit.
- apply bool_decide_spec in Hit;left;auto.
- assert(Ne:YfS m nodes p 8<>leaf)by(intro X;assert(bool_decide(YfS m nodes p 8=leaf)=true)by(apply bool_decide_spec;assumption);congruence).
right;split;[reflexivity|tauto]. }
apply(Yd1q m(YHn m tab leaf)nodes root bits live tag leaf p sib g Links Root L D Tag eq_refl eq_refl S).
- destruct Pair as[[_ A]|[A _]];[rewrite<-A;apply Back;first[assumption|right;reflexivity]|rewrite<-A;apply Back;first[assumption|left;reflexivity]].
- exact Pair.
- intros i off V Int Lane;destruct(Ord i V)as(_&_&Next);destruct(Next Int)as(l&h&A&B&LL&HH&_).
unfold m;destruct Lane as[->| ->];[rewrite(Y1I _ _ _ _ _ A)|rewrite(Y1I _ _ _ _ _ B)];assumption.
- exact Par.
- exact Ch.
Qed.
End QaZp.

Module QaZq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZb QaZf QaZg QaZh QaZd QaZi QaZe QaZj QaZk QaZl QaZm QaZo.
Theorem Yd1y {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let bits:=(bytes*n2w 8)%w in let p:=YfS m nodes leaf 0 in
YCz s tab nodes order root bytes current cap live tag ->
journal_parent_links m nodes root bits live tag ->Yd1Y m nodes order current live tag bits ->
0<w2n current ->live leaf ->tag leaf=bits ->leaf<>root ->
Yd1Y(YHn m tab leaf)nodes order(current-n2w 1)%w(YUe live p leaf)tag bits/\
forall i,YUe live p leaf i ->tag i=bits ->w2n(YfS(YHn m tab leaf)nodes i 16)<=cap.
Proof.
intros m bits p T Links Entries Pos L Tag D;pose proof T as(R&Cap&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] &Tree&_).
pose proof Tree as(_&_&Idx&Leaves).
assert(N:Yaa m tab 40=nodes)by(unfold m,Yaa,Yj in*;rewrite Nodes;reflexivity).
assert(O:Yaa m tab 48=order)by(unfold m,Yaa,Yj in*;rewrite Ord;reflexivity).
assert(C:Yaa m tab 24=current)by(unfold m,Yaa,Yj in*;rewrite Count;reflexivity).
assert(H:Yaa m tab 56=root)by(unfold m,Yaa,Yj in*;rewrite Root;reflexivity).
pose proof(proj1(Leaves leaf L Tag))as P;change(w2n(YfS m nodes leaf 16)<=cap)in P.
pose proof(YbXO s nodes root bits cap live tag leaf Tree L Tag D)as Path;change(Yd00 m nodes leaf cap)in Path.
destruct(Yd1r s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Tag D)as(_&_&LeafPos&_);fold m bits in LeafPos.
destruct(Entries _(Yczy current Pos))as(moved&End&ML&MT&MP).
assert(M:w2n(theWord(m(Yfl order(current-n2w 1)%w)))<=cap)by(rewrite End;exact(Idx _ ML)).
destruct(journal_parent_edge _ _ _ _ _ _ Links leaf L D)as(_&PI&_);fold p in PI.
split.
- intros j J.
pose proof(Yd1Z m tab leaf cap current live tag bits p)as Q;rewrite N,O,C in Q.
destruct(Q eq_refl Pos Cap R(Idx _ L)P Idx PI Entries(fun _=>Path)j J)as(k&Read&Alive&Terminal&NP&NL).
exists k;split;[exact Read|split;[split;[exact Alive|auto]|split;[exact Terminal|]]].
rewrite(LeafPos k Alive Terminal).
pose proof(Yd1w m tab leaf current cap live tag bits j k)as Inverse;rewrite N,O,C in Inverse.
exact(Inverse eq_refl Pos Cap R(Idx _ L)P Idx Entries(fun _=>Path)J Read).
- intros i(V&_&_)It;rewrite(LeafPos i V It).
pose proof(Yd03 m tab leaf cap i 16)as Field;rewrite N,O,C in Field.
destruct(Field R P M(Idx _ V)ltac:(lia))as[Old|[_ Changed]];rewrite ?Old,?Changed;[exact(proj1(Leaves i V It))|exact P].
Qed.
End QaZq.

Module QWa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZb QaZf QaZg QaZh QaZd QaZi QaZe QaZj QaZk QaZl QaZm QaZn QaZo QaZp QaZq.
Definition Yx0 {F}(s:state 64 F)tab nodes order root bytes current cap live tag:=
YCz s tab nodes order root bytes current cap live tag/\
journal_parent_links(memory s)nodes root(bytes*n2w 8)%w live tag/\
Yd1Y(memory s)nodes order current live tag(bytes*n2w 8)%w.
Theorem Yd1z {F}(s:state 64 F)tab nodes order root bytes current cap live tag leaf:
let m:=memory s in let p:=YfS m nodes leaf 0 in let after:=YHn m tab leaf in
Yx0 s tab nodes order root bytes current cap live tag ->0<w2n current ->
live leaf ->tag leaf=(bytes*n2w 8)%w ->leaf<>root ->
Yx0(set_memory after s)tab nodes order(Yaa after tab 56)bytes(current-n2w 1)%w cap(YUe live p leaf)tag.
Proof.
intros m p after(T&Links&Entries)Pos L Leaf D;set(bits:=(bytes*n2w 8)%w)in*.
pose proof T as(R&Size&Bytes&Count&Nodes&OrderSlot&Root&Tree&_).
pose proof Tree as(Ord&RootLive&Idx&_).
pose proof(Yd1x s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)as Parents.
destruct(Yd1y s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)as(Items&Positions).
fold m p after bits in Parents,Items,Positions.
split;[|exact(conj Parents Items)].
assert(Keep:forall off v,off<88 ->off<>24 ->off<>56 ->off<>72 ->
Yan s tab off v ->Yan(set_memory after s)tab off v).
{ intros off v Small A B C[Dom Old];split;[exact Dom|].
change(YHn(memory s)tab leaf(tab+n2w off)%w=Word v);rewrite(Yd1u s tab nodes order root bytes current cap live tag leaf off T L Leaf Pos Small A B C);exact Old. }
assert(Count':Yan(set_memory after s)tab 24(current-n2w 1)%w).
{ split;[exact(proj1 Count)|];change(after(tab+n2w 24)%w=Word(current-n2w 1)%w).
rewrite(loaded_word after(tab+n2w 24)%w);f_equal;exact(Yd06 s tab nodes order root bytes current cap live tag leaf T L Leaf Pos). }
assert(Root':Yan(set_memory after s)tab 56(Yaa after tab 56)).
{ split;[exact(proj1 Root)|exact(loaded_word after(tab+n2w 56)%w)]. }
split;[exact R|split;[pose proof(Yczy current Pos);lia|]].
split;[apply Keep;try discriminate;try lia;exact Bytes|split;[exact Count'|split;[apply Keep;try discriminate;try lia;exact Nodes|split;[apply Keep;try discriminate;try lia;exact OrderSlot|split;[exact Root'|]]]]].
split.
- split;[exact(Yd1s s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)|].
split.
+destruct(Yd1r s tab nodes order root bytes current cap live tag leaf T Links Entries Pos L Leaf D)as(New&_).
fold m after p in New;rewrite New;unfold Yd1m;destruct(bool_decide(root=p))eqn:Same.
*exact(proj1(proj2(proj2(Yd1g s nodes root bits live tag leaf Ord Links L D)))).
*split;[exact RootLive|split;[intro X;assert(bool_decide(root=p)=true)by(apply bool_decide_spec;exact X);congruence|congruence]].
+split;[intros i(V&_);exact(Idx i V)|].
intros i V It;split;[exact(Positions i V It)|].
intro Nonroot;destruct Parents as[NZ Top Back Dist Parent].
destruct(Parent i V Nonroot)as(Q&Internal&Edge).
set(q:=YfS after nodes i 0)in*.
split;[exact Q|split;[exact Internal|]].
change(w2n(YfS after nodes q 0)<=cap).
destruct(classical_dec(q=Yaa after tab 56))as[->|Ne];[rewrite Top;apply N.le_0_l|].
exact(Idx _(proj1(proj1(Parent q Q Ne)))).
- intros j J;destruct(Items j J)as(i&Read&V&_);exists i;auto.
Qed.
End QWa.

Module QaZr.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac QR4 QRt QSd QvH QSe Qys QLq.
Import Parameters.
Import Qgf QeT Qsp QPj QgP QRX QxG QaB3 QkV Qjc QaAm QLY Qjx QaC3 QaC2 Qa37 Qn8 QIX QaC7 QWa QaZi QaZe QaJo QaZT.
Lemma Yd20 {F} (s t:state 64 F)tab nodes order root bytes count cap live tag idx value ret:
Yx0 s tab nodes order root bytes count cap live tag ->
live idx ->tag idx=(bytes*n2w 8)%w ->
Ya s(strlit "t")tab ->Ya s(strlit "leaf")idx ->eval s(Var Local(strlit "value"))=Some(Val value) ->
evaluate(YPT,s)=(Some(panSem.Return ret),t) ->
Yx0 t tab nodes order root bytes count cap live tag.
Proof.
intros(Index&Links&Items)Li Tag T I V Run.
split;[exact(Ybaz s t tab nodes order root bytes count cap live tag idx value ret Index Li Tag T I V Run)|].
pose proof Index as((Lo&NR&OR) &Cap&Len&Count&Ns&Ord&Root& (Tree&Top&Bound&_) &_).
pose proof(Ydg _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
destruct(Ybaq _ _ _ _ _ _ Read I V Run)as(_&Mem).
assert(Field:forall i off,live i ->off<32 ->(off<>8 \/tag i<>(bytes*n2w 8)%w) ->
YfS(memory t)nodes i off=YfS(memory s)nodes i off).
{ intros i off L Small Diff;unfold YfS;rewrite Mem;[reflexivity|].
intro Eq;destruct(YbXg nodes order cap i idx off 8 NR(Bound i L) (Bound idx Li)Small eq_refl Eq);intuition congruence. }
assert(Zero:0<>8)by discriminate.
assert(Sixteen:16<>8)by discriminate.
destruct Links as[NZ RP Back Dist Parent];split.
- constructor.
+exact NZ.
+rewrite(Field root 0 Top eq_refl(or_introl Zero));exact RP.
+intros i off L Int Lane;assert(Small:off<32)by(destruct Lane;subst;lia).
rewrite(Field i off L Small(or_intror Int)).
destruct(Tree i L)as(_&_&Kids);destruct(Kids Int)as(l&h&A&B&LL&HH&_).
assert(Child:live(YfS(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y1I _ _ _ _ _ A);exact LL|rewrite(Y1I _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl(or_introl Zero));exact(Back i off L Int Lane).
+intros i L Int;rewrite(Field i 8 L eq_refl(or_intror Int)),(Field i 16 L eq_refl(or_intror Int));exact(Dist i L Int).
+intros i L Ne;cbv zeta;rewrite(Field i 0 L eq_refl(or_introl Zero)).
destruct(Parent i L Ne)as(P&Internal&Edge);rewrite(Field _ 8 P eq_refl(or_intror Internal)),(Field _ 16 P eq_refl(or_intror Internal));auto.
- intros j Below;destruct(Items j Below)as(i&Entry&L&It&Pos).
exists i;rewrite(Field i 16 L eq_refl(or_introl Sixteen)).
split;[|auto];rewrite Mem;[exact Entry|];intro Eq;apply(f_equal w2n)in Eq.
assert(Fit:w2n nodes+(cap+1)*32<=dimword 64)by(pose proof(w2n_lt order);lia).
rewrite(YMy order j cap OR ltac:(lia)),(Yq7 nodes idx(n2w 8)cap Fit(Bound idx Li)ltac:(reflexivity))in Eq.
change(w2n order+w2n j*8=w2n nodes+w2n idx*32+8)in Eq;pose proof(Bound idx Li);lia.
Qed.
End QaZr.

Module QaZs.
Import Base Classical.
Import words.
Import panSem.
Import QaZi QgP QaZT QaJo QMS Qej QaZb.
Open Scope N_scope.

Theorem Yd21 {F} (s:state 64 F) (m:YDc)nodes moved root bits live tag:
journal_parent_links(memory s)nodes root bits live tag ->
YqV s nodes bits live tag ->live root ->
(forall i off,live i ->off<32 ->m(YbO moved i(n2w off))=memory s(YbO nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros[NZ Top Back Dist Parent]Ord Root Same.
assert(Field:forall i off,live i ->off<32 ->YfS m moved i off=YfS(memory s)nodes i off).
{ intros i off L Fit;unfold YfS;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root eq_refl);exact Top.
- intros i off L Int Lane;assert(Fit:off<32)by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
destruct(Ord i L)as(_&_&Edges);destruct(Edges Int)as(l&h&A&B&LL&HH&_).
assert(Child:live(YfS(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y1I _ _ _ _ _ A);exact LL|
rewrite(Y1I _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D)as(P&I&Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
Qed.
End QaZs.

Module QaZt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZT QaZS QaZb QaZf QaZg QaZh QaZd QaZi QaZl QLe Q1F.
Theorem Yd22 m after nodes root bits live tag n p ni nl d:
journal_parent_links m nodes root bits live tag ->live root ->live n ->YfS m nodes n 0=p ->
~live ni ->~live nl ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits ->
(forall i off,live i ->tag i<>bits ->Yd1W off ->live(YfS m nodes i off)) ->
(forall i,live i ->YfS after nodes i 0=Yd1n n ni i(YfS m nodes i 0)) ->
YfS after nodes ni 0=p ->YfS after nodes nl 0=ni ->
(forall i off,live i ->tag i<>bits ->Yd1W off ->
YfS after nodes i off=Y81 n ni(YfS m nodes i off)) ->
((YfS after nodes ni 8=n/\YfS after nodes ni 16=nl) \/
(YfS after nodes ni 8=nl/\YfS after nodes ni 16=n)) ->
journal_parent_links after nodes(YpI p ni root)bits(Yj5 live ni nl)(Ylb tag ni nl d bits).
Proof.
intros Old Root N Par FI FL Diff IZ LZ Internal Kids OldP NewP NewL Edge Branch;destruct Old as[NZ RootP Back Children Parent].
set(live':=Yj5 live ni nl);set(tag':=Ylb tag ni nl d bits).
assert(VI:live' ni)by(unfold live',Yj5;auto).
assert(VL:live' nl)by(unfold live',Yj5;auto).
assert(V:forall i,live i ->live' i)by(unfold live',Yj5;auto).
assert(OT:forall i,live i ->tag' i=tag i)by(intros i L;unfold tag',Ylb;repeat destruct(decide _);subst;intuition).
assert(TI:tag' ni=d)by(unfold tag',Ylb;destruct(decide _);congruence).
assert(TL:tag' nl=bits)by(unfold tag',Ylb;repeat destruct(decide _);congruence).
assert(R0:p=n2w 0<->n=root).
{ split;[intros Z;destruct(classical_dec(n=root))as[Eq|D];[assumption|exfalso;apply(NZ p);[rewrite<-Par;exact(proj1(Parent n N D))|exact Z]]|congruence]. }
assert(Now:YfS after nodes n 0=ni)by(rewrite(OldP n N);unfold Yd1n;destruct(bool_decide(n=n))eqn:E;[reflexivity|assert(bool_decide(n=n)=true)by(apply bool_decide_spec;reflexivity);congruence]).
assert(Other:forall i,live i ->i<>n ->YfS after nodes i 0=YfS m nodes i 0)
by(intros i L D;rewrite(OldP i L);unfold Yd1n;destruct(bool_decide(i=n))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]).
constructor.
- intros i[L|[->| ->]];auto.
- unfold YpI;destruct(decide(p=n2w 0))as[Z|Z];[congruence|rewrite Other;[exact RootP|exact Root|intro Eq;apply Z;apply R0;congruence]].
- intros i off[L|[->| ->]]Int Lane.
+rewrite(OT i L)in Int;rewrite(Edge i off L Int Lane);set(c:=YfS m nodes i off).
assert(LC:live c)by exact(Kids i off L Int Lane);pose proof(Back i off L Int Lane)as B;fold c in B.
destruct(classical_dec(c=n))as[Eq|D];[rewrite Eq,Yd1o,NewP;congruence|rewrite Yd1p by exact D;rewrite Other by assumption;exact B].
+destruct Branch as[(A&B)|(A&B)];destruct Lane as[->| ->];rewrite ?A,?B;assumption.
+contradiction.
- intros i[L|[->| ->]]Int.
+rewrite(OT i L)in Int;rewrite(Edge i 8 L Int(or_introl eq_refl)),(Edge i 16 L Int(or_intror eq_refl)).
pose proof(Children i L Int);pose proof(Kids i 8 L Int(or_introl eq_refl));pose proof(Kids i 16 L Int(or_intror eq_refl)).
unfold Y81;destruct(bool_decide(YfS m nodes i 8=n))eqn:A;destruct(bool_decide(YfS m nodes i 16=n))eqn:B;
try(apply bool_decide_spec in A);try(apply bool_decide_spec in B);intro Eq;try congruence.
+destruct Branch as[(A&B)|(A&B)];congruence.
+contradiction.
- intros i[L|[->| ->]]Nonroot.
+destruct(classical_dec(i=n))as[->|D].
*rewrite Now;split;[exact VI|split;[congruence|destruct Branch as[(A&_)|(_&B)];auto]].
*rewrite Other by assumption.
assert(IR:i<>root)by(intro X;unfold YpI in Nonroot;destruct(decide(p=n2w 0))as[Z|Z];[apply R0 in Z|];congruence).
destruct(Parent i L IR)as(Q&QI&E);set(q:=YfS m nodes i 0)in*.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge q 8 Q QI(or_introl eq_refl)),(Edge q 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply Yd1p;exact D.
+rewrite NewP;assert(D:p<>n2w 0)by(intro Eq;unfold YpI in Nonroot;destruct(decide(p=n2w 0));congruence).
assert(NR:n<>root)by(intro Eq;apply D;apply R0;exact Eq).
destruct(Parent n N NR)as(Q&QI&E);rewrite Par in Q,QI,E.
split;[exact(V _ Q)|split;[rewrite OT by exact Q;exact QI|]].
rewrite(Edge p 8 Q QI(or_introl eq_refl)),(Edge p 16 Q QI(or_intror eq_refl));destruct E as[A|B];[left;rewrite A|right;rewrite B];apply Yd1o.
+rewrite NewL;split;[exact VI|split;[congruence|destruct Branch as[(_&B)|(A&_)];auto]].
Qed.
End QaZt.

Module QaZu.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Qbf QU QgM Qad Qej QuW QgP QaZT QaJo QIX QaBa QaBY QaBU Q3Z Qjc QaZi QaZd QaZt QaZl QaZb QLe Q1F QxG.
Open Scope N_scope.

Lemma Yd23 left right n ni off:
left<>right -> (left=n \/right=n) ->Yd1W off ->
(if decide(off=YbZS left n)then ni else if decide(off=8)then left else right)
=Y81 n ni(if decide(off=8)then left else right).
Proof.
intros Dist Side[->| ->];unfold YbZS,Y81;
repeat destruct(decide _);repeat destruct(bool_decide _)eqn:H;try reflexivity;
repeat match goal with H:bool_decide _=true|- _=>apply bool_decide_spec in H
|H:bool_decide ?P=false|- _=>assert(~P)by(intro E;apply(proj2(bool_decide_spec P))in E;congruence);clear H end;
intuition congruence.
Qed.

Theorem Yd24 {F}(s t:state 64 F)tab nodes order cap root bits live tag n p ni nl d ret:
YlW tab nodes order cap ->w2n ni<=cap ->w2n nl<=cap ->
journal_parent_links(memory s)nodes root bits live tag ->YqV s nodes bits live tag ->
live root ->live n ->YfS(memory s)nodes n 0=p ->
(forall i,live i ->w2n i<=cap) -> ~live ni -> ~live nl ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->d<>bits ->
Ya s(strlit "t")tab ->eval s(Yez 40)=Some(ValWord nodes) ->
Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
journal_parent_links(memory t)nodes(YpI p ni root)bits(Yj5 live ni nl)(Ylb tag ni nl d bits).
Proof.
intros Range BI BL Links Tree Root N Parent Bound FI FL IL IZ LZ D T Read I L Sub P Run.
pose proof Links as[NZ RootP Back Dist Up].
assert(Pvalid:p=n2w 0 \/live p).
{ destruct(classical_dec(n=root))as[->|Other];[left;congruence|right;rewrite<-Parent;exact(proj1(Up n N Other))]. }
assert(BP:w2n p<=cap)by(destruct Pvalid as[->|V];[apply N.le_0_l|exact(Bound _ V)]).
assert(IP:ni<>p)by(destruct Pvalid;intuition congruence).
assert(BN:=Bound n N).
destruct(YbXh s t tab nodes order cap ni nl n p ret Range BI BL BN BP IL ltac:(congruence)ltac:(congruence)IP T Read I L Sub P Run)
as(A&B&C&Branch&_).
assert(Convert:forall i off v,Yfq t nodes i off v ->YfS(memory t)nodes i off=v)
by(intros i off v E;unfold Yfq,YfS in*;rewrite E;reflexivity).
apply(Yd22(memory s) (memory t)nodes root bits live tag n p ni nl d);try assumption.
- intros i off V Int[->| ->];destruct(Tree i V)as(_&_&Children);
destruct(Children Int)as(l&h&Left&Right&LL&HH&_);
first[rewrite(Y1I _ _ _ _ _ Left);exact LL|rewrite(Y1I _ _ _ _ _ Right);exact HH].
- intros i V;unfold Yd1n;destruct(bool_decide(i=n))eqn:Eq.
+apply bool_decide_spec in Eq;subst i;exact(Convert _ _ _ C).
+assert(Ne:i<>n)by(intro E;apply(proj2(bool_decide_spec _))in E;congruence).
unfold YfS;rewrite(YbZI s t tab nodes order cap ni nl n p ret i Range BI BL BN BP(Bound i V)ltac:(congruence)ltac:(congruence)Ne T Read I L Sub P Run);reflexivity.
- exact(Convert _ _ _ A).
- exact(Convert _ _ _ B).
- intros i off V Int Lane.
destruct(classical_dec(i=p))as[->|Other].
+assert(Nonzero:=NZ p V).
assert(NR:n<>root)by(intro E;subst n;congruence).
destruct(Up n N NR)as(_&_&Edge);rewrite Parent in Edge.
destruct(Tree p V)as(_&_&Kids);destruct(Kids Int)as(l&h&Left&Right&_).
pose proof(Y1I _ _ _ _ _ Left)as Lo;pose proof(Y1I _ _ _ _ _ Right)as Hi.
rewrite Lo,Hi in Edge;pose proof(Dist p V Int)as Ne;rewrite Lo,Hi in Ne.
pose proof(proj2(YbZV s t tab nodes order cap ni nl n p l ret Range BI BL BN BP ltac:(congruence)Nonzero T Read I L Sub P Left Run)off Lane)as Write.
pose proof(Yd23 l h n ni off Ne Edge Lane)as Eq.
assert(At:YfS(memory s)nodes p off=if decide(off=8)then l else h).
{ destruct Lane as[->| ->];[exact Lo|exact Hi]. }
rewrite At. unfold YfS at 1;rewrite Write.
destruct(decide(off=YbZS l n));[exact Eq|rewrite<-At in Eq|-*;exact Eq].
+assert(Small:off<32)by(destruct Lane;subst;lia).
assert(Nonzero:off<>0)by(destruct Lane;subst;lia).
assert(Diff:YfS(memory s)nodes i off<>n)by(intro E;pose proof(Back i off V Int Lane);rewrite E,Parent in H;congruence).
rewrite Yd1p by exact Diff;unfold YfS;rewrite(YbZ3 s t tab nodes order cap ni nl n p ret i off Range BI BL BN BP(Bound i V)Small Nonzero(or_intror(conj(fun E:i=ni=>FI(eq_rect i live V ni E))Other))T Read I L Sub P Run);reflexivity.
- destruct Branch as[(X&Y)|(X&Y)];[right|left];split;apply Convert;assumption.
Qed.
End QaZu.

Module QaZv.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A Q1F QLe QZc QY7 QaBa QaZu Q6N QWa QaZi QaZe QaJo QaZT.
Theorem Yd25 {F} (s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
Yzx s tab ni size stride keys nodes order count cap ->Yan s tab 56 root ->
YIM s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YkI s nodes ni 24 d ->YkI s nodes nl 24 bits ->w2n(Ykd s nodes nl 16)<=cap ->
memaddrs s(YbO nodes ni(n2w 8)) ->memaddrs s(YbO nodes ni(n2w 16)) ->
(forall j,w2n j<w2n count ->exists i,memory s(Yfl order j)=Word i/\((live i/\ tag i=bits) \/i=nl) /\ YfS(memory s)nodes i 16=j) ->
Ya s(strlit "t")tab ->Ya s(strlit "ni")ni ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yut,s)=(Some(panSem.Return ret),t) ->
Yx0 t tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni nl)(Ylb tag ni nl d bits).
Proof.
intros bits Lay Root Tree Links BL IL IZ LZ FI FL N Par Strict TI TL Ord D8 D16 Entries T I L Sub P Run.
pose proof Tree as(Ordered&Top&Bound&_);pose proof Ordered as OrderInfo.
pose proof Lay as(Range&BI&Size&_&_&_&_&_&_&Ns&_).
pose proof(Ydg _ _ _ _ T(proj1 Ns)(proj2 Ns))as Read.
pose proof Links as[NZ RootP Back Different Parent].
assert(Upper:=proj1(proj2(Ordered n N))).
assert(D:d<>bits)by(intro Eq;rewrite Eq in Strict;lia).
assert(Old:YfS(memory s)nodes n 0=p).
{ destruct Par as[(-> & ->)|(V&Cut& [Left|Right])];[exact RootP| |].
- assert(B:=Back p 8 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_introl eq_refl)).
unfold YfS,Yfq in*;rewrite Left in B;exact B.
- assert(B:=Back p 16 V ltac:(intro Eq;rewrite Eq in Cut;lia) (or_intror eq_refl)).
unfold YfS,Yfq in*;rewrite Right in B;exact B. }
split.
- apply(YbZW s t tab nodes order keys size stride cap root count ni nl n p d live tag ret);
try assumption. intros j J;destruct(Entries j J)as(i&Cell&V&Pos);exists i;tauto.
- split.
+exact(Yd24 s t tab nodes order cap root bits live tag n p ni nl d ret Range BI BL Links Ordered Top N Old Bound FI FL IL IZ LZ D T Read I L Sub P Run).
+assert(Cases:p=n2w 0 \/ (live p/\ tag p<>bits)).
{ destruct Par as[(Z&_)|(V&Cut&_)];[auto|right;split;[exact V|intro E;rewrite E in Cut;lia]]. }
assert(BP:w2n p<=cap)by(destruct Cases as[->|(V&_)];[apply N.le_0_l|exact(Bound _ V)]).
intros j J;destruct(Entries j J)as(i&Cell&Kind&Pos).
assert(Live:Yj5 live ni nl i)by(unfold Yj5;tauto).
assert(Tag:Ylb tag ni nl d bits i=bits)
by(unfold Ylb;repeat destruct(decide _);intuition congruence).
assert(BoundI:w2n i<=cap)by(destruct Kind as[(V&_)| ->];auto).
assert(Other:i<>ni/\ i<>p).
{ destruct Kind as[(V&It)| ->];[pose proof(NZ i V)|];destruct Cases as[Z|(PV&PT)];split;intuition congruence. }
exists i;rewrite(YbZB s t tab nodes order cap ni nl n p ret j Range BI BL(Bound n N)BP ltac:(lia)T Read I L Sub P Run).
split;[exact Cell|split;[exact Live|split;[exact Tag|]]].
unfold YfS in*;rewrite(YbZ3 s t tab nodes order cap ni nl n p ret i 16 Range BI BL(Bound n N)BP BoundI eq_refl ltac:(discriminate) (or_intror Other)T Read I L Sub P Run);exact Pos.
Qed.
End QaZv.

Module QaZw.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA QaAk Qxy QgP QaCN QO0 Q5B.
Theorem Yd26 {F} (s t:state 64 F)tab nodes next successor bit ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Yan s tab 72 next ->next<>n2w 0 ->YkI s nodes next 0 successor ->Yan s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next/\(forall k,List.In k[0;8;16;24] ->memaddrs s(YbO nodes next(n2w k))) /\forall a,memory t a=initialized_word YbVy nodes next bit a
(if decide(a=(tab+n2w 72)%w)then Word successor else memory s a).
Proof.
intros C T Bit[D H]NZ Link Ns Run.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y22,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbR entry z tab nodes next successor id C Ns Link eq_refl D H NZ Call)as(_&Count).
destruct(YbVx entry z tab next id eq_refl D H NZ Call)as(-> &Unchanged).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Yez 40)=Some(ValWord nodes)).
{ apply(Ydg _ _ _ _ Tp);[change(memaddrs z(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Call));exact(proj1 Ns)|].
assert(Ne:(tab+n2w 40)%w<>(tab+n2w 72)%w)by(intro Eq;pose proof(proj1(Ydn tab 40 72 ltac:(reflexivity)ltac:(reflexivity))Eq);discriminate).
exact(eq_trans(Unchanged _ Ne)(proj2 Ns)). }
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(v&last&Get&Init& ->);change(eval pre(Yez 40)=Some v)in Get;rewrite Read in Get;injection Get as<-.
lazymatch type of Init with evaluate(_,?st)=_=>set(stores:=st)in Init end.
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
assert(Np:Ya pre(strlit "n")next)by apply YaS.
assert(Dom:forall k,List.In k[0;8;16;24] ->memaddrs s(YbO nodes next(n2w k))).
{ intros k In;change(memaddrs entry(YbO nodes next(n2w k)));rewrite<-(proj1(evaluate_invariants _ _ _ _ Call)).
change(memaddrs stores(YbO nodes next(n2w k))).
apply(YbZC YbVy stores last nodes next bit ret ltac:(apply YaS)
ltac:(apply Yat;[discriminate|exact Np])ltac:(apply Yat;[discriminate|exact Bp])Init k In). }
destruct(YbW6 YbVy stores last nodes next bit ret ltac:(apply YaS)
ltac:(apply Yat;[discriminate|exact Np])ltac:(apply Yat;[discriminate|exact Bp])Init)as(-> &Mem).
split;[reflexivity|split;[exact Dom|intros a]];change(memory(last)a=initialized_word YbVy nodes next bit a(if decide(a=(tab+n2w 72)%w)then Word successor else memory s a));rewrite Mem;change(memory stores a)with(memory z a).
destruct(decide(a=(tab+n2w 72)%w))as[->|Ne];[unfold Yj in Count;rewrite Count|rewrite Unchanged by exact Ne];reflexivity.
Qed.
End QaZw.

Module QaZx.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QKT QNA QaAk Qxy QaAp QIX QkV QxG QgP QyE QaZw.
Theorem Yd27 {F} (s t:state 64 F)tab nodes order next successor cap bit ret:
YlW tab nodes order cap ->w2n next<=cap ->
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->
Yan s tab 72 next ->next<>n2w 0 ->YkI s nodes next 0 successor ->Yan s tab 40 nodes ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord next/\Yfq t nodes next 24 bit/\
(forall off,off<64 ->Yj t tab off=Yj s tab off) /\
(forall i off,w2n i<=cap ->i<>next ->off<32 ->
memory t(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory t(Yfl order j)=memory s(Yfl order j)).
Proof.
intros Layout Next Code T Bit Head NZ Link Ns Run;pose proof Layout as(Lo&NR&OR).
destruct(Yd26 s t tab nodes next successor bit ret Code T Bit Head NZ Link Ns Run)as(Id&Dom&Mem).
assert(Sep:Yvc tab nodes cap)by(unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]).
assert(Keep:forall cell,cell<>(tab+n2w 72)%w ->~YUF nodes next cell ->memory t cell=memory s cell).
{ intros cell D Out;rewrite Mem,YTb by exact Out;destruct(decide _);congruence. }
split;[exact Id|split;[unfold Yfq;rewrite Mem,YbW8 by auto;reflexivity|]].
split.
- intros off Less;apply Keep.
+intro Eq;apply(proj1(Ydn tab off 72 ltac:(change(off<18446744073709551616);lia)ltac:(reflexivity)))in Eq;lia.
+intros(k&In&Eq);assert(K:k<32)by(cbn[List.In]in In;lia).
exact(Yy7 tab nodes cap next(n2w k)off Sep Next ltac:(rewrite w2n_n2w,N.mod_small;[exact K|change(k<18446744073709551616);lia])ltac:(lia)Eq).
- split.
+intros i off I Diff O;apply Keep.
*intro Eq;apply(Yy7 tab nodes cap i(n2w off)72 Sep I ltac:(rewrite w2n_n2w,N.mod_small;[exact O|change(off<18446744073709551616);lia])ltac:(reflexivity));symmetry;exact Eq.
*intros(k&In&Eq);apply Diff;apply(proj1(YbXg nodes order cap i next off k NR I Next O ltac:(cbn[List.In]in In;lia)Eq)).
+intros j J;apply Keep.
*intro Eq;apply(f_equal w2n)in Eq;rewrite(YMy _ _ _ OR J)in Eq;unfold word_add in Eq;rewrite w2n_n2w in Eq;
change(w2n(n2w 72:word 64))with 72 in Eq;change(dimword 64)with 18446744073709551616 in Eq;pose proof(w2n_lt nodes);rewrite N.mod_small in Eq by lia;lia.
*intros(k&In&Eq);apply(proj1(YbXE tab nodes order cap next next j k Layout Next Next J ltac:(cbn[List.In]in In;lia)));symmetry;exact Eq.
Qed.
End QaZx.

Module QaZy.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q6N QLe Q1F Ql1 QZc QY7 QaZs QaZv QWa QaJo QaZi QaZw QaZx.
Theorem Yd28 {F} (s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
Yzx s tab ni size stride keys nodes order count cap ->Yan s tab 56 root ->
YIM s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
(YDT s tab ni(n2w cap) \/ (Yan s tab 72 ni/\ exists successor,YkI s nodes ni 0 successor)) ->code s=Yi ->Ya s(strlit "d")d ->YkI s nodes nl 24 bits ->w2n(Ykd s nodes nl 16)<=cap ->
(forall j,w2n j<w2n count ->exists i,memory s(Yfl order j)=Word i/\((live i/\ tag i=bits) \/i=nl) /\ YfS(memory s)nodes i 16=j) ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
Yx0 t tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni nl)(Ylb tag ni nl d bits).
Proof.
intros bits Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict Head Code Bit TL Ord Entries T L N P Run.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Layout as(Ranges&BI&Count&_&_&_&_&_&_&Ns&_).
assert(Ix:w2n ni<=w2n(n2w cap:word 64)).
{ pose proof Ranges as(Lo&NR&OR);change(w2n Yz)with 2952790016 in OR;rewrite w2n_n2w,N.mod_small;[exact BI|change(cap<18446744073709551616);lia]. }
assert(Domain:forall off,off=8 \/off=16 \/off=24 ->memaddrs s(YbO nodes ni(n2w off))).
{ intros off Test;destruct Head as[H|(H&successor&Link)].
- apply(YbZD entry z tab nodes ni(n2w cap)d id Code eq_refl eq_refl H Ix Ns Call);cbn[List.In];intuition congruence.
- destruct(Yd26 entry z tab nodes ni successor d id Code eq_refl eq_refl H IZ Link Ns Call)as(_&D&_);apply D;cbn[List.In];intuition congruence. }
assert(Effects:id=ValWord ni/\ Yfq z nodes ni 24 d/\
(forall off,off<64 ->Yj z tab off=Yj s tab off) /\
(forall i off,w2n i<=cap ->i<>ni ->off<32 ->memory z(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))) /\
(forall j,w2n j<=cap ->memory z(Yfl order j)=memory s(Yfl order j))).
{ destruct Head as[H|(H&successor&Link)].
- exact(YbXi entry z tab nodes order ni cap d id Ranges BI Code eq_refl eq_refl H Ns Call).
- exact(Yd27 entry z tab nodes order ni successor cap d id Ranges BI Code eq_refl eq_refl H IZ Link Ns Call). }
destruct Effects as(-> &Internal&Header&Other&Order).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Lay:Yzx pre tab ni size stride keys nodes order count cap)by exact(YacE s pre _ _ _ _ _ _ _ _ _ Dom Header Layout).
pose proof Tree as(_&Top&Bounds&_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off V Small;apply Other;[apply Bounds;exact V|intro Eq;apply Fresh;rewrite<-Eq;exact V|exact Small]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off V Small;split;[exact(Field i off V Small)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(Yx0 fin tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni nl)(Ylb tag ni nl d bits)).
apply(Yd25 pre fin tab nodes order keys size stride cap root count ni nl n p d live tag ret Lay).
- destruct Root as(RD&Cell);split;[rewrite Dom;exact RD|change(Yj z tab 56=Word root);rewrite Header by lia;exact Cell].
- exact Tr.
- exact(Yd21 s(memory pre)nodes nodes root bits live tag Links(proj1 Tree)Top Field).
- exact BL.
- exact Dist.
- exact IZ.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- split;[exact Internal|rewrite Dom;apply Domain;auto].
- destruct TL as(Val&M);split;[unfold Yfq;change(memory pre)with(memory z);rewrite(Other nl 24 BL ltac:(congruence)ltac:(lia));exact Val|rewrite Dom;exact M].
- unfold Ykd;change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Ord.
- rewrite Dom;apply Domain;auto.
- rewrite Dom;apply Domain;auto.
- intros j J;destruct(Entries j J)as(i&E&Kind&Pos);exists i;split;[change(memory pre)with(memory z);rewrite(Order j ltac:(lia));exact E|].
split;[exact Kind|]. unfold YfS;destruct Kind as[(V&_)| ->].
+rewrite(Field i 16 V eq_refl);exact Pos.
+change(memory pre)with(memory z);rewrite(Other nl 16 BL ltac:(congruence)ltac:(lia));exact Pos.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.

Theorem Yd29 {F} (s t:state 64 F)tab nodes order keys size stride cap root count ni nl n p d live tag ret:
let bits:=(n2w size*n2w 8)%w in
Yzx s tab ni size stride keys nodes order count cap ->Yan s tab 56 root ->
YIM s nodes root bits cap live tag ->journal_parent_links(memory s)nodes root bits live tag ->
w2n nl<=cap ->ni<>nl ->ni<>n2w 0 ->nl<>n2w 0 ->~live ni ->~live nl ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YDT s tab ni(n2w cap) ->code s=Yi ->Ya s(strlit "d")d ->YkI s nodes nl 24 bits ->w2n(Ykd s nodes nl 16)<=cap ->
(forall j,w2n j<w2n count ->exists i,memory s(Yfl order j)=Word i/\((live i/\ tag i=bits) \/i=nl) /\ YfS(memory s)nodes i 16=j) ->
Ya s(strlit "t")tab ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
Yx0 t tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni nl)(Ylb tag ni nl d bits).
Proof.
intros bits Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict Head Code Bit TL Ord Entries T L N P Run.
exact(Yd28 s t tab nodes order keys size stride cap root count ni nl n p d live tag ret
Layout Root Tree Links BL Dist IZ LZ Fresh Free Sub Par Strict(or_introl Head)Code Bit TL Ord Entries T L N P Run).
Qed.
End QaZy.

Module QaZz.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7 QaZy QWa QaZs QaZi QaJo.
Theorem Yd2A {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next n p d live tag value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->w2n next+1<=cap ->w2n pos<cap ->next<>n2w 0 ->
~live ni ->~live next ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
Yx0 t tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni next)(Ylb tag ni next d bits).
Proof.
intros ni count bits Lay((Ranges&_&_&_&_&_&Root&Tree&Index) &Links&Items)Head Room Pos LZ Fresh Free Sub Par Strict M T Bit V N P Run.
pose proof(journal_live_nonzero _ _ _ _ _ _ Links)as NZ.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y5j entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbWd entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZE entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YDT pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
change(Yx0 fin tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni next)(Ylb tag ni next d bits)).
apply(Yd29 pre fin tab nodes order keys size stride cap root count ni next n p d live tag ret
(YXG pre tab keys nodes order count size stride cap ni Layout ltac:(lia))).
- exact(YbZF entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root).
- exact Tr.
- exact(Yd21 s(memory pre)nodes nodes root bits live tag Links(proj1 Tree) (proj1(proj2 Tree))Field).
- exact B.
- intro Eq;rewrite Eq in IS;lia.
- intro Eq;rewrite Eq in IS;change(0=w2n next+1)in IS;lia.
- exact LZ.
- exact Fresh.
- exact Free.
- exact Sub.
- exact Pr.
- exact Strict.
- exact Alloc.
- exact(eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M)).
- apply Yat;[discriminate|exact Bit].
- rewrite word_mul_n2w;exact Tag.
- change(w2n(Ykd z nodes next 16)<=cap);rewrite(link_value _ _ _ _ _ Back);lia.
- intros j J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
+destruct(Items j Prior)as(i&E&Valid&Tag' &Position);exists i;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold YfS;rewrite(Field i 16 Valid eq_refl);exact Position].
+assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold YfS,Yfq in*;change(memory pre)with(memory z);rewrite Back;reflexivity.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
End QaZz.

Module Qaa0.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QWa QaZz.
Theorem Yd2B {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next d live tag value key stored leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YJ6 s nodes live tag stored bits ->YcT s key d<>YcT s(stored leaf)d ->
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
exists p,Yx0 t tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni next)(Ylb tag ni next d bits).
Proof.
intros ni count bits Lay Index Head Positive Room Pos Before M T D V Key Cut Leaf Parts Diff Path Run.
pose proof(proj1 Index)as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(NextNZ:next<>n2w 0)by(intro E;rewrite E in Positive;contradiction(N.lt_irrefl 0 Positive)).
assert(Fresh:~live ni)by(intro H;specialize(Before _ H);lia).
assert(Free:~live next)by(intro H;specialize(Before _ H);lia).
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaL s t Yjy nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts Diff Path
(Ydg s tab 40 nodes T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&_) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Post:Yx0 fin tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni next)(Ylb tag ni next d bits)).
{ apply(Yd2A u fin tab keys nodes order pos size stride cap root next i p d live tag value ret);try assumption.
all:first[change(YdE(Yl u)tab keys nodes order pos size stride cap)|change(Yx0(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydf(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yk7(Yl u)nodes)root d p i)|change(mapped(Yl u))];rewrite Fr;assumption. }
exists p.
change(Yx0(Yl t)tab nodes order(YpI p ni root)(n2w size)count cap(Yj5 live ni next)(Ylb tag ni next d bits));rewrite<-Final;exact Post.
Qed.
End Qaa0.

Module Qaa1.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QWa QaZr Qaa0.
Definition Yd2C {F} (s:state 64 F)tab nodes order root size pos next cap live tag:=
Yx0 s tab nodes order root(n2w size)pos cap live tag \/
exists p d,Yx0 s tab nodes order(YpI p(next+n2w 1)%w root)(n2w size)(pos+n2w 1)%w cap
(Yj5 live(next+n2w 1)%w next)(Ylb tag(next+n2w 1)%w next d(n2w size*n2w 8)%w).
Theorem Yd2D {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->YuM s tab nodes order root size pos cap live tag stored ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->size=20 \/size=52 ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->Yd2C t tab nodes order root size pos next cap live tag.
Proof.
intros stored bits Lay Routed Linked Head Positive Room Pos Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbH s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
change(Yx0(Yl t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
apply(Yd20 pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Linked Live Tag).
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&_).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[->| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Yd2B pre fin tab keys nodes order pos size stride cap root next d live tag value key stored leaf ret Lay Linked Head Positive Room Pos Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(change(YcT s key d<>YcT s(stored leaf)d);rewrite Side,Opp;destruct side;discriminate)Path New)as(p&Post).
exists p,d;change(Yx0(Yl t)tab nodes order(YpI p(next+n2w 1)%w root)(n2w size)(pos+n2w 1)%w cap(Yj5 live(next+n2w 1)%w next)(Ylb tag(next+n2w 1)%w next d bits));rewrite Frame;exact Post.
Qed.
Theorem Yd2E {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key ret:
let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->YuM s tab nodes order root size pos cap live tag stored ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
size=20 \/size=52 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yd2C t tab nodes order root size pos next cap live tag.
Proof.
intros stored Lay Routed Linked Head Positive Room Pos Before M T V K Width Run.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Yd2C last tab nodes order root size pos next cap live tag).
apply(Yd2D st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdE(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbN s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Yx0(Yl st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Linked.
- change(Ydf(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Positive.
- exact Room.
- exact Pos.
- exact Before.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qaa1.

Module Qaa2.
Import Base Classical.
Import words.
Import panSem.
Import QWa Qjx QaH QaZT QgP QJn QaCf Qaa1 QLe Q1F Qlj QaJo.
Open Scope N_scope.

Lemma Yd2F {F} (s:state 64 F)tab nodes order root1 root2 bytes a b cap l1 l2 t1 t2:
YCz s tab nodes order root1 bytes a cap l1 t1 ->
YCz s tab nodes order root2 bytes b cap l2 t2 ->
a=b/\root1=root2/\forall i,l1 i ->l2 i ->t1 i=t2 i.
Proof.
intros(_&_&_& [_ A] &_&_& [_ R] & (Tree&_) &_)
(_&_&_& [_ B] &_&_& [_ S] & (Other&_) &_).
split;[congruence|split;[congruence|]].
intros i L V;destruct(Tree i L)as[X _];destruct(Other i V)as[Y _].
pose proof(Y1I _ _ _ _ _ X);pose proof(Y1I _ _ _ _ _ Y);congruence.
Qed.

Definition Yd2G {F} (s:state 64 F)tab keys nodes order root size stride pos cap live tag:=
YuM s tab nodes order root size pos cap live tag(fun i=>slot_address keys i stride) /\
Yx0 s tab nodes order root(n2w size)pos cap live tag.

Theorem Yd2H {F} (s:state 64 F)tab keys nodes order root size stride pos next cap live tag:
pos<>(pos+n2w 1)%w ->
Ybc3 s tab keys nodes order root size stride pos next cap live tag ->
Yd2C s tab nodes order root size pos next cap live tag ->
Yd2G s tab keys nodes order root size stride pos cap live tag \/
exists p d,Yd2G s tab keys nodes order(YpI p(next+n2w 1)%w root)size stride(pos+n2w 1)%w cap
(Yj5 live(next+n2w 1)%w next)(Ylb tag(next+n2w 1)%w next d(n2w size*n2w 8)%w).
Proof.
intros Room[R|(p&d&R)] [L|(q&e&L)];try solve[left;split;assumption].
all:destruct(Yd2F s tab nodes order _ _ _ _ _ cap _ _ _ _(proj1 R)(proj1 L))as(Count&Root&Tags);try congruence.
set(ni:=(next+n2w 1)%w)in*.
assert(New:Yj5 live ni next ni)by(unfold Yj5;auto).
specialize(Tags ni New New);unfold Ylb in Tags;destruct(decide(ni=ni))in Tags;[|contradiction];subst e.
right;exists p,d;split;[exact R|rewrite Root;exact L].
Qed.
End Qaa2.

Module Qaa3.
Import Base Classical.
Import words.
Import lemmas.
Import panLang.
Import panSem.
Import SourceSemantics.
Import QZ Qxq Qit.

Import finite_map.
Import string.
Import mlstring.
Import asm.

Import panProps.
Import Ast.
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT Qae QaG QaK QaZ Qay QaD Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs QdM Qlw QiG Qm4 QuW Qw4 Qej Qec QaH QoT QyD Qdj QKT QNA Qa1 Qeg Q9E QgP QaAl QaAk QxG QrM.
Lemma Yd2I {F} (s t:state 64 F)tab nodes idx bytes pos order cap ret value:
YlW tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "n")idx ->
Ya s(strlit "klen")bytes ->Ya s(strlit "pos")pos ->Yan s tab 48 order ->
memory s(YbO nodes idx(n2w 0))=value ->evaluate(YaYk,s)=(Some(panSem.Return ret),t) ->
memory t(YbO nodes idx(n2w 0))=value.
Proof.
intros R Ix P T B I K LP[D O]Pos Run.
destruct(YaZR _ _ _ _ _ _ R Ix P)as(A&B' &C&E&_).
pose proof(YbWJ s t tab nodes idx bytes pos order ret T B I K LP D O A B' C E Run)as Mem.
rewrite Mem;[exact Pos|apply YbW7;[reflexivity|reflexivity|discriminate]| |].
- destruct R as(Low&NR&OR);change(w2n Yz)with 2952790016 in OR.
intro Eq;apply(f_equal w2n)in Eq;rewrite(Yq7 nodes idx(n2w 0)cap ltac:(change(dimword 64)with 18446744073709551616;lia)Ix ltac:(reflexivity))in Eq.
unfold Yfl,word_add,word_mul in Eq;rewrite !w2n_n2w in Eq;change(w2n(n2w 8:word 64))with 8 in Eq;change(dimword 64)with 18446744073709551616 in*;repeat rewrite N.mod_small in Eq by lia;lia.
- intro Eq;apply(YaYA tab nodes cap idx(n2w 0));[destruct R as(Lo&NR&OR);unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|symmetry;exact Eq].
Qed.

Theorem Yd2J {F} (s t:state 64 F)tab nodes idx bytes value pos order cap ret:
YlW tab nodes order cap ->w2n idx<=cap ->w2n pos<=cap ->
Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->Ya s(strlit "klen")bytes ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yan s tab 40 nodes ->Yan s tab 24 pos ->Yan s tab 48 order ->
evaluate(YaZC,s)=(Some(panSem.Return ret),t) ->
memory t(YbO nodes idx(n2w 0))=Word(n2w 0).
Proof.
intros Layout Ix Bound T I K V(Dn&Mn)Count Ord Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&last&Read&Body& ->).
change(eval s(Yez 40)=Some v)in Read;rewrite(Ydg _ _ _ _ T Dn Mn)in Read;injection Read as<-.
set(one:=set_var(strlit "nodes") (ValWord nodes)s)in*.
assert(B:Ya one(strlit "nodes")nodes)by apply YaS.
assert(I1:Ya one(strlit "n")idx)by(apply Yat;[discriminate|exact I]).
destruct(YcO _ _ _ _ _ _ Body)as(u&S0&Tail).
pose proof(Yac7 one u tab nodes order idx cap(n2w 0) (panLang.Const(n2w 0))_ Layout Ix ltac:(reflexivity)B I1 eq_refl S0)as F0.
destruct F0 as(Lu&Du&Hu).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
assert(Iu:Ya u(strlit "n")idx)by(unfold Ya;rewrite Lu;exact I1).
assert(Vu:eval u(Var Local(strlit "value"))=Some(Val value))by(cbn[eval];rewrite Lu;unfold one;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
destruct(YcO _ _ _ _ _ _ Tail)as(z&S8&More).
destruct(Yac7 u z tab nodes order idx cap(n2w 8)_ _ Layout Ix ltac:(reflexivity)Bu Iu Vu S8)as(Lz&Dz&Hz).
assert(Tz:Ya z(strlit "t")tab)by(unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ More)as(v&fin&Read&Writes& ->).
change(eval z(Yez 24)=Some v)in Read.
assert(CountZ:Yan z tab 24 pos).
{ destruct Count as(D&C);split;[rewrite Dz,Du|rewrite Hz,Hu by reflexivity];assumption. }
rewrite(Ydg _ _ _ _ Tz(proj1 CountZ) (proj2 CountZ))in Read;injection Read as<-.
set(pre:=set_var(strlit "pos") (ValWord pos)z)in*.
assert(P:Ya pre(strlit "pos")pos)by apply YaS.
assert(Bp:Ya pre(strlit "nodes")nodes)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Bu]).
assert(Ip:Ya pre(strlit "n")idx)by(apply Yat;[discriminate|unfold Ya;rewrite Lz;exact Iu]).
destruct(YcO _ _ _ _ _ _ Writes)as(endst&S16&Mark).
destruct(Yac7 pre endst tab nodes order idx cap(n2w 16) (Var Local(strlit "pos"))_ Layout Ix ltac:(reflexivity)Bp Ip P S16)as(Le&De&He).
assert(OrdE:Yan endst tab 48 order).
{ destruct Ord as(D&C);split;[rewrite De;change(memaddrs z(tab+n2w 48)%w);rewrite Dz,Du|rewrite He by reflexivity;change(Yj z tab 48=panSem.Word order);rewrite Hz,Hu by reflexivity];assumption. }
assert(Value:memory z(YbO nodes idx(n2w 0))=Word(n2w 0)).
{ destruct(Yblo u z _ _ _ _(YB4 u _ _ _(n2w 8)Bu Iu)Vu S8)as(_&_&Keep).
rewrite Keep by(apply YbW7;[reflexivity|reflexivity|discriminate]).
exact(proj1(proj2(YbH one u _(panLang.Const(n2w 0))_ _(YB4 one _ _ _(n2w 0)B I1)eq_refl S0))). }
destruct(YbH pre endst _(Var Local(strlit "pos"))_ _(YB4 pre _ _ _(n2w 16)Bp Ip)P S16)as(_&_&Other).
change(memory fin(YbO nodes idx(n2w 0))=Word(n2w 0)).
eapply(Yd2I endst fin tab nodes idx bytes pos order cap ret(Word(n2w 0))Layout Ix Bound);try exact Mark;try exact OrdE.
all:try(unfold Ya;rewrite Le;first[exact Bp|exact Ip|exact P|apply Yat;[discriminate|first[exact Tz|unfold Ya;rewrite Lz,Lu;apply Yat;[discriminate|exact K]]]]).
rewrite Other;[exact Value|apply YbW7;[reflexivity|reflexivity|discriminate]].
Qed.
Theorem Yd2K {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
code s=Yi ->Ya s(strlit "t")tab ->Ya s(strlit "n")idx ->
FLOOKUP(locals s) (strlit "value")=Some(Val value) ->
Yzx s tab idx size stride keys nodes order pos cap ->
evaluate(Y1e,s)=(Some(panSem.Return ret),t) ->
memory t(YbO nodes idx(n2w 0))=Word(n2w 0).
Proof.
intros Code T I V(Ranges&Ix&Bound&Low&Room&Small&Len&Str&Key&Nodes&Count&Ord)Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last&Read&Tail& ->).
rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
set(one:=set_var(strlit "klen") (ValWord(n2w size))s)in*.
assert(T1:Ya one(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(w&fin&Read&Body& ->).
rewrite(Ydg _ _ _ _ T1(proj1 Str) (proj2 Str))in Read;injection Read as<-.
set(two:=set_var(strlit "stride") (ValWord(n2w stride))one)in*.
assert(T2:Ya two(strlit "t")tab)by(apply Yat;[discriminate|exact T1]).
assert(I2:Ya two(strlit "n")idx)by(repeat(apply Yat;[discriminate|]);exact I).
assert(K2:Ya two(strlit "klen") (n2w size))by(apply Yat;[discriminate|apply YaS]).
destruct(Ydq _ _ _ _ _(Ymh Y7v eq_refl)Body)as(u&Copy&Stores).
assert(Id:Ya two(strlit "n") (n2w(w2n idx)))by(now rewrite n2w_w2n).
destruct(YaZB two u tab keys nodes(w2n idx)stride size Code T2(proj1 Key) (proj2 Key)Id(YaS _ _ _)K2 Low Room ltac:(pose proof(w2n_lt nodes);lia)Small Copy)as(Lu&Hu&_).
pose proof(proj1(evaluate_invariants _ _ _ _ Copy))as Du.
assert(Slots:forall f x,f+8<=88 ->Yan s tab f x ->Yan u tab f x).
{ intros f x B(D&C);split;[rewrite Du|rewrite Hu by exact B];assumption. }
assert(Vu:FLOOKUP(locals u) (strlit "value")=Some(Val value))by(rewrite Lu;unfold two,one;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
exact(Yd2J u fin tab nodes idx(n2w size)value pos order cap ret Ranges Ix Bound
ltac:(unfold Ya;rewrite Lu;exact T2)ltac:(unfold Ya;rewrite Lu;exact I2)ltac:(unfold Ya;rewrite Lu;exact K2)Vu
(Slots 40 _ ltac:(lia)Nodes) (Slots 24 _ ltac:(lia)Count) (Slots 48 _ ltac:(lia)Ord)Stores).
Qed.

Import Qxy Q7O.
Theorem Yd2L {F} (s t:state 64 F)tab next size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)next cap stride ->w2n next<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->
Yfq t nodes next 0(n2w 0).
Proof.
intros M T V Head Ix P Layout0 Run.
pose proof Layout0 as(Ranges&Low&Room&_&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yz)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y26 in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.

assert(H:YDT entry tab next(n2w cap))by(intros off w Case;apply Head;destruct Case as[Eq|[Eq|Eq]];auto).
assert(Ixw:w2n next<=w2n(n2w cap:word 64))by(rewrite w2n_n2w,N.mod_small by lia;exact Ix).
pose proof(YbWW entry z tab next(n2w cap)id(proj1 M)eq_refl H Ixw Node)as Gz.
destruct(YaZ9 entry z tab next(n2w cap)id eq_refl H Ixw Node)as(-> &Changed&Outside).
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
assert(Dz:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Node)).
assert(Post:forall off w,off+8<=88 ->off<>64 ->Yan s tab off w ->Yan pre tab off w).
{ intros off w B Diff[Dom Old];split;[rewrite Dz;exact Dom|].
change(memory z(tab+n2w off)%w=panSem.Word w);rewrite Outside;[exact Old|].
intro Eq;apply Ydn in Eq;[lia|change(off<18446744073709551616);lia|reflexivity]. }
assert(HeadP:Ydf pre tab(n2w 0) (next+n2w 1)%w cap stride).
{ intros off w Case;destruct Case as[[= -> ->]|[[= -> ->]|[[= -> ->]|[= -> ->]]]].
1,3,4:apply Post;[lia|discriminate|apply Head;auto 8].
split;[rewrite Dz;exact(proj1(Head 64 next(or_intror(or_introl eq_refl))))|exact Changed]. }
assert(LayoutP:YdE pre tab keys nodes order pos size stride cap).
{ unfold YdE;repeat first[assumption|solve[eapply Post;[lia|discriminate|assumption]]|split|lia]. }
assert(Ready:Yzx pre tab next size stride keys nodes order pos cap).
{ destruct LayoutP as(R&KL&KR&W&S&L&StrideSlot&KeySlot&NodeSlot&LengthSlot&OrderSlot).
assert(Times:w2n next*stride<=cap*stride)by(apply N.mul_le_mono_r;exact Ix).
unfold Yzx;repeat first[assumption|split|lia]. }
pose proof(Yd2K pre fin tab next size stride keys nodes order pos cap value ret Cp Tp(YaS _ _ _)Vp Ready Tail)as Result.
exact Result.
Qed.
End Qaa3.

Module Qaa4.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qdj QO0 QKT Quy QdI QcN Qoe Qac.

Import QxG Qxy Qsp Qaa3 QaCH QWa QaJo QaZi QaZe Qjc.
Lemma Yd2M {F} (s t:state 64 F)tab nodes order cap idx ret:
YlW tab nodes order cap ->w2n idx<=cap ->Ya s(strlit "t")tab ->Ya s(strlit "nl")idx ->
Yfq s nodes idx 0(n2w 0) ->evaluate(YaYq,s)=(Some(panSem.Return ret),t) ->Yfq t nodes idx 0(n2w 0).
Proof.
intros(Lo&NR&OR)Ix T I Parent Run.
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&End).
destruct(YbH _ _ _(Var Local(strlit "nl"))_ _(Ybd _ _ _(n2w 56)T)I Put)as(_&_&Other).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate].
change(Yfq u nodes idx 0(n2w 0));unfold Yfq;rewrite Other;[exact Parent|].
intro Eq;apply(Yy7 tab nodes cap idx(n2w 0)56);[unfold Yvc;pose proof(w2n_lt order);split;[lia|split;[lia|auto]]|exact Ix|reflexivity|reflexivity|symmetry;exact Eq].
Qed.
Lemma Yd2N {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Ydf s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(YrC,s)=(Some(panSem.Return ret),t) ->Yfq t nodes idx 0(n2w 0).
Proof.
intros M T V Head Ix Bound Layout Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->).

cbn[extra.OPT_MMAP eval]in A;rewrite T,V in A;destruct(FLOOKUP(locals s)(strlit "key"));[injection A as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L.
rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y5j entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as(Id&G&H&Lay).
pose proof(Yd2L entry z tab idx size stride keys nodes order pos cap value val M eq_refl eq_refl Head Ix Bound Layout Call)as Parent.
subst val;lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
exact(Yd2M pre u tab nodes order cap idx ret(proj1 Layout)Ix(Yat s(strlit "nl") (ValWord idx) (strlit "t")tab ltac:(discriminate)T) (YaS _ _ _)Parent Tail).
Qed.
Theorem Yd2O {F} (s t:state 64 F)tab idx size stride keys nodes order pos cap value ret:
mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->
Yd6 s tab ->Ydf s tab(n2w 0)idx cap stride ->w2n idx<=cap ->w2n pos<cap ->
YdE s tab keys nodes order pos size stride cap ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yfq t nodes idx 0(n2w 0).
Proof.
intros M T V Empty Head Ix Bound Layout Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&_&R1& ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&_&R2& ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as<-|discriminate A].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YaZH entry z tab val eq_refl Empty Call)as ->.
pose proof(YyK entry z _(proj1 M)Call)as Frame.
assert(Mem:memory z=memory s)by exact(f_equal(@memory 64 F)Frame).
assert(Gl:globals z=globals s)by exact(f_equal(@globals 64 F)Frame).
pose proof(proj1(evaluate_invariants _ _ _ _ Call))as Dom;change(memaddrs z=memaddrs s)in Dom.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(kptr&fin&_&Branch& ->).
lazymatch type of Branch with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(T0:Ya st0(strlit "t")tab)by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(V0:FLOOKUP(locals st0)(strlit "value")=Some(Val value))by(unfold st0,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Zero:Ya st0(strlit "leaf") (n2w 0))by(unfold st0,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(G:eval st0 Ymm=Some(ValWord(n2w 1)))by(cbn[Ymm eval];rewrite Zero;reflexivity).
lazymatch type of Branch with evaluate(Seq _ ?other,_) =_=>change(evaluate(Seq(If Ymm YrC panLang.Skip)other,st0)=(Some(panSem.Return ret),fin))in Branch end.
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite G in Branch.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Branch.
destruct(evaluate(YrC,st0))as[[r|]finish]eqn:R;[injection Branch as -> ->|exact(False_ind _(YaaK st0 finish R))].
assert(Head0:Ydf st0 tab(n2w 0)idx cap stride)by(unfold Ydf,Yj;change(memaddrs st0)with(memaddrs z);change(memory st0)with(memory z);rewrite Dom,Mem;exact Head).
assert(Layout0:YdE st0 tab keys nodes order pos size stride cap)by
(change(YdE z tab keys nodes order pos size stride cap);unfold YdE,Yan,Yj;rewrite Dom,Mem;exact Layout).
exact(Yd2N st0 fin tab idx size stride keys nodes order pos cap value ret(YQ _ entry _ _ Call M)T0 V0 Head0 Ix Bound Layout0 R).
Qed.

Theorem Yd2P {F} (s:state 64 F)tab keys nodes order size stride cap:
1<=cap ->YbWe s tab keys nodes order(n2w 0) (n2w 1)size stride cap ->
Yfq s nodes(n2w 1)0(n2w 0) ->
Yx0 s tab nodes order(n2w 1) (n2w size) (n2w 1)cap(fun i=>i=n2w 1) (fun _=>n2w(size*8)).
Proof.
intros Cap Ready Parent;split;[exact(YbbJ s tab keys nodes order size stride cap Cap Ready)|].
rewrite word_mul_n2w;split.
- constructor.
+intros i ->;discriminate.
+unfold YfS,Yfq in*;rewrite Parent;reflexivity.
+intros i off L D;contradiction.
+intros i L D;contradiction.
+intros i L D;contradiction.
- destruct Ready as(_&_&_&_&Entry&Back).
intros j Small;change(w2n j<1)in Small;assert(E:w2n j=0)by lia.
rewrite<-(n2w_w2n j),E;exists(n2w 1);split;[exact Entry|].
split;[reflexivity|split;[reflexivity|unfold YfS,Yfq in*;rewrite Back;reflexivity]].
Qed.
End Qaa4.

Module Qaa5.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QlA QlV QsS QWa Qaa4.
Lemma Yd2Q {F}(s t:state 64 F)tab keys nodes order:
mapped s ->Ya s(strlit "aa")tab ->
fresh_layout s tab keys nodes order(n2w 0)20 24 64(n2w 1) ->Yd6 s tab ->
evaluate(warm_sender,s)=(None,t) ->Yx0 t tab nodes order(n2w 1) (n2w 20) (n2w 1)64(fun i=>i=n2w 1) (fun _=>n2w 160).
Proof.
intros M Aa(Lay&H)Empty Run;destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa in Args;destruct(FLOOKUP(locals s)(strlit "sender"));[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite(proj1 M)in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT.
subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
destruct(YbWh en mid tab(n2w 1)20 24 keys nodes order(n2w 0)64(panSem.Word(n2w 1))ret M eq_refl eq_refl Empty H ltac:(change(1<=64);lia)ltac:(change(0<64);lia)Lay Body)as(_&Ready).
pose proof(Yd2O en mid tab(n2w 1)20 24 keys nodes order(n2w 0)64(panSem.Word(n2w 1))ret M eq_refl eq_refl Empty H ltac:(change(1<=64);lia)ltac:(change(0<64);lia)Lay Body)as Parent.
exact(Yd2P mid tab keys nodes order 20 24 64 ltac:(lia)Ready Parent).
Qed.

Import Qa1 Q8c Q5D Qab Q6h.
Lemma Yd2R {F}(s last:state 64 F)tab:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->aligned 3 tab ->
follows_route[binding_tail;seq_second;seq_second]Ybcf s Y37 last ->
exists nodes order,Ya last(strlit "aa")tab/\ Yx0 last tab nodes order(n2w 1) (n2w 20) (n2w 1)64(fun i=>i=n2w 1) (fun _=>n2w 160).
Proof.
intros M Hp Base Lim Al Path;apply aligned_iff in Al;change(w2n tab mod 8=0)in Al.
rewrite(proj2 address_constructor_syntax)in Path;destruct Path as(q&v& [= <-] &Edge&Rest).
destruct(Yl4 _ _ _ _ _ _ _ _ s v(proj2 sender_path_checked) (proj1 M)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YbWV entry z tab 20 24 64 val M Hp Base Lim Al eq_refl eq_refl ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Body)as(-> &keys&nodes&order&Lay&H&Empty).
destruct Rest as(q&x& [= <-] &Skip&q2&y& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion Call;subst.
lazymatch goal with E:evaluate(warm_sender,?st)=(None,?t) |- _=>
exists nodes,order;split;[unfold Ya;rewrite(YhE _ _ _ _ E);apply YaS|
exact(Yd2Q st t tab keys nodes order(YQ _ _ _ _ Body M) (YaS _ _ _) (conj Lay H)Empty E)]end.
Qed.

Theorem Yd2S {F}(start last:state 64 F):
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y37 last ->
exists tab nodes order,Ya last(strlit "aa")tab/\
Yx0 last tab nodes order(n2w 1) (n2w 20) (n2w 1)64(fun i=>i=n2w 1) (fun _=>n2w 160).
Proof.
intros M Base At.
destruct(YeF _ _ _ _ _ _ sender_path_checked(proj1 M)At)as(u&Site&Path).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
rewrite(proj1 address_constructor_syntax)in Path,Site;destruct Path as(q&v& [= <-] &Edge&Tail).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Bind.
destruct(YbvW start v Ybcf M Base eq_refl Bind)as(hp&Hp&L&H&Al).
inversion Edge;subst;lazymatch goal with E:evaluate(Ybcg,u)=(None,v) |- _=>
exists hp;exact(Yd2R v last hp(YQ _ _ _ _ E Mu)Hp L H Al Tail)end.
Qed.
End Qaa5.

Module Qaa6.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QlA Qaa2 Qaa1 QLe Q1F QJn Qjx QWa Qjc QqZ Qaa5 QaCI QaCJ.
Definition Yd2T {F}(s:state 64 F)tab keys nodes order j:=exists pos next root live tag,
Ybcc s keys nodes order 64/\fresh_layout s tab keys nodes order pos 20 24 64 next/\
Yd2G s tab keys nodes order root 20 24 pos 64 live tag/\
(forall i,live i ->0<w2n i<w2n next) /\0<w2n next<=2+2*j/\w2n pos<=1+j/\w2n next=2*w2n pos.

Theorem Yd2U {F}(start s:state 64 F)m:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y37 s ->
Ybcj s m ->exists tab keys nodes order,Ya s(strlit "aa")tab/\w2n m+176<=w2n tab/\Yd2T s tab keys nodes order 0.
Proof.
intros M Base At(tab&keys&nodes&order&Aa&Low& (Fresh&oldroot&oldlive&oldtag&R&Range) &Back).
destruct(Yd2S start s M Base At)as(a&ns&ord&A&L).
unfold Ya in Aa,A;rewrite Aa in A;injection A as<-.
pose proof(proj1 R)as(_&_&_&_& [_ N] & [_ O] &_).
pose proof(proj1 L)as(_&_&_&_& [_ N'] & [_ O'] &_).
assert(ns=nodes)by congruence;subst ns.
assert(ord=order)by congruence;subst ord.
exists tab,keys,nodes,order;split;[exact Aa|split;[exact Low|]].
exists(n2w 1),(n2w 2),(n2w 1),(fun i=>i=n2w 1),(fun _:word 64=>n2w 160).
split;[exact Back|split;[exact Fresh|split]].
- split;[split;[exact(proj1 L)|split;[apply YbbL|apply YbbM]]|exact L].
- split;[intros i ->;change(0<1<2);lia|change(0<2<=2/\1<=1/\2=2*1);lia].
Qed.
End Qaa6.

Module Qaa7.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv.
Import Parameters SourceSemantics.
Import QB7 QaBe QaBf QyD Qad Qjx QQ QZ QaBi QaBj Qlw Qec QaH QiG QdM Ql6 QaBJ Qm4 Qdj QoT QRt Ql1 Q23 QgP Qxy Q5N QWa QaZi QaZs QaJo QaZe.
Definition Yd2V {F} (s:state 64 F)tab nodes order root bytes pos nl cap live tag:=
YIR s tab nodes order root bytes pos nl cap live tag/\
journal_parent_links(memory s)nodes root(bytes*n2w 8)%w live tag/\
forall j,w2n j<w2n(pos+n2w 1)%w ->exists i,memory s(Yfl order j)=Word i/\
((live i/\ tag i=(bytes*n2w 8)%w) \/i=nl) /\ YfS(memory s)nodes i 16=j.
End Qaa7.

Module Qaa8.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv.
Import Parameters SourceSemantics.
Import QB7 QaBe QaBf QyD Qad Qjx QQ QZ QaBi QaBj Qlw Qec QaH QiG QdM Ql6 QaBJ Qm4 Qdj QaE7 QaE8 Q5N QZc QY7.
Import Base Classical.
Import words.
Import panSem.
Import QaZi QgP QaZT QaJo QMS Qej QaZb.
Open Scope N_scope.

Theorem copied_journal_parents {F} (s:state 64 F) (m:YDc)nodes moved root bits live tag:
journal_parent_links(memory s)nodes root bits live tag ->
YqV s nodes bits live tag ->live root ->
(forall i off,live i ->(off=0 \/off=8 \/off=16) ->m(YbO moved i(n2w off))=memory s(YbO nodes i(n2w off))) ->
journal_parent_links m moved root bits live tag.
Proof.
intros[NZ Top Back Dist Parent]Ord Root Same.
assert(Field:forall i off,live i ->(off=0 \/off=8 \/off=16) ->YfS m moved i off=YfS(memory s)nodes i off).
{ intros i off L Fit;unfold YfS;rewrite Same by assumption;reflexivity. }
constructor.
- exact NZ.
- rewrite(Field root 0 Root ltac:(auto));exact Top.
- intros i off L Int Lane;assert(Fit:off=0 \/off=8 \/off=16)by tauto.
rewrite(Field i off L Fit).
destruct(Ord i L)as(_&_&Edges);destruct(Edges Int)as(l&h&A&B&LL&HH&_).
assert(Child:live(YfS(memory s)nodes i off)).
{ destruct Lane as[->| ->];[rewrite(Y1I _ _ _ _ _ A);exact LL|
rewrite(Y1I _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child ltac:(auto));exact(Back i off L Int Lane).
- intros i L Int;rewrite(Field i 8 L ltac:(auto)),(Field i 16 L ltac:(auto));exact(Dist i L Int).
- intros i L D;cbv zeta;rewrite(Field i 0 L ltac:(auto)).
destruct(Parent i L D)as(P&I&Edge).
rewrite(Field _ 8 P ltac:(auto)),(Field _ 16 P ltac:(auto));auto.
Qed.
Theorem Yd2W {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdE s tab keys old order count size stride cap ->
YIR s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yk7 s old)root d p n ->
Ya s(strlit "t")tab ->Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
Yjs cap stride ->YjC cap stride ->
(journal_parent_links(memory s)old root(n2w size*n2w 8)%w live tag/\
(forall j,w2n j<w2n count ->exists i,memory s(Yfl order j)=Word i/\((live i/\ tag i=(n2w size*n2w 8)%w) \/i=nl) /\ YfS(memory s)old i 16=j)) ->
evaluate(Yh guestFn_htab_new_node,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx/\exists nodes ord,YdE t tab heap nodes ord count size stride(2*cap) /\
YIR t tab nodes ord root(n2w size)pos nl(2*cap)live tag/\insertion_parent live tag(Yk7 t nodes)root d p n/\ journal_parent_links(memory t)nodes root(n2w size*n2w 8)%w live tag/\
(forall j,w2n j<w2n count ->exists i,memory t(Yfl ord j)=Word i/\((live i/\ tag i=(n2w size*n2w 8)%w) \/i=nl) /\ YfS(memory t)nodes i 16=j).
Proof.
intros count M Base Lay Stage Par T Head Hp Lim Al AO End[Greater Bound]BL Fit Large(Links&Inverse)Run.
destruct Lay as(R&KLo&KEnd&P&Width&Len&Str&K&N&Count&O).
pose proof R as(Lo&NR&OR).
destruct(Ybkp s t tab heap old order idx cap stride ret(proj1 M)R(proj2 N) (proj2 O)T Head Hp Lim Al AO End Greater Fit Large Run)as(nn&oo&PN&PO&AN&_&Above&R2&Root&Copy&OC).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
destruct(Ybkq s t tab old order nn oo root(n2w size)pos nl cap live tag p n d(YQ _ _ _ _ Run M)ltac:(lia)AN R2 Dom Root Copy OC BL P Stage Par)as(Stage2&Par2).
assert(Slots:YacJ s tab size count).
{ split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]. }
change(w2n Yz)with 2952790016 in Lim.
destruct(YbYS s t tab heap idx size stride count cap ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Slots(conj Greater Bound)ltac:(lia)Width ltac:(change(dimword 64)with 18446744073709551616;nia)Run)
as(nodes&ord&stop&Layout&_).
pose proof Layout as(_&_&_&_&_&_&_&_& [_ Node] &_& [_ Order]).
rewrite Node in PN;injection PN as<-;rewrite Order in PO;injection PO as<-.
split;[exact(proj1(Yac2 s t tab heap idx cap stride ret(proj1 M)T Head Hp ltac:(lia)Lim ltac:(pose proof(w2n_lt idx);lia)Fit Large Run))|exists nodes,ord;split;[exact Layout|split;[exact Stage2|split;[exact Par2|split]]]].
- destruct Stage as(_&Tree&_);destruct Tree as(Ordered&Top&Bounds&_).
apply(copied_journal_parents s(memory t)old nodes root(n2w size*n2w 8)%w live tag Links Ordered Top).
intros i off V[->|[->| ->]];first[exact(Copy i 0(Bounds i V)eq_refl)|exact(Copy i 1(Bounds i V)eq_refl)|exact(Copy i 2(Bounds i V)eq_refl)].
- intros j J;destruct(Inverse j J)as(i&Entry&Leaf&Ordinal).
exists i;split;[rewrite(OC j ltac:(lia));exact Entry|split;[exact Leaf|]].
assert(Ix:w2n i<=cap)by(destruct Leaf as[(V&_)| ->];[destruct Stage as(_& (_&_&B&_) &_);exact(B i V)|exact BL]).
pose proof(Copy i 2 Ix eq_refl)as Lane;change(memory t(YbO nodes i(n2w 16))=memory s(YbO old i(n2w 16)))in Lane;unfold YfS;rewrite Lane;exact Ordinal.
Qed.
End Qaa8.

Module Qaa9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv.
Import Parameters SourceSemantics.
Import QB7 QaBe QaBf QyD Qad Qjx QQ QZ QaBi QaBj Qlw Qec QaH QiG QdM Ql6 QaBJ Qm4 Qdj QaE7 QaE8 Q5N QZc QY7 QNA QaCQ QaE9 Q23 QaJo QaCP Qaa7 Qaa8 QaZs.
Theorem Yd2X {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdE s tab keys old order count size stride cap ->
Yd2V s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yk7 s old)root d p n ->
Ya s(strlit "t")tab ->Ya s(strlit "bit")d ->Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->
ret=ValWord idx/\exists nodes ord,YbbU t tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag/\ Yd2V t tab nodes ord root(n2w size)pos nl(2*cap)live tag.
Proof.
intros count M Base Layout(Stage&Links&Inverse)Par T Bit Head Hp Lim Al AO End Bound BL Fit Large Run.
pose proof Stage as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro L;specialize(Bounds idx L);lia).
assert(Dist:idx<>nl)by(intros ->;lia).
pose proof(proj1 M)as C.
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y22,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd2W entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Layout Stage Par eq_refl Head Hp Lim Al AO End Bound BL Fit Large(conj Links Inverse)Call)as(-> &nodes&ord&Layout2&Stage2&Parent&Links2&Inv2).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof(YXG pre tab heap nodes ord count size stride(2*cap)idx Layout2 ltac:(lia))as Ready.
destruct(YbbV pre fin tab heap nodes ord root size stride pos idx nl n p d(2*cap)live tag ret Ready Stage2 Parent Fresh Dist ltac:(lia) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Tail)as(Ret&Done).
split;[exact Ret|exists nodes,ord;split;[exact Done|]].
change(Yd2V fin tab nodes ord root(n2w size)pos nl(2*cap)live tag).
split;[exact(proj1(proj2 Done))|].
pose proof Ready as(Ranges&BI&Count&_&_&_&_&_&_&Ns&_).
destruct(YbbT pre fin tab nodes ord idx(2*cap)d ret Ranges BI(YaS _ _ _)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit])Ns Tail)as(_&_&Header&Other&Order).
pose proof Stage2 as(_& (Ordered&Top&B&_) &_).
assert(Field:forall i off,live i ->off<32 ->memory fin(YbO nodes i(n2w off))=memory pre(YbO nodes i(n2w off))).
{ intros i off V Small;apply Other;[exact(B i V)|congruence|exact Small]. }
split;[exact(Yd21 pre(memory fin)nodes nodes root(n2w size*n2w 8)%w live tag Links2 Ordered Top Field)|].
intros j J;change(w2n j<w2n count)in J;destruct(Inv2 j J)as(i&E&Leaf&Slot);exists i;split;[rewrite(Order j ltac:(lia));exact E|split;[exact Leaf|]].
unfold YfS;destruct Leaf as[(V&_)| ->].
- rewrite(Field i 16 V eq_refl);exact Slot.
- rewrite(Other nl 16 ltac:(lia)ltac:(congruence)ltac:(lia));exact Slot.
Qed.
End Qaa9.

Module QaaA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB.
Import alignment.
Import Q5j QcZ QU Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Qlw QyD QaBI Qjc Q4S QAH Qej QaBb QaBc QjK QaBd QaAy.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Q4S QaBc Q5j QcZ Qgv.
Import Parameters SourceSemantics.
Import QB7 QaBe QaBf QyD Qad Qjx QQ QZ QaBi QaBj Qlw Qec QaH QiG QdM Ql6 QaBJ Qm4 Qdj QaE7 QaE8 Q5N QZc QY7 QNA QaCQ QaE9 Q23 QuW QKe QaEE Q6N QLe Q1F Qaa7 Qaa9 QaZv QWa.
Theorem Yd2Y {F} (s t:state 64 F)tab heap keys old order root size pos nl idx cap stride live tag p n d ret:
let count:=(pos+n2w 1)%w in
mapped s ->sourceBase<=w2n heap ->YdE s tab keys old order count size stride cap ->
Yd2V s tab old order root(n2w size)pos nl cap live tag ->insertion_parent live tag(Yk7 s old)root d p n ->
Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->Ydf s tab(n2w 0)idx cap stride ->Yo s heap ->w2n heap<=w2n Yz ->
aligned 3 old ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->cap<w2n idx<=2*cap ->w2n nl<=cap ->
w2n pos<=cap ->nl<>n2w 0 ->(forall i,live i ->i<>n2w 0) ->~live nl ->live n ->w2n d<w2n(tag n) ->
Yjs cap stride ->YjC cap stride ->
evaluate(Yoq,s)=(Some(panSem.Return ret),t) ->
exists nodes ord,Yx0 t tab nodes ord(YpI p idx root)(n2w size)count(2*cap)(Yj5 live idx nl)(Ylb tag idx nl d(n2w size*n2w 8)%w).
Proof.
intros count M Base Lay Stage Par T Bit L N P Head Hp Lim Al AO End Bound BL Pos LZ NZ Free Sub Strict Fit Large Run.
pose proof(proj1 Stage)as(_& (_&_&Bounds&_) &_);assert(Fresh:~live idx)by(intro V;specialize(Bounds idx V);lia).
assert(IZ:idx<>n2w 0)by(intro E;rewrite E in Bound;change(cap<0<=2*cap)in Bound;lia).
pose proof(proj1 M)as Code.
change Yoq with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yut)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Yd2X entry z tab heap keys old order root size pos nl idx cap stride live tag p n d id M Base Lay Stage Par eq_refl eq_refl Head Hp Lim Al AO End Bound BL Fit Large Call)as(-> &moved&ord& (Layout& (Root&Tree&Leaf&Back&Entries) &Parent&Internal&D8&D16) & (_&Links&Inverse)).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
exists moved,ord;change(Yx0 fin tab moved ord(YpI p idx root)(n2w size)count(2*cap)(Yj5 live idx nl)(Ylb tag idx nl d(n2w size*n2w 8)%w)).
apply(Yd25 pre fin tab moved ord heap size stride(2*cap)root count idx nl n p d live tag ret Layout Root Tree Links ltac:(lia)ltac:(intro E;rewrite E in Bound;lia)IZ LZ Fresh Free Sub Parent Strict Internal Leaf).
- change(w2n(Ykd z moved nl 16)<=2*cap);rewrite(link_value _ _ _ _ _ Back);lia.
- exact D8.
- exact D16.
- exact Inverse.
- apply Yat;[discriminate|exact T].
- apply YaS.
- apply Yat;[discriminate|exact L].
- apply Yat;[discriminate|exact N].
- apply Yat;[discriminate|exact P].
- exact Tail.
Qed.
End QaaA.

Module QaaB.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaJo QaZs Qaa7 QaaA QWa Qjc.
Theorem Yd2Z {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next n p d live tag value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->w2n next=cap ->sourceBase<=w2n heap ->Yo s heap ->w2n heap<=w2n Yz ->aligned 3 nodes ->aligned 3 order ->w2n order+(cap+1)*8<=w2n heap ->Yjs cap stride ->YjC cap stride ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live next ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
exists moved ord,Yx0 t tab moved ord(YpI p ni root)(n2w size)count(2*cap)(Yj5 live ni next)(Ylb tag ni next d bits).
Proof.
intros ni count bits Lay((Ranges&_&_&_&_&_&Root&Tree&Index) &Links&Items)Head AtCap Base Hp Lim AN AO End Fit Large Pos LZ NZ Free Sub Par Strict M T Bit V N P Run.
change Yjy with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Yoq)in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(Small:cap+2<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(B:w2n next<=cap)by lia.
assert(IS:w2n ni=w2n next+1)by(apply Yq;lia).
assert(CS:w2n count=w2n pos+1)by(apply Yq;lia).
destruct(Y5j entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head B Pos Lay Call)as(-> &Gl&Next&Layout).
destruct(YbWd entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Tag&E1&Back).
destruct(YbZE entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call)as(Old&Entries).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Dom:memaddrs pre=memaddrs s)by exact(proj1(evaluate_invariants _ _ _ _ Call)).
assert(Alloc:YDT pre tab ni(n2w cap))by(intros off w Cases;apply Next;destruct Cases as[Eq|[Eq|Eq]];auto).
pose proof Tree as(_&_&Bounds&_).
assert(Field:forall i off,live i ->off<32 ->memory pre(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off Valid Low;apply Old;[apply Bounds;exact Valid|intro Eq;apply Free;rewrite<-Eq;exact Valid|exact Low]. }
assert(Tr:YIM pre nodes root bits cap live tag).
{ apply(YZX s pre nodes nodes root bits cap live tag Tree);intros i off Val Low;split;[exact(Field i off Val Low)|rewrite Dom;auto]. }
assert(Pr:insertion_parent live tag(Yk7 pre nodes)root d p n).
{ destruct Par as[R|(VP&Cut&Edge)];[left;exact R|right;split;[exact VP|split;[exact Cut|]]].
unfold Yk7,Yfq in*;rewrite(Field p 8 VP ltac:(reflexivity)),(Field p 16 VP ltac:(reflexivity));exact Edge. }
assert(Stage:YIR pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact(YbZF entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head B Pos Lay Call 56 root ltac:(lia)ltac:(discriminate)ltac:(discriminate)Root)|split;[exact Tr|]].
split;[rewrite word_mul_n2w;exact Tag|split;[exact Back|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
- destruct(Index j Prior)as(oldleaf&E&Valid);exists oldleaf;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|left;exact Valid].
- assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|right;reflexivity]. }
assert(Full:Yd2V pre tab nodes order root(n2w size)pos next cap live tag).
{ split;[exact Stage|split;[exact(Yd21 s(memory pre)nodes nodes root bits live tag Links(proj1 Tree) (proj1(proj2 Tree))Field)|]].
intros j J;change(w2n j<w2n count)in J;destruct(N.lt_ge_cases(w2n j)(w2n pos))as[Prior|Last].
+destruct(Items j Prior)as(i&E&Valid&Tag' &Position);exists i;split;[change(memory pre)with(memory z);rewrite(Entries j Prior);exact E|].
split;[left;auto|unfold YfS;rewrite(Field i 16 Valid eq_refl);exact Position].
+assert(Eq:j=pos)by(apply word_eq_w2n;lia);subst j;exists next;split;[exact E1|split;[right;reflexivity|]].
unfold YfS,Yfq in*;change(memory pre)with(memory z);rewrite Back;reflexivity. }
assert(Map:mapped pre)by exact(YQ _ _ _ _ Call M).
assert(Hp2:Yo pre heap)by(change(Yo z heap);unfold Yo;rewrite Gl;exact Hp).
change(exists moved ord,Yx0 fin tab moved ord(YpI p ni root)(n2w size)count(2*cap)(Yj5 live ni next)(Ylb tag ni next d bits)).
exact(Yd2Y pre fin tab heap keys nodes order root size pos next ni cap stride live tag p n d ret Map Base Layout Full Pr
ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Next Hp2 Lim AN AO End ltac:(lia)B ltac:(lia)LZ NZ Free Sub Strict Fit Large Tail).
Qed.
End QaaB.

Module QaaC.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB QaCb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaCc QaCM Qlj Qlp Q2O QJn QaEI QdM Qlw QaEJ QaEK QfK QBa QaEO QaaB Qaa2 QWa Qjc.
Definition Y28 {F} (s:state 64 F)tab keys nodes order size stride cap pos next:=
fresh_layout s tab keys nodes order pos size stride cap next/\ exists root live tag,
Yd2G s tab keys nodes order root size stride pos cap live tag/\ forall i,live i ->0<w2n i<w2n next.
Theorem Yd2a {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->w2n key+size+7<=w2n tab ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
exists ns ord,Y28 t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Journal Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
pose proof(proj1 Journal)as Index.
destruct(YblH s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run)as(ns&ord&Routed).
pose proof Index as(Ranges&_&_&_&_&_&_& (_&_&Bounds&_) &_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(YblR s t tab heap keys nodes order pos size stride cap next n p d value ret(conj Lay Head)Hp ltac:(destruct Ranges as(A&B&_);lia)Lim Min Room Pos BN BP M T Bit V N P Run)as(nodes2&order2&Layout).
pose proof Layout as((_&_&_&_&_&_&_&_& (_&NPtr) &_& (_&OPtr)) &_).
pose proof Routed as((_&_&_&_& (_&N2) & (_&O2) &_) &_).
rewrite NPtr in N2;injection N2 as<-;rewrite OPtr in O2;injection O2 as<-.
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Fits:Yjs cap stride/\YjC cap stride).
{ unfold Yjs,YjC;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yz)with 2952790016 in OR2;nia. }
destruct(Yd2Z s t tab heap keys nodes order pos size stride cap root next n p d live tag value ret Lay Journal Head Room ltac:(destruct Ranges as(_&NR&_);lia)Hp Lim An Ao End(proj1 Fits)(proj2 Fits)Pos LZ NZ Free Sub Par Strict M T Bit V N P Run)as(ns1&od1&J).
pose proof(proj1 J)as(_&_&_&_& [_ NP] & [_ OP] &_).
rewrite NPtr in NP;injection NP as<-;rewrite OPtr in OP;injection OP as<-.
exists nodes2,order2;split;[exact Layout|exists(YpI p ni root),(Yj5 live ni next),(Ylb tag ni next d bits);split;[exact(conj Routed J)|]].
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(NI:w2n ni=cap+1)by(unfold ni;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0)as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.
End QaaC.

Module QaaD.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QaC8 QaCF QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O.
Theorem Yd2b {F} (s t:state 64 F)tab keys nodes order pos size stride cap root next live tag value key ret:
let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->YuM s tab nodes order root size pos cap live tag stored ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next+1<=cap ->w2n pos<cap ->
YzG tab order cap key size ->w2n key+size<=dimword 64 ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
size=20 \/size=52 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Ybc3 t tab keys nodes order root size stride pos next cap live tag.
Proof.
intros stored Lay Routed Head Nonzero Room Pos Above SR Before M T V K Width Run.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Ybc3 last tab keys nodes order root size stride pos next cap live tag).
apply(Ybc4 st0 last tab keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdE(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbN s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydf(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Above.
- exact SR.
- exact Before.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QaaD.

Module QaaE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH Qaa6 QaaC Qaa2 Qaa1 QaaD QlA.
Definition Yd2c {F}(s:state 64 F)tab cap keys nodes order pos next:=
Y28 s tab keys nodes order 20 24 cap pos next/\Ybcc s keys nodes order cap/\2<=cap/\0<w2n next<=cap+1/\w2n pos<=cap/\w2n next=2*w2n pos/\exists half,cap=2*half.
Definition Yd2d {F}(s:state 64 F)tab:=exists cap keys nodes order pos next,Yd2c s tab cap keys nodes order pos next.
Lemma Yd2e {F}(s:state 64 F)tab cap keys nodes order pos next:
Yd2c s tab cap keys nodes order pos next ->Ybdy s tab cap keys nodes order pos next.
Proof. intros((Fresh&r&l&g& [R J] &B) &Rest);split;[split;[exact Fresh|exists r,l,g;auto]|exact Rest]. Qed.
Lemma Yd2f {F}(s:state 64 F)tab keys nodes order:Yd2T s tab keys nodes order 18 ->Yd2d s tab.
Proof. intros(pos&next&r&l&g&Back&Fresh&Both&Before&Bounds);exists 64,keys,nodes,order,pos,next;split;[split;[exact Fresh|exists r,l,g;auto]|split;[exact Back|repeat split;try lia;exists 32;reflexivity]]. Qed.
Lemma Yd2g {F}(s t:state 64 F)tab m cap keys nodes order pos next key:
mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->Yd2c s tab cap keys nodes order pos next ->
w2n next+1<=cap ->w2n pos<cap ->eval s access_key=Some(ValWord key) ->
YzG tab order cap key 20 ->w2n key+20<=dimword 64 ->
evaluate(Y4j access_key,s)=(None,t) ->
Yd2d t tab/\Yj t m 40=Yj s m 40.
Proof.
intros M Aa Low(Fused&Back&Min&Nonzero&Count&Occupancy&Even)Room Pos K Sep Fit E.
destruct Fused as(Fresh&root&live&tag& [Route Link] &Before).
assert(Ready:YvD s tab keys nodes order 20 24 cap pos next)by(split;[exact Fresh|exists root,live,tag;auto]).
pose proof(Ybce s t(Y4j access_key)None keys nodes order cap(Ybci _)M Back E(or_introl eq_refl))as Bt.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "aa";access_key;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
pose proof(YbcE en mid tab keys nodes order pos 20 24 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)Room Pos Sep Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Out.
pose proof(Yd2b en mid tab keys nodes order pos 20 24 cap root next live tag _ key ret(proj1 Fresh)Route(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Sep Fit Before M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Routed.
pose proof(Yd2E en mid tab keys nodes order pos 20 24 cap root next live tag _ key ret(proj1 Fresh)Route Link(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Before M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Linked.
pose proof(proj1(proj1 Fresh))as(_&_&Lim);change(w2n Yz)with 2952790016 in Lim.
assert(One:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Next:w2n(next+n2w 1)%w=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Two:w2n((next+n2w 1)+n2w 1)%w=w2n next+2)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Ne:pos<>(pos+n2w 1)%w)by(intro Eq;rewrite<-Eq in One;lia).
pose proof(Yd2H mid tab keys nodes order root 20 24 pos next cap live tag Ne Routed Linked)as Aligned.
split.
- destruct Out as[(F0&r&l&g&I&B)|(F1&r&l&g&I&B)];destruct Aligned as[Old|(p&d&New)].
+exists cap,keys,nodes,order,pos,next;split;[split;[exact F0|exists root,live,tag;auto]|exact(conj Bt(conj Min(conj Nonzero(conj Count(conj Occupancy Even)))))].
+destruct(Yd2F mid tab nodes order _ _ _ _ _ cap _ _ _ _(proj1 I)(proj1(proj1 New)))as[Eq _];contradiction.
+destruct(Yd2F mid tab nodes order _ _ _ _ _ cap _ _ _ _(proj1(proj1 Old))(proj1 I))as[Eq _];contradiction.
+exists cap,keys,nodes,order,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;split.
*split;[exact F1|];eexists _,_,_;split;[exact New|];intros i[Live|[Eq|Eq]];try subst i;[specialize(Before i Live)| |];lia.
*split;[exact Bt|repeat split;try exact Even;lia].
- apply(YbcT en mid tab keys nodes order pos 20 24 cap next _ key ret Ready ltac:(lia)Room Pos Sep Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body).
left;rewrite Yq by(pose proof(w2n_lt tab);lia);lia.
Qed.
End QaaE.

Module QaaF.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O QBa QaCh QaEN QlV QaEO QfK QaaC QWa.
Theorem Yd2h {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->w2n key+size+7<=w2n tab ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
exists ns ord,Y28 t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w/\YNW t tab(2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof(proj1 Index)as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaL s t Yjy nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 nodes T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCb s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,Y28 fin tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w).
{ apply(Yd2a u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(Yo(Yl u)heap)|change(YdE(Yl u)tab keys nodes order pos size stride cap)|change(Yx0(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydf(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yk7(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(YCb(Yl u)nodes bits live tag stored i leaf d side)|change(YcT(Yl u)key d=Some side)|change(forall q,w2n q<w2n d ->YcT(Yl u)key q=YcT(Yl u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:YNW fin tab(2*cap)).
{ apply(YblQ u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(Yo(Yl u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(Yl u));rewrite Fr;exact M. }
destruct Post as(ns&ord&Post);exists ns,ord;split;[|change(YNW(Yl t)tab(2*cap));rewrite<-Final;exact Frame];change(Y28(Yl t)tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w);rewrite<-Final;exact Post.
Qed.
End QaaF.

Module QaaG.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O.

Import QlV QaC8 QaCF QaCh QBa QfK Qaa2 QaaC QaaF QaZr QWa.
Definition Yd2i {F}(t:state 64 F)tab heap keys nodes order size stride cap pos next:=
Y28 t tab keys nodes order size stride cap pos next \/exists ns ord,
Y28 t tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w/\YNW t tab(2*cap).
Import Qdz.
Theorem Yd2j {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->YuM s tab nodes order root size pos cap live tag stored ->Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->w2n key+size+7<=w2n tab ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->Yd2i t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yl t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ybc9 pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];split.
2:{ change(Yx0(Yl t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
apply(Yd20 pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Link Live Tag);try exact Up;
unfold pre,Ya;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(YbbN fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(Ybb0 pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YbbE _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Yd2h pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(ns&ord&Ready&Storage).
exists ns,ord;split;[|change(YNW(Yl t)tab(2*cap));rewrite Frame;exact Storage];change(Y28(Yl t)tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem Yd2k {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap next value key ret:
Y28 s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->w2n key+size+7<=w2n tab ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yd2i t tab heap keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag& [Routed Link] &Before)Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Yd2i last tab heap keys nodes order size stride cap pos next).
apply(Yd2j st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(YdE(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbN s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Yx0(Yl st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Link.
- change(Ydf(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
- exact Before.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QaaG.

Module QaaH.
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
Import QT QU QN Qaw Qat QaE QwI Qnv QeX QQ QbS Qmk QgM QY Qak QfB QaCb.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qad QgT QZ Qae QaG QaK QaZ Qay Qak QaD QN QT Qgv Qn8 Qa6 Qbf Qa0 Qap QdI QiZ Qbc Ql6 Qgs Qnv QdM Qlw QiG Qm4 QuW Qej Qec QaH Qw4 QoT QyD Qeg.

Import Q0E QxG Q2V QIX Q2F Qjx QgP Qjc Q3Z QKe Q3P Q5A QyE Q5B Q7o Q23 Q7O Qxy Qsp Qdj Q9N Q6N QLe Q1F Ql1 QZc QY7.
Import alignment.
Import Parameters.
Import Q5N QaCc QaCM Qlj Qlp Q2O QJn QaEI QdM Qlw QaEJ QaEK QfK QBa QaEO QaaB Qaa2 QWa Qjc Ql2 QaaC QaaG QaZr QaCK Qdz.
Theorem Yd2l {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->w2n next=cap ->w2n pos<cap ->next<>n2w 0 ->
(forall i,live i ->i<>n2w 0) ->~live ni ->~live next ->live n ->
insertion_parent live tag(Yk7 s nodes)root d p n ->w2n d<w2n(tag n) ->
YCb s nodes bits live tag stored n witness d side ->YcT s key d=Some side ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored witness)q) ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->
w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YoP tab heap keys nodes order cap stride key size ->Ya s(strlit "key")key ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->
evaluate(Yjy,s)=(Some(panSem.Return ret),t) ->
exists ns ord,Y28 t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w.
Proof.
intros ni count bits stored Lay Journal Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run.
pose proof(proj1 Journal)as Index.
destruct(YblW s t tab heap keys nodes order pos size stride lanes cap root next n p d live tag key witness side value ret Lay Index Head Room Pos LZ NZ Fresh Free Sub Par Strict Facts Query Earlier Hp Lim KB Ak An Ao Ah End Str Min Sep K M T Bit V N P Run)as(ns&ord&Routed).
pose proof Index as(Ranges&_&_&_&_&_&_& (_&_&Bounds&_) &_).
assert(BN:w2n n<=cap)by exact(Bounds n Sub).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(Valid&_)];[apply N.le_0_l|exact(Bounds p Valid)]).
destruct(YblR s t tab heap keys nodes order pos size stride cap next n p d value ret(conj Lay Head)Hp ltac:(destruct Ranges as(A&B&_);lia)Lim Min Room Pos BN BP M T Bit V N P Run)as(nodes2&order2&Layout).
pose proof Layout as((_&_&_&_&_&_&_&_& (_&NPtr) &_& (_&OPtr)) &_).
pose proof Routed as((_&_&_&_& (_&N2) & (_&O2) &_) &_).
rewrite NPtr in N2;injection N2 as<-;rewrite OPtr in O2;injection O2 as<-.
pose proof Lay as(_&KL&KR&_&Width&_).
assert(Fits:Yjs cap stride/\YjC cap stride).
{ unfold Yjs,YjC;split;intros j[->|[->| ->]];change(dimword 64)with 18446744073709551616;pose proof Ranges as(HL&NR&OR2);change(w2n Yz)with 2952790016 in OR2;nia. }
destruct(Yd2Z s t tab heap keys nodes order pos size stride cap root next n p d live tag value ret Lay Journal Head Room ltac:(destruct Ranges as(_&NR&_);lia)Hp Lim An Ao End(proj1 Fits)(proj2 Fits)Pos LZ NZ Free Sub Par Strict M T Bit V N P Run)as(ns1&od1&J).
pose proof(proj1 J)as(_&_&_&_& [_ NP] & [_ OP] &_).
rewrite NPtr in NP;injection NP as<-;rewrite OPtr in OP;injection OP as<-.
exists nodes2,order2;split;[exact Layout|exists(YpI p ni root),(Yj5 live ni next),(Ylb tag ni next d bits);split;[exact(conj Routed J)|]].
pose proof Ranges as(_&_&OR);change(w2n Yz)with 2952790016 in OR.
assert(NI:w2n ni=cap+1)by(unfold ni;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros i[Valid|[->| ->]];rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
- split;[destruct(N.eq_dec(w2n i)0)as[Z|Ne];[exfalso;apply(NZ i Valid);apply word_eq_w2n;exact Z|lia]|pose proof(Bounds i Valid);lia].
- lia.
- lia.
Qed.

Import QaBo Q5C Qlp Q8z Qwd Qac QA6 QN0 QYL Q4g QaCd QaCM QJn QaBs Qlj Q2O QBa QaCh QaEN QlV QaEO QfK QaaC QWa.

Theorem Yd2m {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret:
let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in
YdE s tab keys nodes order pos size stride cap ->
Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YoP tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
w2n d<w2n bits ->tag leaf=bits ->YJ6 s nodes live tag stored bits ->YOP s nodes live tag stored bits ->YcT s key d=Some side ->YcT s(stored leaf)d=Some(negb side) ->
(forall q,w2n q<w2n d ->YcT s key q=YcT s(stored leaf)q) ->
lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(YEM Yjy,s)=(Some(panSem.Return ret),t) ->
exists ns ord,Y28 t tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w/\YNW t tab(2*cap).
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof(proj1 Index)as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yz)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbaL s t Yjy nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path
(Ydg s tab 40 nodes T ND NV)(Ydg s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YCb s nodes bits live tag stored i leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix i x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(IS:w2n ni=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(LZ:next<>n2w 0)by(intros E;rewrite E in Nonzero;change(0<0)in Nonzero;lia).
assert(Fresh:~live ni)by(intro Valid;specialize(Before ni Valid);lia).
assert(Free:~live next)by(intro Valid;specialize(Before next Valid);lia).
assert(Post:exists ns ord,Y28 fin tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w).
{ apply(Yd2l u fin tab heap keys nodes order pos size stride lanes cap root next i p d live tag key leaf side value ret);try assumption.
all:first[change(Yo(Yl u)heap)|change(YdE(Yl u)tab keys nodes order pos size stride cap)|change(Yx0(Yl u)tab nodes order root(n2w size)pos cap live tag)|change(Ydf(Yl u)tab(n2w 0)next cap stride)|change(insertion_parent live tag(Yk7(Yl u)nodes)root d p i)|change(mapped(Yl u))|change(YCb(Yl u)nodes bits live tag stored i leaf d side)|change(YcT(Yl u)key d=Some side)|change(forall q,w2n q<w2n d ->YcT(Yl u)key q=YcT(Yl u)(stored leaf)q)];rewrite Fr;assumption. }
assert(Frame:YNW fin tab(2*cap)).
{ apply(YblQ u fin tab heap keys nodes order pos size stride cap next i p d value ret);try assumption.
- change(fresh_layout(Yl u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head).
- change(Yo(Yl u)heap);rewrite Fr;exact Hp.
- lia.
- pose proof(Before i L);lia.
- destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia].
- change(mapped(Yl u));rewrite Fr;exact M. }
destruct Post as(ns&ord&Post);exists ns,ord;split;[|change(YNW(Yl t)tab(2*cap));rewrite<-Final;exact Frame];change(Y28(Yl t)tab heap ns ord size stride(2*cap)count(ni+n2w 1)%w);rewrite<-Final;exact Post.
Qed.

Import QaBo Q5C Qlp Q8z Qwd QA6 QN0 QYL Q4g QJn Qlj QIH QLY Qac QaCK QaCL QQM Qoe Quy Qec Q4J QaCf Q2O.

Import QlV QaC8 QaCF QaCh QBa QfK Qaa2 QaaC QaaF QaZr QWa.

Theorem Yd2n {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret:
let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in
YdE s tab keys nodes order pos size stride cap ->YuM s tab nodes order root size pos cap live tag stored ->Yx0 s tab nodes order root(n2w size)pos cap live tag ->
Ydf s tab(n2w 0)next cap stride ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YoP tab heap keys nodes order cap stride key size ->
(forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Ya s(strlit "klen")(n2w size) ->Yky size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->
eval s Yoe=Some(ValWord(stored leaf)) ->lookup_path(YtN s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->
evaluate(Yq1,s)=(Some(panSem.Return ret),t) ->Yd2i t tab heap keys nodes order size stride cap pos next.
Proof.
intros stored bits Lay Routed Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbG s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;split.
+lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof(Before leaf Live)as LL.
change(fresh_layout(Yl t)tab keys nodes order pos size stride cap next);rewrite Frame.
exact(Ybc9 pre fin tab keys nodes order pos size stride cap next leaf value ret(conj Lay Head)ltac:(lia)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf)
ltac:(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V)Up).
+exists root,live,tag;split;[|exact Before];split.
2:{ change(Yx0(Yl t)tab nodes order root(n2w size)pos cap live tag);rewrite Frame.
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
apply(Yd20 pre fin tab nodes order root(n2w size)pos cap live tag leaf value ret Link Live Tag);try exact Up;
unfold pre,Ya;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;assumption. }
apply(YbbN fin t _ _ _ _ _ _ _ _ _ _ Frame).
lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
pose proof Lay as(_&LK&KN&_&Size&_).
apply(Ybb0 pre fin tab keys nodes order root size stride pos cap live tag leaf value ret Routed LK KN Size Live).
*rewrite<-word_mul_n2w;exact Tag.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T.
*unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
*unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
*exact Up.
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|exact(proj2(YbbE _ Width))]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
destruct(Yd2m pre fin tab heap keys nodes order pos size stride lanes cap root next d live tag value key side leaf ret Lay Link Head Nonzero Room Pos Hp Lim KB Ak An Ao Ah End Str Min Sep Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New)as(ns&ord&Ready&Storage).
exists ns,ord;split;[|change(YNW(Yl t)tab(2*cap));rewrite Frame;exact Storage];change(Y28(Yl t)tab heap ns ord size stride(2*cap)(pos+n2w 1)%w((next+n2w 1)+n2w 1)%w);rewrite Frame;exact Ready.
Qed.
Theorem Yd2o {F} (s t:state 64 F)tab heap keys nodes order pos size stride lanes cap next value key ret:
Y28 s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next=cap ->w2n pos<cap ->
Yo s heap ->w2n heap<=w2n Yz ->sourceBase<=w2n keys ->aligned 3 keys ->aligned 3 nodes ->aligned 3 order ->aligned 3 heap ->w2n order+(cap+1)*8<=w2n heap ->stride=8*lanes ->2<=cap ->YoP tab heap keys nodes order cap stride key size ->
mapped s ->Ya s(strlit "t")tab ->
FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->
Yky size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yd2i t tab heap keys nodes order size stride cap pos next.
Proof.
intros((Lay&Head) &root&live&tag& [Routed Link] &Before)Nonzero Room Pos Hp Lim KB Ak An Ao Ah After Lanes Min Sep M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Yez 0)=Some len)in Read;rewrite(Ydg _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Yez 8)=Some str)in ReadS.
rewrite(Ydg _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbO entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(Y9M entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YyK entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Yez 32)=Some keyptr)in KR;rewrite(Ydg _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ymm YrC panLang.Skip)Yq1,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ymm=Some(ValWord(n2w 0))).
{ cbn[Ymm eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yoe=Some(ValWord(stored leaf))).
{ unfold Yoe,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
change(Yd2i last tab heap keys nodes order size stride cap pos next).
apply(Yd2n st0 last tab heap keys nodes order pos size stride lanes cap root next live tag value key leaf ret).
- change(YdE(Yl st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbbN s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Yx0(Yl st0)tab nodes order root(n2w size)pos cap live tag);rewrite F0;exact Link.
- change(Ydf(Yl st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- change(Yo(Yl st0)heap);rewrite F0;exact Hp.
- exact Lim.
- exact KB.
- exact Ak.
- exact An.
- exact Ao.
- exact Ah.
- exact After.
- exact Lanes.
- exact Min.
- exact Sep.
- exact Before.
- exact(YQ _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YtN(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End QaaH.

Module QaaI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF Q5D QyH QXv Qmj QiO QaS QlA Q5T QaaE QaaG QaaC.
Lemma Yd2p {F}(s t:state 64 F)tab m cap keys nodes order pos next key heap:
mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->
Yd2c s tab cap keys nodes order pos next ->(cap<w2n next+1 \/cap<=w2n pos) ->
eval s access_key=Some(ValWord key) ->w2n key+27<=w2n tab ->sourceBase<=w2n tab ->
Yo s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yz ->aligned 3 heap ->
evaluate(Y4j access_key,s)=(None,t) ->Yd2d t tab/\Yj t m 40=Yj s m 40.
Proof.
intros M Aa Low Table Full K KeyLow Base Hp Floor Lim Ah E.
pose proof(Yd2e _ _ _ _ _ _ _ _ Table)as Weaker;pose proof(proj1 Weaker)as Ready.
destruct Table as(Both&Back&Min&Bounds&Count&Occupancy& (half&Even)).
pose proof(Ybce s t(Y4j access_key)None keys nodes order cap(Ybci _)M Back E(or_introl eq_refl))as Bt.
destruct Back as(Ak&An&Ao&h&Hh&End&Limit);unfold Yo in Hp;rewrite Hp in Hh;injection Hh as<-.
assert(Init:YaJ 0(globals s))by(exists heap;split;[exact Hp|lia]).
pose proof(Y14 s t _ _ 0(Ybci _)M Init E(or_introl eq_refl))as Top.
assert(KB:sourceBase<=w2n keys)by(pose proof Ready as(((_&L&_) &_) &_);lia).
assert(Edge:w2n next=cap)by lia;assert(Pos:w2n pos<cap)by lia.
assert(Sep:YzG tab order cap key 20)by(right;lia).
assert(Fit:w2n key+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "aa";access_key;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
split.
- destruct(Yd2k en mid tab heap keys nodes order pos 20 24 3 cap next(panSem.Word(n2w 1))key ret Both ltac:(lia)Edge Pos Hp Lim KB Ak An Ao Ah End eq_refl Min ltac:(lia)M eq_refl eq_refl eq_refl(or_introl(or_introl eq_refl))Body)as[Hit|(ns&ord&Insert&Storage)].
+exists cap,keys,nodes,order,pos,next;unfold Yd2c;split;[exact Hit|];split;[exact Bt|repeat split;try lia;exists half;exact Even].
+exists(2*cap),heap,ns,ord,(pos+n2w 1)%w,((next+n2w 1)+n2w 1)%w;unfold Yd2c;split;[exact Insert|];split;[exact(Ybcd mid tab heap ns ord _ 20 24(2*cap) (proj1(proj1 Insert))Storage Top)|].
pose proof Ready as((((_&_&High) &_) &_) &_);change(w2n Yz)with 2952790016 in High.
assert(N1:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
rewrite !Yq by(change(dimword 64)with 18446744073709551616;lia);repeat split;try lia;exists cap;reflexivity.
- apply(YbvN en mid tab heap keys nodes order pos 20 24 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Min Hp Floor Lim Sep Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body).
rewrite Yq by(pose proof(w2n_lt tab);lia);lia.
Qed.
End QaaI.

Module QaaJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 QhN QpF QyH QXv QaS Q5T Qhm Q3o QiO QlA Q5U QaaE QaaI.
Lemma Yd2q {F} root(start s t:state 64 F)tab m array count j:
YbvT root start tab ->sourceBase<=w2n tab ->reached root start Ybdw s ->
mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->Yd2d s tab ->
Ya s(strlit "al_addrs")array ->Ya s YuQ(n2w j) ->j<count ->
YM7 s tab array count ->evaluate(Ybdw,s)=(None,t) ->
Ya t(strlit "aa")tab/\Yd2d t tab/\YM7 t tab array count/\
Ya t YuQ(n2w(j+1)) /\Yj t m 40=Yj s m 40.
Proof.
intros Heap Base Path M Aa Low(cap&keys&nodes&order&pos&next&Table)A I J Bound Run.
rewrite(proj1(proj2 access_commands))in Run,Path.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y4j access_key,s))as[[r|]u]eqn:Call in Run;[discriminate|].
pose proof(reached_child _ _ _ _ _ _ Path(seq_left_run _ _ s))as At.
destruct(Heap s At)as(hp&Hp&Floor&Limit&Al).
destruct(YbvS s u tab array count j A I Bound J Call)as(key&K&KeyLow).
pose proof(YbvQ s u tab cap keys nodes order pos next key hp M Aa(Yd2e _ _ _ _ _ _ _ _ Table)Hp Floor Limit K KeyLow Call)as Keep.
assert(Ok:Yd2d u tab/\Yj u m 40=Yj s m 40).
{ destruct(N.le_gt_cases(w2n next+1)cap)as[Room|Full];[destruct(N.lt_ge_cases(w2n pos)cap)as[Pos|FullPos]|].
- apply(Yd2g s u tab m cap keys nodes order pos next key M Aa Low Table Room Pos K);[right;lia|pose proof(w2n_lt tab);lia|exact Call].
- exact(Yd2p s u tab m cap keys nodes order pos next key hp M Aa Low Table(or_intror FullPos)K KeyLow Base Hp Floor Limit Al Call).
- exact(Yd2p s u tab m cap keys nodes order pos next key hp M Aa Low Table(or_introl Full)K KeyLow Base Hp Floor Limit Al Call). }
assert(Au:Ya u(strlit "aa")tab)by(unfold Ya;rewrite(QaP.Ybk(strlit "aa") (Y4j access_key)eq_refl s u _ Call Logic.I);exact Aa).
assert(Iu:Ya u YuQ(n2w j))by(unfold Ya;rewrite(QaP.Ybk YuQ(Y4j access_key)eq_refl s u _ Call Logic.I);exact I).
rewrite evaluate_eqn in Run;cbn[Ybcp evaluate_body]in Run;rewrite(Ybd u YuQ _(n2w 1)Iu)in Run.
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate];rewrite word_add_n2w.
destruct Ok as(Layout&Gas);split;[apply Yat;[discriminate|exact Au]|split;[exact Layout|split;[exact(YbvR s u tab array count Bound Keep)|split;[apply YaS|exact Gas]]]].
Qed.

Lemma Yd2r {F} root(start:state 64 F)tab m array n:
YbvT root start tab ->sourceBase<=w2n tab ->
forall j s t,reached root start access_loop s ->mapped s ->Ya s(strlit "aa")tab ->
w2n m+176<=w2n tab ->Yd2d s tab ->Ya s(strlit "al_addrs")array ->
Ya s(strlit "nal")n ->Ya s YuQ(n2w j) ->j<=w2n(n+n2w 1)%w ->
YM7 s tab array(w2n(n+n2w 1)%w) ->evaluate(access_loop,s)=(None,t) ->
Ya t(strlit "aa")tab/\Yd2d t tab/\Yj t m 40=Yj s m 40.
Proof.
intros Heap Base j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t Path M Aa Low Layout A Nl I J Bound Run.
rewrite evaluate_eqn in Run;cbn[access_loop evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Ybdv)as[[[w]| | ]|]eqn:G in Run;try discriminate.
destruct(negb _)eqn:On in Run;[|injection Run as<-;auto].
assert(Lt:j<w2n(n+n2w 1)%w).
{ destruct(N.eq_dec j(w2n(n+n2w 1)%w))as[->|Ne];[|lia].
rewrite n2w_w2n in I;change(eval s(Cmp Less(Var Local YuQ)(increment(strlit "nal")(n2w 1)))=Some(ValWord w))in G.
cbn[eval]in G;rewrite I,(Ybd s _ _ _ Nl)in G;cbn[ValWord word_cmp]in G;rewrite word_lt_Zs,Z.ltb_irrefl in G;injection G as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
assert(Nz:w<>n2w 0)by(intro Eq;subst w;discriminate On).
destruct(evaluate(Ybdw,dec_clock s))as[[r|]u]eqn:Iter in Run.
{ pose proof(YfQ _(proj2(proj2 access_commands))_ _ _ Iter)as Ex;destruct r;try discriminate;contradiction. }
pose proof(reached_child _ _ _ _ _ _ Path(while_body_run _ _ _ _ G Nz Tick))as At.
destruct(Yd2q root start(dec_clock s)u tab m array _ j Heap Base At M Aa Low Layout A I Lt Bound Iter)as(Au&Lu&Bu&Iu&Gas).
pose proof(reached_child _ _ _ _ _ _ Path(while_next_run _ _ _ _ _ _ G Nz Tick Iter(or_introl eq_refl)))as Next.
assert(Au2:Ya u(strlit "al_addrs")array)by(unfold Ya;rewrite(QaP.Ybk(strlit "al_addrs")Ybdw eq_refl _ _ _ Iter Logic.I);exact A).
assert(Nu:Ya u(strlit "nal")n)by(unfold Ya;rewrite(QaP.Ybk(strlit "nal")Ybdw eq_refl _ _ _ Iter Logic.I);exact Nl).
pose proof(evaluate_clock _ _ _ _ Iter)as Dec;change(clock u<=clock s-1)in Dec.
destruct(IH(clock u)ltac:(lia) (j+1)u eq_refl t Next(YQ _ _ _ _ Iter M)Au Low Lu Au2 Nu Iu ltac:(lia)Bu Run)as(AaT&LtT&End).
exact(conj AaT(conj LtT(eq_trans End Gas))).
Qed.
End QaaJ.

Module QaaK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QlA Qaa2 Qaa1 QaaD QLe Q1F QJn Qjx QWa Qjc QqZ Qaa5 Qaa6.
Lemma Yd2s {F}(s t:state 64 F)tab keys nodes order m j e key:
mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<18 ->Yd2T s tab keys nodes order j ->
eval s e=Some(ValWord key) ->w2n key+27<=w2n tab ->
evaluate(Y4j e,s)=(None,t) ->Yd2T t tab keys nodes order(j+1) /\Yj t m 40=Yj s m 40/\
locals t=locals s/\FLOOKUP(globals t)YDa=FLOOKUP(globals s)YDa.
Proof.
intros M Aa Low J(pos&next&root&live&tag&Back&Fresh& [Route Link] &Before&Positive&Slots)K Sep E.
assert(Ready:YvD s tab keys nodes order 20 24 64 pos next)by(split;[exact Fresh|exists root,live,tag;auto]).
pose proof(Ybce s t(Y4j e)None keys nodes order 64(Ybci _)M Back E(or_introl eq_refl))as Bt.
pose proof(Yap _ _ protected_precompiles(Y4j e,s) (proj1 M)eq_refl _ _ E)as Global.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "aa";e;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look. rewrite(proj1 M),Fn in Look. destruct(_&&_)%bool in Look;[|discriminate Look]. injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
assert(Query:YzG tab order 64 key 20)by(right;lia).
assert(Fit:w2n key+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
pose proof(YbcE en mid tab keys nodes order pos 20 24 64 next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Query Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Out.
pose proof(Yd2b en mid tab keys nodes order pos 20 24 64 root next live tag _ key ret(proj1 Fresh)Route(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Query Fit Before M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Routed.
pose proof(Yd2E en mid tab keys nodes order pos 20 24 64 root next live tag _ key ret(proj1 Fresh)Route Link(proj2 Fresh)ltac:(lia)ltac:(lia)ltac:(lia)Before M eq_refl eq_refl eq_refl(or_introl eq_refl)Body)as Linked.
assert(One:w2n(pos+n2w 1)%w=w2n pos+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Next:w2n(next+n2w 1)%w=w2n next+1)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Two:w2n((next+n2w 1)+n2w 1)%w=w2n next+2)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Ne:pos<>(pos+n2w 1)%w)by(intro Eq;rewrite<-Eq in One;lia).
pose proof(Yd2H mid tab keys nodes order root 20 24 pos next 64 live tag Ne Routed Linked)as Aligned.
split.
- destruct Out as[(F0&r&l&g&I&B)|(F1&r&l&g&I&B)];destruct Aligned as[Old|(p&d&New)].
+exists pos,next,root,live,tag;split;[exact Bt|split;[exact F0|split;[exact Old|split;[exact Before|lia]]]].
+destruct(Yd2F mid tab nodes order _ _ _ _ _ 64 _ _ _ _(proj1 I)(proj1(proj1 New)))as[Eq _];contradiction.
+destruct(Yd2F mid tab nodes order _ _ _ _ _ 64 _ _ _ _(proj1(proj1 Old))(proj1 I))as[Eq _];contradiction.
+eexists _,_,_,_,_;split;[exact Bt|split;[exact F1|split;[exact New|split]]].
*intros i[Live|[Eq|Eq]];try subst i;[specialize(Before i Live)| |];lia.
*lia.
- split;[|split;[reflexivity|exact Global]].
apply(YbcT en mid tab keys nodes order pos 20 24 64 next _ key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Query Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body).
left;rewrite Yq by(pose proof(w2n_lt tab);lia);lia.
Qed.
End QaaK.

Module QaaL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf Qax Qao Qck Qb7 QaL QdO QG Qam Qag.
Open Scope N_scope.
Import asm.
Import panLang.
Import QcP QgH Qaf QU QgN QaT Qfa Qc5 QaN QcI QlR QcS Qa7 Qdn QaY QaP QY Qba Qaw Qa6 Qfk Qav Qae Qhq Qag Qm2 Qoz Qak QZ Qbc QQ QoJ Qbv QbD.
Import Parameters.
Import lemmas.
Import QmI Qdt QdU QaK Qi1 Qdi QaG Qdd QeB QmJ QkH Qfl Qqw Qpy QlJ Qdy Qfo QiS Qe6 QaB Qdo QaS Qa3 Qgh QbK QaZ QDP Qg7 QAq Qiw QrC Qo9 Qbr Qch QFD Qbi QzF QCf Qy5 Qea Qbx QDl QBG Qfk QbX Qbu QD9 Qzr Qmd QcI QD2 Qaa QbC Qbf Qay QcN Qgf QhN Qqr QpF QBa QeT QfK Qg0 Qlt Qdj Qad Qys Qxy Qsp QaH.
Import alignment.
Import QsS Qah QbU QfB Qwd Qdl.
Local Opaque Yi guestAst evaluate.
Import QqZ Qds QfU QvE Q1V Q18 Qaa6 QaaK.
Lemma Yd2t {F}(s t:state 64 F)tab keys nodes order m base j:
mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<18 ->Yd2T s tab keys nodes order j ->
FLOOKUP(globals s)YDa=Some(ValWord base) ->w2n base+367<=w2n tab ->Ya s YuQ(n2w j) ->
evaluate(Ybcq,s)=(None,t) ->
Ya t YuQ(n2w(j+1)) /\Ya t(strlit "aa")tab/\Yd2T t tab keys nodes order(j+1) /\Yj t m 40=Yj s m 40/\FLOOKUP(globals t)YDa=Some(ValWord base).
Proof.
intros M Aa Low J Ready Ptr Space I Run;rewrite evaluate_eqn in Run;cbn[Ybcq evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Y4j Ybco,s))as[[r|]u]eqn:Insert in Run;[discriminate|].
assert(Key:eval s Ybco=Some(ValWord(base+n2w(j*20))%w)).
{ cbn[Ybco eval extra.OPT_MMAP];rewrite Ptr,I.
change(Some(ValWord(base+(n2w j*n2w 20+n2w 0))%w)=Some(ValWord(base+n2w(j*20))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(Fit:w2n(base+n2w(j*20))%w+27<=w2n tab)by(rewrite Yq by(pose proof(w2n_lt tab);lia);lia).
destruct(Yd2s s u tab keys nodes order m j Ybco _ M Aa Low J Ready Key Fit Insert)as(A&G&L&P).
assert(Iu:Ya u YuQ(n2w j))by(unfold Ya;rewrite L;exact I).
rewrite evaluate_eqn in Run;cbn[Ybcp evaluate_body]in Run;rewrite(Ybd u YuQ _(n2w 1)Iu)in Run;destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
rewrite word_add_n2w;split;[apply YaS|split].
- apply Yat;[discriminate|unfold Ya;rewrite L;exact Aa].
- split;[exact A|split;[exact G|exact(eq_trans P Ptr)]].
Qed.
Theorem Yd2u {F}(s t:state 64 F)tab keys nodes order m base j:
mapped s ->Ya s(strlit "aa")tab ->w2n m+176<=w2n tab ->j<=18 ->Yd2T s tab keys nodes order j ->
FLOOKUP(globals s)YDa=Some(ValWord base) ->w2n base+367<=w2n tab ->Ya s YuQ(n2w j) ->
evaluate(warm_loop,s)=(None,t) ->Ya t(strlit "aa")tab/\Yd2T t tab keys nodes order 18/\Yj t m 40=Yj s m 40.
Proof.
remember(18-j)as left;revert j s Heqleft;induction left as[left IH]using(well_founded_induction N.lt_wf_0).
intros j s ->M Aa Low Range Ready Ptr Space I Run.
rewrite evaluate_eqn in Run;cbn[warm_loop evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(eval s Ybcr)as[[[w]| | ]|]eqn:Guard in Run;try discriminate.
destruct(negb _)eqn:On in Run.
2:{ injection Run as<-;assert(Eq:j=18).
{ destruct(N.eq_dec j 18)as[Done|Ne];[exact Done|].
assert(Check:forallb(fun k=>((n2w(N.of_nat k):word 64)<n2w 18)%w)(List.seq 0 18)=true)by(vm_compute;reflexivity).
apply forallb_forall with(x:=N.to_nat j)in Check;[|apply in_seq;lia].
rewrite N2Nat.id in Check;cbn[Ybcr eval]in Guard;rewrite I in Guard;cbn[ValWord word_cmp]in Guard;rewrite Check in Guard;injection Guard as<-;discriminate On. }
subst j;auto. }
assert(J:j<18).
{ destruct(N.eq_dec j 18)as[->|Ne];[|lia].
cbn[Ybcr eval]in Guard;rewrite I in Guard;change(Some(ValWord(n2w 0))=Some(ValWord w))in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in Run;[discriminate|].
destruct(evaluate(Ybcq,dec_clock s))as[[r|]u]eqn:Step in Run.
{ pose proof(YfQ Ybcq eq_refl(dec_clock s)u _ Step)as Ex;destruct r;try discriminate;contradiction. }
destruct(Yd2t(dec_clock s)u tab keys nodes order m base j M Aa Low J Ready Ptr Space I Step)as(Iu&Au&R&Gas&P).
destruct(IH(18-(j+1))ltac:(lia) (j+1)u eq_refl(YQ _ _ _ _ Step M)Au Low ltac:(lia)R P Space Iu Run)as(At&Final&G);exact(conj At(conj Final(eq_trans G Gas))).
Qed.
Lemma Yd2v {F}(start s t:state 64 F)m base tab:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Y37 s ->
mapped s ->Ybcj s m ->Ya s(strlit "aa")tab ->FLOOKUP(globals s)YDa=Some(ValWord base) ->w2n base+367<=w2n tab ->
follows_route Ybdr Y37 s YPY t ->exists keys nodes order,Ya t(strlit "aa")tab/\Yd2T t tab keys nodes order 18/\Yj t m 40=Yj s m 40.
Proof.
intros Ms Base At M Init A Ptr Space Path.
destruct(Yd2U start s m Ms Base At Init)as(a&keys&nodes&order&Aa&Low&Ready);unfold Ya in Aa;rewrite A in Aa;injection Aa as<-.
rewrite warming_commands in Path;destruct Path as(q&x& [= <-] &E1&b&y& [= <-] &E2&r&z& [= <-] &E3&_& <-).
inversion E1;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion E2;subst;match goal with E:evaluate(Assign Local YuQ _,_)=(None,_) |- _=>rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(is_valid_value _ _ _ _)in E;[injection E as<-|discriminate]end.
inversion E3;subst.
lazymatch goal with E:evaluate(warm_loop,?st)=(None,_) |- _=>
exists keys,nodes,order;apply(Yd2u st _ tab keys nodes order m base 0 M ltac:(apply Yat;[discriminate|exact A])Low ltac:(lia)Ready Ptr Space(YaS _ _ _)E)end.
Qed.
End QaaL.

Module QaaM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaJO QaJP QiQ QaJR QaG0.


Import QaJS QaJT QaJW QaJX QaAz QMS QaJY QaJm QaJl Qbz QaJp QaZR QaJq.
Fixpoint framed_rollback_run(passes depth:nat)(m:YDc)tab(saved:word 64) (owned:word 64->bool):bool:=
if w2n(Yaa m tab 24)<=?w2n saved then true else
match passes with O=>false|S rest=>YcBN depth m tab(fun leaf=>
List.forallb owned(Yd09 m tab leaf) &&framed_rollback_run rest depth(YHn m tab leaf)tab saved owned)end.
Lemma Yd2w {F} (s t:state 64 F):evaluate(truncate_body,s)<>(Some panSem.Break,t).
Proof. intro Run;exact(Yio truncate_body eq_refl _ _ _ Run). Qed.
Lemma Yd2x {F}(s u finish:state 64 F)tab r:
mapped s ->Ya s(strlit "t")tab ->Yao YMS s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YSx,s)=(r,finish) ->r<>Some TimeOut ->
exists(findst z:state 64 F)leaf,locals u=locals s/\memory findst=memory s/\Ya findst(strlit "t")tab/\leaf<>n2w 0/\
evaluate(Yh guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\
memory u=YHn(memory s)tab leaf.
Proof. intros M T On Body Loop Done.
destruct(Yb6d truncate_body(dec_clock s) (dec_clock s)u(reached_root _ _) (proj1 M)Body)as(Loc&rv&Call&Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1)))as[E|E];[exact E|exfalso];specialize(Fail E).
apply(Ybv3 YMS truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args&ls&sh&entry&last&RS&C&Fr&_&Del&End&Arg).
pose proof(f_equal(@memory 64 F)Fr)as Me;change(memory entry=memory s)in Me.
pose proof(f_equal(@code 64 F)Fr)as Ce;change(code entry=code s)in Ce.
destruct(YcBG entry last tab(eq_trans Ce(proj1 M))(Arg tab T)Del)as(findst&z&leaf&Tf&Ff&NZ&Lookup&Result).
pose proof(f_equal(@memory 64 F)Ff:memory findst=memory entry)as Mf.
pose proof(f_equal(@memory 64 F)End)as Out;change(memory u=memory last)in Out.
exists findst,z,leaf;split;[exact Loc|split;[congruence|split;[exact Tf|split;[exact NZ|split;[exact Lookup|rewrite Out,Result,Me;reflexivity]]]]].
Qed.
Theorem Yd2y {F} passes depth(s t:state 64 F)tab saved owned:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->
framed_rollback_run passes depth(memory s)tab saved owned=true ->evaluate(YSx,s)=(None,t) ->
forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
revert s;induction passes as[|p IH];intros s Map T N Check Run cell Outside;pose proof Run as Loop.
all:change(evaluate(While YMS truncate_body,s)=(None,t))in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;
destruct(eval s YMS)as[[[v]| | ]|]eqn:G;try discriminate Run;destruct(negb(bool_decide(v=n2w 0)))eqn:Take in Run;try solve[injection Run as<-;reflexivity];
assert(NZ:v<>n2w 0)by(intro D;subst;discriminate Take);cbn[framed_rollback_run]in Check;rewrite(YcBP _ _ _ _ T N G NZ)in Check;try discriminate Check.
destruct(clock s=?0)eqn:C in Run;[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(truncate_body,dec_clock s))as[[exit|]u]eqn:Body in Run.
{ destruct exit;try discriminate Run;exfalso;first[exact(Yd2w _ _ Body)|exact(Yaa6 _ _ Body)]. }
assert(On:Yao YMS s=true)by(unfold Yao;rewrite G;cbn[ValWord];rewrite Take,C;reflexivity).
destruct(Yd2x s u t tab None Map T On Body Loop ltac:(discriminate))as(st&z&leaf&Loc&Mem&Tb&Nonzero&Lookup&Image).
rewrite<-Mem in Check;destruct(YcBO _ _ _ _ depth _ Tb Check Lookup)as(i&E&Paid);injection E as<-.
destruct Paid as[Z|Paid];[contradiction|];rewrite Mem in Paid;apply Bool.andb_true_iff in Paid as[Slots Next];rewrite<-Image in Next.
transitivity(memory u cell).
- apply(IH u(YQ _ _ _ _ Body Map));[unfold Ya;rewrite Loc;exact T|unfold Ya;rewrite Loc;exact N|exact Next|exact Run|exact Outside].
- rewrite Image;apply Yd0A;intro In;apply List.forallb_forall with(x:=cell)in Slots;congruence||exact In.
Qed.
End QaaM.

Module QaaN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaJO QaJP QiQ QaJR QaG0.


Import QaJS QaJT QaJW QaJX QaAz QMS QaJY QaJm QaJl Qbz QaJp QaZR QaJq QaJo QaaM QaJt QaJr Qay.
Lemma Yd2z depth mem nodes bits(P Q:word 64->bool):
(forall i,P i=true ->Q i=true) ->forall i,check_lookup_tree depth mem nodes bits P i=true ->
check_lookup_tree depth mem nodes bits Q i=true.
Proof.
intros Weaken;induction depth as[|d IH];intros i Good;cbn[check_lookup_tree]in*;destruct(bool_decide(i=n2w 0));try reflexivity;
destruct(bool_decide(YfS mem nodes i 24=bits));try exact(Weaken i Good);try discriminate Good.
apply Bool.andb_true_iff in Good as[L R];apply Bool.andb_true_iff;split;apply IH;assumption.
Qed.
Lemma Yd30 passes depth m tab saved owned:framed_rollback_run passes depth m tab saved owned=true ->
check_rollback_run passes depth m tab saved=true.
Proof.
revert m;induction passes as[|p IH];intros m Good;cbn[framed_rollback_run]in Good;cbn[check_rollback_run];
destruct(w2n(Yaa m tab 24)<=?w2n saved);try reflexivity;try discriminate Good.
unfold YcBN in*;eapply Yd2z;[|exact Good].
intros i Q;apply Bool.andb_true_iff in Q as[_ Tail];exact(IH _ Tail).
Qed.
Lemma Yd31 {F} g p(s t:state 64 F)value:
falls_through p=true ->evaluate(While g p,s)<>(Some(panSem.Return value),t).
Proof.
intro Shape;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate E;destruct(negb _);[|discriminate E].
destruct(clock s=?0)eqn:Z;[discriminate E|apply N.eqb_neq in Z].
destruct(evaluate(p,dec_clock s))as[[r|]u]eqn:B.
- destruct r;try discriminate E;pose proof(Yio p Shape _ _ _ B);contradiction.
- pose proof(evaluate_clock _ _ _ _ B)as K;cbn[clock dec_clock set_clock]in K;exact(IH(clock u)ltac:(lia)u eq_refl E).
Qed.
Theorem Yd32 {F} (s t:state 64 F)tab saved passes depth owned ret k:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->
framed_rollback_run passes depth(memory s)tab saved owned=true ->
evaluate(Yh guestFn_htab_truncate,s)=(Some(panSem.Return ret),t) ->
source_work YI(Yh guestFn_htab_truncate)s=Some k ->
k<=YcBj passes/\ forall cell,owned cell=false ->memory t cell=memory s cell.
Proof.
intros M T N Check Run Work;split.
- exact(YcBk s t tab saved depth _ k passes M T N(Yd30 _ _ _ _ _ _ Check)Run ltac:(discriminate)Work).
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&_&Tail& ->).
set(entry:=set_var(strlit "stride")v s)in*.
destruct(Ydq YSx(panLang.Return(panLang.Const(n2w 0)))entry fin ret
(fun a b w=>Yd31 YMS truncate_body a b w eq_refl)Tail)as(u&Loop&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
exact(Yd2y passes depth entry u tab saved owned M(Yat s(strlit "stride")v(strlit "t")tab ltac:(discriminate)T)
(Yat s(strlit "stride")v(strlit "n")saved ltac:(discriminate)N)Check Loop).
Qed.
End QaaN.

Module QaaO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZk.
Theorem Yd33 {F}(s:state 64 F)tab nodes order root bytes current cap live tag:
YCz s tab nodes order root bytes current cap live tag ->tag root=(bytes*n2w 8)%w ->0<w2n current ->
Yaa(YHn(memory s)tab root)tab 56=n2w 0.
Proof.
intros T Tag Pos;pose proof T as(R&Cap&_& [_ Count] & [_ Nodes] & [_ Ord] & [_ Root] & (_&Live&Idx&Leaves) &Slots).
set(m:=memory s).
assert(N:Yaa m tab 40=nodes)by(unfold m,Yaa,Yj in*;rewrite Nodes;reflexivity).
assert(O:Yaa m tab 48=order)by(unfold m,Yaa,Yj in*;rewrite Ord;reflexivity).
assert(C:Yaa m tab 24=current)by(unfold m,Yaa,Yj in*;rewrite Count;reflexivity).
assert(H:Yaa m tab 56=root)by(unfold m,Yaa,Yj in*;rewrite Root;reflexivity).
destruct(Slots _(Yczy current Pos))as(i&Entry&LI).
assert(New:Yaa(YTu m tab root)tab 56=root).
{ transitivity(Yaa m tab 56);[|exact H];apply(Yd05 _ _ _ cap);rewrite ?N,?O,?C.
- exact R.
- exact(proj1(Leaves root Live Tag)).
- unfold m;rewrite Entry;exact(Idx _ LI). }
change(Yaa(YcB8(YTu m tab root)tab(Yaa m tab 40)root)tab 56=n2w 0).
rewrite N;unfold YcB8;rewrite New;destruct(bool_decide(root=root))eqn:E.
- exact(Yd1l _ tab nodes root cap(Yd02 _ _ _ _ R)(Idx _ Live)).
- assert(bool_decide(root=root)=true)by(apply bool_decide_spec;reflexivity);congruence.
Qed.
End QaaO.

Module Q5c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import option.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QQ QgM QbW QaaM QaJq QaaN Qoe Qbz Qak Qjc QaJl QaO QWa QaaO QaZU QX4 QaZT QaJp QaJo Qjx QaZb QaZ QaK Qaw QT QN QsB Qa4 Qay Qbf QaMu QpO QY.
Open Scope N_scope.
Local Opaque evaluate.

Definition journal_region {F} tab bytes nodes order cap(m:Yyy) :=
Yaa m tab 56=n2w 0 \/
exists(s:state 64 F)root current live tag,memory s=m/\
Yx0 s tab nodes order root bytes current cap live tag.
End Q5c.

Module QaaP.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panSem.
Import QaO Ql1 Qjx QWa QaZi QaZe Qjc QaZT QaZf QgP Qhm QY QaH Qaw Qak QZ Qbz QaZb QaZd QkV Qej Qec QaJo.
Open Scope N_scope.

Definition Yd34 tab nodes order cap(a:word 64) :=
(exists off,off<64/\ a=(tab+n2w off)%w) \/
(exists(i:word 64)off,w2n i<=cap/\ off<32/\ a=YbO nodes i(n2w off)) \/
(exists i,w2n i<=cap/\ a=Yfl order i).

Theorem Yd35 {F} (s:state 64 F)m tab nodes order root bytes current cap live tag:
Yx0 s tab nodes order root bytes current cap live tag ->
(forall a,Yd34 tab nodes order cap a ->m a=memory s a) ->
Yx0(set_memory m s)tab nodes order root bytes current cap live tag.
Proof.
intros(Table&Parents&Entries)Same.
destruct Table as(Ranges&Size&Bytes&Count&Nodes&Order&Root&Tree&Slots).
pose proof Tree as(Ord&RootLive&Bound&_).
assert(Header:forall off x,off<64 ->Yan s tab off x ->
Yan(set_memory m s)tab off x).
{ intros off x Fit(Dom&Cell);split;[exact Dom|].
change(m(tab+n2w off)%w=Word x);rewrite Same;[exact Cell|left;exists off;auto]. }
assert(Node:forall i off,live i ->off<32 ->
m(YbO nodes i(n2w off))=memory s(YbO nodes i(n2w off))).
{ intros i off L Fit;apply Same;right;left;exists i,off;auto. }
assert(Field:forall i off,live i ->off<32 ->YfS m nodes i off=YfS(memory s)nodes i off).
{ intros i off L Fit;unfold YfS;rewrite Node by assumption;reflexivity. }
assert(Item:forall j,w2n j<w2n current ->m(Yfl order j)=memory s(Yfl order j)).
{ intros j J;apply Same;right;right;exists j;split;[lia|reflexivity]. }
split.
- split;[exact Ranges|split;[exact Size|]].
split;[apply Header;[lia|exact Bytes]|split;[apply Header;[lia|exact Count]|]].
split;[apply Header;[lia|exact Nodes]|split;[apply Header;[lia|exact Order]|split;[apply Header;[lia|exact Root]|]]].
split.
+apply(YZX s(set_memory m s)nodes nodes root(bytes*n2w 8)%w cap live tag Tree).
intros i off L Fit;split;[apply Node;assumption|auto].
+intros j J;destruct(Slots j J)as(i&Read&L);exists i;split;[exact(eq_trans(Item j J)Read)|exact L].
- split.
+change(journal_parent_links m nodes root(bytes*n2w 8)%w live tag).
destruct Parents as[NZ Top Back Dist Parent]. constructor.
*exact NZ.
*rewrite(Field root 0 RootLive eq_refl);exact Top.
*intros i off L Int Lane.
assert(Fit:off<32)by(destruct Lane;subst;lia).
rewrite(Field i off L Fit).
assert(Child:live(YfS(memory s)nodes i off)).
{ destruct(Ord i L)as(_&_&Edges);destruct(Edges Int)as(l&h&A&B&LL&HH&_).
destruct Lane as[->| ->];[rewrite(Y1I _ _ _ _ _ A);exact LL|
rewrite(Y1I _ _ _ _ _ B);exact HH]. }
rewrite(Field _ 0 Child eq_refl);exact(Back i off L Int Lane).
*intros i L Int;rewrite(Field i 8 L eq_refl),(Field i 16 L eq_refl);exact(Dist i L Int).
*intros i L D;cbv zeta;rewrite(Field i 0 L eq_refl).
destruct(Parent i L D)as(P&I&Edge).
rewrite(Field _ 8 P eq_refl),(Field _ 16 P eq_refl);auto.
+change(Yd1Y m nodes order current live tag(bytes*n2w 8)%w).
intros j J;destruct(Entries j J)as(i&Cell&L&Tag&Position).
exists i;rewrite(Item j J),(Field i 16 L eq_refl);auto.
Qed.
End QaaP.

Module QaaQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdU QaD QT QN QU Qak Qdt Qap Qac QaZ Qaw QfG QgM QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qoe Qeg QY QaG QcK.
Import asm.
Import QPF Qt6 QaK QjK QP3 Qhm Qej Qbf QRI QHD QQ QbW Qa4 Qat QaE QfU QsB QJ QQB QaAr Qh6 QaAz QaJS QcX Qoj QaJb QMS QaJZ Qjc QaJc QaJd QaJe QaJg QaAx QaJf QaH Qec Qn8 QaAu QaP QaJj Qbz QaJk QaJl QaJr QaZO QaJo QaJi QxG QkV Qad QaZP QQc Qjx QgP QZ QaZQ QaZR QaO QX4 QaJm QaJp QaZb QaZf QaZg QaZh QaZd QaZi QaZe QaZj QaZk QaZl QaZm QaZn QaZo QaZp QaZq QWa QaaO QaZT QaZS.
Definition Yd36 {F} tab bytes(m:YDc):Prop:=
Yaa m tab 56=n2w 0 \/exists(s:state 64 F)nodes order root current cap live tag,
memory s=m/\ Yx0 s tab nodes order root bytes current cap live tag.
Lemma Yd37 depth m nodes bits accept:
covered_lookup_leaves depth m nodes bits accept(n2w 0).
Proof. destruct depth;cbn[covered_lookup_leaves];exact I. Qed.
Theorem Yd38 {F} tab bytes saved m:
@Yd36 F tab bytes m ->
exists n,rollback_pass_bound(N.to_nat(w2n(Yaa m tab 24)-w2n saved))
(N.to_nat(w2n(bytes*n2w 8)%w))m tab saved=Some n/\
N.of_nat n<=w2n(Yaa m tab 24)-w2n saved.
Proof.
intro Initial;eapply(Yd0H _ tab saved(@Yd36 F tab bytes));[|exact Initial|lia].
intros u[Empty|(s&nodes&order&root&current&cap&live&tag& <- &Linked)]Need.
- rewrite Empty;apply Yd37.
- pose proof Linked as(T&Parents&Entries);pose proof T as(_&_& [_ Bytes] & [_ Count] & [_ Nodes] &_& [_ Root] & (Order&L&_) &_).
assert(B:Yaa(memory s)tab 0=bytes)by(unfold Yaa,Yj in*;rewrite Bytes;reflexivity).
assert(C:Yaa(memory s)tab 24=current)by(unfold Yaa,Yj in*;rewrite Count;reflexivity).
assert(N:Yaa(memory s)tab 40=nodes)by(unfold Yaa,Yj in*;rewrite Nodes;reflexivity).
assert(R:Yaa(memory s)tab 56=root)by(unfold Yaa,Yj in*;rewrite Root;reflexivity).
rewrite B,N,R,C;rewrite C in Need;assert(Pos:0<w2n current)by lia.
eapply(Yd0I s nodes(bytes*n2w 8)%w live tag _ Order);[|exact L|lia].
intros i V Tag;split.
+destruct(classical_dec(i=root))as[Eq|D].
*left;subst i;exact(Yd33 s tab nodes order root bytes current cap live tag T Tag Pos).
*right;set(after:=YHn(memory s)tab i);exists(set_memory after s),nodes,order,(Yaa after tab 56),(current-n2w 1)%w,cap,(YUe live(YfS(memory s)nodes i 0)i),tag.
split;[reflexivity|exact(Yd1z s tab nodes order root bytes current cap live tag i Linked Pos V Tag D)].
+rewrite(Yd06 s tab nodes order root bytes current cap live tag i T V Tag Pos);exact(Yczy current Pos).
Qed.
End QaaQ.
