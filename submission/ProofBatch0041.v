From Candidate Require Import ProofBatch0000 ProofBatch0004 ProofBatch0006 ProofBatch0005 ProofBatch0009 ProofBatch0014 ProofBatch0011 ProofBatch0007 ProofBatch0012 ProofBatch0018 ProofBatch0022 ProofBatch0027 ProofBatch0016 ProofBatch0026 ProofBatch0036 ProofBatch0020 ProofBatch0023 ProofBatch0015 ProofBatch0019 ProofBatch0013 ProofBatch0001 ProofBatch0037 ProofBatch0040 ProofBatch0028 ProofBatch0003 ProofBatch0008 ProofBatch0024 ProofBatch0010 ProofBatch0030 ProofBatch0031 ProofBatch0017 ProofBatch0029 ProofBatch0032 ProofBatch0039 ProofBatch0035 ProofBatch0025 ProofBatch0033 ProofBatch0034 ProofBatch0038 ProofBatch0021.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment byte.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
From Stdlib Require List FunctionalExtensionality.
From Galette.HOL.src.list.src.list Require extra.
From InitE.Baseline Require Submission.
From Galette.cakeml.compiler.backend.semantics Require targetSem.
From Galette.HOL.src.coretypes Require option.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.pancake.proofs Require pan_globalsProof.

Module QcpM.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Import QbIV.
Theorem Yi7Y {F} (s t:state 64 F)ev rec tail hp n ret:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->
Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(Yh guestFn_op_push,s)=(Some(panSem.Return ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)+w2n(YaBG n)<=Ygp s((ev,rec)::tail).
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(YaBF s n N)in Run.
destruct(Ya5V _ _ _ _ _ _ s t ret(proj1 M) (Yagr(YaBG n))Run)as(v & paid & Pay & Tail).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in Pay end.
destruct(YrG s entry _ _ _ eq_refl Ch)as(Ce & W).
destruct(YboS entry paid ev rec tail _ v M Ce Place eq_refl Pay)as(Cp & Debit).
pose proof(Yeg8 entry paid _ _ _ _(proj1 Ce)(Yaef s entry _ _ _ eq_refl Lay)Pay)as Lp.
destruct(YI8 entry paid ev v(proj1 Ce)Pay)as(G & _).
set(x:=set_locals(locals s)paid)in Tail.
destruct(YrG paid x _ _ _ eq_refl Cp)as(Cx & Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(Yi75 x t ev rec tail hp n ret(YP _ _ _ _ Pay M)Cx Place
(Yaef paid x _ _ _ eq_refl Lp)Hx Cap Low N Size Tail)as(Ct & Bound);split;[exact Ct|lia].
Qed.
End QcpM.

Module QXb.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Import QbIV.
Import QcpM.
Definition YeUo(b:N):exp 64 :=
if b=?95 then Const(n2w 0)else Op Sub[Var Local(strlit "op");Const(n2w 95)].
Definition push_leaf b:prog 64 :=
Seq(panLang.Call(Some(None,None))(strlit "op_push")[YeUo b])(panLang.Return(Const(n2w 0))).
Definition routed_leaf b:option(prog 64) :=
match YfR(n2w b)dispatcher with Some(_,leaf)=>leaf|None=>None end.
Definition YbMG:=List.map N.of_nat(List.seq 95 33).
Example reflected_push_routes:
List.map routed_leaf YbMG=List.map(fun b=>Some(push_leaf b))YbMG.
Proof. vm_compute;reflexivity. Qed.
Lemma YcXs {A B} (f g:A->B)xs x:
List.map f xs=List.map g xs ->List.In x xs ->f x=g x.
Proof. induction xs as[|y ys IH];cbn;[tauto|];intros Eq[<-|In];injection Eq as H T;[exact H|exact(IH T In)]. Qed.
Lemma YasF b:95<=b<=127 ->routed_leaf b=Some(push_leaf b).
Proof.
intros Range;apply(YcXs _ _ _ _ reflected_push_routes).
unfold YbMG;apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Lemma YgIs {F} (s:state 64 F)b:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->eval s(YeUo b)=Some(ValWord(n2w(b-95))).
Proof.
intros Range O;unfold YeUo;destruct(b=?95)eqn:E.
- apply N.eqb_eq in E;subst;reflexivity.
- cbn[eval extra.OPT_MMAP];rewrite O. change(Some(@ValWord 64(n2w b-n2w 95)%w)=Some(ValWord(n2w(b-95)))).
assert(Table:List.map(fun i:N=>w2n(n2w i-n2w 95:word 64)%w)YbMG=List.map(fun i:N=>w2n(n2w(i-95):word 64))YbMG)by(vm_compute;reflexivity).
assert(In:List.In b YbMG)by(apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia]).
f_equal;f_equal;apply word_eq_w2n;exact(YcXs _ _ _ _ Table In).
Qed.
End QXb.

Module QZL.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Import QbIV.
Import QcpM QXb.
Definition push_locals(n:word 64):=FEMPTY |+ (strlit "nbytes",ValWord n).
Lemma YgIz n:
lookup_code Yi(strlit "op_push")[ValWord n]=Some(Yh guestFn_op_push,(push_locals n,One)).
Proof.
unfold lookup_code;assert(L:FLOOKUP Yi(strlit "op_push")=Some([(strlit "nbytes",One)],(Yh guestFn_op_push,One)))by(vm_compute;reflexivity).
rewrite L;match goal with |- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma YaJA {F} b(s t:state 64 F)rv:
95<=b<=127 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->
evaluate(push_leaf b,s)=(Some(panSem.Return rv),t) ->
exists v u,evaluate(Yh guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(panSem.Return v),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YgIs s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YgIz in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_push,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run;destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[injection Run as _ <-|discriminate Run].
repeat eexists.
Qed.
Theorem Ykk6 {F} b(s t:state 64 F)ev rec tail hp rv:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->
YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)+w2n(YaBG(n2w(b-95)))<=Ygp s((ev,rec)::tail).
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(YasF b Range)as L.
unfold routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as[_[Path _]];rewrite Path in Run.
destruct(YaJA b s t rv Range(proj1 M)O Run)as(v & u & Call & End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(YrG s entry _ _ _ eq_refl Ch)as(Ce & We).
assert(N:Ya entry(strlit "nbytes")(n2w(b-95)))by(unfold Ya,entry,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(Yi7Y entry u ev rec tail hp _ v M Ce Place(Yaef s entry _ _ _ eq_refl Lay)Hp Cap Low N Size Call)as(Cu & D).
destruct(YrG u t _ _ _ End Cu)as(Ct & Wt);split;[exact Ct|lia].
Qed.
End QZL.

Module QcTl.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Import QbIV.
Import Parameters.
Import QZL Qaw.
Lemma Yguh {F} (s:state 64 F)ev rec tail:Y7 s ->YQK s ev rec tail ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy /\w2n Yy<=w2n rec.
Proof.
intros(hp & fp & sp & (Hp & Fp & Sp) & Base & Cap & Low & Frame & Scratch & Align)
(_ & _ & _ & _ & _ & _ & _ & _ & _ & fp' & sp' & Fp' & Sp' & Bound).
rewrite Fp in Fp';injection Fp' as <-;exists hp;split;[exact Hp|change(w2n hp<=scratchStart /\scratchStart<=w2n rec);lia].
Qed.
Theorem Yjhm {F} b(s t:state 64 F)ev rec tail rv:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->
YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->Y7 s ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)+w2n(YaBG(n2w(b-95)))<=Ygp s((ev,rec)::tail).
Proof.
intros Byte Op M Ch Place Layout Arenas Run;destruct(Yguh s ev rec tail Arenas Layout)as(hp & Hp & Cap & Low).
exact(Ykk6 b s t ev rec tail hp rv Byte Op M Ch Place Layout Hp Cap Low Run).
Qed.
End QcTl.

Module QcpN.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Import QbIV.
Import Parameters.
Import QZL Qaw.
Import QcTl QXb.
Definition Yc23(b:N):N:=if b=?95 then 2 else 3.
Lemma YkkX b:95<=b<=127 ->w2n(YaBG(n2w(b-95)))=Yc23 b.
Proof.
intros Range.
assert(Table:List.map(fun i=>w2n(YaBG(n2w(i-95))))YbMG=List.map Yc23 YbMG)by(vm_compute;reflexivity).
apply(YcXs _ _ _ _ Table);apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Theorem YkQS {F} b(s t:state 64 F)ev rec tail rv:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->
YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->Y7 s ->
evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)+Yc23 b<=Ygp s((ev,rec)::tail).
Proof.
intros Range O M Ch Place Layout Arenas Run;rewrite <-(YkkX b Range).
exact(Yjhm b s t ev rec tail rv Range O M Ch Place Layout Arenas Run).
Qed.
End QcpN.

Module QcfS.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QaI6 QQK Qek Qa1 Qca QaK QiV Qbj QFm Qrd QjL Qq1 QJ.
Import QcB1 QcpL Qad2 QzR QAe.
Import Q8Z QcpN Qaw.
Theorem Yi7Z {F} (s t:state 64 F)b j n:
mapped s ->YaN2 s ->YbBQ s ->Y7 s ->95<=w2n b<=127 ->Yfv s n ->
Ysm(dec_clock s)t(opcode_returned b j) ->exists m,Yfv t m /\m+Yc23(w2n b)<=n.
Proof.
intros M Layout Operands Arenas Range Pot(pc & z & rv & Fetch & Byte & Grade & Run & End).
destruct(Ybis s n Pot)as(ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:YaK s ev rec tail)by(repeat split;assumption).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
destruct(YrG s entry _ _ _ eq_refl Ch)as(Ce & Before).
assert(Op:Ya entry(strlit "op")(n2w(w2n b)))by reflexivity.
destruct(YkQS(w2n b)entry z ev rec tail rv Range Op M Ce(Layout _ _ _ Ch)
(Yaef s entry _ _ _ eq_refl(Operands _ _ _ Ch))Arenas Run)as(Cz & Pay).
destruct(YrG z t _ _ _(f_equal(@Yx F)End)Cz)as((Et & Ct & Next) & After).
exists(Ygp t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QcfS.

Module QbIW.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg QwK QaFd QrR Qcv QgZ QcZ.
Import QaI6 QQK Qek Qa1 Qca QaK QiV Qbj QFm Qrd QjL Qq1 QJ.
Import Qa2I Qb8d QJ5 QbK QeO Qbjh.
Import Qay Qdi QKR QSU QFP Qbq QY9 QkS.
Import SourceSemantics.
Import QEv Q8Z.
Import QEA QcfS QcpN Qaw.
Definition YbH8(b:word 8):bool:=(95<=?w2n b) && (w2n b<=?127).






Lemma Yf8B b:YbH8 b=true ->95<=w2n b<=127.
Proof. unfold YbH8;rewrite Bool.andb_true_iff,!N.leb_le;auto. Qed.
End QbIW.

Module QcpO.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT QX9 Qkp.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaI7 QN4 QhP.
Fixpoint excludes_evm_call(depth:nat) (f:funname):bool:=
match depth with O=>false|S d=>
match FLOOKUP Yi f with Some(_,(p,_))=>avoids_exception(strlit "EvmErr")(excludes_evm_call d)p
|None=>false end end.
Lemma YiE7 {F} depth f(vs:list(panSem.v 64))b ls rt:
excludes_evm_call depth f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) ->
@YVT(strlit "EvmErr")F b.
Proof.
revert F f vs b ls rt;induction depth as[|d IH];intros F f vs b ls rt A L;[discriminate A|].
cbn[excludes_evm_call]in A;unfold lookup_code in L;
destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Lookup;[|discriminate A];
destruct(_ && _)%bool in L;[injection L as <- _ <-|discriminate L].
apply(YRC _(excludes_evm_call d));[intros;eapply IH;eassumption|exact A].
Qed.
Definition YdOd:=map strlit["heap_mark";"alloc";"buffer_read";"u256_from_be";"heap_release"].
Example reflected_push_helpers:List.forallb(excludes_evm_call 5)YdOd=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YgIF {F} f(vs:list(panSem.v 64))b ls rt:List.In f YdOd ->
lookup_code Yi f vs=Some(b,(ls,rt)) ->@YVT(strlit "EvmErr")F b.
Proof.
intros In L;apply(YiE7 5 f vs b ls rt);[exact(proj1(List.forallb_forall _ _)reflected_push_helpers f In)|exact L].
Qed.
End QcpO.

Module QcB2.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qat QN QcpO QaI7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YbwA {F} name sh f es p(s t:state 64 F)err:
List.In f YdOd ->code s=Yi ->
evaluate(DecCall name sh f es p,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs /\lookup_code(code s)f vs=Some(b,(ls,rt)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
evaluate(p,set_var name val(set_locals(locals s)z))=(Some(Exception(strlit "EvmErr")err),u) /\t=YcP s u name.
Proof.
intros In C;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate 1.
- destruct(_ && _)%bool;[|discriminate];destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists vs,b,ls,rt,v,z,u;exact(conj eq_refl(conj Look(conj B(conj U eq_refl)))).
- intros[= -> -> <-];rewrite C in Look;exfalso;exact(YgIF f vs b ls rt In Look(set_locals ls(dec_clock s))z err C B).
Qed.
Lemma YcwM {F} f es p(s t:state 64 F)err:
List.In f YdOd ->code s=Yi ->
evaluate(Seq(Call(Some(None,None))f es)p,s)=(Some(Exception(strlit "EvmErr")err),t) ->
exists u,evaluate(Call(Some(None,None))f es,s)=(None,u) /\evaluate(p,u)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros In C;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Call _ _ _,s))as[[r|]u]eqn:R.
- intros[= -> <-];exfalso;refine(@YRC(strlit "EvmErr")(fun g=>bool_decide(g=f))_ F(Call(Some(None,None))f es)_ s u err C R).
+ intros G g vs b ls rt A L;apply bool_decide_spec in A;subst;exact(YgIF _ _ _ _ _ In L).
+ cbn[avoids_exception];apply bool_decide_spec;reflexivity.
- intros Run;exists u;auto.
Qed.
End QcB2.

Module QJx.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Import QbIV.
Import QcB2 QcpO QcpC Qbe.
Lemma Yi7N {F} (s t:state 64 F)hp n ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")n ->
evaluate(YOc,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists(x last:state 64 F),mapped x /\memory x=memory s /\globals x=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))) /\
Ya x(strlit "mark")hp /\Ya x(strlit "tmp")hp /\Ya x(strlit "nbytes")n /\
w2n hp+32<=w2n Yy /\evaluate(Y1e,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap N E;destruct(YbwA _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs & pc & ls & sh & v & u & z & A & L & Mark & Rest & ->);injection A as <-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YM5).
pose proof(Ybg9 s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(Yar1 _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu & Cu & ->).
destruct(YbwA _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs & b & ls' & sh' & v & mid & last & Args & Look & Alloc & Tail & ->);injection Args as <-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yet in Look;destruct(_ && _)%bool in Look;[injection Look as <- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(YdK entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p & Ptr & Fits & Top & -> & Mm & Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as <-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
assert(Map:mapped mid)by(exact(YP _ _ _ _ Alloc(YP _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s |+ (strlit "heap_ptr",ValWord(Yaa hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.

Lemma Yi7S {F} (s t:state 64 F)dst n mark ret:
mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->
w2n dst+32<dimword 64 ->evaluate(Y1e,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
exists(x z:state 64 F),mapped x /\globals x=globals s |+ (strlit "heap_ptr",ValWord mark) /\YdA s x(w2n dst)(w2n n) /\
evaluate(YPi,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yx t=Yx z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y1e with Seq ?p ?q=>destruct(YcwM(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u & Read & Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(Ycg1 s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu & Gu & W)end.
assert(Code:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(YbwA _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs & pc & ls & sh & v & y & z & _ & Look & Decode & Rest & ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(YbP 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(YcwM(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x & Release & Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(Yabp entry x mark Ce Me Release)as(_ & Mx & Gx).
exists x,z;split;[exact(YP _ _ _ _ Release(YP _ _ _ _ Decode(YP _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.

Theorem Yi72 {F} (s t:state 64 F)ev rec tail hp n ret:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->
Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(YOc,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
YaK t ev rec tail /\Ygp t((ev,rec)::tail)<=Ygp s((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(Yi7N s t hp n ret M Hp Cap N Run)as(x & last & Mx & Mem & G & Mk & Tmp & Len & Fit & R & End).
destruct(Yi7S x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt Yy);lia)R)as(u & z & Mu & Gu & Outside & Push & Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a)by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(Yflc s u ev rec tail Globals Keep Ch Place Layout)as(Cu & Eq & Lu).
destruct(Yehr YPi u z ev rec tail _ ltac:(vm_compute;reflexivity)Mu Cu Place Lu Push eq_refl)as(Cz & Bound).
destruct(YrG z t _ _ _(eq_trans End Last)Cz)as(Ct & Final);split;[exact Ct|lia].
Qed.
End QJx.

Module QdiO.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Import QbIV.
Import QJx Qcpy QiY.
Theorem Yi7X {F} (s t:state 64 F)ev rec tail hp n ret:
mapped s ->YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->
Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(Yh guestFn_op_push,s)=(Some(Exception(strlit "EvmErr")ret),t) ->
YbGx s t ev rec tail.
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(YaBF s n N)in Run.
assert(L:=Yagr(YaBG n));rewrite <-(proj1 M)in L.
destruct(YerD _ _ _ _ _ _ s t(strlit "EvmErr")ret L Run)as[(u & Failed & End)|(v & paid & Pay & Tail)].
{ lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(Yafp st u _ ret(proj1 M)Failed)as Same end.
exact(YbeE s t ev rec tail(eq_trans End Same)Ch). }
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in Pay end.
destruct(YrG s entry _ _ _ eq_refl Ch)as(Ce & W).
destruct(YboS entry paid ev rec tail _ v M Ce Place eq_refl Pay)as(Cp & Debit).
pose proof(Yeg8 entry paid _ _ _ _(proj1 Ce)(Yaef s entry _ _ _ eq_refl Lay)Pay)as Lp.
destruct(YI8 entry paid ev v(proj1 Ce)Pay)as(G & _).
set(x:=set_locals(locals s)paid)in Tail.
destruct(YrG paid x _ _ _ eq_refl Cp)as(Cx & Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(Yi72 x t ev rec tail hp n ret(YP _ _ _ _ Pay M)Cx Place
(Yaef paid x _ _ _ eq_refl Lp)Hx Cap Low N Size Tail)as(Ct & Bound).
assert(Bit:YgO s ev rec<=1)by(unfold YgO;destruct(_ && _)%bool;lia).
assert(Pos:0<w2n(YaBG n))by(unfold YaBG;destruct(bool_decide _);[change(0<2)|change(0<3)];lia).
split;[exact Ct|lia].
Qed.
End QdiO.

Module QZY.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE QjL.
Import QB3 QeN QWu Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QdS QaI6.
Import QGC.
Import QfZ Qdl Qik QaY Qbc QaF QaHi.
Import Qa1G QhP QaC.
Import QOh QHe.
Import QN4 QcE.
Import QbcV Qgb Qa2I.
Import QhY.
Import QAe.
Import QGN Qdw Qae Qkw.
Import QlM QHm Qpl Qq7 Qad2 QzR.
Import QbIV.
Import QcpM QXb.
Import QdiO QZL.
Lemma YaJz {F} b(s t:state 64 F)rv:
95<=b<=127 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->
evaluate(push_leaf b,s)=(Some(Exception(strlit "EvmErr")rv),t) ->
exists u,evaluate(Yh guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(Exception(strlit "EvmErr")rv),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YgIs s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YgIz in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_push,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-;exists u;auto.
Qed.
Theorem Ykk3 {F} b(s t:state 64 F)ev rec tail hp rv:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->
YaK s ev rec tail ->Yi9 ev rec tail ->YQK s ev rec tail ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->
evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")rv),t) ->
YbGx s t ev rec tail.
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(YasF b Range)as L.
unfold routed_leaf in L;destruct(YfR _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YkK _ _ _ R s O)as[_[Path _]];rewrite Path in Run.
destruct(YaJz b s t rv Range(proj1 M)O Run)as(u & Call & End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(YrG s entry _ _ _ eq_refl Ch)as(Ce & We).
assert(N:Ya entry(strlit "nbytes")(n2w(b-95)))by(unfold Ya,entry,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(Yi7X entry u ev rec tail hp _ rv M Ce Place(Yaef s entry _ _ _ eq_refl Lay)Hp Cap Low N Size Call)as(Cu & D).
destruct(YbeE u t _ _ _ End Cu)as(Ct & Wt);change(YgO entry ev rec)with(YgO s ev rec)in D;split;[exact Ct|lia].
Qed.
End QZY.

Module QcTm.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz QeO.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg Qbq QwK QaFd QrR Qcv QgZ QcZ.
Import QaI6 QQK Qek Qa1 Qca QaK QiV Qbj QFm Qrd QjL Qq1 QJ.
Import QcB1 QcpL Qad2 QzR QAe.
Import Q8Z QZY QcTl Qaw QKR Qbjh Qa2I QbK QJ5.
Theorem YhXC {F} (s t:state 64 F)b n:
mapped s ->Ybd s ->YaN2 s ->YbBQ s ->
(forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgO s ev rec=1) ->
Y7 s ->95<=w2n b<=127 ->Yfv s n ->YbYS(dec_clock s)t b ->
exists m,Yfv t m /\m<n.
Proof.
intros M Em Layout Operands Ready Arenas Range Pot(pc & u & z & exn & Run & Handler & End).
destruct(Ybis s n Pot)as(ev & rec & tail & Ev & Cur & Chain & ->).
assert(Ch:YaK s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YrG s en _ _ _ eq_refl Ch)as(Ce & Initial).
destruct(Yguh s ev rec tail Arenas(Operands _ _ _ Ch))as(hp & Hp & Cap & Low).
destruct(Ykk3(w2n b)en z ev rec tail hp exn Range eq_refl M Ce Layout(Yaef s en _ _ _ eq_refl(Operands _ _ _ Ch))Hp Cap Low Run)as(Cz & Debit).
change(YgO en ev rec)with(YgO s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YP _ _ _ _ Run(M:mapped en)).
assert(Emz:Ybd z)by exact(YsF _ _ _ _(strlit "evm_empty") (Em:Ybd en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yg9 caught u exn(proj1 Mz)Err Handler)as(err & ls & fin & rv & _ & Slot & Body & Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(YrG z inner _ _ _ eq_refl Cz)as(Ci & Eq).
destruct(Ydyi inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf & Pay).
change(YgO inner ev rec)with(YgO z ev rec)in Pay.
destruct(YrG fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et & Ct & Next) & Final).
exists(Ygp t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QcTm.

Module QDH.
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
Import QT QN QU QaX Qak Qat QhI Qav QbD QdQ Qdr QgZ QcE QY Qbp.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qrm.
Import QnN QaP QcW.
Import Qks QaJ QaF QiG Qr7 Qfb Qi3 Qap Qa7.
Import QAz QeT Qvj.
Import MessageFields QhP QZ QaC.
Import alignment.
Import QL6 Qkr.
Import Qag QgB QQ Qmo.
Import QbF Qgg QZK.
Import QdW Qdu Qac Qs9 Qcc Qbh.
Import QaAK QVj QUz.
Import Qalo.
Import QaID QaHP Q8c QaIE.
Import QB3 QeN QWu QaHi Qayg QwK QaFd QrR Qcv QgZ QcZ.
Import QaI6 QQK Qek Qa1 Qca QaK QiV Qbj QFm Qrd QjL Qq1 QJ.
Import Qa2I Qb8d QJ5 QbK QeO Qbjh.
Import Qay Qdi QKR QSU QFP Qbq QY9 QkS.
Import SourceSemantics.
Import QEv Q8Z.
Import QEA QbIW QcfS QcpN QcTm.
Definition YR0 e:=match e with opcode_returned b _|opcode_failed b _ _=>YbH8 b|_=>false end.
End QDH.

Module Qa5a.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QbP QG3 QJ Qml QxP Qdn QT QN QkC QaEq QaVR QaCX.
Open Scope N_scope.
Definition Yjgv insertion:=fold_left YNJ YbAr(Y9t
|+ (strlit "_mpt_insert_node",insertion) |+ (strlit "_mpt_delete_node_body",YdKq)
|+ (strlit "_node_rlp_fill",Yeen)).
Local Opaque Y9t YdKq Yeen.


Local Transparent Y9t YdKq Yeen.
End Qa5a.

Module QamR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Local Opaque evaluate.
Definition Y2x:=If(Cmp asm.Equal(Var Local(strlit "slot"))(Const(n2w 0)))
(Assign Local(strlit "result")(Var Local(strlit "r")))
(Store(Var Local(strlit "slot"))(Var Local(strlit "r"))):prog 64.
Definition Y8Z:=Seq(Assign Local(strlit "node")(Var Local(strlit "next_node")))
(Seq(Assign Local(strlit "slot")(Var Local(strlit "next_slot")))YbY1).
Example insertion_tail_shape:YXN=Seq Y2x Y8Z.
Proof. reflexivity. Qed.
Lemma YgBs {F} (s t:state 64 F)slot r:
Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->
evaluate(Y2x,s)=(None,t) ->
forall a,memory t a=if bool_decide(slot<>n2w 0 /\a=slot)then panSem.Word r else memory s a.
Proof.
intros S R E;unfold Y2x in E;pose proof(branch_guard s _ slot(n2w 0)S)as G.
destruct(bool_decide(slot=n2w 0))eqn:Test.
- apply bool_decide_spec in Test;subst slot;rewrite(Yrz _ _ _ _ G)in E.
rewrite(YMQ _ _ _ _ _ R E);intro a;destruct(bool_decide _)eqn:A;[apply bool_decide_spec in A;tauto|reflexivity].
- assert(N:slot<>n2w 0)by(intro U;subst;discriminate Test).
rewrite(Yn1 _ _ _ _ G)in E.
destruct(YbE s t(Var Local(strlit "slot"))(Var Local(strlit "r"))slot r S R E)as(_ & Hit & Rest);intro a;destruct(bool_decide(slot<>n2w 0 /\ a=slot))eqn:A.
+ apply bool_decide_spec in A;destruct A as[_ ->];exact Hit.
+ apply Rest;intro Eq;assert(T:bool_decide(slot<>n2w 0 /\ a=slot)=true)by(apply bool_decide_spec;auto);congruence.
Qed.
Lemma YgYO {F} (s t:state 64 F):evaluate(Y8Z,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(Ypm _ _ _ _ E)as(u & A & Tail);destruct(Ypm _ _ _ _ Tail)as(v & B & C).
unfold YbY1 in C;repeat match goal with
|H:evaluate(Assign Local _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;
destruct(eval _ _)in H;[|discriminate H];destruct(is_valid_value _ _ _ _)in H;[injection H as <-|discriminate H]
end;reflexivity.
Qed.
Theorem Yjgq {F} (s t:state 64 F)slot r:
Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->
evaluate(YXN,s)=(None,t) ->
forall a,memory t a=if bool_decide(slot<>n2w 0 /\ a=slot)then panSem.Word r else memory s a.
Proof.
intros S R E;rewrite insertion_tail_shape in E;destruct(Ypm _ _ _ _ E)as(u & A & B).
rewrite(YgYO _ _ B);exact(YgBs s u slot r S R A).
Qed.
End QamR.

Module QaHm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Definition Ydm0 addr delta:prog 64:=
Seq(Assign Local(strlit "r")(Var Local(strlit "node")))
(Seq(Assign Local(strlit "next_node")(panLang.Load One addr))
(Seq(Assign Local(strlit "next_slot")addr)(YcG7 delta))).
Definition child_address branch:exp 64:=if branch:bool then
Op Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]
else Op Add[Var Local(strlit "node");panLang.Const(n2w 48)].
Example checked_child_setups:
Ybrt=Ydm0(child_address false)(Var Local(strlit "pl")) /\
Yfw5=Ydm0(child_address true)(panLang.Const(n2w 1)).
Proof. split;reflexivity. Qed.
Lemma YgMx {F} (s:state 64 F)addr v:
eval s(panLang.Load One addr)=Some v ->
exists p w,eval s addr=Some(ValWord p) /\memory s p=panSem.Word w /\v=ValWord w.
Proof.
cbn[eval];destruct(eval s addr)as[[[p]| |]|]eqn:A;
destruct(is_wf_shape _ _)eqn:Sh;try discriminate.
cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[|discriminate].
destruct(memory s p)as[w]eqn:M;intros[= <-];exists p,w;auto.
Qed.
Lemma assigned_value {F} (s t:state 64 F)key e:
evaluate(Assign Local key e,s)=(None,t) ->exists v,eval s e=Some v /\t=set_var key v s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate];destruct(is_valid_value _ _ _ _);[intros[= <-];eauto|discriminate].
Qed.
Lemma YfCT {F} (s:state 64 F)branch v:
eval(set_var(strlit "next_node")v s)(child_address branch)=eval s(child_address branch).
Proof. destruct branch;cbn[child_address eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. Qed.
Definition YdHs {F} (s:state 64 F):=exists slot child,
Ya s(strlit "next_slot")slot /\Ya s(strlit "next_node")child /\memory s slot=panSem.Word child.
Theorem Ydm1 {F} branch delta(s t:state 64 F)node:
Ya s(strlit "node")node ->evaluate(Ydm0(child_address branch)delta,s)=(None,t) ->
memory t=memory s /\Ya t(strlit "r")node /\YdHs t.
Proof.
intros Node E;destruct(Ypm _ _ _ _ E)as(u & Save & Body).
destruct(Ypm _ _ _ _ Body)as(v & Fetch & Tail).
destruct(Ypm _ _ _ _ Tail)as(z & Slot & Advance).
destruct(Ypm _ _ _ _ Advance)as(y & Level & Go).
destruct(assigned_value _ _ _ _ Go)as(gv & _ & ->);destruct(assigned_value _ _ _ _ Level)as(lv & _ & ->).
destruct(assigned_value _ _ _ _ Slot)as(sv & Address & ->).
destruct(assigned_value _ _ _ _ Fetch)as(cv & Read & ->).
destruct(YgMx _ _ _ Read)as(p & w & At & M & ->).
rewrite YfCT,At in Address;injection Address as <-.
rewrite(YMQ _ _ _ _ _ Node Save)in *.
split;[reflexivity|];split.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists p,w;unfold Ya;cbn[set_var set_locals locals memory];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaHm.

Module QaQk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm.
Definition cursor_link {F} (s:state 64 F):=exists slot node,Ya s(strlit "slot")slot /\
Ya s(strlit "node")node /\(slot<>n2w 0 ->memory s slot=panSem.Word node).
Lemma Ye22 {F} (s t:state 64 F)slot child:
Ya s(strlit "next_slot")slot ->Ya s(strlit "next_node")child ->
evaluate(Y8Z,s)=(None,t) ->Ya t(strlit "slot")slot /\Ya t(strlit "node")child.
Proof.
intros S N E;destruct(Ypm _ _ _ _ E)as(u & A & Tail).
destruct(Ypm _ _ _ _ Tail)as(v & B & C).
destruct(assigned_value _ _ _ _ C)as(lv & _ & ->).
rewrite(YMQ _ _ _ _ _ N A)in *.
assert(Su:Ya(set_var(strlit "node")(ValWord child)s)(strlit "next_slot")slot)by
(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
rewrite(YMQ _ _ _ _ _ Su B).
unfold Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QaQk.

Module Qa2M.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Definition YcOc {F} (s t:state 64 F)node:=
inactive(strlit "go")t \/ (memory t=memory s /\Ya t(strlit "r")node /\YdHs t).
Definition YaUN {F} p:=forall(s t:state 64 F)node,code s=Yi ->
Ya s(strlit "node")node ->inactive(strlit "go")s ->evaluate(p,s)=(None,t) ->YcOc s t node.
Definition YdrG k:=k<>strlit "node" /\k<>strlit "go" /\k<>strlit "r" /\k<>strlit "next_slot" /\k<>strlit "next_node".
Lemma YfOB {F} p:framed(strlit "go")p=true ->@YaUN F p.
Proof.
intros Q s t node _ _ Off E;left;unfold inactive,Ya in *;rewrite(Ybl _ _ Q s t None E I);exact Off.
Qed.
Lemma Yen8 {F} g a b:@YaUN F a ->@YaUN F b ->@YaUN F(If g a b).
Proof.
intros A B s t node C N Off E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply A|eapply B];eassumption.
Qed.
Lemma YirN {F} k v(s z u:state 64 F)node:YdrG k ->
memory z=memory s ->YcOc(set_var k v(set_locals(locals s)z))u node ->YcOc s(YcP s u k)node.
Proof.
intros(_ & G & R & P & W)M[Off|(Heap & Saved & p & w & Ps & Ws & Cell)].
- left;eapply YcI;[exact G|exact Off].
- right;split;[exact(eq_trans Heap M)|split;[exact(YcI _ _ _ _ _ R Saved)|]].
exists p,w;split;[exact(YcI _ _ _ _ _ P Ps)|split;[exact(YcI _ _ _ _ _ W Ws)|exact Cell]].
Qed.
Lemma Yg2o {F} k v p(s z u:state 64 F)node:
YdrG k ->@YaUN F p ->code z=Yi ->memory z=memory s ->
Ya s(strlit "node")node ->inactive(strlit "go")s ->
evaluate(p,set_var k v(set_locals(locals s)z))=(None,u) ->YcOc s(YcP s u k)node.
Proof.
intros T P C M N Off E;apply(YirN k v s z u node T M);apply(P(set_var k v(set_locals(locals s)z))u node C);[| |exact E];
destruct T as(D & G & _);unfold inactive,Ya in *;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YirK {F} k sh e p:YdrG k ->@YaUN F p ->@YaUN F(Dec k sh e p).
Proof.
intros T B s t node C N Off E;destruct(YdH _ _ _ _ _ _ E)as(v & u & _ & Run & ->).
apply(Yg2o k v p s s u node T B C eq_refl N Off);destruct s;exact Run.
Qed.
Lemma YirL {F} k sh f args p:YdrG k ->YaVb f=true ->@YaUN F p ->
@YaUN F(DecCall k sh f args p).
Proof.
intros T Read B s t node C N Off E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & u & _ & L & Run & Body & ->).
rewrite C in L;pose proof(YNZ _ Read vs pc ls rt L(set_locals ls(dec_clock s))z _ C Run)as M.
apply(Yg2o k v p s z u node T B(eq_trans(evaluate_code_invariant _ _ _ _ Run)C) (f_equal fst M)N Off Body).
Qed.
Theorem Yfm1 {F}:@YaUN F Yanv /\@YaUN F YaHS.
Proof.
split.
all:repeat first[solve[apply YfOB;reflexivity]|apply Yen8|apply YirK;[repeat split;discriminate|]|
apply YirL;[repeat split;discriminate|vm_compute;reflexivity|]|
solve[intros s t node C N Off E;right;exact(Ydm1 false(Var Local(strlit "pl"))s t node N E)]|
solve[intros s t node C N Off E;right;exact(Ydm1 true(panLang.Const(n2w 1))s t node N E)]].
Qed.
End Qa2M.

Module QAJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Local Opaque evaluate Yi.
Import QaAa QaJ Qa5.
Import Qol Qa7 QaF QiC.
Definition YV4:prog 64:=panLang.Call(Some(None,None))(strlit "node_invalidate")[Var Local(strlit "node")].
Example invalidate_lookup:FLOOKUP Yi(strlit "node_invalidate")=Some
([(strlit "nd",One)],(Yh guestFn_node_invalidate,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YcpU {F} (s t:state 64 F)node i:
Ya s(strlit "nd")node ->
evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->
Ya t(strlit "nd")node /\ forall a,a<>(node+n2w i)%w ->memory t a=memory s a.
Proof.
intros Nd Run;destruct(YbE s t _(panLang.Const(n2w 0))_(n2w 0) (Ybc _ _ _ _ Nd)eq_refl Run)as(_ & _ & Keep).
destruct(Ybi _ _ _ _ Run)as(L & _);split;[unfold Ya;rewrite L;exact Nd|exact Keep].
Qed.
Theorem Yagg {F} (s t:state 64 F)node:
code s=Yi ->Ya s(strlit "node")node ->
evaluate(YV4,s)=(None,t) ->locals t=locals s /\
forall a,a<>(node+n2w 8)%w -> a<>(node+n2w 16)%w -> a<>(node+n2w 24)%w ->memory t a=memory s a.
Proof.
intros Code Node E;destruct(YbI _ _ _ _ _ E I)as(vs & pc & ls & rt & val & u & Args & L & Run & _ & ->).
split;[reflexivity|]. cbn[extra.OPT_MMAP eval]in Args;rewrite Node in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Nd:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcM _ _ _ _ _ _ Run)as(x & A & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(y & B & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(z & C & End).
destruct(YcpU entry x node 8 Nd A)as(Nx & M1).
destruct(YcpU x y node 16 Nx B)as(Ny & M2).
destruct(YcpU y z node 24 Ny C)as(_ & M3).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate].
intros a D8 D16 D24;change(memory z a=memory s a);rewrite M3,M2,M1 by assumption;reflexivity.
Qed.
End QAJ.

Module QaSW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import Ast.
Import QT QaX Qav QaP Qc2 Q4S QcN QdQ Qat Qwi.
Import list.
Import QaaZ Qak QadM.
Import Q89 QafX QaY Qfx QZ.
Local Opaque evaluate Yi.
Import QaAa QaJ Qa5.
Import Qol Qa7 QaF QiC.
Import QAJ.
Definition Yaqm(node a:word 64):Prop:=
a=(node+n2w 8)%w \/ a=(node+n2w 16)%w \/ a=(node+n2w 24)%w.
Lemma Yefu {F} (s t:state 64 F)node i:
Ya s(strlit "nd")node ->
evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->
forall a,memory t a=if bool_decide(a=(node+n2w i)%w)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Nd E;destruct(YbE s t _(panLang.Const(n2w 0))_(n2w 0) (Ybc _ _ _ _ Nd)eq_refl E)as(_ & Hit & Miss).
intro a;destruct(bool_decide(a=(node+n2w i)%w))eqn:K;[apply bool_decide_spec in K;subst;exact Hit|].
apply Miss;intro Eq;subst a;assert(B:bool_decide((node+n2w i)%w=(node+n2w i)%w)=true)by(apply bool_decide_spec;reflexivity);congruence.
Qed.
Theorem Yjio {F} (s t:state 64 F)node:
code s=Yi ->Ya s(strlit "node")node ->evaluate(YV4,s)=(None,t) ->
forall a,memory t a=if bool_decide(Yaqm node a)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Code Node E;destruct(YbI _ _ _ _ _ E I)as(vs & pc & ls & rt & val & u & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Node in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Nd:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YcM _ _ _ _ _ _ Run)as(x & A & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(y & B & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(z & C & End).
destruct(YcpU entry x node 8 Nd A)as(Nx & M1).
destruct(YcpU x y node 16 Nx B)as(Ny & M2).
destruct(YcpU y z node 24 Ny C)as(_ & M3).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate].
intro a;change(memory z a=if bool_decide(Yaqm node a)then panSem.Word(n2w 0)else memory s a);rewrite(Yefu y z node 24 Ny C a),(Yefu x y node 16 Nx B a),(Yefu entry x node 8 Nd A a).
unfold Yaqm;repeat match goal with |-context[if bool_decide ?P then _ else _]=>destruct(bool_decide P)eqn:? end;
try reflexivity;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;
repeat match goal with H:bool_decide ?P=false|-_=>assert(~P)by(intro V;apply(proj2(bool_decide_spec _))in V;congruence);clear H end;tauto.
Qed.
End QaSW.

Module QaTC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Definition Yh1w {F} (s t:state 64 F)node:=inactive(strlit "go")t \/
((forall a,memory t a=if bool_decide(Yaqm node a)then panSem.Word(n2w 0)else memory s a) /\
Ya t(strlit "r")node /\YdHs t).
Theorem Yhwm {F} (s t:state 64 F)node:
code s=Yi ->Ya s(strlit "node")node ->inactive(strlit "go")s ->
evaluate(Ysp,s)=(None,t) ->Yh1w s t node.
Proof.
intros Code N Off E;let p:=eval hnf in Ysp in change(evaluate(p,s)=(None,t))in E.
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yrz _ _ _ _ Guard)in E;left;unfold inactive,Ya in *;
lazymatch type of E with evaluate(?cmd,s)=_=>rewrite(Ybl(strlit "go")cmd eq_refl s t None E I)end;exact Off.
- rewrite(Yn1 _ _ _ _ Guard)in E;destruct(YdH _ _ _ _ _ _ E)as(val & fin & _ & Run & ->).
set(entry:=set_var(strlit "k")val s)in *;destruct(Ypm _ _ _ _ Run)as(u & Check & Tail).
pose proof(YMq _ _ entry u Code Check)as ->;destruct(Ypm _ _ _ _ Tail)as(z & Inval & Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Yagg entry z node Code En Inval)as[Loc _].
assert(Nz:Ya z(strlit "node")node)by(unfold Ya;rewrite Loc;exact En).
assert(Offz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Arm:YcOc z fin node).
{ lazymatch type of Choose with evaluate(?cmd,z)=_=>assert(B:@YaUN F cmd)end.
{ apply Yen8;[apply YfOB;reflexivity|apply Yen8;[exact(proj1 Yfm1)|exact(proj2 Yfm1)]]. }
exact(B z fin node(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code)Nz Offz Choose). }
destruct Arm as[Stop|(Mem & R & p & w & P & W & Cell)].
+ left;eapply YcI;[discriminate|exact Stop].
+ right;split.
* intro a;change(memory fin a=if bool_decide(Yaqm node a)then panSem.Word(n2w 0)else memory s a);rewrite Mem;exact(Yjio entry z node Code En Inval a).
* split;[eapply YcI;[discriminate|exact R]|exists p,w;split;[eapply YcI;[discriminate|exact P]|split;[eapply YcI;[discriminate|exact W]|exact Cell]]].
Qed.
End QaTC.

Module QaYx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm.
Import QaQk QaSW QAJ.
Definition Yajg {F} (s:state 64 F):=cursor_link s \/ Ya s(strlit "node")(n2w 0).
Definition YbjI(slot node a:word 64):=Yaqm node a /\ ~(slot<>n2w 0 /\ a=slot).
Lemma YhS1 {F} (s v t:state 64 F)node slot:
(slot<>n2w 0 ->memory s slot=panSem.Word node) ->
(forall a,memory v a=if bool_decide(Yaqm node a)then panSem.Word(n2w 0)else memory s a) ->
Ya v(strlit "slot")slot ->Ya v(strlit "r")node ->YdHs v ->
evaluate(YXN,v)=(None,t) ->
Yajg t /\ forall a,memory t a=if bool_decide(YbjI slot node a)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Link Cached S R(p & child & Ps & Cs & Read)Tail.
pose proof(Yjgq v t slot node S R Tail)as Write.
assert(Final:forall a,memory t a=if bool_decide(YbjI slot node a)then panSem.Word(n2w 0)else memory s a).
{ intro a;rewrite Write,Cached;unfold YbjI.
destruct(bool_decide(slot<>n2w 0 /\a=slot))eqn:Hit;destruct(bool_decide(Yaqm node a))eqn:Cache;
destruct(bool_decide(Yaqm node a /\ ~(slot<>n2w 0 /\ a=slot)))eqn:Both;try reflexivity;
repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;
repeat match goal with H:bool_decide ?P=false|-_=>assert(~P)by(intro V;apply(proj2(bool_decide_spec _))in V;congruence);clear H end;
try tauto;destruct Hit as[N ->];symmetry;apply Link,N. }
split;[|exact Final].
rewrite insertion_tail_shape in Tail;destruct(Ypm _ _ _ _ Tail)as(u & Parent & Rotate).
assert(U:Ya u(strlit "next_slot")p /\Ya u(strlit "next_node")child).
{ unfold Ya;rewrite(Ybl(strlit "next_slot")Y2x eq_refl v u None Parent I),(Ybl(strlit "next_node")Y2x eq_refl v u None Parent I);auto. }
destruct(Ye22 u t p child(proj1 U)(proj2 U)Rotate)as[P C].
destruct(decide(child=n2w 0))as[->|Nonzero];[right;exact C|left].
exists p,child;split;[exact P|split;[exact C|intros Nz]].
rewrite(Cached p)in Read;destruct(bool_decide(Yaqm node p))eqn:Cl;[injection Read as <-;contradiction|].
rewrite Final;destruct(bool_decide(YbjI slot node p))eqn:H;[|exact Read].
apply bool_decide_spec in H as[H _];apply(proj2(bool_decide_spec _))in H;congruence.
Qed.
End QaYx.

Module QaSj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Definition YgZf {F} (s t:state 64 F):=inactive(strlit "go")t \/
(Yajg t /\exists node slot,Ya s(strlit "node")node /\Ya s(strlit "slot")slot /\
forall a,memory t a=if bool_decide(YbjI slot node a)then panSem.Word(n2w 0)else memory s a).
Definition Yefp {F} p:=forall(s t:state 64 F),code s=Yi ->Yajg s ->
evaluate(p,s)=(None,t) ->YgZf s t.
Definition Yemh k:=k<>strlit "node" /\k<>strlit "slot" /\k<>strlit "go".
Lemma Yil5 {F} k val(s:state 64 F):Yemh k ->Yajg s ->Yajg(set_var k val s).
Proof.
intros(Dn & Ds & Dg) [(slot & node & S & N & Old)|Z];[left;exists slot,node|right];unfold Ya in *;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Lemma Yjr1 {F} k(s t:state 64 F):Yemh k ->Yajg t ->Yajg(YcP s t k).
Proof.
intros(Dn & Ds & _) [(slot & node & S & N & Old)|Z];[left;exists slot,node;split;[eapply YcI;eassumption|split;[eapply YcI;eassumption|exact Old]]|right;eapply YcI;eassumption].
Qed.
Lemma YhS4 {F} k sh e p:Yemh k ->@Yefp F p ->@Yefp F(Dec k sh e p).
Proof.
intros Temp B s t C Cur E;destruct(YdH _ _ _ _ _ _ E)as(v & z & _ & Body & ->).
destruct(B(set_var k v s)z C(Yil5 k v s Temp Cur)Body)as[Off|(Link & node & slot & N & S & Data)].
- left;eapply YcI;[exact(proj2(proj2 Temp))|exact Off].
- right;split;[exact(Yjr1 k s z Temp Link)|exists node,slot].
destruct Temp as(Dn & Ds & _);unfold Ya in *;cbn[set_var set_locals locals]in N,S;rewrite FLOOKUP_UPDATE in N,S;repeat destruct(decide _)in *;intuition congruence.
Qed.
Lemma YjPy {F} (s t:state 64 F):Ya s(strlit "node")(n2w 0) ->inactive(strlit "go")s ->
evaluate(Ysp,s)=(None,t) ->inactive(strlit "go")t.
Proof.
intros N Off E;let p:=eval hnf in Ysp in change(evaluate(p,s)=(None,t))in E.
rewrite(Yrz _ _ _ s(branch_guard s _ _(n2w 0)N))in E.
unfold inactive,Ya in *;lazymatch type of E with evaluate(?p,s)=_=>rewrite(Ybl(strlit "go")p eq_refl s t None E I)end;exact Off.
Qed.
Theorem YdBa {F}:@Yefp F Yeq.
Proof.
repeat(apply YhS4;[repeat split;discriminate|]).
intros s t C Cur E;destruct(Ypm _ _ _ _ E)as(u & Reset & Rest).
destruct(Ypm _ _ _ _ Rest)as(v & Choice & Tail).
destruct(assigned_value _ _ _ _ Reset)as(zero & [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s)in *.
assert(Off:inactive(strlit "go")entry)by(unfold inactive,Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Stop:inactive(strlit "go")v ->YgZf s t).
{ intro V;left;unfold inactive,Ya;rewrite(Ybl(strlit "go")YXN eq_refl v t None Tail I);exact V. }
destruct Cur as[(slot & node & S & N & Old)|Z].
- assert(Nu:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Yhwm entry v node C Nu Off Choice)as[Done|(Mem & R & Child)];[apply Stop,Done|].
assert(Sv:Ya v(strlit "slot")slot).
{ unfold Ya;rewrite(Ybl(strlit "slot")Ysp eq_refl entry v None Choice I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S. }
destruct(YhS1 s v t node slot Old Mem Sv R Child Tail)as[Link Data].
right;split;[exact Link|exists node,slot;auto].
- apply Stop;apply(YjPy entry v);[unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z|exact Off|exact Choice].
Qed.
End QaSj.

Module Qa7X.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import QaL.
Open Scope N_scope.
Definition YcLx(m n:YxR):=forall a,n a=m a \/ n a=Word(n2w 0).
Definition occupied(m:YxR)(a:word 64):N:=if bool_decide(m a=Word(n2w 0))then 0 else 1.
Lemma Yhs6:bool_decide(Word(n2w 0:word 64)=Word(n2w 0))=true.
Proof. apply bool_decide_spec;reflexivity. Qed.
Lemma Ygtm m n a:YcLx m n ->occupied n a<=occupied m a.
Proof.
intros H;unfold occupied;destruct(H a)as[->|Z];[reflexivity|rewrite Z,Yhs6;apply N.le_0_l].
Qed.
Lemma YjP5 m n a:YcLx m n ->n a<>m a ->occupied n a<occupied m a.
Proof.
intros H Diff;destruct(H a)as[Eq|Z];[contradiction|].
unfold occupied;rewrite Z,Yhs6;destruct(bool_decide(m a=Word(n2w 0)))eqn:E.
- apply bool_decide_spec in E;congruence.
- reflexivity.
Qed.
Fixpoint occupied_prefix(size:nat)(m:YxR):N:=match size with
|O=>0|S k=>occupied_prefix k m+occupied m(n2w(N.of_nat k))end.
Lemma prefix_cap k m:occupied_prefix k m<=N.of_nat k.
Proof.
induction k;[reflexivity|];cbn[occupied_prefix];rewrite Nat2N.inj_succ;unfold occupied;destruct(bool_decide _);lia.
Qed.
Lemma YgFh k m n:YcLx m n ->occupied_prefix k n<=occupied_prefix k m.
Proof.
intros H;induction k;[reflexivity|];cbn[occupied_prefix];apply N.add_le_mono;[exact IHk|apply Ygtm,H].
Qed.
Lemma YkdE k m n:YcLx m n ->forall i,(i<k)%nat ->
n(n2w(N.of_nat i))<>m(n2w(N.of_nat i)) ->occupied_prefix k n<occupied_prefix k m.
Proof.
intros H;induction k as[|k IH];intros i Bound Diff;[lia|];cbn[occupied_prefix].
destruct(Nat.eq_dec i k)as[->|Ne].
- pose proof(YgFh k m n H);pose proof(YjP5 m n _ H Diff);lia.
- specialize(IH i ltac:(lia)Diff);pose proof(Ygtm m n(n2w(N.of_nat k))H);lia.
Qed.
Definition YeL7:=occupied_prefix(N.to_nat(dimword 64)).


Lemma YjLb a b:a<b ->(N.to_nat a<N.to_nat b)%nat.
Proof. lia. Qed.
End Qa7X.

Module Qa9b.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import QaSj Qa7X.


Local Opaque YeL7.
Definition YhYy {F} (s t:state 64 F):=exists a,memory t a<>memory s a.
Theorem YfGL {F} (s t:state 64 F):
code s=Yi ->Yajg s ->evaluate(Yeq,dec_clock s)=(None,t) ->
~inactive(strlit "go")t ->Yajg t /\YcLx(memory s)(memory t).
Proof.
intros Code Link E Active;destruct(YdBa(dec_clock s)t Code Link E)as[Stop|(Next & node & slot & _ & _ & Foot)].
- contradiction.
- split;[exact Next|];intro a;rewrite Foot;destruct(bool_decide(YbjI slot node a));auto.
Qed.
Inductive continuing_insert_prefix {F} (s:state 64 F):state 64 F->N->Prop:=
| here_insert_prefix:continuing_insert_prefix s s 0
| extend_insert_prefix u t k:continuing_insert_prefix s u k ->
evaluate(Yeq,dec_clock u)=(None,t) ->~inactive(strlit "go")t ->
continuing_insert_prefix s t(k+if bool_decide(YhYy u t)then 1 else 0).
End Qa9b.

Module Qa7Y.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import Qoe.
Definition YaiZ:=map strlit["node";"slot";"level";"result";"go"].
Definition YbBk {F} names(s:state 64 F):=forall key,List.In key names ->exists w,Ya s key w.
Fixpoint encode_slots {F} names(s:state 64 F):N:=match names with
|[]=>0|key::tail=>Yuf w2n s key+dimword 64*encode_slots tail s end.
Definition YbCD(names:list mlstring):=dimword 64^N.of_nat(List.length names).
Lemma YleA {F} names(s:state 64 F):encode_slots names s<YbCD names.
Proof.
unfold YbCD;induction names as[|a xs IH];[reflexivity|];cbn[List.length encode_slots];rewrite Nat2N.inj_succ,N.pow_succ_r'.
assert(B:Yuf w2n s a<dimword 64).
{ unfold Yuf;destruct(FLOOKUP(locals s)a)as[[[w]| |]|];try reflexivity;apply w2n_lt. }
change(dimword 64)with 18446744073709551616 in *;lia.
Qed.
Lemma YhGP {F} names(s t:state 64 F):
YbBk names s ->YbBk names t ->encode_slots names s=encode_slots names t ->
forall k,List.In k names ->FLOOKUP(locals s)k=FLOOKUP(locals t)k.
Proof.
induction names as[|a xs IH];intros S T E k M;[inversion M|].
destruct(S a(or_introl eq_refl))as(v & V);destruct(T a(or_introl eq_refl))as(w & W).
cbn[encode_slots]in E;rewrite(YvB _ _ _ _ V),(YvB _ _ _ _ W)in E.
assert(C:encode_slots xs s=encode_slots xs t /\w2n v=w2n w).
{ pose proof(w2n_lt v);pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in *;lia. }
destruct C as[Tail Word];destruct M as[<-|Inside].
- unfold Ya in V,W;rewrite V,W;apply(f_equal(@n2w 64))in Word;rewrite !n2w_w2n in Word;congruence.
- eapply IH;[intros y Y;exact(S y(or_intror Y))|intros y Y;exact(T y(or_intror Y))|exact Tail|exact Inside].
Qed.
Lemma YgZn {F} names(s t:state 64 F):
YbBk names s ->evaluate(Yeq,s)=(None,t) ->YbBk names t.
Proof.
intros B E k H;destruct(B k H)as(w & W).
pose proof(YaKV k Yeq eq_refl s t None E I)as Sh.
unfold YH3 in Sh;unfold Ya in *;rewrite W in Sh.
destruct(FLOOKUP(locals t)k)as[[[v]| |]|];try discriminate Sh;exists v;reflexivity.
Qed.
End Qa7Y.

Module Qa9c.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import Qoe.
Import Qa7Y Qat QaC QSh.
Definition writable(names:list mlstring)k:=existsb(fun x=>bool_decide(k=x))names.
Fixpoint writes_locals names(p:prog 64):bool:=match p with
|Dec k _ _ b|DecCall k _ _ _ b=>writes_locals(k::names)b
|Seq a b|If _ a b=>writes_locals names a && writes_locals names b
|Assign Local k _|panLang.Call(Some(Some(Local,k),None))_ _=>writable names k
|panLang.Call(Some(None,None))_ _|panLang.Store _ _|panLang.Skip|panLang.Return _=>true
|_=>false end.
Definition Yc7H {F} names(s t:state 64 F):=forall k,~List.In k names ->
FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Lemma Ygxh {F} names key(s z u:state 64 F)v:
Yc7H(key::names)(set_var key v(set_locals(locals s)z))u ->
Yc7H names s(YcP s u key).
Proof.
intros H k D;destruct(decide(k=key))as[->|Dif].
- unfold YcP;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
- rewrite(YanL s u key k ltac:(congruence)),H by(cbn;intuition congruence).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Yhsa names k key:writable names key=true ->~List.In k names ->k<>key.
Proof.
intros H D ->;apply existsb_exists in H as(v & Inside & Eq);apply bool_decide_spec in Eq;congruence.
Qed.
Theorem YlS9 {F} p:forall names,writes_locals names p=true ->forall(s t:state 64 F),
evaluate(p,s)=(None,t) ->Yc7H names s t.
Proof.
induction p;intros names Q st fin E;cbn[writes_locals]in Q;try discriminate Q.
all:try solve[intros k D;lazymatch type of E with evaluate(?cmd,?initial)=(None,?last)=>exact(Ybl k cmd eq_refl initial last None E I)end].
- destruct(YdH _ _ _ _ _ _ E)as(v & u & _ & Run & ->).
eapply(Ygxh names m st st u v);destruct st;exact(IHp _ Q _ _ Run).
- destruct v;try discriminate Q;intros k D;refine(Ybl k(Assign Local m e)_ st fin None E I).
cbn[framed];apply Bool.negb_true_iff;destruct(bool_decide(k=m))eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(Yhsa names k m Q D Eq).
- destruct(Ypm _ _ _ _ E)as(u & A & B);apply andb_true_iff in Q as[Qa Qb].
intros k D;rewrite(IHp2 _ Qb u fin B k D);apply(IHp1 _ Qa st u A k D).
- apply andb_true_iff in Q as[Qa Qb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[[[kind key]|][handler|]]|];try destruct kind;try discriminate Q.
all:intros k D;lazymatch type of E with evaluate(?cmd,?a)=(None,?b)=>refine(Ybl k cmd _ a b None E I)end;cbn[framed];try reflexivity.
apply Bool.negb_true_iff;destruct(bool_decide(k=key))eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(Yhsa names k key Q D Eq).
- destruct(Yhj _ _ _ _ _ _ _ E)as(vs & b & ls & rt & val & z & u & _ & _ & _ & Run & ->).
exact(Ygxh names m st z u val(IHp _ Q _ _ Run)).
Qed.
Example row_writes_checked:writes_locals YaiZ Yeq=true.
Proof. reflexivity. Qed.
Lemma YgZv {F} (s t:state 64 F):evaluate(Yeq,s)=(None,t) ->Yc7H YaiZ s t.
Proof. apply(YlS9 Yeq YaiZ row_writes_checked). Qed.
End Qa9c.

Module Qa7Z.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qak Qac Qag Qcv QoF QbP.
Definition YbG5 {F} (s:state 64 F):=set_memory(fun _=>panSem.Word(n2w 0))s.
Definition YaBU {F} (s:state 64 F):=YbG5(Qac.Yl s).
Definition YaQz {F} p:=forall(s t:state 64 F),code s=Yi ->evaluate(p,s)=(None,t) ->
YaBU t=YaBU s.
Local Opaque Yi.
Definition YgpC f:=bool_decide(f=strlit "min").
Lemma YgMv {F} allow f ps p sh:
@Ybu6 F _(@YbG5 F)allow ->FLOOKUP Yi f=Some(ps,(p,sh)) ->
Qag.Ylk allow p=true ->@Yctv F _(@YbG5 F)f.
Proof.
intros Env D Q vs b ls rt L;unfold lookup_code in L;rewrite D in L.
lazymatch type of L with(if ?ok then _ else _)=_=>destruct ok in L end;[|discriminate L].
injection L as <- _ _;exact(YBX(@YbG5 F)allow Env p Q).
Qed.
Lemma YjHZ {F}:@Ybu6 F _(@YbG5 F)YgpC.
Proof.
intros f H;apply bool_decide_spec in H;subst f.
refine(YgMv no_reads _[(strlit "a",One);(strlit "b",One)] (Yh guestFn_min)One _ _ _).
- intros name X;discriminate X.
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma Ykdp {F}:@Yctv F _(@YbG5 F)(strlit "common_prefix_length").
Proof.
refine(YgMv YgpC _[(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)] (Yh guestFn_common_prefix_length)One YjHZ _ _).
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma YeW5 {F} p:Qag.Ylk no_reads p=true ->@YaQz F p.
Proof. intros Q s t Code E;exact(YBX(@YbG5 F)no_reads(fun _ X=>False_rect _(Bool.diff_false_true X))_ Q s t None Code E). Qed.
Lemma YdOB {F} a b:@YaQz F(panLang.Store a b).
Proof.
intros s t _ E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[p]| |]|],(eval s b)as[v|];try discriminate E.
destruct(mem_stores _ _ _ _)in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Lemma Ykn7 {F} p q:@YaQz F p ->@YaQz F q ->@YaQz F(Seq p q).
Proof.
intros P Q s t C E;destruct(Ypm _ _ _ _ E)as(u & A & B).
exact(eq_trans(Q u t(eq_trans(evaluate_code_invariant _ _ _ _ A)C)B)(P s u C A)).
Qed.
Lemma Yknl {F} g p q:@YaQz F p ->@YaQz F q ->@YaQz F(If g p q).
Proof.
intros P Q s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(P s t C E)|exact(Q s t C E)].
Qed.
Lemma Yknm {F}:@YaQz F YV4.
Proof.
intros s t Code E;destruct(YbI _ _ _ _ _ E I)as(vs & b & ls & rt & val & u & _ & Look & Run & _ & ->).
unfold lookup_code in Look;rewrite Code,invalidate_lookup in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as <- _ _;destruct(YcM _ _ _ _ _ _ Run)as(x & A & Tail).
destruct(YcM _ _ _ _ _ _ Tail)as(y & B & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(z & C & End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
change(YaBU z=YaBU s).
rewrite(YdOB _ _ y z(eq_trans(evaluate_code_invariant _ _ _ _ B)(eq_trans(evaluate_code_invariant _ _ _ _ A)Code))C).
rewrite(YdOB _ _ x y(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)B).
exact(YdOB _ _(set_locals ls(dec_clock s))x Code A).
Qed.
End Qa7Z.

Module Qa9d.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qak Qac Qag Qcv QoF QbP.
Import Qa7Z.
Local Opaque Yi evaluate.
Definition YaWM {F} p:=forall(s t:state 64 F),code s=Yi ->inactive(strlit "go")s ->
evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/YaBU t=YaBU s.
Lemma Yknu {F} p:@YaQz F p ->@YaWM F p.
Proof. intros Q s t C _ E;right;exact(Q s t C E). Qed.
Lemma YiS0 {F} p:framed(strlit "go")p=true ->@YaWM F p.
Proof. intros Q s t C Off E;left;unfold inactive,Ya in *;rewrite(Ybl _ _ Q s t None E I);exact Off. Qed.
Lemma Yi7F {F} g p q:@YaWM F p ->@YaWM F q ->@YaWM F(If g p q).
Proof.
intros P Q s t C Off E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(P s t C Off E)|exact(Q s t C Off E)].
Qed.
Lemma YkdN {F} p q:framed(strlit "go")p=true ->@YaQz F p ->@YaWM F q ->@YaWM F(Seq p q).
Proof.
intros G P Q s t C Off E;destruct(Ypm _ _ _ _ E)as(u & A & B).
assert(U:inactive(strlit "go")u)by(unfold inactive,Ya;rewrite(Ybl _ _ G s u None A I);exact Off).
destruct(Q u t(eq_trans(evaluate_code_invariant _ _ _ _ A)C)U B)as[Stop|Same];[auto|right;exact(eq_trans Same(P s u C A))].
Qed.
Lemma YilZ {F} k sh e p:k<>strlit "go" ->@YaWM F p ->@YaWM F(Dec k sh e p).
Proof.
intros D P s t C Off E;destruct(YdH _ _ _ _ _ _ E)as(v & u & _ & Run & ->).
assert(U:inactive(strlit "go")(set_var k v s))by(unfold inactive,Ya in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P(set_var k v s)u C U Run)as[Stop|Same];[left;eapply YcI;eassumption|right;exact Same].
Qed.
Lemma Ykdt {F} k sh f args p:k<>strlit "go" ->@Yctv F _(@YbG5 F)f ->
@YaWM F p ->@YaWM F(DecCall k sh f args p).
Proof.
intros D Read P s t C Off E;destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & z & u & _ & Look & Run & Body & ->).
rewrite C in Look;pose proof(Read vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Same.
set(entry:=set_var k v(set_locals(locals s)z))in *.
assert(U:inactive(strlit "go")entry)by(unfold inactive,Ya,entry in *;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P entry u(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)U Body)as[Z|Pass].
- left;eapply YcI;eassumption.
- right;exact(eq_trans Pass Same).
Qed.
Lemma Ykm8 {F} g args:@YaQz F(If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip).
Proof. intros s t C E;rewrite(YMq g args s t C E);reflexivity. Qed.
Theorem Yh1A {F}:@YaWM F Ysp.
Proof.
repeat first[solve[apply YiS0;reflexivity]|solve[apply Yknu,YeW5;reflexivity]|
apply Yi7F|apply YilZ;[discriminate|]|apply Ykdt;[discriminate|exact Ykdp|]|
apply YkdN;[reflexivity|first[apply Ykm8|apply Yknm]|]].
Qed.
Lemma YfdH {F}:@YaQz F YXN.
Proof. rewrite insertion_tail_shape;apply Ykn7;[apply Yknl;[apply YeW5;reflexivity|apply YdOB]|apply YeW5;reflexivity]. Qed.
Definition YeVa {F} p:=forall(s t:state 64 F),code s=Yi ->evaluate(p,s)=(None,t) ->
inactive(strlit "go")t \/YaBU t=YaBU s.
Lemma Yk3e {F} k sh e p:k<>strlit "go" ->@YeVa F p ->@YeVa F(Dec k sh e p).
Proof.
intros D P s t C E;destruct(YdH _ _ _ _ _ _ E)as(v & u & _ & Body & ->).
destruct(P(set_var k v s)u C Body)as[Off|Same];[left;eapply YcI;eassumption|right;exact Same].
Qed.
Theorem YgZw {F}:@YeVa F Yeq.
Proof.
repeat(apply Yk3e;[discriminate|]);intros s t C E;destruct(Ypm _ _ _ _ E)as(u & Reset & Rest).
destruct(Ypm _ _ _ _ Rest)as(v & Choose & Tail).
destruct(assigned_value _ _ _ _ Reset)as(zero & [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s)in *.
assert(Off:inactive(strlit "go")entry)by(unfold inactive,Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yh1A entry v C Off Choose)as[V|Same].
- left;unfold inactive,Ya;rewrite(Ybl(strlit "go")YXN eq_refl v t None Tail I);exact V.
- right;exact(eq_trans(YfdH v t(eq_trans(evaluate_code_invariant _ _ _ _ Choose)C)Tail)Same).
Qed.
End Qa9d.

Module QbvR.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import Qa5.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Yfd1 {F} p(s u t:state 64 F)r:
clock u<clock s ->evaluate(p,s)=(r,t) ->evaluate(p,u)=(r,t) ->r<>Some TimeOut ->
set_clock(clock s)u<>s.
Proof.
intros Less First Next Done Same.
pose proof(evaluate_add_clock_eq p u r t(clock s-clock u)(conj Next Done))as Extra.
replace(clock u+(clock s-clock u))with(clock s)in Extra by lia.
rewrite Same,First in Extra;injection Extra as Eq.
pose proof(f_equal(@clock 64 F)Eq)as C;cbn[clock set_clock]in C;lia.
Qed.
Theorem Yfd2 {F} g b(s u t:state 64 F)body_result r:
Yal g s=true ->evaluate(b,dec_clock s)=(body_result,u) ->YmW body_result=true ->
evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->set_clock(clock s)u<>s.
Proof.
intros Guard Body Again Run Done;unfold Yal in Guard.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;try discriminate Guard.
apply Bool.andb_true_iff in Guard as[Take Tick];apply Bool.negb_true_iff in Tick.
pose proof(evaluate_clock _ _ _ _ Body)as Smaller;cbn[clock dec_clock set_clock]in Smaller.
apply(Yfd1(While g b)s u t r);[apply N.eqb_neq in Tick;lia|exact Run| |exact Done].
rewrite(evaluate_eqn(While g b))in Run;cbn[evaluate_body]in Run;rewrite G,Take,Tick,fix_clock_evaluate,Body in Run.
destruct body_result as[result|];[destruct result|];try discriminate Again;exact Run.
Qed.
End QbvR.

Module QdiP.
Import Base Classical.
Import panLang.
Import panSem.
Import QaH QbvR.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Walk.
Context {F X:Type} (p:prog 64) (charge:prog 64->N) (valid:state 64 F->Prop)
(phase index:state 64 F->N) (environment:state 64 F->X) (size terminal edge:N).
Hypothesis index_bound:forall s,valid s ->index s<size.
Hypothesis restore:forall s u,valid s ->valid u ->index s=index u ->environment s=environment u ->
set_clock(clock s)u=s.
Hypothesis advance:forall s r t k,valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work charge p s=Some k ->
k<=terminal \/ exists u h,valid u /\clock u<clock s /\phase u<=phase s /\
(phase u=phase s ->environment u=environment s) /\
evaluate(p,u)=(r,t) /\source_work charge p u=Some h /\ k<=edge+h.
Definition YbSi(s:state 64 F):=phase s*size+index s.
Lemma YiCS s u:valid s ->valid u ->YbSi s=YbSi u ->phase s=phase u /\index s=index u.
Proof.
intros S U;unfold YbSi;pose proof(index_bound s S);pose proof(index_bound u U);intro E.
destruct(N.lt_trichotomy(phase s)(phase u))as[L|[Eq|G]];[|subst;split;lia|].
all:exfalso;first[assert((phase s+1)*size<=phase u*size)by(apply N.mul_le_mono_r;lia)|
assert((phase u+1)*size<=phase s*size)by(apply N.mul_le_mono_r;lia)];nia.
Qed.
Theorem Yj9o s r t k:valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->
source_work charge p s=Some k ->k<=terminal+edge*((1+phase s)*size).
Proof.
intros S Run Done Work.
assert(Trace:forall f st j,clock st=f ->valid st ->evaluate(p,st)=(r,t) ->source_work charge p st=Some j ->
exists path:list N,NoDup path /\(forall id,In id path ->exists u,valid u /\id=YbSi u /\
clock u<=f /\phase u<=phase st /\(phase u=phase st ->environment u=environment st) /\evaluate(p,u)=(r,t)) /\
j<=terminal+edge*N.of_nat(length path)).
{ induction f as[f IH]using(well_founded_induction N.lt_wf_0).
intros st j <- V E W;destruct(advance st r t j V E Done W)as[Stop|(u & h & Vu & Lt & Le & Env & EU & WU & Paid)].
- exists[];split;[constructor|split;[intros x H;inversion H|cbn;lia]].
- destruct(IH(clock u)Lt u h eq_refl Vu EU WU)as(xs & ND & Seen & Cost).
exists(YbSi st::xs);split.
+ constructor;[|exact ND];intro In0;destruct(Seen _ In0)as(z & Vz & Id & Cl & Ph & Same & EZ).
destruct(YiCS st z V Vz Id)as[P K].
apply(Yfd1 p st z t r ltac:(lia)E EZ Done).
apply(restore st z V Vz K);rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
+ split.
* intros x[<-|Member];[exists st;repeat split;auto;lia|].
destruct(Seen x Member)as(z & Vz & Id & Cl & Ph & Same & EZ).
exists z;split;[exact Vz|split;[exact Id|split;[lia|split;[lia|split;[|exact EZ]]]]].
intro Eq;rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
* cbn[length];rewrite Nat2N.inj_succ;nia. }
destruct(Trace(clock s)s k eq_refl S Run Work)as(xs & ND & Seen & Cost).
set(cap:=(1+phase s)*size).
assert(Incl:incl xs(List.map N.of_nat(seq 0(N.to_nat cap)))).
{ intros x I;destruct(Seen x I)as(u & V & -> & _ & Le & _).
apply in_map_iff;exists(N.to_nat(YbSi u));split;[apply N2Nat.id|apply in_seq].
assert(YbSi u<cap)by(unfold YbSi,cap;pose proof(index_bound u V);pose proof(N.mul_le_mono_r _ _ size Le);nia);lia. }
pose proof(NoDup_incl_length ND Incl)as Count;rewrite length_map,length_seq in Count;unfold cap in Count;nia.
Qed.
End Walk.
End QdiP.

Module Qa9e.
Import Base.
Import panLang.
Import panSem.
Import Qbbx QfX QaH.
Import List.
Import ListNotations.
Open Scope N_scope.

Import words.
Import panProps.
Import Qa5 Qb3 QQ QdG.
Import QdiP.
Theorem Yj9p {F X} charge g b(valid:state 64 F->Prop)
(phase index:state 64 F->N)(env:state 64 F->X)size price:
@Ycm F charge b price ->(forall s,valid s ->mapped s) ->
(forall s,valid s ->index s<size) ->
(forall s u,valid s ->valid u ->index s=index u ->env s=env u ->set_clock(clock s)u=s) ->
(forall s r u,valid s ->0<clock s ->evaluate(b,dec_clock s)=(r,u) ->YmW r=true ->
(valid u /\phase u<=phase s /\(phase u=phase s ->env u=env s)) \/ Yal g u=false) ->
forall s r t k,valid s ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->
source_work charge(While g b)s=Some k ->
k<=charge(While g b)+(charge(While g b)+price)*(1+(1+phase s)*size).
Proof.
intros cost Map Index Restore Step start r t k V Run NT Work;set(guard:=charge(While g b)).
assert(Bound:k<=guard+(guard+price)+(guard+price)*((1+phase start)*size)).
{ eapply(Yj9o(While g b)charge valid phase index env size(guard+(guard+price)) (guard+price)Index Restore);
[|exact V|exact Run|exact NT|exact Work].
intros s out st h small E good W.
rewrite Ybn in W;cbn[work_layer]in W;unfold Yal in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[left;injection W as <-;unfold guard;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[left;injection W as <-;unfold guard;lia|].
destruct(clock s=?0)eqn:Z;[left;injection W as <-;unfold guard;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as <- _;contradiction).
destruct(YaQ charge b(dec_clock s))as[j J].
pose proof(cost(dec_clock s)_ _ _(Map s small)B nt J)as cap.
rewrite <-Ybn,J in W.
destruct(YmW res)eqn:R.
2:{ left;injection W as <-;unfold guard;lia. }
assert(tail:evaluate(While g b,u)=(out,st))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(YaQ charge(While g b)u)as[a A];rewrite A in W;injection W as <-.
destruct(Step s res u small ltac:(lia)B R)as[(U & Le & Stable)|stop].
- right;exists u,a;pose proof(evaluate_clock _ _ _ _ B)as Less.
cbn[clock dec_clock set_clock]in Less.
split;[exact U|split;[lia|split;[exact Le|split;[exact Stable|split;[exact tail|split;[exact A|unfold guard;lia]]]]]].
- rewrite Ybn in A;cbn[work_layer]in A;rewrite stop in A;injection A as <-;left;unfold guard;lia. }
unfold guard in *;nia.
Qed.
End Qa9e.

Module Qbc1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Definition YesK {F} (entry s:state 64 F):=mapped s /\Yajg s /\
YbBk YaiZ s /\Yc7H YaiZ entry s.
Definition Ybgb {F} (s:state 64 F):=(memory s,YaBU s).
Lemma YkzG {F} (entry s u:state 64 F):
YesK entry s ->YesK entry u ->
encode_slots YaiZ s=encode_slots YaiZ u ->
Ybgb s=Ybgb u ->set_clock(clock s)u=s.
Proof.
intros(_ & _ & Ws & Fs) (_ & _ & Wu & Fu)Bank[= Mem Env].
assert(Loc:locals u=locals s).
{ apply fmap_eq_flookup;intro key;destruct(classical_dec(List.In key YaiZ))as[In0|Out].
- symmetry;exact(YhGP YaiZ s u Ws Wu Bank key In0).
- rewrite(Fs key Out),(Fu key Out);reflexivity. }
clear Ws Wu Fs Fu Bank;destruct s,u;cbn in *;subst;reflexivity.
Qed.
Definition Yjgg:=1+(1+dimword 64)*YbCD YaiZ.
Definition YgbY:=4+(4+YlO Yeq Ya5m)*Yjgg.
Lemma Yc7k {F} (s t:state 64 F):evaluate(Yeq,s)<>(Some panSem.Continue,t).
Proof. exact(Qib.YFQ Yeq eq_refl s t). Qed.
Local Opaque YeL7 YbCD encode_slots Yeq YlO.
End Qbc1.

Module QaWC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbc1 QaNL.
Definition YesJ:=declaration_work YaBW
(1+YgbY+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque YgbY.
End QaWC.

Module Qbtl.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Definition YiIS:=Eval vm_compute in match YaZ
(Yjgv YesJ)(strlit "mpt_set")with Some n=>n|None=>0 end.
End Qbtl.

Module QNa.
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
Import SourceSemantics Parameters.
Import QVB QSI QpK QS9 QGy QVA Qsx Qfi Qrp.
Import QJ QzL QhZ QaNK.
Import ffi.
Import GasLimit HostMemory.
Import Challenge NatE SubmissionModel Observations.
Import Submission.
Import targetSem.
Import QeI QbVX QBz Qa40 Qtt QG Qaj Q0M QnM.
Import Qtk Qu1.
Import QMd.
Definition YhVc si ph eb:=YjgQ(YboK+si+ph+eb).
End QNa.

Module Qb8e.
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
Import QN QT QU Qwi Qzp QbN Qfb QaY QaF Qbc QA2 QcE QdQ QZ QaX Qav QaKt Qae.
Open Scope N_scope.
Local Opaque evaluate.
Import Qakt QKa Qb1h Qb3 Qay QaH Qb6 Qdn QbMz Qrp Qdx Qoy QED QAi Qdz Qd3 QtJ Qa0L QQ QpK QmE.
Import QcST Qu6 Qhw QdG.
Import QCs.
Local Opaque Yi.
Lemma YlQ4 {F} (s:state 64 F)n:mapped s ->Ya s(strlit "ll")(n2w n) ->n<=8 ->
YbV s YcFZ(1+(5+(1+((6+161)+4)))).
Proof.
intros M Len Small;apply(Ys3 s Yfj5(Seq Yd52 Ycd7)5 _).
- intros r t k;exact(@Ye7 F YvA Yy7 Yfj5 5 eq_refl s r t k M).
- intros u E;assert(Mu:mapped u)by exact(YP _ _ _ _ E M).
apply(YGN Yd52 Ycd7 _ 4 u Mu);[|exact(@Ye7 F YvA Yy7 Ycd7 4 eq_refl)].
apply(YlRe u n Mu);[pose proof(Yor(strlit "ll")Yfj5 0 eq_refl s(n2w n)Len)as X;rewrite E in X;cbn[Yuo]in X;rewrite(proj1 WORD_ADD_0)in X;exact X|exact Small].
Qed.
Definition Yhro:=2+(113+(1+(5+(1+((6+161)+4))))).
Lemma YlQZ {F}:@Ycm F YI Ydfi Yhro.
Proof.
intros s r t k M;apply(YcAE s(strlit "ll")One(strlit "rlp_be_len") [Var Local(strlit "w")]YcFZ 113 _ M).
intros vs pc ls sh Args Look entry;cbn[OPT_MMAP]in Args;destruct(eval s(Var Local(strlit "w")))as[arg|]in Args;[injection Args as <-|discriminate Args].
assert(D:FLOOKUP Yi(strlit "rlp_be_len")=Some([(strlit "v",One)],(Yh guestFn_rlp_be_len,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),D in Look.
destruct(_ && _)%bool eqn:Accept in Look;[injection Look as <- L <-|discriminate Look].
apply Bool.andb_true_iff in Accept as[_ Types];apply bool_decide_spec in Types;inversion Types as[|? ? ? ? Shape Tail];subst.
destruct arg as[[w]| |];try discriminate Shape.
split;[intros o u j;exact(@length_price F entry o u j M)|intros ret u Run].
assert(V:Ya entry(strlit "v")w)by(unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yc6P entry u w ret V Run)as(len & -> & Small).
apply(YlQ4 _ len);[exact(YP _ entry _ _ Run M)| |exact Small].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Definition Yhrl:=1+(10+(1+(10+Yhro))).
Theorem YlQP {F}:@Ycm F YI Y4M Yhrl.
Proof.
intros s r t k M;apply(YGN(fst Ydfh) (Seq(snd Ydfh)Ydfi)10 _ s M).
- intros o u j;exact(@Ye7 F YvA Yy7(fst Ydfh)10 eq_refl s o u j M).
- intros u o z j Mu;apply(YGN(snd Ydfh)Ydfi 10 _ u Mu);[|apply YlQZ].
intros res fin cost;exact(@Ye7 F YvA Yy7(snd Ydfh)10 eq_refl u res fin cost Mu).
Qed.
End Qb8e.

Module QLa.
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
Import SourceSemantics Parameters.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qb8e QCs.
Definition Yaep(update digest:N)f:=
if bool_decide(f=strlit "rlp_encode_word")then Some Yhrl else YbAq update digest f.
Lemma YdXK {F} root(s:state 64 F)update digest:
Ycj root s(Yh guestFn_mpt_set)update ->
Ycj root s(Yh guestFn_mpt_root)digest ->Ykr root s(Yaep update digest).
Proof.
intros U R f ps p sh n D;unfold Yaep;destruct(bool_decide(f=strlit "rlp_encode_word"))eqn:K.
- apply bool_decide_spec in K;subst f;intros[= <-].
assert(Fn:FLOOKUP Yi(strlit "rlp_encode_word")=Some([(strlit "dst",One);(strlit "w",One)],(Y4M,One)))by(vm_compute;reflexivity).
rewrite Fn in D;injection D as _ <- _;apply Yfu,YlQP.
- exact(YlC6 _ _ _ _ U R f ps p sh n D).
Qed.
Definition YayA update digest:=7776239615+1944059872*(340+update)+digest.
Definition Yg7N update digest row:=normal_quote_using(YcEg row) (Yaep update digest) (Yh guestFn_build_mpt_indexed).
Ltac reduce_sized_trie_calls update digest:=
change(Yaep update digest(strlit "heap_mark"))with(Some 2);
change(Yaep update digest(strlit "heap_release"))with(Some 5);
change(Yaep update digest(strlit "rlp_encode_word"))with(Some 315);
change(Yaep update digest(strlit "mpt_new"))with(Some 100);
change(Yaep update digest(strlit "mpt_set"))with(Some update);
change(Yaep update digest(strlit "mpt_root"))with(Some digest).
Lemma YdXL update digest:YdL(Yaep update digest)YkH=Some(340+update).
Proof.
unfold YkH,YbaD,Yh,YdL;cbn[guestFn_build_mpt_indexed body snd normal_quote_using].
reduce_sized_trie_calls update digest;cbn[Ylp Yto YCC option_map].
f_equal;repeat match goal with |-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;lia.
Qed.
Lemma Yldf update digest:Yg7N update digest(340+update)=Some(YayA update digest).
Proof.
unfold Yg7N,Yh;cbn[guestFn_build_mpt_indexed body normal_quote_using].
reduce_sized_trie_calls update digest;cbn[YcEg Ylp Yto YCC option_map].
f_equal;repeat match goal with |-context[YI ?p]=>let n:=eval vm_compute in(YI p)in change(YI p)with n end;
rewrite trie_window_checked;unfold YayA;lia.
Qed.
End QLa.

Module QNb.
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
Import SourceSemantics Parameters.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qb8e QCs.
Import QLa.
Lemma Yjad {F} root(start:state 64 F)b:
Ycj root start YkH b ->
reached_loops root start(YcEg b)(Yh guestFn_build_mpt_indexed).
Proof.
intro Row;unfold Yh;cbn[guestFn_build_mpt_indexed body reached_loops];split;[|repeat split].
intros extra H;unfold YcEg in H;injection H as <-;exact(YlC9 root start b Row).
Qed.
Local Opaque YkH Yaep YcEg YbRV guestFn_build_mpt_indexed.
Theorem Yldb {F} root(start:state 64 F)update digest:
Ycj root start(Yh guestFn_mpt_set)update ->
Ycj root start(Yh guestFn_mpt_root)digest ->
Ycj root start(Yh guestFn_build_mpt_indexed)(YayA update digest).
Proof.
intros U R;pose proof(YdXK _ _ _ _ U R)as Env.
apply(Y6m root start(YcEg(340+update))(Yaep update digest)Env);
[apply Yjad;exact(YSo root start _ _ Env YkH _(YVN _) (YdXL update digest))|exact(Yldf update digest)].
Qed.
End QNb.

Module QN0.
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
Import SourceSemantics Parameters.
Import QVB QSI QS9 QGy QVA Qsx Qfi Qrp.
Import QhZ.
Import QTR QfX QpK Qp0 QTQ.
Import list.

Import QeI QtV Qfb QhZ QJ.
Import Qu1 QHX Qml.
Import QDs Qut QqF QbP.
Import QqE.
Lemma Yi1O {F} root(start:state 64 F)trie:
Ycj root start(Yh guestFn_build_mpt_indexed)trie ->
Ycj root start(Yh guestFn_payload_header) (YaVX+2*trie).
Proof.
intro Indexed.
refine(YSo root start YdeY(YcSD trie)_ _ _(YlNu _) (Yi2x trie)).
intros f ps p sh n D;unfold YcSD;destruct(bool_decide(f=strlit "build_mpt_indexed"))eqn:C.
{ apply bool_decide_spec in C;subst;intros[= <-].
assert(L:FLOOKUP Yi(strlit "build_mpt_indexed")=Some([(strlit "slice_arr",One);(strlit "n",One);(strlit "out",One)],(Yh guestFn_build_mpt_indexed,One)))by(vm_compute;reflexivity).
rewrite L in D;injection D as _ <- _;exact Indexed. }
intros Q;apply Yfu;exact(@YeQz F f ps p sh n D Q).
Qed.
End QN0.

Module Q22.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import QMT Qkx Qkq.
Import QcS QNa QMd Qi1 QAT Qa40 Qtt QBz.
Import Qaj QLa QNb QN0.
Definition YaTK update digest block :=
YhVc YcT7(YaVX+2*YayA update digest)block.






Local Opaque YaVX Yhke YayA YcT7 YboK.
End Q22.

Module QaUk.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.


Lemma YeLV {F}(s t:state 64 F):mapped s ->evaluate(Ypq,s)=(None,t) ->YMk s "top"<heapEnd.
Proof.
intros M E;rewrite YcEL in E;destruct(YdH _ _ _ _ _ _ E)as(v & end_ & Read & _).
destruct(Y5V false(increment YbF(n2w 8))s v(proj2 M)Read)as(addr & A & Range).
destruct(YDM _ _ _ _ A)as(q & d & H & D & Eq);injection D as <-;injection Eq as ->.
unfold YMk;fold YbF;rewrite(YvB w2n s YbF q H).
change(2701131776<=w2n(q+n2w 8)%w<33806089704)in Range;change(w2n q<33806089704).
unfold word_add in Range;rewrite !w2n_n2w in Range;change(dimword 64)with 18446744073709551616 in Range.
change(8 mod 18446744073709551616)with 8 in Range;pose proof(w2n_lt q)as B;change(w2n q<18446744073709551616)in B.
destruct(N.lt_ge_cases(w2n q+8)18446744073709551616);[rewrite N.mod_small in Range by lia;lia|].
replace(w2n q+8)with((w2n q+8-18446744073709551616)+1*18446744073709551616)in Range by lia.
rewrite N.Div0.mod_add,N.mod_small in Range by lia;lia.
Qed.
End QaUk.

Module Qabd.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Import Q2I.
Lemma Ycsu {F} (s t:state 64 F)dst len ret:mapped s ->
Ya s(strlit "dst")dst ->Ya s(strlit "n")len ->
evaluate(Yh guestFn_memcpy,s)=(Some(panSem.Return ret),t) ->w2n len<=heapEnd+31.
Proof.
intros M D Nn E;assert(B:YUm dst<dimword 64).
{ unfold YUm;apply N.max_lub_lt;[apply w2n_lt|vm_compute;reflexivity]. }
pose proof(Ybpv s t dst len ret M D Nn B E);unfold YUm in *;lia.
Qed.
End Qabd.

Module QcB3.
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
Import Parameters.
Import Qat Qav QaB QfZ Qabd Qaa QN QaX QU QaJ QnG Qkk QQ QaaY Qa0 QT QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YgsB {F} (s t:state 64 F)dst src size len:mapped s ->
eval s size=Some(ValWord len) -> evaluate(copy_call dst src size,s)=(None,t) -> w2n len<=heapEnd+31.
Proof.
intros M Len E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & sh & val & z & Args & Look & Call & _ & ->).
change(OPT_MMAP(eval s)[dst;src;size]=Some vs)in Args.
cbn[OPT_MMAP]in Args;destruct(eval s dst)as[av|];[|discriminate Args];
destruct(eval s src)as[sv|];[|discriminate Args];rewrite Len in Args;injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_ && _)%bool eqn:Valid;[injection Look as <- <- <-|discriminate Look].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of av=One)by(inversion Shape;subst;cbn in *;auto).
destruct av as[[dw]| |];try discriminate Sh.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in * end.
apply(Ycsu entry z dw len val M);[| |exact Call];unfold entry,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.

Lemma Yejc {F} (s t:state 64 F)a b ret:mapped s ->
Ya s(strlit "al")a ->Ya s(strlit "bl")b ->
evaluate(Yh guestFn_nibbles_concat,s)=(Some(panSem.Return ret),t) ->
w2n a<=heapEnd+31 /\ w2n b<=heapEnd+31.
Proof.
intros M A B E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs & pc & ls & sh & h & mid & last & _ & _ & Alloc & Copies & ->).
lazymatch type of Copies with evaluate(_,?st)=_=>set(entry:=st)in * end.

destruct(YaB(copy_call(named "out")(named "a")(named "al"))_ entry last ret eq_refl Copies)as(u & First & Tail).
destruct(YaB(copy_call(Y2D "out" "al")(named "b")(named "bl"))_ u last ret eq_refl Tail)as(v & Second & _).
assert(Me:mapped entry)by exact(YP _ _ _ _ Alloc M).
assert(L:locals u=locals entry)by exact(Yhv _ _ _ _ First).
split.
- refine(YgsB _ _ _ _ _ _ Me _ First);change(Ya entry(strlit "al")a).
unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A.
- refine(YgsB _ _ _ _ _ _(YP _ _ _ _ First Me)_ Second);change(Ya u(strlit "bl")b).
unfold Ya;rewrite L;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact B.
Qed.
End QcB3.

Module QdiQ.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QaTy QcB3.
Theorem YlqA {F} (s t:state 64 F)hp fp sp v :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(concat_finish,s)=(Some(panSem.Return v),t) -> YaFo s t hp fp sp.
Proof.
intros M P O E;pose proof E as Path.
destruct(Ya8 _ _ _ _ _ _ _ _ Path)as(args & pc & ls & rt & buf & z & u & Args & L & Cat & Choose & End).
change(extra.OPT_MMAP(eval s) [named "seg";named "sl";panLang.Load One(increment(strlit "nc")(n2w 32));Y47]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(named "seg"))as[ptr|];try discriminate Args;
destruct(eval s(named "sl"))as[leftlen|]eqn:A;try discriminate Args;
destruct(eval s(panLang.Load One _))as[key|];try discriminate Args;
destruct(eval s Y47)as[length|]eqn:B;try discriminate Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).

unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool eqn:Valid;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of length=One /\ shape_of leftlen=One).
{ repeat match goal with H:list.LIST_REL _(_::_)_ |- _ =>inversion H;clear H;subst end;cbn in *;auto. }
destruct Sh as[Sh Sa];destruct length as[[bl]| |];try discriminate Sh;destruct leftlen as[[al]| |];try discriminate Sa.
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st)in Cat end.
assert(Lens:Ya entry(strlit "al")al /\ Ya entry(strlit "bl")bl)
by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as[Al Bl];destruct(Yejc entry z _ _ buf M Al Bl Cat)as[BoundA Bound].
apply(Yipy s t hp fp sp(w2n al)(w2n bl)v(proj1 M)P O);[rewrite n2w_w2n;exact A|rewrite n2w_w2n;exact B| |exact E].
change(w2n al<=33806089704+31)in BoundA;change(w2n bl<=33806089704+31)in Bound;
change(w2n al+w2n bl+32<18446744073709551616);lia.
Qed.

Theorem YjBK {F} (s t:state 64 F)hp fp sp node child v :
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "node")node ->Ya s(strlit "nc")child ->
(child<>n2w 0 ->memory s child=panSem.Word(n2w 3) -> w2n(node+n2w 48)%w<w2n fp) ->
evaluate(Yh guestFn__delete_ext_finish,s)=(Some(panSem.Return v),t) ->YaFo s t hp fp sp.
Proof.
intros M P O Node Child Slot E;destruct(decide(child=n2w 0))as[->|NZ].
- destruct(YfNF _ _ _ Child E)as(_ & Mem & G);exists hp;split;[lia|split;[unfold YaL;rewrite G;exact P|split;[exact O|intros a _;rewrite Mem;reflexivity]]].
- destruct(decide(memory s child=panSem.Word(n2w 3)))as[Tag|Other].
+ destruct(YipB _ _ _ _ _ Node Child NZ Tag E)as(_ & G & _ & Keep).
exists hp;split;[lia|split;[unfold YaL;rewrite G;exact P|split;[exact O|]]].
intros a Above;apply Keep;specialize(Slot NZ Tag);intros ->;lia.
+ unfold Yh in E;cbn[guestFn__delete_ext_finish body]in E.
assert(G:eval s(Cmp Equal(Var Local(strlit "nc")) (panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ Child);destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;contradiction|reflexivity]. }
rewrite(YaRQ _ _ _ s G)in E;destruct(returned_decl _ _ _ _ _ _ _ E)as(ck & u & Read & Body & ->).
change(eval s(panLang.Load One(increment(strlit "nc")(n2w 0)))=Some ck)in Read;cbn[eval]in Read;rewrite(Ybc _ _ _ _ Child)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;[|discriminate Read];rewrite(proj1 WORD_ADD_0)in Read;injection Read as <-.
set(entry:=set_var(strlit "ck")(Val(memory s child))s)in Body.
assert(K:FLOOKUP(locals entry)(strlit "ck")=Some(Val(memory s child)))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(memory s child)as[tag]eqn:Tag.
* assert(G3:eval entry(Cmp Equal(Var Local(strlit "ck"))(panLang.Const(n2w 3)))=Some(ValWord(n2w 0))).
{ rewrite(branch_guard _ _ _ _ K);destruct(bool_decide _)eqn:H;[apply bool_decide_spec in H;congruence|reflexivity]. }
rewrite(YaRQ _ _ _ entry G3)in Body;apply after_mpt_guard in Body;[|exact(proj1 M)].
exact(YlqA entry u hp fp sp v M P O Body).
Qed.
End QdiQ.

Module QdiR.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QaTy QcB3.
Theorem Ylqz {F} (s t:state 64 F)hp fp sp v :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(YaM8,s)=(Some(panSem.Return v),t) -> YaFo s t hp fp sp.
Proof.
intros M P O E;pose proof E as Path.
destruct(Ya8 _ _ _ _ _ _ _ _ Path)as(args & pc & ls & rt & buf & z & u & Args & L & Cat & Choose & End).
change(extra.OPT_MMAP(eval s) [named "nib";panLang.Const(n2w 1);panLang.Load One(increment(strlit "child")(n2w 32));Yaqy]=Some args)in Args.
cbn[extra.OPT_MMAP]in Args.
destruct(eval s(named "nib"))as[ptr|];try discriminate Args;
destruct(eval s(panLang.Load One _))as[key|];try discriminate Args;
destruct(eval s Yaqy)as[length|]eqn:B;try discriminate Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "nibbles_concat")=Some
([(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)],(Yh guestFn_nibbles_concat,One)))by(vm_compute;reflexivity).

unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_ && _)%bool eqn:Valid;[injection L as <- <- <-|discriminate L].
apply Bool.andb_true_iff in Valid as[_ Shape];apply bool_decide_spec in Shape.
assert(Sh:shape_of length=One).
{ repeat match goal with H:list.LIST_REL _(_::_)_ |- _ =>inversion H;clear H;subst end;cbn in *;auto. }
destruct length as[[bl]| |];try discriminate Sh.
lazymatch type of Cat with evaluate(_,?st)=_=>set(entry:=st)in Cat end.
assert(Lens:Ya entry(strlit "al")(n2w 1) /\ Ya entry(strlit "bl")bl)
by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Lens as[Al Bl];destruct(Yejc entry z _ _ buf M Al Bl Cat)as[_ Bound].
apply(Yh5X s t hp fp sp(w2n bl)v(proj1 M)P O);[rewrite n2w_w2n;exact B| |exact E].
change(w2n bl<=33806089704+31)in Bound;change(1+w2n bl+32<18446744073709551616);lia.
Qed.
End QdiR.

Module QHZ.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ Qkn QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import QdB QdiR QaTy Qay0.
Theorem YjBv {F} (s t:state 64 F)hp fp sp v :
mapped s -> YaL s hp fp sp -> YbK hp fp sp ->
evaluate(YaT3,s)=(Some(panSem.Return v),t) ->YaFo s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M)as C.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(args & pc & ls & rt & nib & z & u & [= <-] & L & Alloc & Body & ->).
rewrite C in L;destruct(YAB _ _ _ _(dec_clock s)z hp fp sp nib C P O L Alloc)
as(-> & Room & P1 & O1 & Mem).
change(w2n hp+8<=w2n(Yaa hp(n2w 8)))in Room.
set(h:=Yaa hp(n2w 8))in *.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(Nib:Ya entry(strlit "nib")hp)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y9I _ _ _ _ _ _ Body)as(mid & Byte & Choose).
destruct(YDQ(named "nib") (named "idx")entry mid hp(w2n hp)8 Nib ltac:(lia)Byte)as(Loc & G & Around).
assert(Cm:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Byte)(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)C)).
assert(Pm:YaL mid h fp sp)by(unfold YaL;rewrite G;exact P1).
assert(Lift:YaFo mid u h fp sp ->YaFo s(YcP s u(strlit "nib"))hp fp sp).
{ intros(next & Rise & P2 & O2 & High);exists next;split;[lia|split;[exact P2|split;[exact O2|]]].
intros a Above;change(memory u a=memory s a);rewrite High by exact Above;rewrite Around;
[change(memory z a=memory s a);rewrite Mem;reflexivity|right;destruct O1 as(_ & H1 & Fp & _);lia]. }
apply Lift.
lazymatch type of Choose with evaluate(Seq(If ?g ?p _) ?q,_) =_ =>
assert(Out:evaluate(p,mid)=(Some(panSem.Return v),u) \/
(eval mid g=Some(ValWord(n2w 0)) /\ evaluate(q,mid)=(Some(panSem.Return v),u)))end.
{ rewrite evaluate_eqn in Choose;cbn[evaluate_body]in Choose;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Choose;cbn[evaluate_body]in Choose.
destruct(eval mid _)as[[[w]| | ]|]eqn:Guard;try discriminate Choose.
destruct(negb _)eqn:T.
- destruct(evaluate(panLang.Call None _ _,mid))as[[r|]z0]eqn:Run;[injection Choose as -> ->;left;reflexivity|].
exfalso;exact(YayW _ _ _ _ Run).
- apply Bool.negb_false_iff in T;apply bool_decide_spec in T;subst w;rewrite evaluate_eqn in Choose;auto. }
destruct Out as[Ext|(Guard & Cat)].
- destruct(YcDp true _ mid u h fp sp v Cm Pm O1 Ext)as(next & _ & Rest);exists next;exact Rest.
- apply(Ylqz mid u h fp sp v);[exact(YP _ _ _ _ Byte(YP _ _ _ _ Alloc M))|exact Pm|exact O1|exact Cat].
Qed.
Lemma YjBV {F} (s t:state 64 F)hp fp sp v :
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(YaAl,s)=(Some(panSem.Return v),t) ->YaFo s t hp fp sp.
Proof.
intros M P O E;destruct(returned_decl _ _ _ _ _ _ _ E)as(val & u & _ & R & ->).
destruct(returned_decl _ _ _ _ _ _ _ R)as(ck & y & _ & Run & ->).
apply after_mpt_guard in Run;[|exact(proj1 M)].
exact(YjBv(set_var(strlit "ck")ck(set_var(strlit "child")val s))y hp fp sp v M P O Run).
Qed.
Theorem YjBA {F} (s t:state 64 F)hp fp sp v :
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(Ybpn,s)=(Some(panSem.Return v),t) ->YaFo s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M)as C.
let body:=eval hnf in Ybpn in change(evaluate(body,s)=(Some(panSem.Return v),t))in E.
lazymatch type of E with evaluate(Seq(If _ ?p _)_,_)=_=>destruct(Yguu _ p _ s t v eq_refl E)as[Leaf|Rest]end.
- apply after_mpt_guard in Leaf;[|exact C].
destruct(YcDp false _ s t hp fp sp v C P O Leaf)as(next & _ & After);exists next;exact After.
- lazymatch type of Rest with evaluate(Seq(If _ ?p _)_,_)=_=>destruct(Yguu _ p _ s t v eq_refl Rest)as[OneChild|Many]end.
+ exact(YjBV s t hp fp sp v M P O OneChild).
+ apply YLD in Many;subst t;exists hp;split;[lia|split;[exact P|split;[exact O|intros a H;reflexivity]]].
Qed.

Theorem YgmM {F} (s t:state 64 F)hp fp sp v :
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
evaluate(Yh guestFn__collapse_branch,s)=(Some(panSem.Return v),t) ->
YaFo s t hp fp sp.
Proof.
intros M P O E;pose proof(proj1 M)as C.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count & u & [= <-] & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(idx & z & [= <-] & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2)as(i & y & [= <-] & R3 & ->).
lazymatch type of R3 with evaluate(_,?st)=_=>set(entry:=st)in R3 end.
lazymatch type of R3 with evaluate(Seq _ ?q,_) =_=>change(evaluate(Seq YauY q,entry)=(Some(panSem.Return v),y))in R3 end.
destruct(Ydl _ _ _ _ _(fun a b w R=>Ybvo scan_guard Yao4(@Yih F Yao4 eq_refl)a b _ R)R3)as(mid & Scan & Cases).
pose proof(Yf6 no_reads(@YgZ F)YauY eq_refl entry mid _ C Scan)as Data.
assert(Mem:memory mid=memory s)by exact(f_equal fst Data).
assert(Gl:globals mid=globals s)by exact(f_equal snd Data).
destruct(returned_decl _ _ _ _ _ _ _ Cases)as(vl & last & _ & Decide & ->).
set(start:=set_var(strlit "vl")vl mid)in Decide.
assert(Pf:YaL start hp fp sp)by(unfold YaL,start;cbn[set_var set_locals globals];rewrite Gl;exact P).
destruct(YjBA start last hp fp sp v(YP _ _ _ _ Scan M)Pf O Decide)as(next & Rise & P2 & O2 & High).
exists next;split;[exact Rise|split;[exact P2|split;[exact O2|]]];intros a A.
change(memory last a=memory s a);rewrite High by exact A;change(memory mid a=memory s a);rewrite Mem;reflexivity.
Qed.
End QHZ.

Module Qa6w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Definition YfWJ(node child hp st pad:word64):Prop:=
w2n hp<=w2n Yy /\w2n node+56<=w2n hp /\w2n child+32<=w2n hp /\
(w2n child+32<=w2n node \/w2n node+56<=w2n child) /\
aligned 3 st /\aligned 3 pad /\
w2n st+200<=N.min(w2n node)(w2n child) /\w2n pad+136<=N.min(w2n node)(w2n child).
Theorem YiHD {F} (s:state 64 F)node child hp st pad:
YfWJ node child hp st pad ->memory s node=panSem.Word(n2w 2) ->
memory s(node+n2w 48)%w=panSem.Word child ->memaddrs s(node+n2w 48)%w ->
ordinaryDomain(child+n2w 16)%w ->w2n(theWord(memory s(child+n2w 16)%w))<=heapEnd ->
YbGw s node hp st pad.
Proof.
intros(Lim & Node & Child & Sep & As & Ap & St & Pad)Kind Field InDom ChDom Size.
pose proof(w2n_lt hp)as Fp;pose proof(w2n_lt Yy)as Fl.
assert(Addr:forall(p:word64)i,w2n p+i<dimword 64 ->i<dimword 64 ->w2n(p+n2w i)%w=w2n p+i).
{ intros p i Sum I;unfold word_add;rewrite !w2n_n2w;rewrite(N.mod_small i _ I);apply N.mod_small;exact Sum. }
assert(AddN:forall i,i<=48 ->w2n(node+n2w i)%w=w2n node+i)by(intros;apply Addr;lia).
assert(AddC:forall i,i<=24 ->w2n(child+n2w i)%w=w2n child+i)by(intros;apply Addr;lia).
set(frame:=YbPc(memory s)node child).
assert(InCell:forall a,cells frame a ->w2n a=w2n node+48 \/w2n a=w2n child \/w2n a=w2n child+16 \/w2n Yy<=w2n a).
{ intros a[[<-|[<-|[<-|[]]]]|High];[left;apply AddN;lia|auto|right;right;left;apply AddC;lia|auto]. }
exists child,(theWord(memory s child)),(theWord(memory s(child+n2w 16)%w)).
split;[exact Kind|split;[exact Node|split;[exact Field|split;[exact InDom|split;[apply Yann|split;[apply Yann|]]]]]].
split;[intros a[<-|[<-|[<-|[]]]];try rewrite AddN by lia;try rewrite AddC by lia;lia|].
split;[exact As|split;[exact Ap|split;[lia|split;[lia|]]]].
split;[intros a Live[Hi Lo];specialize(InCell a Live);lia|].
split;[intros a Live[Hi Lo];specialize(InCell a Live);lia|].
split;[intro H;split;[exact ChDom|split;[change heapEnd with 33806089704 in Size;change(dimword 64)with 18446744073709551616;lia|intro Bad;specialize(InCell _ Bad);rewrite AddC in InCell by lia;lia]]|].
split;intro Bad;specialize(InCell _ Bad);rewrite AddN in InCell by lia;lia.
Qed.
End Qa6w.

Module QaLD.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx Qjs QaHh QiC Qmf Qa1F Qayf QaF2 QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QnI QiQ QoS Qa2H.
Import Qpt QaCZ Qbht Qm2 Qa7U QaTz.
Import QaL QaUi Qaqg QnY QbbF QbkP Qna.
Definition YgId {F} (s t:state 64 F)node:=exists buf bytes,
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord buf) /\w2n buf+bytes<=w2n Yy /\
memory t(node+n2w 8)%w=panSem.Word buf /\memory t(node+n2w 16)%w=panSem.Word(n2w bytes) /\
forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Lemma YiKR {F} (s t:state 64 F)fr node ret:
mapped s ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->YN2 s fr node ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\YgId s t node.
Proof.
intros Map Fr Node Info Run.
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(Yle i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yle;cbn[eval];rewrite(Ybc s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct Info as[Leaf|[Ext|Branch]].
- destruct Leaf as(hp & payload & compact & clen & cf & value & vlen & vf & Hp & Fit & Tag & Pay & Comp & Cl & CF & VF & Ptr & Len & Pm & Lm & Sep & Before & CS & VS & PS & Sum).
destruct(YfYl s t fr node hp payload compact clen cf value vlen vf ret Map Hp Fit Node Fr Tag Pay Comp Cl CF VF(Field 48 value Ptr Pm)(Field 56 vlen Len Lm)Sep Before CS VS PS Sum Run)as(Z & Cache & Count & Room & High).
split;[exact Z|exists hp,(Yj4 payload+w2n payload);exact(conj Hp(conj Room(conj Cache(conj Count High))))].
- destruct Ext as(hp & fp & sp & st & pad & compact & clen & cf & child & tag & len & P & Ord & StG & Pg & Kind & Pay & Comp & Len & First & Before & Ptr & Pm & Tag & Length & Outside & As & Ap & Rs & Rp & St & Pad & Digest & Small & Size & C8 & C16).
set(frame:=YbPc(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite <-Tag,<-Length;repeat split;apply H;left;unfold Yavx;cbn;auto. }
destruct(Yety s t frame fr node hp fp sp st pad compact clen cf child tag len ret Map P Ord ltac:(intros a _;reflexivity)StG Pg Node Fr Kind Pay Comp Len First Before(Field 48 child Ptr Pm)Obs Outside As Ap Rs Rp St Pad Digest Small Size C8 C16 Run)as(Z & Cache & Count & Room & Saved).
split;[exact Z|eexists hp,_;split;[exact(proj1 P)|split;[exact Room|split;[exact Cache|split;[exact Count|intros;apply Saved;right;assumption]]]]].
- destruct Branch as(hp & fp & sp & st & pad & child & tag & len & value & vlen & vf & P & Ord & StG & Pg & Tag & Initial & Small & Ptr & Len & Pm & Lm & First & Below & Size & C8 & C16 & Table & Reads & As & Ap & Rs & Rp & St & Pad & Hash).
set(frame:=Ya86(memory s)node child tag value vlen).
destruct(Yett s t frame fr node hp fp sp st pad child tag len value vlen vf ret Map P Ord StG Pg Node Fr Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First
ltac:(intros m H a Src;apply H;right;left;exact Src) (YdUq _ _ _ _ _ _ _ Below)ltac:(intros a _;reflexivity)Size C8 C16 Table
(YdUr _ _ _ _ _ _ _ Reads)As Ap Rs Rp St Pad Hash Run)as(Z & Cache & Count & Room & Saved).
split;[exact Z|eexists hp,_;split;[exact(proj1 P)|split;[exact Room|split;[exact Cache|split;[exact Count|intros;apply Saved;right;right;assumption]]]]].
Qed.
Theorem YfX6 {F} (s t:state 64 F)fr node:mapped s ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->
YN2 s fr node ->evaluate(YGn,s)=(None,t) ->YgId s t node.
Proof.
intros M Top Nd Data Call;destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 M)in L;destruct(YaLH _ _ _ _ _ _ _ _ _ _ YbGR L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exact(proj2(YiKR entry z fr node ret M eq_refl eq_refl Data Run)).
Qed.
End QaLD.

Module Qbtm.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx Qjs QaHh QiC Qmf Qa1F Qayf QaF2 QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QnI QiQ QoS Qa2H.
Import Qpt QaCZ Qbht Qm2 Qa7U QaTz.
Import QaL QaUi Qaqg QnY QbbF QbkP Qna.
Import QaEr.
Definition YcZq(left right:heap_assertion):heap_assertion.
Proof.
refine {|cells:=fun a=>cells left a \/cells right a;holds:=fun m=>holds left m /\holds right m|}.
intros before after Same(L & R);split;[eapply(holds_local left before after);[intros;apply Same;left;assumption|exact L]|eapply(holds_local right before after);[intros;apply Same;right;assumption|exact R]].
Defined.
Lemma YdnR p q w:Yh8(cells p)w ->Yh8(cells q)w ->Yh8(cells(YcZq p q))w.
Proof. intros P Q a[L|R];[exact(P a L)|exact(Q a R)]. Qed.
Lemma YfFz p q buf:Yaa2 p buf ->Yaa2 q buf ->Yaa2(YcZq p q)buf.
Proof. intros P Q a[L|R];[exact(P a L)|exact(Q a R)]. Qed.
Lemma YciS p q a:~cells p a ->~cells q a ->~cells(YcZq p q)a.
Proof. intros P Q[L|R];contradiction. Qed.
End Qbtm.

Module QcTn.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.

Import QazB Qazf Qaze Qfk.
Import Qazg.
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

Import QcfD Qa6o.
Theorem YjrD {F} (s t:state 64 F)hp payload ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "payload")payload ->
w2n payload+9<dimword 64 ->evaluate(Yaxr,s)=(Some(panSem.Return ret),t) ->
let bytes:=Yj4 payload+w2n payload in exists entry fin:state 64 F,
evaluate(buffer_tail,entry)=(Some(panSem.Return ret),fin) /\memory t=memory fin /\
locals entry=(locals s |+ (strlit "hl",ValWord(n2w(Yj4 payload)))) |+ (strlit "buf",ValWord hp) /\
mapped entry /\w2n hp+bytes<=w2n Yy /\memory entry=memory s /\be entry=be s.
Proof.
intros Map Hp Fit Pay PS E bytes.
destruct(YexS s t payload ret Map Pay E)as(h & last & Fill & Out & Loc & Mh & G & MemH & BEh).
assert(Keys:Ya h(strlit "hl")(n2w(Yj4 payload)) /\Ya h(strlit "payload")payload).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto. }
destruct Keys as(Hl & Payload).
destruct(Ya8 _ _ _ _ _ _ _ _ Fill)as(args & pc & ls & rt & rv & z & fin & A & L & Alloc & Run & Last).
assert(Add:eval h Ya4f=Some(ValWord(n2w bytes))).
{ unfold Ya4f;cbn[eval extra.OPT_MMAP];rewrite Hl,Payload.
change(Some(@ValWord 64(n2w(Yj4 payload)+(payload+n2w 0))%w)=Some(ValWord(n2w bytes)));
rewrite(proj1 WORD_ADD_0);rewrite <-(n2w_w2n payload)at 2;rewrite word_add_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Add in A;injection A as <-.
rewrite(proj1 Mh)in L.
pose proof(evaluate_invariants _ _ _ _ Alloc)as(_ & _ & BE & _).
pose proof(YP _ _ _ _ Alloc Mh)as Mz.
destruct(YdY _ _ _ _ _ _ _ _ Yet L)as(m & [= <-] & Key & ->).
destruct(YdK(set_locals ls(dec_clock h))z(n2w bytes)_(proj1 Mh)Key Alloc)as(p & Gp & Room & Limit & -> & Mem & _).
change(FLOOKUP(globals h)(strlit "heap_ptr")=Some(ValWord p))in Gp;rewrite G,Hp in Gp;injection Gp as <-.
specialize(Room Fit);assert(Small:bytes<dimword 64)by(unfold bytes;pose proof(YaOo payload);lia).
rewrite w2n_n2w,N.mod_small in Room by exact Small.
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exists entry,fin;split;[exact Run|split;[rewrite Out,Last;reflexivity|split;[unfold entry;cbn[set_var set_locals locals];rewrite Loc;reflexivity|split;[exact Mz|split;[lia|split;[exact(eq_trans Mem MemH)|exact(eq_trans BE BEh)]]]]]].
Qed.
End QcTn.

Module QdiS.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.

Import QazB Qazf Qaze Qfk.
Import Qazg QcTn.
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
Import QcfE QcfF QcfG Qa6o.
Import Qazg.
Theorem Ykjj {F} (s t:state 64 F)frame node hp payload compact clen cf value vlen vf ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->holds frame(memory s) ->
Ya s(strlit "node")node ->Ya s(strlit "k")(n2w 1) ->Ya s(strlit "payload")payload ->
Ya s(strlit "cbuf")compact ->Ya s(strlit "clen")clen ->
Yp9 s compact clen cf ->Yp9 s value vlen vf ->eval s(Yle 48)=Some(ValWord value) ->eval s(Yle 56)=Some(ValWord vlen) ->
(forall a,YaXJ node compact value clen vlen a ->w2n a+8<=w2n hp) ->
w2n payload=Yqo clen cf+Yqo vlen vf ->w2n payload+9<dimword 64 ->w2n clen+9<dimword 64 ->w2n vlen+9<dimword 64 ->
Yaa2 frame hp ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->evaluate(Yaxr,s)=(Some(panSem.Return ret),t) ->
holds frame(memory t).
Proof.
intros M Hp Fit Own Node Kind Pay C Cl CF VF V L Sep Sum Size CS VS Out C8 C16 E.
destruct(YjrD s t hp payload ret M Hp Fit Pay Size E)as
(entry & fin & Body & MemOut & Loc & Me & Limit & Mem & BE).
assert(K:Ya entry(strlit "node")node /\Ya entry(strlit "k")(n2w 1) /\Ya entry(strlit "buf")hp /\
Ya entry(strlit "hl")(n2w(Yj4 payload)) /\Ya entry(strlit "payload")payload /\Ya entry(strlit "cbuf")compact /\Ya entry(strlit "clen")clen).
{ unfold Ya;rewrite Loc,!FLOOKUP_UPDATE;auto 8. }
destruct K as(N & KindE & B & H & PayE & Ce & ClE).
assert(D:memaddrs entry=memaddrs s)by(rewrite(proj2 M),(proj2 Me);reflexivity).
assert(Field:forall i,eval entry(Yle i)=eval s(Yle i))by(intro;apply(Y1k s entry node _ Node N D);rewrite Mem;reflexivity).
assert(First:forall ptr len raw,Yp9 s ptr len raw ->Yp9 entry ptr len raw)by(intros;apply(Y5x s entry _ _ _ D BE);[rewrite Mem;reflexivity|assumption]).
assert(Room:w2n hp+Yj4 payload+Yqo clen cf+128<dimword 64)
by(change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
destruct(Yghk entry fin node hp payload compact clen cf value vlen vf ret Me N KindE B H PayE Ce ClE(First _ _ _ CF)(First _ _ _ VF)
(eq_trans(Field 48)V)(eq_trans(Field 56)L)Sep CS VS Room Body)as(_ & _ & _ & Keep).
rewrite MemOut;apply(holds_local frame(memory s)(memory fin));[|exact Own].
intros a Live;rewrite Keep;[rewrite Mem;reflexivity|congruence|congruence|specialize(Out a Live);lia].
Qed.
End QdiS.

Module Qbtn.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.

Import QazB Qazf Qaze Qfk.
Import Qazg QcTn.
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
Import QcfE QcfF QcfG Qa6o.
Import Qazg.
Import QaF1 QaHh QdiS Qnm Qo1 Qna.
Theorem Yjro {F} (s t:state 64 F)frame fr node hp ret:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Ya s(strlit "node")node ->Ya s(strlit "fr")fr ->
YbY4 s fr node ->holds frame(memory s) ->Yaa2 frame hp ->~cells frame(node+n2w 8)%w ->~cells frame(node+n2w 16)%w ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->holds frame(memory t).
Proof.
intros Map Hp Node Fr(base & payload & compact & clen & cf & value & vlen & vf & Hb & Fit & Tag & Payload & Compact & Length & CF & VF & Ptr & Size & Pd & Ld & Sep & Before & CS & VS & PS & Sum)Own Outside C8 C16 Run.
rewrite Hp in Hb;injection Hb as <-.
assert(Fields:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(Yle i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yle;cbn[eval];rewrite(Ybc s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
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
assert(Fi:forall i,eval entry(Yle i)=eval s(Yle i))by(intro;apply(Y1k s entry node i Node Ne);reflexivity).
exact(Ykjj entry last frame node hp payload compact clen cf value vlen vf ret Map Hp Fit Own Ne K Pa Co Cl CF VF
(eq_trans(Fi 48)(Fields 48 value Ptr Pd))(eq_trans(Fi 56)(Fields 56 vlen Size Ld))Sep Sum PS CS VS Outside C8 C16 Header).
Qed.
End Qbtn.

Module QaRH.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx Qjs QaHh QiC Qmf Qa1F Qayf QaF2 QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QnI QiQ QoS Qa2H.
Import Qpt QaCZ Qbht Qm2 Qa7U QaTz.
Import QaL QaUi Qaqg QnY QbbF QbkP Qna.
Import Qtq Qbtm Qbtn QaJA Qee QawD QaBe QaEr.
Definition Yetu(m:YxR)node child:=
(m node=panSem.Word(n2w 2) /\m(node+n2w 48)%w=panSem.Word child) \/
(m node=panSem.Word(n2w 3) /\exists i,i<16 /\m(slot_address node i)=panSem.Word child).
Definition YbDF {F} (s:state 64 F)node frame:=
(forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Yaa2 frame hp) /\
~cells frame(node+n2w 8)%w /\~cells frame(node+n2w 16)%w /\
(memory s node<>panSem.Word(n2w 1) ->forall st pad,
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
Yh8(cells frame)(YnM(w2n st)200) /\Yh8(cells frame)(YnM(w2n pad)136)) /\
(forall child,Yetu(memory s)node child ->YX5 child(Yai1 s child)(child_length s child) ->~cells frame(child+n2w 24)%w).
Theorem YdHI {F} (s t:state 64 F)node fr outer ret:
mapped s ->Ya s(strlit "fr")fr ->Ya s(strlit "node")node ->YN2 s fr node ->
YbDF s node outer ->holds outer(memory s) ->
evaluate(Yh guestFn__node_rlp_finish,s)=(Some(panSem.Return ret),t) ->holds outer(memory t).
Proof.
intros Map Fr Node Info(Outside & O8 & O16 & Scratch & ChildSlot)Own Run.
assert(Field:forall i w,memory s(node+n2w i)%w=panSem.Word w ->memaddrs s(node+n2w i)%w ->eval s(Yle i)=Some(ValWord w)).
{ intros i w Cell Dom;unfold Yle;cbn[eval];rewrite(Ybc s _ _ _ Node);cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[rewrite Cell;reflexivity|contradiction]. }
destruct Info as[Leaf|[Ext|Branch]].
- pose proof Leaf as D;destruct D as(hp & payload & compact & clen & cf & value & vlen & vf & Hp & Rest).
exact(Yjro s t outer fr node hp ret Map Hp Node Fr Leaf Own(Outside _ Hp)O8 O16 Run).
- destruct Ext as(hp & fp & sp & st & pad & compact & clen & cf & child & tag & len & P & Ord & StG & Pg & Kind & Pay & Comp & Len & First & Before & Ptr & Pm & Tag & Length & Outside0 & As & Ap & Rs & Rp & St & Pad & Digest & Small & Size & C8 & C16).
set(frame:=YbPc(memory s)node child).
assert(Obs:forall m,holds frame m ->m(node+n2w 48)%w=memory s(node+n2w 48)%w /\m child=panSem.Word tag /\m(child+n2w 16)%w=panSem.Word len).
{ intros m H;rewrite <-Tag,<-Length;repeat split;apply H;left;unfold Yavx;cbn;auto. }
assert(BaseOwn:holds frame(memory s))by(intros a _;reflexivity).
destruct(Scratch ltac:(rewrite Kind;discriminate)st pad StG Pg)as(OS & OP).
assert(ChildSafe:YX5 child tag len ->~cells outer(child+n2w 24)%w).
{ intros Need;apply(ChildSlot child(or_introl(conj Kind Ptr)));unfold Yai1,child_length;rewrite Tag,Length;exact Need. }
destruct(Yety s t(YcZq frame outer)fr node hp fp sp st pad compact clen cf child tag len ret Map P Ord
(conj BaseOwn Own)StG Pg Node Fr Kind Pay Comp Len First Before(Field 48 child Ptr Pm)
ltac:(intros m[Base X];exact(Obs m Base)) (YfFz _ _ _ Outside0(Outside _(proj1 P)))As Ap Rs Rp
(YdnR _ _ _ St OS)(YdnR _ _ _ Pad OP)
ltac:(intros Need;destruct(Digest Need)as(Dom & Safe & Sep);exact(conj Dom(conj Safe(YciS _ _ _ Sep(ChildSafe Need)))))
Small Size(YciS _ _ _ C8 O8)(YciS _ _ _ C16 O16)Run)as(_ & _ & _ & _ & _ & Keep);exact Keep.
- destruct Branch as(hp & fp & sp & st & pad & child & tag & len & value & vlen & vf & P & Ord & StG & Pg & Tag & Initial & Small & Ptr & Len & Pm & Lm & First & Below & Size & C8 & C16 & Table & Reads & As & Ap & Rs & Rp & St & Pad & Hash).
set(frame:=Ya86(memory s)node child tag value vlen).
assert(BaseOwn:holds frame(memory s))by(intros a _;reflexivity).
destruct(Scratch ltac:(rewrite Tag;discriminate)st pad StG Pg)as(OS & OP).
assert(SafeChild:forall i,i<16 ->YX5(child i)(tag i)(len i) ->~cells outer(child i+n2w 24)%w).
{ intros i I Need;destruct(Reads i I)as(PtrI & Fields);destruct Need as(N & T & Large).
destruct(Fields N)as(Tg & Ln);apply(ChildSlot _(or_intror(conj Tag(ex_intro _ i(conj I PtrI))))).
unfold Yai1,child_length;rewrite Tg,(Ln T);exact(conj N(conj T Large)). }
destruct(Yett s t(YcZq frame outer)fr node hp fp sp st pad child tag len value vlen vf ret
Map P Ord StG Pg Node Fr Tag Initial Small(Field 160 value Ptr Pm)(Field 168 vlen Len Lm)First
ltac:(intros m[H _]a Src;apply H;right;left;exact Src)
(YfFz _ _ _(YdUq _ _ _ _ _ _ _ Below) (Outside _(proj1 P))) (conj BaseOwn Own)
Size(YciS _ _ _ C8 O8)(YciS _ _ _ C16 O16)Table
ltac:(intros m[H _];exact(YdUr _ _ _ _ _ _ _ Reads m H))As Ap Rs Rp(YdnR _ _ _ St OS)(YdnR _ _ _ Pad OP)
ltac:(intros i I Need;destruct(Hash i I Need)as(Dom & Safe & Sep);exact(conj Dom(conj Safe(YciS _ _ _ Sep(SafeChild i I Need)))))
Run)as(_ & _ & _ & _ & _ & Keep);exact Keep.
Qed.
End QaRH.

Module QaCx.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx Qjs QaHh QiC Qmf Qa1F Qayf QaF2 Qaqg QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QnI QiQ QoS Qa2H.
Import Qpt QaCZ Qbht Qm2 Qa7U QaTz.
Import QnY.
Definition Yc7N {F} (s:state 64 F) (fr hp:word64)(extra:N):=
exists compact clen cf,memory s(fr+n2w 24)%w=panSem.Word compact /\memory s(fr+n2w 32)%w=panSem.Word clen /\
memory s(fr+n2w 40)%w=panSem.Word(n2w(Yqo clen cf+extra)) /\Yp9 s compact clen cf /\
((n2w 0<+clen)%w=true ->w2n(byte_align compact)+8<=w2n hp) /\w2n clen<=heapEnd+2.
Definition YkZc {F} (s:state 64 F)fr hp node:=exists value vlen vf,
memory s(node+n2w 48)%w=panSem.Word value /\memory s(node+n2w 56)%w=panSem.Word vlen /\Yp9 s value vlen vf /\Yc7N s fr hp(Yqo vlen vf).
Definition YkxV {F} (s:state 64 F)fr node:=exists hp fp sp,
YaL s hp fp sp /\YbK hp fp sp /\
((Yb2s s hp node /\YkZc s fr hp node) \/exists st pad,
FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\
((YbGw s node hp st pad /\Yc7N s fr hp 0) \/(YazY s node hp st pad /\memory s(fr+n2w 40)%w=panSem.Word(n2w 0)))).
Lemma YiL8 {F} (s:state 64 F)ptr len x y:Yp9 s ptr len x ->Yp9 s ptr len y ->x=y.
Proof. unfold Yp9;destruct((n2w 0<+len)%w);unfold ValWord;congruence. Qed.
Theorem YgOd {F} (s:state 64 F)fr node:YkxV s fr node ->YN2 s fr node.
Proof.
intros(hp & fp & sp & P & Ord & [((v & n & f & Kind & Bound & V & L & DV & DL & First & Below & VS) & (v' & n' & f' & V' & L' & First' & Saved))|(st & pad & Sg & Pg & [[Ext Compact]|[Branch Zero]])]).
- rewrite V in V';injection V' as <-;rewrite L in L';injection L' as <-.
pose proof(YiL8 s v n f f' First First')as <-.
destruct Saved as(buf & clen & cf & Buf & Cl & Pay & CF & Low & CS).
set(count:=Yqo clen cf+Yqo n f).
assert(Small:count+9<dimword 64)by(unfold count;pose proof(YbSw clen cf);pose proof(YbSw n f);change heapEnd with 33806089704 in CS,VS;change(dimword 64)with 18446744073709551616;lia).
assert(C:w2n(n2w count:word64)=count)by(rewrite w2n_n2w,N.mod_small;[reflexivity|lia]).
left;exists hp,(n2w count),buf,clen,cf,v,n,f;split;[exact(proj1 P)|split;[exact(proj1(proj2 Ord))|split;[exact Kind|split;[exact Pay|split;[exact Buf|split;[exact Cl|]]]]]].
split;[exact CF|split;[exact First|split;[exact V|split;[exact L|split;[exact DV|split;[exact DL|split]]]]]].
+ intros a[[<-|[<-|[]]]|[[B ->]|[B ->]]];try(apply Low;exact B);try(apply Below;exact B);rewrite Yq;pose proof(w2n_lt hp);lia.
+ rewrite C;change heapEnd with 33806089704 in CS,VS;change(dimword 64)with 18446744073709551616 in *;repeat split;lia.
- destruct Ext as(child & tag & len & K & Bound & Ptr & Pd & Tag & Len & Below & As & Ap & Rs & Rp & St & Pad & Digest & C8 & C16).
destruct Compact as(buf & clen & cf & Buf & Cl & Pay & CF & Low & CS);rewrite N.add_0_r in Pay.
right;left;exists hp,fp,sp,st,pad,buf,clen,cf,child,tag,len.
split;[exact P|split;[exact Ord|split;[exact Sg|split;[exact Pg|split;[exact K|split;[exact Pay|]]]]]].
split;[exact Buf|split;[exact Cl|split;[exact CF|split;[exact Low|split;[exact Ptr|split;[exact Pd|split;[exact Tag|split;[exact Len|split]]]]]]]].
+ intros a[Meta|High];[left;apply Below;exact Meta|right;exact High].
+ split;[exact As|split;[exact Ap|split;[exact Rs|split;[exact Rp|split;[exact St|split;[exact Pad|split;[exact Digest|]]]]]]].
pose proof(YbSw clen cf);pose proof(YeYm child tag len);change heapEnd with 33806089704 in CS;change(dimword 64)with 18446744073709551616;split;[lia|split;[lia|exact(conj C8 C16)]].
- right;right;exact(YhOT s fr node hp fp sp st pad P Ord Sg Pg Zero Branch).
Qed.
End QaCx.

Module QaJ7.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx Qjs QaHh QiC Qmf Qa1F Qayf QaF2 Qaqg QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QnI QiQ QoS Qa2H.
Import Qpt QaCZ Qbht Qm2 Qa7U QaTz.
Import QnY.
Import QaCx QaL QaEr.
Definition YfFU(fr buf clen a:word64):=
In a[(fr+n2w 24)%w;(fr+n2w 32)%w;(fr+n2w 40)%w] \/((n2w 0<+clen)%w=true /\a=byte_align buf).
Definition Yh66(m:YxR)(fr buf clen:word64):heap_assertion.
Proof.
refine {|cells:=YfFU fr buf clen;holds:=fun m'=>forall a,YfFU fr buf clen a ->m' a=m a|}.
intros before after Equal Saved a Live;rewrite(Equal a Live);apply Saved;exact Live.
Defined.
Definition Ya26(m:YxR)(fr:word64):=theWord(m(fr+n2w 24)%w).
Definition Ya27(m:YxR)(fr:word64):=theWord(m(fr+n2w 32)%w).
Definition YeuS(m:YxR)(fr:word64):=Yh66 m fr(Ya26 m fr)(Ya27 m fr).
Theorem YkYH {F} (s t:state 64 F)fr hp next extra:
Yc7N s fr hp extra ->w2n hp<=w2n next ->memaddrs t=memaddrs s ->be t=be s ->
holds(YeuS(memory s)fr)(memory t) ->Yc7N t fr next extra.
Proof.
intros(buf & n & f & Buf & Len & Pay & First & Low & Size)G D B Same.
unfold YeuS,Ya26,Ya27 in Same;rewrite Buf,Len in Same;cbn[theWord]in Same.
assert(Field:forall i,In i[24;32;40] ->memory t(fr+n2w i)%w=memory s(fr+n2w i)%w).
{ intros i[<-|[<-|[<-|[]]]];apply Same;left;cbn;auto. }
exists buf,n,f;rewrite(Field 24 ltac:(cbn;auto)),(Field 32 ltac:(cbn;auto)),(Field 40 ltac:(cbn;auto)).
split;[exact Buf|split;[exact Len|split;[exact Pay|split;[|split;[intros H;specialize(Low H);lia|exact Size]]]]].
destruct((n2w 0<+n)%w)eqn:Pos;[|unfold Yp9 in *;rewrite Pos in *;exact First].
apply(Y5x s t _ _ _ D B);[apply Same;right;auto|exact First].
Qed.
End QaJ7.

Module QbvS.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx Qjs QaHh QiC Qmf Qa1F Qayf QaF2 QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QnI QiQ QoS Qa2H.
Import Qpt QaCZ Qbht Qm2 Qa7U QaTz.
Import QaL QaUi Qaqg QnY QbbF QbkP Qna.
Import Qtq Qbtm Qbtn QaJA Qee QawD QaBe QaEr.
Import QaRH QaJ7 QaCx QaS Qhp QdK.


Theorem YiKI {F} (s t:state 64 F)fr node outer:
mapped s ->Ya s(strlit "top")fr ->Ya s(strlit "nd")node ->YN2 s fr node ->
YbDF s node outer ->holds outer(memory s) ->evaluate(YGn,s)=(None,t) ->holds outer(memory t).
Proof.
intros M Top Nd Data Perm Own Call;destruct(YbI _ _ _ _ _ Call Logic.I)as(vs & pc & ls & rt & ret & z & Args & L & Run & _ & ->).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "top");Var Local(strlit "nd")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;rewrite Top,Nd in Args;injection Args as <-.
change(lookup_code(code s)(strlit "_node_rlp_finish")[ValWord fr;ValWord node]=Some(pc,(ls,rt)))in L.
rewrite(proj1 M)in L;destruct(YaLH _ _ _ _ _ _ _ _ _ _ YbGR L)as[-> [-> ->]].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
exact(YdHI entry z node fr outer ret M eq_refl eq_refl Data Perm Own Run).
Qed.
End QbvS.

Module Qa70.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx Qjs QaHh QiC Qmf Qa1F Qayf QaF2 QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QnI QiQ QoS Qa2H.
Import Qpt QaCZ Qbht Qm2 Qa7U QaTz.
Import QaL QaUi Qaqg QnY QbbF QbkP Qna.
Import Qtq Qbtm Qbtn QaJA Qee QawD QaBe QaEr.
Import QaRH QaJ7 QaCx QaS Qhp QdK.
Definition YfVA {F} (s:state 64 F)node(a:word64):=
a=(node+n2w 8)%w \/a=(node+n2w 16)%w \/
(memory s node<>panSem.Word(n2w 1) /\exists st pad,FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) /\
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) /\(YnM(w2n st)200 a \/YnM(w2n pad)136 a)) \/
(exists child,Yetu(memory s)node child /\YX5 child(Yai1 s child)(child_length s child) /\a=(child+n2w 24)%w).
Lemma YiLJ {F} (s:state 64 F)node frame:
(forall hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->Yaa2 frame hp) ->
Yh8(cells frame)(YfVA s node) ->YbDF s node frame.
Proof.
intros Outside Apart;split;[exact Outside|split;[intros Live;apply(Apart _ Live);left;reflexivity|split]].
- intros Live;apply(Apart _ Live);right;left;reflexivity.
- split.
+ intros K st pad S P;split;intros a Live Over;apply(Apart _ Live);right;right;left;split;try exact K;exists st,pad;auto 6.
+ intros child Slot Need Live;apply(Apart _ Live);right;right;right;exists child;auto.
Qed.
End Qa70.

Module QaNO.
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
Import Qak QN QT Qaa.
Open Scope N_scope.
Import QdQ QKC Qhj QaX QU QaM Qam Qa8 Qc2 QJ Qyj.
Local Opaque evaluate Yi.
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
Local Opaque Yj4.
Import Q2I.
Import QaxL Qaxn Qaoo.
Import QauW.
Import Qapj Qag7.
Import alignment.
Import QapR.
Import QazB Qazf Qaze Qfk.
Import Qazg.
Import Qm0 Qnm QapQ.
Import QoN.
Import QoV QaYt QaYu.
Import Qa0N QoO QoP QoR.
Import Qa42.
Import Qa1E Qa6p Qa6q.
Import Qa6r QaF1.
Import Qfx QaHh QiC Qa1F Qayf QaA0 QlP QhB Qe5 Qn6.
Import QaCY QoA QnI QiQ Qa2H.
Import Qpt QaCZ Qbht Qm2 Qa7U QaTz.
Import QaL QaUi Qaqg QnY QbbF QbkP Qna.
Import Qtq Qbtm Qbtn QaJA Qee QawD QaBe QaEr.
Import QaRH QaJ7 QaCx QaS Qhp QdK.
Import QhP QiZ Qm1 QoS QaF2 Qmf QmZ Qjs QbL.
Example scratch_alloc_keeps_heap:call_global_check(strlit "heap_ptr")(preserves_key(strlit "heap_ptr")4)(Yh guestFn_scratch_alloc)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YlIU {F} low:@YtB(YaG low)F Yd4j.
Proof.
intros f Checked vs pc ls rt L s t value Map Floor Run;apply bool_decide_spec in Checked;destruct Checked as[->| ->].
- exact(YazF low(strlit "alloc")eq_refl vs pc ls rt L s t value Map Floor Run).
- destruct(YdY _ _ _ _ _ _ _ _ YyY L)as(n & Args & Arg & ->).
destruct Floor as(hp & Hp & Bounds);exists hp;split;[|exact Bounds].
rewrite(YbD _ _(Ybw _ 4)_ scratch_alloc_keeps_heap(set_locals ls s)t _(proj1 Map)Run);exact Hp.
Qed.
Lemma YfhE {F} low:@YtB(YaG low)F walk_helpers.
Proof. exact(YoB Yp4(@YtB(YaG low)F)
(@YCI(YaG low)(Ytr low)F)YcQd Yd4j(YlIU low)). Qed.
Theorem YcFc {F} p(s t:state 64 F)hp r:arena_check walk_helpers p=true ->mapped s ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->
evaluate(p,s)=(r,t) ->successful r ->exists next,FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord next) /\w2n hp<=w2n next<=w2n Yy.
Proof.
intros Ch M Hp Fit E Ok;apply(Yp8 _(Ytr(w2n hp))_(YfhE(w2n hp))p Ch s t r M);[exists hp;exact(conj Hp(conj(N.le_refl _)Fit))|exact E|exact Ok].
Qed.
End QaNO.

Module Qa9f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QawD QaEr.
Lemma YfYn {F} (s t:state 64 F)fr child hp a:
mapped s ->Ya s(strlit "top")fr ->Ya s(strlit "nd")child ->YN2 s fr child ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n a+8<=w2n hp ->
~YfVA s child a ->evaluate(YGn,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Top Nd Data Hp Low Safe Run.
apply(YiKI s t fr child(Yij a(memory s a))M Top Nd Data);[|reflexivity|exact Run].
apply YiLJ.
- intros b B x ->;rewrite Hp in B;injection B as <-;left;exact Low.
- intros x ->;exact Safe.
Qed.
End Qa9f.

Module QEe.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import alignment.
Import QaTz QaCZ QaL Qee QaBe.
Import HostMemory.
Import SourceSemantics.
Import Qaqg QaS Qhp Qa6w QaLD QbvS Qa70 QaRH QaCx QaNO QaEr.
Import Qa9f QaF1 QaJ7 QnI.

Import QaVQ Qtq QaUi QaXB QaBe QawD.

Import QAJ.
Import list.
Theorem Yjit {F} (s t:state 64 F)node ret:
Ya s(strlit "nd")node ->evaluate(Yh guestFn_node_invalidate,s)=(Some(panSem.Return ret),t) ->
ret=ValWord(n2w 0) /\globals t=globals s /\
forall a,memory t a=if decide(In a[(node+n2w 8)%w;(node+n2w 16)%w;(node+n2w 24)%w])then panSem.Word(n2w 0)else memory s a.
Proof.
intros Nd Run;destruct(YcM _ _ _ _ _ _ Run)as(x & A & T1).
destruct(YcM _ _ _ _ _ _ T1)as(y & B & T2).
destruct(YcM _ _ _ _ _ _ T2)as(z & C & End).
destruct(header_store s x _ node 8(panLang.Const(n2w 0))(n2w 0)Nd eq_refl A)as(L1 & G1 & M1).
assert(Nx:Ya x(strlit "nd")node)by(unfold Ya;rewrite L1;exact Nd).
destruct(header_store x y _ node 16(panLang.Const(n2w 0))(n2w 0)Nx eq_refl B)as(L2 & G2 & M2).
assert(Ny:Ya y(strlit "nd")node)by(unfold Ya;rewrite L2,L1;exact Nd).
destruct(header_store y z _ node 24(panLang.Const(n2w 0))(n2w 0)Ny eq_refl C)as(L3 & G3 & M3).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as <- <-|discriminate].
split;[reflexivity|split;[change(globals z=globals s);congruence|]]. intro a;change(memory(empty_locals z)a)with(memory z a);rewrite M3,M2,M1.
repeat destruct(decide _);cbn[In]in *;intuition congruence.
Qed.
Theorem YaHV {F} (s t:state 64 F)node:
code s=Yi ->Ya s(strlit "node")node ->evaluate(YV4,s)=(None,t) ->
globals t=globals s /\
forall a,memory t a=if decide(In a[(node+n2w 8)%w;(node+n2w 16)%w;(node+n2w 24)%w])then panSem.Word(n2w 0)else memory s a.
Proof.
intros Code Node E;destruct(YbI _ _ _ _ _ E Logic.I)as(vs & pc & ls & rt & val & u & Args & L & Run & _ & ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Node in Args;injection Args as <-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct(_ && _)%bool;[injection L as <- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Nd:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
exact(proj2(Yjit entry u node val Nd Run)).
Qed.
End QEe.

Module QbkX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QCF Qaxl Qfx QU QhP Qa7 QZ QaC QN QaX Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qe5 QEe QAJ QaP QaJ.
Import list.
Definition Ylz5 {F}(s:state 64 F):=
Ya s YbF(n2w 0) \/exists sp fp q tail,
FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\w2n fp<=w2n sp /\
Ya s YbF q /\deletion_stack(memory s)(w2n sp)(q::tail).
End QbkX.

Module Qa6x.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ Qkn QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QdiQ QEp QHZ.
Theorem YjBz {F} (s t:state 64 F)hp fp sp res:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->Ya s(strlit "res")res ->
(forall a,eval s YaqN=Some(ValWord a) ->w2n a<w2n fp) ->
evaluate(YcgV,s)=(None,t) ->YaFo s t hp fp sp.
Proof.
intros M P O Res Slot E;destruct(Ya3 _ _ _ _ E)as(mid & Write & Call).
destruct(eval s YaqN)as[[[a]| |]|]eqn:A;try solve[unfold YcNR in Write;rewrite evaluate_eqn in Write;cbn[evaluate_body]in Write;rewrite A in Write;discriminate Write].
destruct(YbE s mid YaqN(named "res")a res A Res Write)as(_ & _ & Other).
destruct(Ybi _ _ _ _ Write)as(_ & G).
destruct(YqM _ _ _ _ _ Call)as(args & pc & ls & sh & rv & z & Args & L & Run & ->).
assert(D:FLOOKUP Yi(strlit "_collapse_branch")=Some([(strlit "node",One)],(Yh guestFn__collapse_branch,One)))by(vm_compute;reflexivity).
assert(Mm:mapped mid)by exact(YP _ _ _ _ Write M).
unfold lookup_code in L;rewrite(proj1 Mm),D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Pm:YaL mid hp fp sp)by(unfold YaL;rewrite G;exact P).
destruct(YgmM entry z hp fp sp rv Mm Pm O Run)as(n & Rise & Pz & Oz & Above).
exists n;split;[exact Rise|split;[exact Pz|split;[exact Oz|]]].
intros x Range;change(memory z x=memory s x);rewrite Above by exact Range.
apply Other;specialize(Slot a eq_refl);intros ->;lia.
Qed.
Theorem YjBJ {F} (s t:state 64 F)node res hp fp sp :
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->
Ya s(strlit "fnode")node ->Ya s(strlit "res")res ->(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) -> w2n(node+n2w 48)%w<w2n fp) ->
evaluate(Ybro,s)=(None,t) ->YaFo s t hp fp sp.
Proof.
intros M P O N R Layout E;pose proof(proj1 M)as C.
destruct(YqM _ _ _ _ _ E)as(args & pc & ls & rt & rv & z & Args & L & Run & ->).
change(extra.OPT_MMAP(eval s)YbGs=Some args)in Args;unfold YbGs in Args;cbn[extra.OPT_MMAP]in Args.
change(eval s(named "fnode")=Some(ValWord node))in N;change(eval s(named "res")=Some(ValWord res))in R;rewrite N,R in Args.
destruct(eval s(panLang.Load One _))as[seg|]eqn:Seg;try discriminate Args;destruct(eval s saved_slot)as[sl|]eqn:Len;try discriminate Args;injection Args as <-.
assert(D:FLOOKUP Yi(strlit "_delete_ext_finish")=Some
([(strlit "node",One);(strlit "seg",One);(strlit "sl",One);(strlit "nc",One)],(Yh guestFn__delete_ext_finish,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Ids:Ya entry(strlit "node")node /\ Ya entry(strlit "nc")res /\ FLOOKUP(locals entry)(strlit "sl")=Some sl)
by(unfold entry,Ya;cbn[set_locals locals];rewrite !FLOOKUP_FUPDATE_LIST;auto).
destruct Ids as(Nd & Ch & Vl).
exact(YjBK entry z hp fp sp node res rv M P O Nd Ch Layout Run).
Qed.

Import QbkX.
Definition YfgQ {F}(s:state 64 F)(fp:word 64):=
exists node res,Ya s(strlit "fnode")node /\Ya s(strlit "res")res /\
forall w,eval s YavN=Some(ValWord w) -> if negb(bool_decide(w=n2w 0))then
(res<>n2w 0 ->memory s res=panSem.Word(n2w 3) ->w2n(node+n2w 48)%w<w2n fp)
else(forall a,eval s YaqN=Some(ValWord a) ->w2n a<w2n fp).
Theorem YjB7 {F}(s t:state 64 F)hp fp sp:
mapped s ->YaL s hp fp sp ->YbK hp fp sp ->YfgQ s fp ->
evaluate(Ycdk,s)=(None,t) ->YaFo s t hp fp sp.
Proof.
intros M P O(node & res & Nn & R & Cases)E;rewrite unwind_branches,evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s YavN)as[[[w]| |]|]eqn:G;try discriminate E;specialize(Cases w eq_refl).
destruct(negb _);[exact(YjBJ _ _ _ _ _ _ _ M P O Nn R Cases E)|exact(YjBz _ _ _ _ _ _ M P O R Cases E)].
Qed.
End Qa6x.

Module QEP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QCF Qaxl Qfx QU QhP Qa7 QZ QaC QN QaX Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qe5 QEe QAJ QaP QaJ.
Import list.
Import QbkX QoF Qib Qag QaY QqR Qil QJ Qaa QbD Qav QcE QaF QQ Qbd.
Definition YciM:prog 64:=panLang.Call(Some(Some(Local,strlit "res"),None))(strlit "_collapse_branch")[Var Local(strlit "node")].
End QEP.

Module QF0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QCF Qaxl Qfx QU QhP Qa7 QZ QaC QN QaX Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qe5 QEe QAJ QaP QaJ.
Import list.
Import QbkX QoF Qib Qag QaY QqR Qil QJ Qaa QbD Qav QcE QaF QQ Qbd.
Import QEP QcJ Qak Qa8.
Import Qkn Qex QT QaX Qa5.
Import Ast.
Lemma Yipx {F}(s:state 64 F)e v:eval s(LoadByte e)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];destruct(eval s e)as[[[ptr]| |]|];try discriminate;unfold mem_load_byte;
destruct(memory s _);destruct(classical_dec _);try discriminate;intros[= <-];eexists;reflexivity.
Qed.


Lemma YiC9 {F}(s t:state 64 F):evaluate(YiH,s)=(None,t) ->exists node,Ya s(strlit "node")node.
Proof.
rewrite erase_reset_site;intro E;destruct(Ya3 _ _ _ _ E)as(u & Reset & Run).
unfold YaVc in Run;cbn[YiH outer_step first_loop Yh guestFn__mpt_delete_node_body body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP(locals u)(strlit "node"))as[[[n]| |]|]eqn:N;try discriminate Run.
exists n;unfold Ya;lazymatch type of Reset with evaluate(?p,_)=_=>rewrite(Ybl(strlit "node")p eq_refl _ _ _ Reset Logic.I)in N end;exact N.
Qed.
End QF0.

Module Qj1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QCF Qaxl Qfx QU QhP Qa7 QZ QaC QN QaX Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qe5 QEe QAJ QaP QaJ.
Import list.
Import QbkX QoF Qib Qag QaY QqR Qil QJ Qaa QbD Qav QcE QaF QQ Qbd.
Import QEP QcJ Qak Qa8.
Import Qkn Qex QT QaX Qa5.
Import Ast.
Import QF0 Qaw QDd QHZ Qfe Qdf Qag QaV Qbr QCx Qh2 Qf2.






Import QhB.
Definition delete_start {F}(s:state 64 F):=set_var(strlit "go")(ValWord(n2w 1))
(set_var(strlit "res")(ValWord(n2w 0))(set_var YbF(ValWord(n2w 0))s)).
Ltac enter_delete_prefix H :=
cbn[Yh guestFn__mpt_delete_node_body body]in H;
do 3(lazymatch type of H with reached ?root ?start(Dec ?k ?sh(Const ?w) ?p) ?s =>
let Next:=fresh "Next" in pose proof(reached_child _ _ _ _ _ _ H(dec_run k sh(Const w)p s(ValWord w)eq_refl eq_refl))as Next;clear H;rename Next into H end).
Theorem YiBN {F}root(start s:state 64 F):
reached root start(Yh guestFn__mpt_delete_node_body)s ->
reached root start(While Yff YiH)(delete_start s) /\Ylz5(delete_start s).
Proof.
intro At;split.
- enter_delete_prefix At;eapply reached_child;[exact At|apply seq_left_run].
- left;unfold delete_start,Ya,YbF;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
Qed.
End Qj1.

Module QaSk.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Fixpoint possible_pops(frames:list(word 64)):N:=match frames with
| []=>0 | q::tail=>if w2n q <? heapEnd then 1+possible_pops tail else 1 end.
Lemma Yeu9 m frames low:deletion_stack m low frames ->
possible_pops frames<=1+(heapEnd+39-low)/40.
Proof.
revert low;induction frames as[|q tail IH];intros low Stack;[cbn;lia|].
destruct Stack as(B & _ & _ & Rest);cbn[possible_pops];destruct(N.ltb_spec(w2n q)heapEnd);[|lia].
specialize(IH _ Rest);assert(Le:(heapEnd+39-(w2n q+40))/40+1<=(heapEnd+39-low)/40).
{ replace((heapEnd+39-(w2n q+40))/40+1)with(((heapEnd+39-(w2n q+40))+1*40)/40)by(rewrite N.div_add;lia).
apply N.Div0.div_le_mono;lia. }
lia.
Qed.
Definition YiPI:=Eval vm_compute in(1+(heapEnd+39)/40).
End QaSk.

Module QcTo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qiz QaF QZ QaP.
Import SourceSemantics Parameters.
Import lemmas.

Import QnH QaB QagT QaJ.
Definition Yc8m key(p:prog 64):=match p with
| Seq(Store _ _)(Seq(Store _ _)(Seq(Store a(panLang.Const _))_))=>
match YyK key a with Some off=>off=?16|None=>false end|_=>false end.
Lemma YjB1 {F} key prog(s t:state 64 F)q:Yc8m key prog=true ->
Ya s key q ->mapped s ->evaluate(prog,s)=(None,t) ->w2n q<33806089704.
Proof.
destruct prog;try discriminate;destruct prog1;try discriminate;destruct prog2;try discriminate;
destruct prog2_1;try discriminate;destruct prog2_2;try discriminate;destruct prog2_2_1;try discriminate;
match goal with |-Yc8m _(Seq _(Seq _(Seq(Store ?a ?v)_)))=_ ->_=>destruct v;try discriminate;
cbn[Yc8m];destruct(YyK key a)as[off|]eqn:Off;[|discriminate]end.
intros Eq Base M E;apply N.eqb_eq in Eq;subst off.
destruct(Ypm _ _ _ _ E)as(u & S0 & R0);destruct(Ypm _ _ _ _ R0)as(v & S1 & R1);
destruct(Ypm _ _ _ _ R1)as(z & S2 & R2).
assert(B:Ya v key q)by(unfold Ya;rewrite(proj1(Ybi _ _ _ _ S1)),(proj1(Ybi _ _ _ _ S0));exact Base).
lazymatch type of S2 with evaluate(Store ?a(panLang.Const ?c),v)=_=>pose proof(proj1(YbE v z a(panLang.Const c)_ c(YamU _ _ _ _ _ Off B)eq_refl S2))as Inside end.
assert(Mv:mapped v)by exact(YP _ _ _ _ S1(YP _ _ _ _ S0 M)).
rewrite(proj2 Mv)in Inside;destruct(YBS _ Inside)as[Lo Hi].
change(2701131776<=w2n(q+n2w 16)%w)in Lo;change(w2n(q+n2w 16)%w+8<=33806089704)in Hi.
unfold word_add in Lo,Hi;rewrite !w2n_n2w in Lo,Hi;change(dimword 64)with 18446744073709551616 in *.
change(16 mod 18446744073709551616)with 16 in *;pose proof(w2n_lt q)as Bound;change(dimword 64)with 18446744073709551616 in Bound.
destruct(N.lt_ge_cases(w2n q+16)18446744073709551616)as[Small|Big];[rewrite N.mod_small in Hi by lia;lia|].
replace(w2n q+16)with((w2n q+16-18446744073709551616)+1*18446744073709551616)in Lo by lia.
rewrite N.Div0.mod_add in Lo;rewrite N.mod_small in Lo by lia;lia.
Qed.
End QcTo.

Module QboI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qiz QaF QZ QaP.
Import SourceSemantics Parameters.
Import lemmas.

Import QnH QaB QagT QaJ.
Import QcTo Qik.
Definition YaPk:=4225761215.
Lemma YjO7 {F} allow key sh args q(s t:state 64 F):
@global_env F allow ->Yc8l args=true ->Yc8m key q=true ->
globals_check allow q=true ->mapped s ->evaluate(DecCall key sh(strlit "scratch_alloc")args q,s)=(None,t) ->
Yaek(globals t)<YaPk.
Proof.
intros Env Size Check Keep M E.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & b & ls & rt & v & z & u & Args & L & Alloc & Run & ->).
destruct(Yg2x _ _ _ Size Args)as(bytes & -> & W);rewrite(proj1 M)in L.
destruct(YdY _ _ _ _ _ _ _ _ YyY L)as(w & [= <-] & Arg & ->).
destruct(Yya bytes(set_locals ls(dec_clock s))z v(proj1 M)Arg Alloc)as(p & low & P & Low & Above & _ & -> & _ & G).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in * end.
assert(Me:mapped entry)by exact(YP _ _ _ _ Alloc M).
assert(B:Ya entry key(Ypx bytes p))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence).
pose proof(YjB1 key q entry u _ Check B Me Run)as Fits.
change(Yaek(globals u)<YaPk);rewrite(globals_check_sound _ Env _ Keep _ _ _(proj1 Me)Run).
change(Yaek(globals z)<YaPk).
unfold Yaek,YaPk;rewrite G,!FLOOKUP_UPDATE.
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Low.
change((match FLOOKUP(globals s)(strlit "frame_mem_ptr")with |Some(Val(Word f))=>if w2n f<=?w2n(Ypx bytes p)then 1+(w2n(Ypx bytes p)-w2n f)/8 else 2+dimword 64/8 |_=>2+dimword 64/8 end)<4225761215). rewrite Low;cbn[ValWord].
destruct(N.leb_spec(w2n low)(w2n(Ypx bytes p)));lia.
Qed.
End QboI.

Module QdiT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qiz QaF QZ QaP.
Import SourceSemantics Parameters.
Import lemmas.

Import QnH QaB QagT QaJ.
Import QcTo Qik.
Import QaY QboI Qib QoF QQ.
Fixpoint capped_after_reset allow key(p:prog 64) := match p with
| Seq a b=>QaP.framed key a && capped_after_reset allow key b
| If _ a b=>capped_after_reset allow key a && capped_after_reset allow key b
| Dec name _ _ b=>bool_decide(name<>key) && capped_after_reset allow key b
| DecCall name _ f args b=>if bool_decide(f=strlit "scratch_alloc")then
Yc8l args && Yc8m name b && globals_check allow b
else bool_decide(name<>key) && capped_after_reset allow key b
| _=>QaP.framed key p end.
Lemma YhU2 {F} allow key:@global_env F allow ->forall p,capped_after_reset allow key p=true ->
forall(s t:state 64 F),mapped s ->inactive key s ->evaluate(p,s)=(None,t) ->
inactive key t \/Yaek(globals t)<YaPk.
Proof.
intros Env p;induction p;cbn[capped_after_reset];
try solve[intros C s t M I E;left;unfold inactive,Ya;rewrite(Ybl key _ C s t None E Logic.I);exact I].
- intros C st t M I E;apply Bool.andb_true_iff in C as[D C];apply bool_decide_spec in D.
destruct(YdH _ _ _ _ _ _ E)as(v & u & _ & B & ->).
destruct(IHp C(set_var m v st)u M(YdEG _ _ _ st st D I)B)as[H|H];
[left;apply Yb2v;assumption|right;exact H].
- intros C st t M I E;apply Bool.andb_true_iff in C as[Ca Cb];destruct(Ya3 _ _ _ _ E)as(u & A & B).
refine(IHp2 Cb u t(YP _ _ _ _ A M)_ B).
unfold inactive,Ya;rewrite(Ybl key _ Ca _ _ _ A Logic.I);exact I.
- intros C st t M I E;apply Bool.andb_true_iff in C as[Ca Cb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;
destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _);[exact(IHp1 Ca st t M I E)|exact(IHp2 Cb st t M I E)].
- intros C st t M I E;destruct(bool_decide _)eqn:Alloc.
+ apply bool_decide_spec in Alloc;subst;apply Bool.andb_true_iff in C as[B G];apply Bool.andb_true_iff in B as[Size Check].
right;eapply YjO7;eassumption.
+ apply Bool.andb_true_iff in C as[D Tail];apply bool_decide_spec in D.
destruct(Yhj _ _ _ _ _ _ _ E)as(vs & pc & ls & rt & v & u & z & Args & L & Run & B & ->).
lazymatch type of B with evaluate(_,?entry)=_=>destruct(IHp Tail entry z(YP _ _ _ _ Run M) (YdEG _ _ _ st u D I)B)as[H|H]end;
[left;apply Yb2v;assumption|right;exact H].
Qed.
Example capped_erase_tail:capped_after_reset Ydt0(strlit "go")YaVc=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YjBI {F}(s t:state 64 F):mapped s ->evaluate(YiH,s)=(None,t) ->
inactive(strlit "go")t \/Yaek(globals t)<YaPk.
Proof.
intros M E;rewrite erase_reset_site in E;destruct(Ya3 _ _ _ _ E)as(u & Reset & Tail).
rewrite evaluate_eqn in Reset;cbn[evaluate_body eval]in Reset;destruct(is_valid_value _ _ _ _);[injection Reset as <-|discriminate Reset].
lazymatch type of Tail with evaluate(_,?st)=_=>refine(YhU2 _ _(@YfUF F)_ capped_erase_tail st t M _ Tail)end.
unfold inactive,Ya;cbn[set_kvar set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QdiT.

Module Qbto.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaH QdG Qa5 Qay.
Open Scope N_scope.

Import Qib QhB QQ Qb3.
Import Qkn QfX QmR.

Import Classical.
Import mlstring.
Import QdiT QboI Qll QmZ QeI QkC.
Definition YboJ {F}(s:state 64 F):=N.min YaPk(Ybq9 s).
Lemma Yfz3 {F}(s t:state 64 F)v r:mapped s ->eval s Yff=Some(ValWord v) ->v<>n2w 0 ->0<clock s ->
evaluate(YiH,dec_clock s)=(r,t) ->r<>Some TimeOut ->
match r with None|Some panSem.Continue=>YboJ t<YboJ s|_=>0<YboJ s end.
Proof.
intros M G NZ P E Good;pose proof(YiCZ _ _ _ _ M G NZ P E Good)as Drop.
assert(L:0<YaPk)by reflexivity.
destruct r as[exit|];[destruct exit|];unfold YboJ;try lia.
- exfalso;exact(YFQ YiH eq_refl _ _ E).
- destruct(YjBI(dec_clock s)t M E)as[Stop|Bound];unfold Ybq9 at 1;destruct(classical_dec _)as[Off|On];try contradiction;try lia.
unfold Ybq9 at 1 in Drop;destruct(classical_dec _)as[Off|Ok];try contradiction;lia.
Qed.
Theorem YjBH {F}:@Ycm F YI(While Yff YiH)
(4+(4+YlO YiH Ycmc)*YaPk).
Proof.
intros s r t k M E NT W.
eapply N.le_trans with(m:=4+(4+YlO YiH Ycmc)*YboJ s).
- eapply(YnI YI Yff YiH(fun u j=>mapped u /\j=YboJ u)_);
[|exact(conj M eq_refl)|exact E|exact NT|exact W].
intros u j v res z(Mu & ->)G NZ C Body Good;split;[intros i I;exact(YiC1(dec_clock u)_ _ _ Mu Body Good I)|].
pose proof(Yfz3 u z v res Mu G NZ C Body Good)as R.
destruct res as[exit|];[destruct exit|];try exact R.
all:exists(YboJ z);split;[exact R|split;[exact(YP _ _ _ _ Body Mu)|reflexivity]].
- apply N.add_le_mono_l,N.mul_le_mono_l,N.le_min_l.
Qed.
End Qbto.

Module QboJ.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Import Qib QaSk Qbto QboI Qhw QM9 Qdx QdG QEP.
Definition YdoT:=4+(4+YlO YiH Ycmc)*YaPk.
Definition Yicd:=4+(4+YlO Ypq Ycdn)*YiPI.
Definition Yib2:=Eval vm_compute in(2+(2+(2+(1+(YdoT+(1+(Yicd+2))))))).


Local Opaque YlO.
End QboJ.

Module Qa9g.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qag7.
Import QboJ QaSk QEP Qab.
Definition Yicb:=fold_left YNJ YbAr(Y9t
|+ (strlit "_mpt_insert_node",YesJ) |+ (strlit "_mpt_delete_node_body",Yib2)).
Definition Yica:=Eval vm_compute in match YaZ Yicb(strlit "mpt_set")with Some n=>n|None=>0 end.
End Qa9g.

Module QbMY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import Qag7.
Definition YiKE:list(exp 64):=[Var Local(strlit "top");Var Local(strlit "nd")].
Definition YiKH:prog 64:=Call(Some(None,None))(strlit "_node_rlp_finish")YiKE.
Definition YcQf:=match Y5w with Seq _ p=>p|_=>Skip end.
Example pop_code:Y5w=Seq YiKH YcQf.
Proof. reflexivity. Qed.
Lemma YiKJ:FLOOKUP Yi(strlit "_node_rlp_finish")=Some
([(strlit "fr",One);(strlit "node",One)],(Yh guestFn__node_rlp_finish,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi Yh.
End QbMY.

Module QcB4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Import QbMY Qag7.

Local Opaque evaluate.








Definition YlFY:=1073392291.
End QcB4.

Module Qqt.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import QMT Qkx Qkq.
Import QcS QNa QMd Qi1 QAT Qa40 Qtt QBz.
Import Qaj QLa QNb QN0.
Import QN Q22 QboF Qaxl.
Import Qa9g QaSk QEP.
Import QkC QbMY Qag7 QaVR Qb3 Qb6 QxP QbP QhB QmY Qkn QmH Qay QG3 Qml QaEq Qdn Qjs.
Import Qlp QeI.
Import QcB4.
Import finite_map.
Import string.
Import mlstring.
Definition YlFZ:=YgwC Y9t(YglT Yj0 YbGG YlFY)guestFn__node_rlp_fill.
Definition Yd3A:=Eval vm_compute in match YlFZ with Some n=>n|None=>0 end.


Definition YhlN:=fold_left YNJ YbAr(Y9t |+ (strlit "_node_rlp_fill",Yd3A)).
Definition Y6T:=Eval vm_compute in match YaZ YhlN(strlit "mpt_root")with Some n=>n|None=>0 end.
Lemma YlF0:YaZ YhlN(strlit "mpt_root")=Some Y6T.
Proof. vm_compute;reflexivity. Qed.


Local Opaque Y9t YlO Yi panSem.evaluate.




Local Transparent Yi panSem.evaluate.
End Qqt.

Module QcfT.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import Qbjf QbkO.
Import Qa41.
Import alignment.
Import Qbte Qbyv Qa41.
Import QbFn.
Import alignment.
Import QbIM Qbfv Qbu QaET Qb6 QdG.
Import Qb1E QbRE QbV2 Qa3L Qbhs Qbfw Qa7T QAb Qaw QVs.
Lemma Yfea {F} (s:state 64 F)a b qb x y tmp:
full_workspace s a b qb x y tmp ->full_workspace(dec_clock s)a b qb x y tmp.
Proof. destruct 1;constructor;assumption. Qed.
Lemma Yf2h {F} (s t:state 64 F)r k:mapped s ->YaWi s ->
evaluate(YLm,s)=(r,t) ->r<>Some TimeOut ->source_work YI YLm s=Some k ->k<=Ybvq.
Proof.
intros M Work E Good W.
set(inv:=fun(st:state 64 F)(n:N)=>mapped st /\YaWi st /\n=1+YUt st).
assert(B:k<=YI YLm+(YI YLm+pass_cost)*(1+YUt s)).
{ eapply(YnI YI Ycmg YDj inv pass_cost);[|exact(conj M(conj Work eq_refl))|exact E|exact Good|exact W].
intros st n w exit u[Map[(a & b & qb & x & y & tmp & Init) ->]]G NZ C Run NT.
pose proof(Yfea _ _ _ _ _ _ _ Init)as At.
assert(A:YbrZ(dec_clock st))by(apply YevM;exists a,b,qb,x,y,tmp;exact At).
split;[intros h H;exact(YiS8(dec_clock st)_ _ _ Map A Run NT H)|].
destruct exit as[[]|];try lia;try solve[exfalso;exact(Yc1k _ _ _ Run)].
exists(1+YUt u);split.
- pose proof(Yevz(dec_clock st)_ _ Map A Run(or_introl eq_refl))as Drop.
assert(Same:YUt(dec_clock st)=YUt st).
{ unfold YUt;change(locals(dec_clock st))with(locals st);destruct(FLOOKUP(locals st)(strlit "r1"))as[[[b0]|fs|nm fs]|];try reflexivity;apply YdON;reflexivity. }
rewrite Same in Drop;lia.
- split;[exact(YP _ _ _ _ Run Map)|split;[exists b,a,qb,y,tmp,x;exact(YevL(dec_clock st)u _ _ _ _ _ _ Map At Run)|reflexivity]]. }
unfold Ybvq;pose proof(YepF s);nia.
Qed.
Local Opaque YLm YaWj source_work evaluate YaZ YGL.
Lemma YiTq {F} (s t:state 64 F)r k:mapped s ->YaWi s ->
evaluate(YajY,s)=(r,t) ->r<>Some TimeOut ->source_work YI YajY s=Some k ->
k<=1+Ybvq+Ycm1.
Proof.
intros M I E NT W;rewrite YaU2 in E,W;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite Ybn in W;cbn[work_layer]in W.
destruct(evaluate(YLm,s))as[[exit|]mid]eqn:Loop.
- injection E as R T;subst r t;destruct(YaQ YI YLm s)as(j & J).
pose proof(Yf2h _ _ _ _ M I Loop NT J);rewrite <-!Ybn,J in W;injection W as <-;change(1+j<=1+Ybvq+Ycm1);lia.
- destruct(YaQ YI YLm s)as(j & J).
pose proof(Yf2h _ _ _ _ M I Loop ltac:(discriminate)J)as Outer.
destruct(YaQ YI YaWj mid)as(h & H).
pose proof(@Yacr F _ 2 Yalc _ _(f_equal snd init_finish_prices)mid r t h
(YP _ _ _ _ Loop M)E NT H).
rewrite <-!Ybn,J,H in W;injection W as <-;change(1+(j+h)<=1+Ybvq+Ycm1);lia.
Qed.
Import QVs.
Definition YevD {F} (s:state 64 F):=forall u,caller_path Yany YajY u QaET.inverse_body s ->YaWi u.
Theorem YiTp {F} (s t:state 64 F)r k:
mapped s ->YevD s ->evaluate(QaET.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI QaET.inverse_body s=Some k ->k<=Yb1L.
Proof.
intros M Init E NT W;pose proof(YbhG _ _ _ _ YeAg(1+Ybvq+Ycm1)s r t k YclC
(@Ye7 F _ Yalc _ _(f_equal fst init_finish_prices))ltac:(lia)
(fun u P Mu r' t' j=>YiTq u t' r' j Mu(Init u P))M E NT W)as Bound.
assert(Num:YeAg+(1+Ybvq+Ycm1)=Yb1L+1)by(vm_compute;reflexivity);lia.
Qed.
Theorem Yeaj {F} (s:state 64 F)hp: mapped s ->YbIF hp ->YcYA s hp ->
YaWi s.
Proof.
intros Map Space Layout;exists(YY4 hp 0),(YY4 hp 1),(YY4 hp 4),(YY4 hp 2),(YY4 hp 3),(YY4 hp 5).
constructor;try assumption.
all:try solve[exact(Layout _ 0%nat eq_refl)|exact(Layout _ 1%nat eq_refl)|exact(Layout _ 2%nat eq_refl)|exact(Layout _ 3%nat eq_refl)|exact(Layout _ 4%nat eq_refl)|exact(Layout _ 5%nat eq_refl)].
all:try solve[apply YeRT;[exact Map|apply YeBX;[exact Space|lia]]].
all:try solve[exact(proj2(proj2(YeBX hp 4 Space ltac:(lia))))].
all:unfold Ybgi;repeat first[split|solve[apply YhrG;[exact Space|lia]]|solve[apply N.lt_le_incl,YhrG;[exact Space|lia]]|solve[apply YlRB;[exact Space|lia|lia|lia]]].
Qed.
End QcfT.

Module QcpP.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import Qbjf QbkO.
Import Qa41.
Import alignment.
Import Qbte Qbyv Qa41.
Import QbFn.
Import alignment.
Import QbIM Qbfv Qbu QaET Qb6 QdG.
Import Qb1E QbRE QbV2 Qa3L Qbhs QAb Qaw QVs.
Import Qat Qae Qbfw Qa7T Qab Qdw.
Definition Ycxi(hp:word 64):=Yaa hp(n2w 416).
Definition YaYA(hp:word 64)(i:nat):=Nat.iter i Ycxi hp.
Fixpoint raw_bind hp i names(ls:fmap decname(v 64)):=match names with
|[]=>ls|key::rest=>raw_bind hp(S i)rest(ls |+ (key,ValWord(YaYA hp i)))end.
Lemma YgKU {F} (s t:state 64 F)pc ls sh v:
mapped s ->lookup_code(code s)(strlit "alloc")[ValWord(n2w 416)]=Some(pc,(ls,sh)) ->
evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),t) ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\v=ValWord hp /\
FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Ycxi hp)) /\w2n(Ycxi hp)<=w2n Yy.
Proof.
intros M L E;unfold lookup_code in L;rewrite(proj1 M),Yet in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of E with evaluate(_,?st)=_=>set(entry:=st)in E end.
destruct(YdK entry t(n2w 416)v(proj1 M)eq_refl E)as(p & P & _ & Room & -> & _ & Global).
exists p;split;[exact P|split;[reflexivity|split;[rewrite Global,FLOOKUP_UPDATE;reflexivity|exact Room]]].
Qed.
Local Opaque YajY Yi evaluate.
Lemma Ykqo {F} hp names i(s u:state 64 F)tail:
mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord(YaYA hp i)) ->
caller_path Yany YajY u(Ybnt names tail)s ->
exists st,mapped st /\locals st=raw_bind hp i names(locals s) /\
(names<>[] ->w2n(YaYA hp(i+List.length names)%nat)<=w2n Yy) /\
caller_path Yany YajY u tail st.
Proof.
revert i s;induction names as[|key rest IH];intros i s M Ptr P.
- exists s;split;[exact M|split;[reflexivity|split;[congruence|exact P]]].
- cbn[Ybnt]in P;rewrite YaU2 in P;inversion P;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & Look & _)end;injection Args as <-.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>
destruct(YgKU s _ _ _ _ _ M Look H)as(p & Key & -> & Updated & Room);
pose proof(YP _ _ _ _ H(M:mapped(set_locals _(dec_clock s))))as Map end.
rewrite Ptr in Key;injection Key as <-.
match goal with T:caller_path _ _ _(Ybnt rest tail) ?st|-_=>
rewrite <-YaU2 in T;destruct(IH(S i)st Map Updated T)as(z & Mz & Loc & Limit & End)end.
exists z;split;[exact Mz|split;[exact Loc|split;[|exact End]]].
intros _;cbn[List.length];rewrite Nat.add_succ_r,<-Nat.add_succ_l.
destruct rest;[cbn[List.length];rewrite Nat.add_0_r;exact Room|apply Limit;discriminate].
Qed.
End QcpP.

Module QcB5.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import Qbjf QbkO.
Import Qa41.
Import alignment.
Import Qbte Qbyv Qa41.
Import QbFn.
Import alignment.
Import QbIM Qbfv Qbu QaET Qb6 QdG.
Import Qb1E QbRE QbV2 Qa3L Qbhs QAb Qaw QVs.
Import Qat Qae Qbfw Qa7T Qab Qdw.
Import QcpP.
Lemma YiL5 {F} key keys body(s u:state 64 F):mapped s ->
caller_path Yany YajY u(Ybnt(key::keys)body)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp).
Proof.
intros M P;cbn[Ybnt]in P;rewrite YaU2 in P;inversion P;subst.
match goal with H:entry_call _ _ _ _ _ _|-_=>destruct H as(vs & Args & Look & _)end;injection Args as <-.
match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>destruct(YgKU s _ _ _ _ _ M Look H)as(p & Ptr & _);eauto end.
Qed.
Theorem YeVC {F} (s u:state 64 F):mapped s ->
caller_path Yany YajY u QaET.inverse_body s ->
exists hp st ls,mapped st /\locals st=raw_bind hp 0 YOO ls /\
w2n(YaYA hp 6)<=w2n Yy /\caller_path Yany YajY u YajV st.
Proof.
intros M P;change QaET.inverse_body with(Yh guestFn_fq12_inv)in P;rewrite checked_allocation_prefix,YaU2 in P;inversion P;subst.
match goal with T:caller_path _ _ _ _ ?st|-_=>set(entry:=st)in T;rewrite <-YaU2 in T;rename T into Tail end.
assert(Map:mapped entry).
{ unfold entry;match goal with H:evaluate(_,?ent)=(Some(panSem.Return _),_)|-_=>exact(YP _ ent _ _ H(M:mapped ent))end. }
destruct(YiL5(strlit "r0") (List.tl YOO)YajV entry u Map Tail)as(hp & Ptr).
destruct(Ykqo hp YOO 0 entry u YajV Map Ptr Tail)as(st & Ms & Loc & Bound & Init).
exists hp,st,(locals entry);split;[exact Ms|split;[exact Loc|split;[exact(Bound ltac:(discriminate))|exact Init]]].
Qed.
End QcB5.

Module QcfU.
Import Base.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QaC QbN QYg Qvj QYp QYU QYq QYr.
Open Scope N_scope.
Import Ast.
Import QzL QJ QaxK QaAv QaAJ Qdn Qml.
Import QaNK QaAY Qb3 QaH Qay QQ.
Import QaM QaC QaSf.
Import extra.
Import QaFO QaP Qib QOO.
Import QaGr QaSe QaxK QaAY QaAv QaDf Q9g Qas5 Qio QaFx.
Import QayZ QfI Qcv Qg1 QaGN QaGO QeT QaHf QhI Qaiy Qa7 QaHg.
Import lemmas.
Import Qbjf QbkO.
Import Qa41.
Import alignment.
Import Qbte Qbyv Qa41.
Import QbFn.
Import alignment.
Import QbIM Qbfv Qbu QaET Qb6 QdG.
Import Qb1E QbRE QbV2 Qa3L Qbhs Qbfw Qa7T QAb Qaw QVs.
Import Parameters SourceSemantics.

Import alignment.
Import Qiz QcpB QbqC Qvj QaJ.
Import QcfT QsY QcB5 QcpP Qae QZ.
Lemma YkqD p:aligned 3(Ycxi p)=true.
Proof. apply aligned_align. Qed.
Lemma YdOR hp i:ordinaryDomain hp ->(i<=6)%nat ->
w2n(YaYA hp i)=w2n hp+416*N.of_nat i.
Proof.
intros Dom;induction i as[|i IH];intro Cap;[change(w2n hp=w2n hp+0);lia|].
rewrite Nat2N.inj_succ;change(YaYA hp(S i))with(Ycxi(YaYA hp i)).
pose proof(YBS hp Dom)as Bounds;change heapEnd with 33806089704 in Bounds.
assert(Prev:=IH ltac:(lia)).
assert(Al:aligned 3(YaYA hp i)=true)by(destruct i;[exact(YLw hp Dom)|apply YkqD]).
apply aligned_iff in Al;change(w2n(YaYA hp i)mod 8=0)in Al.
unfold Ycxi,Yaa;rewrite w2n_align;change(w2n(YaYA hp i+n2w 423)%w/8*8=w2n hp+416*N.succ(N.of_nat i)).
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ykqw hp i:ordinaryDomain hp ->(i<=6)%nat ->YaYA hp i=YY4 hp(N.of_nat i).
Proof.
intros D Bound;pose proof(YBS hp D)as Room;change heapEnd with 33806089704 in Room.
rewrite <-(n2w_w2n(YaYA hp i)),<-(n2w_w2n(YY4 hp(N.of_nat i))).
rewrite(YdOR hp i D Bound),YcHL by(change(dimword 64)with 18446744073709551616;lia);reflexivity.
Qed.
Lemma YeVF {F} (s:state 64 F)hp ls:ordinaryDomain hp ->
locals s=raw_bind hp 0 YOO ls ->YcYA s hp.
Proof.
intros Dom L name idx Nth;unfold Ya;rewrite L.
do 6(destruct idx as[|idx];[injection Nth as <-;cbn[YOO List.map raw_bind];rewrite !FLOOKUP_UPDATE;rewrite <-Ykqw by(exact Dom || lia);reflexivity|]).
destruct idx;discriminate Nth.
Qed.
Theorem YgmR {F} (s t:state 64 F)r k:
mapped s -> evaluate(QaET.inverse_body,s)=(r,t) ->r<>Some TimeOut ->
source_work YI QaET.inverse_body s=Some k ->k<=QaET.Yb1L.
Proof.
intros M E NT W;apply(YiTp s t r k M);try assumption.
intros u Path;destruct(YeVC s u M Path)as(hp & st & ls & Map & Loc & Bound & Init).
assert(Ptr:Ya st(strlit "r0")hp)by(unfold Ya;rewrite Loc;cbn[raw_bind YOO List.map];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YeAv st u hp Map Ptr Init)as Dom.
assert(Space:YbIF hp).
{ split;[exact(proj1(YBS _ Dom))|split;[rewrite(YdOR hp 6 Dom ltac:(lia))in Bound;exact Bound|exact(YLw hp Dom)]]. }
refine(Yeaj u hp _ Space(YeEA st u hp(YeVF st hp ls Dom Loc)Init)).
exact(Qab.path_mapped _ _ _ _ Map(YZY _ _ _ _ _ Init _ _(reached_root YajV st))).
Qed.
End QcfU.

Module QNf.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import QqD Qdt QbP Qml Qb6 QG3 Qbfw QaET QAb Qaw QU Qb3.
Import alignment.
Import Qwv QcfT.
Import QcfU.
Lemma YgmP {F} root(start:state 64 F):Ycj root start(Yh guestFn_frame_start)Ybkg.
Proof.
refine(YiCg _ _ _ _(YhOt root start _)startup_budget_checked).
intros s r t k Site M E NT W.
eapply N.le_trans;[exact(YgmR s t r k M E NT W)|].
vm_compute;discriminate.
Qed.
Local Opaque Yajo Ybkg YepP Yi Yh.
Theorem YjBU {F} root(start:state 64 F)driver price:
YaZ(YawR driver)(strlit "process_message_call")=Some price ->
Ycj root start(Yh guestFn_run_frames)driver ->
Ycj root start(Yh guestFn_process_message_call)price.
Proof.
intros Priced Driver.
assert(Base:Ykr root start(YaZ Yajo)).
{ intros f ps p sh n D Q;apply Yfu;exact(YcN6 _ _ _ _ _ D Q). }
assert(Decl:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
assert(Op:Ycj root start(Yh guestFn_frame_open)5856480364847).
{ apply Yfu;exact(YcL4 _ _ _ _ _ Decl(f_equal snd checked_constructor_prices)). }
assert(St:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Dr:FLOOKUP Yi(strlit "run_frames")=Some([],(Yh guestFn_run_frames,One)))by(vm_compute;reflexivity).
pose proof(Y8I root start _ _ _ _ _ _ Base Decl Op)as B.
pose proof(Y8I root start _ _ _ _ _ _ B St(YgmP root start))as C.
pose proof(Y8I root start _ _ _ _ _ _ C Dr Driver)as Seed.
assert(Table:Ykr root start(YaZ(YawR driver))).
{ unfold YawR;exact(YoB YNJ(fun m=>Ykr root start(YaZ m)) (Ya1P root start)YeJu(YeJF driver)Seed). }
assert(Wrapper:FLOOKUP Yi(strlit "process_message_call")=Some([(strlit "msg",One)],(Yh guestFn_process_message_call,One)))by(vm_compute;reflexivity).
exact(Table _ _ _ _ _ Wrapper Priced).
Qed.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import Q5z Q6B QPo QUo Qam.
Import Qdn Q4G Q7i QUz QxP.
Import Qwv Qa1 Qbj QsH QNH Qb3 QbP QG3 Qb6 Qay Qdt.
Import QMj QEW QiV Qbc0 QbFm.
Import Qx3.
Local Opaque Yajo Ybkg Yi Yh Yd5I YabR.
Theorem YjBF {F} root(start:state 64 F)decoder price:
YfMW decoder=Some price ->
Ycj root start(Yh guestFn_htab_truncate)(8+YabR(2^64)) ->
Ycj root start(Yh guestFn_decode_witness_to_mpt)decoder ->
Ycj root start YU price.
Proof.
intros Checked Roll Decode.
assert(Base:Ykr root start(YaZ Yajo)).
{ intros f ps p sh n D Q;apply Yfu;exact(YcN6 _ _ _ _ _ D Q). }
assert(Decl:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yh guestFn_frame_open,One)))by(vm_compute;reflexivity).
assert(Op:Ycj root start(Yh guestFn_frame_open)5856480364847).
{ apply Yfu;exact(YcL4 _ _ _ _ _ Decl(f_equal snd checked_constructor_prices)). }
assert(St:FLOOKUP Yi(strlit "frame_start")=Some([],(Yh guestFn_frame_start,One)))by(vm_compute;reflexivity).
assert(Dec:FLOOKUP Yi(strlit "decode_witness_to_mpt")=Some([(strlit "db",One);(strlit "root_hash",One)],(Yh guestFn_decode_witness_to_mpt,One)))by(vm_compute;reflexivity).
assert(Tr:FLOOKUP Yi(strlit "htab_truncate")=Some([(strlit "t",One);(strlit "n",One)],(Yh guestFn_htab_truncate,One)))by(vm_compute;reflexivity).
pose proof(Y8I root start _ _ _ _ _ _ Base Decl Op)as B.
pose proof(Y8I root start _ _ _ _ _ _ B St(YgmP root start))as C.
pose proof(Y8I root start _ _ _ _ _ _ C Dec Decode)as D.
pose proof(Y8I root start _ _ _ _ _ _ D Tr Roll)as Seed.
assert(Table:Ykr root start(YaZ(YemV decoder))).
{ unfold YemV;exact(YoB YNJ(fun m=>Ykr root start(YaZ m)) (Ya1P root start)YeuB(YfMX decoder)Seed). }
exact(YSo root start _ _ Table _ _(YVN _)Checked).
Qed.

Lemma YjBW {F} root(start:state 64 F):
Ycj root start(Yh guestFn_htab_truncate)(8+YabR(2^64)) ->
(forall s,reached root start(Yh guestFn_decode_witness_to_mpt)s ->mapped s ->Y7 s) ->
Ycj root start YU Ybvh.
Proof.
intros Roll Layout;apply(YjBF root start _ _ ordered_row_checked Roll).
intros s r t k Site M;exact(Ygvh s M(Layout s Site M)r t k).
Qed.
End QNf.

Module QbFD.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QU QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import QaCX Qa5a Qbtl Qag7.
Import Qqt Qa9g QaSk QEP Q22 QNa QLa QNb.




Definition YlF2:=YaVE Yica Y6T YaHq.
Definition YfgF:=Eval vm_compute in match YlF2 with Some n=>n|None=>0 end.












Local Opaque YbQr YcKQ YfgF Ya3h YaVE Y4F Yav4 YcKO.
End QbFD.

Module Q2W.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import QMT Qkx Qkq.
Import QcS QNa QMd Qi1 QAT Qa40 Qtt QBz.
Import Qaj QLa QNb QN0.
Import QN Q22 QboF Qaxl.
Import Qa9g QaSk QEP.
Import QkC QbMY Qag7 QaVR Qb3 Qb6 QxP QbP QhB QmY Qkn QmH Qay QG3 Qml QaEq Qdn Qjs.
Import Qlp QeI.
Import QcB4.
Import finite_map.
Import string.
Import mlstring.
Import QbFD Qqt.

Local Opaque Y9t YlO Yi panSem.evaluate.




Local Transparent Yi panSem.evaluate.
End Q2W.

Module QyF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Qae Qat QN QU.
Open Scope N_scope.
Import panLang.
Import QeS QmZ QaX QhP QbL QdK QbP QQ.
Import QT.
Import Qhp QaC Qll Qio Qjs.
Import Qmf Qil QJ QmH QhB QmY Qlp Qkn QkC QeI Qay Qb3.
Local Opaque evaluate.
Import Qh2 Qav QeK.
Import Ast.
Import QdQ Qhj Ql6.
Import lemmas.
Import QaP.
Import alist.
Import panProps.
Import QbN Qkk QnR Qmg QaJ Qfx Qdz.
Import asm.
Import Qm0 Qak QaF Qap Qbc.
Import QoA Qo1.
Import QfI QaY Qa0 Qjs Qd3 QcJ Qlt Qag Qjl.
Import Qa7 QZ.
Import Qfe Qoo Qog Qnm.
Import Parameters.
Import Qna QoO QoN QpC QoP.
Import QoV.
Local Opaque Yi.
Import Qoe QoR QiQ.
Import Qpm.
Local Opaque Yi.
Import Qoz ProtectedGlobal QlP Qe5 Qa2.
Import QoS Qn6 QiC.
Import Qm1 QnI Qpe Qoh QaM Qlu QnX Qaw.
Import Qp9 QnY Qp6 Qqm.
Import Qqn Qqy Qpt Qm2.
Import Qax Qbi Qan Qjr QbY Qjv Ql9 QG QcS Qaj Qau.
Import QbO QkR Qk0.
Import QiB Qao QcA Qcu.
Import Qaa QfE QqC QjC Qiq Qou QxI QnT Qjm QbL QqB Qah.
Import Qqj Qwj Qwu Qj5 QaN Qf9.
Import Qaxl Qa6x QaSk Qaf QEP.
Definition Yhkc(p:prog 64):=heap_observer p ||match p with panLang.Call _ f _=>bool_decide(f=strlit "_collapse_branch")|Seq _(Assign Local k(panLang.Load One _))=>bool_decide(k=strlit "top")|_=>false end.




Section Observer.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YeZx root start.
Let Valid p(s:state 64 F):=YpF p /\Y7 s.
Let Closed p:=excludes_site Yhkc YlE p=true.


End Observer.
Local Opaque guestAst Yi evaluate.
End QyF.

Module QsE.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QnM QG QT QQ Qaw QJ Q0M Qtk QuJ QqE QDs.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qxn Qpc Qb0 QKC Qyj Q3I QBx QN.
Import Qyt Qkz QkE Qyp.
Import Qod Qq6.
Import Q4z QW6 QXA QvA QkM.
Import Q5A QpT.
Import QaRD.
Import QMM Qbc0.
Import Qwv QUo Qam.
Import QMj QiV Qdn.
Import Qlp QaEq.
Import Qu1 QhZ Qtt Qa40.
Import HostMemory.
Import Qa1.
Import QaVR QboH Qx3 Qaxl Qi1 QAT.
Import QbqL QcS.
Import QL7 QwN QsZ Qasr QLY.
Import QMp QM1 QEW QkS QFm.
Import Qq1 QbqM Qbtk.
Import QMU QDH.
Import QsH.
Import QaCX Qa5a Qbtl Qag7.
Import Qa9g QaSk QEP Q22 QNa QLa QNb.
Import QNf QbFD Qqt Q2W Qaj QMT Qkx Qkq.
Import Qay QU Qaa Qib QyF QHX Qbl Qb3 Qaxk Qau.
Definition window_rows processing:=(row_fixed+processing)*(1+YaSh).
Lemma YlM0 {F} root(start:state 64 F)processing:
Ycj root start Yar processing ->Ycj root start YeU(4+window_rows processing).
Proof.
intros P s r t k At M E Good Work.
pose proof(Qpc.priced_row root start processing P)as Price.
set(b:=26+Ybur+processing)in *.
assert(B:k<=4+(4+b)*(1+YaSi s)).
{ eapply(YnI YI tx_guard Yd1
(fun st j=>mapped st /\reached root start YeU st /\j=1+YaSi st)b);
[|exact(conj M(conj At eq_refl))|exact E|exact Good|exact Work].
intros st j w res u(Map & Visit & ->)G Nz Tick Step NT.
assert(Row:reached root start Yd1(dec_clock st))by(eapply reached_child;[exact Visit|eapply while_body_run;eassumption || lia]).
split;[intros h;exact(Price _ _ _ h Row Map Step NT)|].
destruct res as[exit|];[destruct exit|];try lia.
- exfalso;exact(YFQ Yd1 eq_refl _ _ Step).
- exists(1+YaSi u);split;[pose proof(Yfe6 st u(proj2 Map)Step);lia|].
split;[exact(YP _ _ _ _ Step Map)|split;[|reflexivity]].
eapply reached_child;[exact Visit|eapply while_next_run;[exact G|exact Nz|lia|exact Step|auto]]. }
unfold window_rows;change(row_fixed+processing)with(4+b) || replace(row_fixed+processing)with(4+b)by(unfold b,row_fixed;lia).
pose proof(Ydc4 s);nia.
Qed.
Definition YlMG update digest processing(other:mlstring->N)f:=
if bool_decide(f=Yady)then window_rows processing else if bool_decide(f=strlit "build_mpt_indexed")
then YayA update digest else other f.










Local Opaque YbQr YcKQ YfgF Ya3h YaVE Y4F Yav4 YcKO.
End QsE.

Module Qa3R.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import QmH Qg1 Qfb QaJ.
Import QaSk.
Definition Ybmk:=sourceBase-8.
Definition YlGx(address:N):=1+(heapEnd+39-N.max Ybmk address)/40.
Definition Ycdm:=Eval vm_compute in YlGx 0.
End Qa3R.

Module QbmL.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
Import Qg1 Qfb QaJ.
Import QaH Qil QaUk Qa6x Qj1 QbkX.
Import Qbto QboI Qhw QM9 Qdx QdG.
Import Qa9g Qa3R.
Import QmH Qib Qdn Qb6 QaEq QG3 QbP Qml QxP Qjs.
Import QG QaVR QaK4 QaCX Qa5a.
Import QaWC.
Import Qag7.
Import QboJ QaSk QEP Qab.
Definition Yd2F:=4+(4+YlO Ypq Ycdn)*Ycdm.
Definition Ydde:=Eval vm_compute in(2+(2+(2+(1+(YdoT+(1+(Yd2F+2))))))).
Local Opaque YlO.
End QbmL.

Module Qbhx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbc1 QaNL.
Import Qb3 QaK4 QbcU.
Definition YdHm {F} p:=forall(s t:state 64 F),evaluate(p,s)=(None,t) ->
exists n,Ya s(strlit "node")n.
Lemma Ydm7 {F}:@YdHm F Ysp.
Proof.
intros s t E;let p:=eval hnf in Ysp in change(evaluate(p,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
destruct(FLOOKUP(locals s)(strlit "node"))as[[[n]| |]|]eqn:N;try discriminate E;exists n;exact N.
Qed.
Lemma Yil7 {F} k sh e p:k<>strlit "node" ->@YdHm F p ->@YdHm F(Dec k sh e p).
Proof.
intros Other P s t E;destruct(YdH _ _ _ _ _ _ E)as(val & z & _ & B & _).
destruct(P _ _ B)as(n & N);exists n;unfold Ya in *;cbn[set_var set_locals locals]in N;
rewrite FLOOKUP_UPDATE in N;destruct(decide _);congruence.
Qed.
Lemma Ye3v {F}:@YdHm F Yeq.
Proof.
repeat(apply Yil7;[discriminate|]).
intros s t E;destruct(Ypm _ _ _ _ E)as(u & Reset & Rest).
destruct(Ypm _ _ _ _ Rest)as(v & Choice & Tail).
destruct(Ydm7 u v Choice)as(n & N);exists n;unfold Ya in *.
lazymatch type of Reset with evaluate(?p,s)=_=>rewrite(Ybl(strlit "node")p eq_refl s u None Reset I)in N end;exact N.
Qed.
End Qbhx.

Module Qbhy.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaTx QkC Qlp QaM QaP QaC QJ Qio QSh Qdz QU Qll QhB QN.
Open Scope N_scope.
Import QbN.
Definition YcIW {F}(s:state 64 F):=Ya s(strlit "go")(n2w 0) \/Ya s(strlit "go")(n2w 1).
Definition Yet6(p:prog 64):bool:=match p with
|Assign Local key(panLang.Const w)=>bool_decide(key=strlit "go" /\(w=n2w 0 \/ w=n2w 1))|_=>false end.
Example insert_flag_writes:check_local_post Yet6[strlit "go"]Yeq=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgbM {F}(s t:state 64 F):YcIW s ->evaluate(Yeq,s)=(None,t) ->YcIW t.
Proof.
intros Old Run;refine(YhZc Yeq s[strlit "go"]YcIW _ Yet6 _
Yeq insert_flag_writes s t(reached_root _ _)Run Old).
- intros a b S;unfold YcIW,Ya;rewrite(S _(or_introl eq_refl));auto.
- intros p a b Mark Site E _;unfold Yet6 in Mark.
repeat match type of Mark with context[match ?x with _=>_ end]=>destruct x;try discriminate Mark end.
apply bool_decide_spec in Mark as[-> [->| ->]];
destruct(YcU _ _ _ _ E)as(v & [= <-] & ->);
unfold YcIW,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;auto.
Qed.
End Qbhy.

Module Qbhz.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qg1 QmH QaUk.
Import Parameters.
Lemma Yjgf {F}(s t:state 64 F)node:
mapped s ->Ya s(strlit "node")node ->evaluate(Ysp,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N E;let p:=eval hnf in Ysp in change(evaluate(p,s)=(None,t))in E.
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- apply bool_decide_spec in Null;subst;vm_compute;reflexivity.
- rewrite(Yn1 _ _ _ _ Guard)in E;destruct(YdH _ _ _ _ _ _ E)as(val & fin & Read & _).
destruct(Y5V false(increment(strlit "node")(n2w 0))s val(proj2 Map)Read)as(addr & A & R).
rewrite(Ybc _ _ _ _ N),(proj1 WORD_ADD_0)in A;injection A as <-;lia.
Qed.
Lemma YkQy {F}(s t:state 64 F)node:
mapped s ->Ya s(strlit "node")node ->evaluate(Yeq,s)=(None,t) ->w2n node<heapEnd.
Proof.
intros Map N Run.
do 4(destruct(YdH _ _ _ _ _ _ Run)as(?x & ?u & ?Read & Tail & _);clear Run;rename Tail into Run).
destruct(Ypm _ _ _ _ Run)as(v & Reset & Rest).
destruct(Ypm _ _ _ _ Rest)as(z & Choose & Last).
destruct(assigned_value _ _ _ _ Reset)as(zero & [= <-] & ->).
lazymatch type of Choose with evaluate(_,?st)=_=>apply(Yjgf st z node);[exact Map| |exact Choose]end.
unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N.
Qed.
Definition Ya5l:=heapEnd+24.
Lemma YhYz {F}(s t:state 64 F)a:
mapped s ->Yajg s ->evaluate(Yeq,s)=(None,t) ->~inactive(strlit "go")t ->
memory t a<>memory s a ->w2n a<Ya5l.
Proof.
intros Map Cur Run On Changed;destruct(YdBa s t(proj1 Map)Cur Run)as[Off|(_ & node & slot & N & S & Foot)];[contradiction|].
pose proof(YkQy s t node Map N Run)as Bound.
rewrite Foot in Changed;destruct(bool_decide(YbjI slot node a))eqn:Cell;[|contradiction].
apply bool_decide_spec in Cell;destruct Cell as[[->|[->| ->]]_];unfold Ya5l,word_add;rewrite w2n_n2w;
change(heapEnd)with 33806089704 in *;change(dimword 64)with 18446744073709551616;
change(w2n(n2w 8:word 64))with 8 || change(w2n(n2w 16:word 64))with 16 || change(w2n(n2w 24:word 64))with 24;
rewrite N.mod_small by lia;lia.
Qed.
End Qbhz.

Module QbhA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.

Definition Ycuv(slot node:word 64):N:=
if bool_decide(slot=n2w 0)then w2n node
else if bool_decide(node=n2w 0)then dimword 64+w2n slot else 2*dimword 64+w2n slot.
Lemma YeOI slot node:Ycuv slot node<3*dimword 64.
Proof. unfold Ycuv;pose proof(w2n_lt slot);pose proof(w2n_lt node);repeat destruct(bool_decide _);lia. Qed.
Lemma Yj0I m slot node slot' node':
(slot<>n2w 0 ->node<>n2w 0 ->m slot=panSem.Word node) ->
(slot'<>n2w 0 ->node'<>n2w 0 ->m slot'=panSem.Word node') ->
Ycuv slot node=Ycuv slot' node' ->slot=slot' /\node=node'.
Proof.
intros L R;unfold Ycuv;pose proof(w2n_lt slot);pose proof(w2n_lt slot');pose proof(w2n_lt node);pose proof(w2n_lt node').
destruct(bool_decide(slot=n2w 0))eqn:S0;destruct(bool_decide(slot'=n2w 0))eqn:S1;
destruct(bool_decide(node=n2w 0))eqn:N0;destruct(bool_decide(node'=n2w 0))eqn:N1;
repeat match goal with H:bool_decide ?P=true |- _=>apply bool_decide_spec in H
|H:bool_decide ?P=false |- _=>let N:=fresh in assert(N:~P)by(intro K;pose proof(proj2(bool_decide_spec P)K);congruence);clear H end;
intro Equal;try lia;try solve[split;[congruence|apply w2n_11;lia]|split;[apply w2n_11;lia|congruence]].
assert(S:slot=slot')by(apply w2n_11;lia);subst slot';split;[reflexivity|].
assert(A:m slot=panSem.Word node)by auto;assert(B:m slot=panSem.Word node')by auto;congruence.
Qed.
Definition YaqJ {F}(s:state 64 F)k:word 64:=n2w(YMk s k).
Lemma YZg {F}(s:state 64 F)k w:Ya s(strlit k)w ->YaqJ s k=w.
Proof. intro H;unfold YaqJ,YMk;rewrite(YvB w2n _ _ _ H),n2w_w2n;reflexivity. Qed.
Definition Yckr {F}(s:state 64 F):=Ycuv(YaqJ s "slot")(YaqJ s "node").
Definition YbXf:=map strlit["level";"result"].
Definition Ydqo:=3*dimword 64.
Definition YcpK {F}(s:state 64 F):=Yckr s+Ydqo*encode_slots YbXf s.
Definition YdBc:=Ydqo*YbCD YbXf.
Lemma Yjgl {F}(s:state 64 F):YcpK s<YdBc.
Proof.
unfold YcpK,YdBc,Ydqo,Yckr;pose proof(YeOI(YaqJ s "slot")(YaqJ s "node")).
pose proof(YleA YbXf s);change(dimword 64)with 18446744073709551616 in *;lia.
Qed.
Lemma YfLO {F}(s:state 64 F):Yajg s ->
let p:=YaqJ s "slot" in let n:=YaqJ s "node" in
p<>n2w 0 -> n<>n2w 0 ->memory s p=panSem.Word n.
Proof.
intros[(p & n & P & N & H)|N];cbv zeta;rewrite(YZg _ _ _ N).
- rewrite(YZg _ _ _ P);auto.
- contradiction.
Qed.

Lemma Yjgm {F}(s u:state 64 F):
Yajg s ->Yajg u ->memory s=memory u ->
YcpK s=YcpK u ->
encode_slots(map strlit["node";"slot";"level";"result"])s=
encode_slots(map strlit["node";"slot";"level";"result"])u.
Proof.
intros S U Mem Eq;unfold YcpK in Eq.
pose proof(YeOI(YaqJ s "slot")(YaqJ s "node"))as L.
pose proof(YeOI(YaqJ u "slot")(YaqJ u "node"))as R.
fold(Yckr s)in L;fold(Yckr u)in R;unfold Ydqo in Eq.
change(dimword 64)with 18446744073709551616 in Eq,L,R.
assert(Reg:encode_slots YbXf s=encode_slots YbXf u)by lia.
assert(Label:Yckr s=Yckr u)by lia.
pose proof(YfLO s S)as Cs;pose proof(YfLO u U)as Cu;rewrite <-Mem in Cu.
destruct(Yj0I _ _ _ _ _ Cs Cu Label)as[Slot Node].
unfold YaqJ in Slot,Node;apply(f_equal w2n)in Slot,Node;rewrite !w2n_n2w in Slot,Node.
assert(Bnd:forall(st:state 64 F)key,YMk st key<dimword 64).
{ intros st key;unfold YMk,Yuf;destruct(FLOOKUP(locals st)(strlit key))as[[[w]| |]|];try reflexivity;apply w2n_lt. }
rewrite !N.mod_small in Slot,Node by apply Bnd.
change(YMk s "node"+dimword 64*(YMk s "slot"+dimword 64*encode_slots YbXf s)=
YMk u "node"+dimword 64*(YMk u "slot"+dimword 64*encode_slots YbXf u)).
rewrite Slot,Node,Reg;reflexivity.
Qed.
End QbhA.

Module QbhB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbc1 Qbhy Qbhz QbhA.
Definition YcpL:=map strlit["node";"slot";"level";"result"].
Lemma YiA1 {F}(s:state 64 F)xs ys:
encode_slots(xs++ys)s=encode_slots xs s+YbCD xs*encode_slots ys s.
Proof.
induction xs as[|x xs IH];[change(encode_slots ys s=0+1*encode_slots ys s);lia|].
cbn[List.app encode_slots];rewrite IH.
unfold YbCD;cbn[List.length];rewrite Nat2N.inj_succ,N.pow_succ_r';ring.
Qed.
Definition Yaed {F}(entry s:state 64 F):=YesK entry s /\Ya s(strlit "go")(n2w 1).
Lemma YeXQ {F}(entry s u:state 64 F):
Yaed entry s ->Yaed entry u ->
encode_slots YcpL s=encode_slots YcpL u ->
Ybgb s=Ybgb u ->set_clock(clock s)u=s.
Proof.
intros[S Go] [U Go']Index Env;apply(YkzG entry s u S U);[|exact Env].
change(encode_slots(YcpL++[strlit "go"])s=encode_slots(YcpL++[strlit "go"])u).
rewrite !YiA1,Index;cbn[encode_slots];rewrite(YvB w2n _ _ _ Go),(YvB w2n _ _ _ Go');reflexivity.
Qed.
Definition YdT6:=1+(1+Ya5l)*YdBc.
Definition Yc7w:=4+(4+YlO Yeq Ya5m)*YdT6.
Local Opaque Ya5l occupied_prefix YeL7 YbCD encode_slots Yeq YlO.
Theorem YkXf {F} (s:state 64 F):
mapped s ->Yajg s ->YbBk YaiZ s ->Ya s(strlit "go")(n2w 1) ->
Qdx.YbV s(While Yff Yeq)Yc7w.
Proof.
intros M Cur Words Go r t k Run NT W.
assert(Init:Yaed s s)by exact(conj(conj M(conj Cur(conj Words(fun k _=>eq_refl))))Go).
pose proof(Yj9p YI Yff Yeq(Yaed s)
(fun st=>occupied_prefix(N.to_nat Ya5l)(memory st))YcpK Ybgb
YdBc(YlO Yeq Ya5m)YeBh
(fun st H=>proj1(proj1 H)) (fun st _=>Yjgl st)
(fun a b Sa Sb Lab Env=>YeXQ s a b Sa Sb
(Yjgm a b(proj1(proj2(proj1 Sa))) (proj1(proj2(proj1 Sb))) (f_equal fst Env)Lab)Env))as Bound.
assert(Step:forall st res u,Yaed s st ->0<clock st ->
evaluate(Yeq,dec_clock st)=(res,u) ->YmW res=true ->
(Yaed s u /\occupied_prefix(N.to_nat Ya5l)(memory u)<=occupied_prefix(N.to_nat Ya5l)(memory st) /\
(occupied_prefix(N.to_nat Ya5l)(memory u)=occupied_prefix(N.to_nat Ya5l)(memory st) ->Ybgb u=Ybgb st)) \/
Yal Yff u=false).
{ intros st res u[(Map & Link & Slots & Frame)Flag]_ E Repeats.
destruct res as[o|];[destruct o;try discriminate Repeats;exfalso;exact(Yc7k _ _ E)|].
destruct(classical_dec(inactive(strlit "go")u))as[Off|Live].
- right;unfold Yal;cbn[Yff Yyv eval];unfold inactive,Ya in Off;rewrite Off;reflexivity.
- left;destruct(YfGL st u(proj1 Map)Link E Live)as[Next Clear].
split.
+ split;[|destruct(YgbM(dec_clock st)u(or_intror Flag)E)as[Z|One];[contradiction|exact One]].
split;[exact(YP _ _ _ _ E Map)|split;[exact Next|split;[exact(YgZn YaiZ(dec_clock st)u Slots E)|]]].
intros key Out;rewrite(YgZv _ _ E key Out);exact(Frame key Out).
+ split;[exact(YgFh _ _ _ Clear)|intro Same].
assert(Heap:memory u=memory st).
{ apply functional_extensionality;intro a;destruct(decide(memory u a=memory st a))as[Eq|Diff];[exact Eq|].
pose proof(YhYz(dec_clock st)u a Map Link E Live Diff)as Inside.
pose proof(YkdE(N.to_nat Ya5l) (memory st) (memory u)Clear(N.to_nat(w2n a))
(YjLb _ _ Inside)ltac:(rewrite N2Nat.id,n2w_w2n;exact Diff));lia. }
destruct(YgZw(dec_clock st)u(proj1 Map)E)as[Stop|Unchanged];[contradiction|].
unfold Ybgb;rewrite Heap,Unchanged;reflexivity. }
specialize(Bound Step s r t k Init Run NT W);unfold Yc7w,YdT6.
change(YI(While Yff Yeq))with 4 in Bound.
eapply N.le_trans;[exact Bound|];apply N.add_le_mono_l,N.mul_le_mono_l,N.add_le_mono_l,N.mul_le_mono_r,N.add_le_mono_l;pose proof(prefix_cap(N.to_nat Ya5l)(memory s))as Cap;rewrite N2Nat.id in Cap;exact Cap.
Qed.
End QbhB.

Module QbvT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QkC QhB Qlp QaEp QaCX Qdz QU Qdx Qaix QOO QQ QJ Qay.
Open Scope N_scope.
Import Qio QaF QaJ QaY QafX QadM Qav QaP Qfx.
Import asm.
Import QaAa QamR.
Local Opaque evaluate.
Import QaHm QaQk QoF Qag QSh QaC Qll.
Import Qa2M QaSW QAJ Q1f.
Import QaTC QaYx.
Import Qa9b Qa7X Qa9c Qa7Y Qa9d Qa7Z QaSj Qa9e Qac Qib QeI Qkn QaH Qa5.
Import FunctionalExtensionality.
Import Qbc1 QaNL.
Import Qbhx QbhB QaWC QbcU QaK4 QG.
Definition YdT5:=declaration_work YaBW
(1+Yc7w+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque Yc7w.
Theorem YkXc {F} (s:state 64 F)node level:
mapped s ->Ya s(strlit "node")node ->Ya s(strlit "level")level ->
Qdx.YbV s(Yh guestFn__mpt_insert_node)YdT5.
Proof.
intros M Node Level;rewrite insertion_prologue_checked;apply YVM.
cbn[YaBW YaBT Yanw after_declarations];intros x[= <-]y[= <-]z[= <-].
set(entry:=set_var(strlit "go")(ValWord(n2w 1))(set_var(strlit "slot")(ValWord(n2w 0))(set_var(strlit "result")(ValWord(n2w 0))s))).
assert(Scalars:YbBk YaiZ entry).
{ intros key K;cbn[YaiZ List.map List.In]in K;destruct K as[<-|[<-|[<-|[<-|[<-|[]]]]]];
unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
first[exists node;exact Node|exists level;exact Level|eexists;reflexivity]. }
assert(Link:Yajg entry).
{ left;exists(n2w 0),node;unfold Ya,entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;
split;[reflexivity|split;[exact Node|congruence]]. }
intros r t k E NT W;refine(YaA5(While Yff Yeq)_ entry t r k _ _ E NT W).
apply(YkXf entry M Link Scalars);unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Import Qb3.
Lemma Yjin {F} (s:state 64 F)iterations:1<=iterations ->
mapped s ->(~exists n,Ya s(strlit "node")n) ->
Qdx.YbV s(While Yff Yeq) (4+(4+YlO Yeq Ya5m)*iterations).
Proof.
intros One M Bad r t k E NT W;set(price:=YlO Yeq Ya5m).
assert(B:k<=YI(While Yff Yeq)+(YI(While Yff Yeq)+price)*1).
{ eapply(YnI YI Yff Yeq(fun st j=>st=s /\j=1)price);
[|split;reflexivity|exact E|exact NT|exact W].
intros st j x res u[-> ->]G NZ Pos B Ok;split;[intros h H;exact(YeBh(dec_clock s)_ _ _ M B Ok H)|].
destruct res as[o|];[destruct o|];try reflexivity;exfalso;first[exact(Yc7k _ _ B)|exact(Bad(Ye3v(dec_clock s)u B))]. }
change(YI(While Yff Yeq))with 4 in B.
eapply N.le_trans;[exact B|];apply N.add_le_mono_l,N.mul_le_mono_l;exact One.
Qed.
Local Transparent Yc7w.
Lemma YkXd {F} (s:state 64 F)level:
mapped s ->Ya s(strlit "level")level ->
Qdx.YbV s(Yh guestFn__mpt_insert_node)YdT5.
Proof.
intros M L;destruct(classical_dec(exists node,Ya s(strlit "node")node))as[[n N]|Bad].
- exact(YkXc s n level M N L).
- rewrite insertion_prologue_checked;apply YVM.
cbn[YaBW YaBT Yanw after_declarations];intros x[= <-]y[= <-]z[= <-].
intros r t k E NT W;eapply YaA5;[|exact E|exact NT|exact W].
apply(Yjin _ YdT6);[unfold YdT6;lia|exact M|];intros(n & N);apply Bad;exists n.
unfold Ya in *;cbn[set_var set_locals locals]in N;rewrite !FLOOKUP_UPDATE in N;exact N.
Qed.
Theorem Yjhu {F} (start:state 64 F):code start=Yi ->
Ycj QG.entry_call start(Yh guestFn__mpt_insert_node)YdT5.
Proof.
intros C s r t k Site M;destruct(YdPc start s C Site)as(n & K & Zero & Bound).
exact(YkXd s(n2w 0)M Zero r t k).
Qed.
End QbvT.

Module QqN.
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
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QfZ Qat QhD Qaw QcE QaHO Qik Qdl QQ Qe5.
Import Qaxl Qfx QaF.
Import QpH Qi3.
Import Q48 Qae QJW.
Import Parameters.
Import alist.
Import Qkk QaOv QaQV QZ QpH Qat QaC.
Import QDd.
Import QJ QU Qdz QaP QaJ QbN QaY QDe.
Import Qmg Qag Qcv QY Qh2.
Import Qay0 Qaxm Qfe.
Import QEp Qaf.
Import QhB Qkn QeI Qb3 QmR QmY QkC QayZ QQ Qay Qdt Qlp.
Import Parameters.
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
Definition YgZT:=fold_left YNJ YbAr(Y9t
|+ (strlit "_mpt_insert_node",YdT5) |+ (strlit "_mpt_delete_node_body",Ydde)).
Definition YaKB:=Eval vm_compute in match YaZ YgZT(strlit "mpt_set")with Some n=>n|None=>0 end.
Lemma YkXh:YaZ YgZT(strlit "mpt_set")=Some YaKB.
Proof. vm_compute;reflexivity. Qed.
End QqN.

Module QbbO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Definition YcEm {F} (s:state 64 F):N:=1+match eval s(YeB 24)with
|Some(Val(Word w))=>w2n w|_=>0 end.
Lemma YlDv {F} (s:state 64 F):YcEm s<=2^64.
Proof.
unfold YcEm;destruct(eval s(YeB 24))as[[[w]| | ]|];try lia;pose proof(w2n_lt w);change(w2n w<2^64)in H;lia.
Qed.
Lemma Yhkt {F} (s:state 64 F)v:eval s YLK=Some(ValWord v) ->v<>n2w 0 ->
exists tab saved current,Ya s(strlit "t")tab /\Ya s(strlit "n")saved /\
memaddrs s(tab+n2w 24)%w /\Yj s tab 24=Word current /\w2n saved<w2n current.
Proof.
intros G NZ;unfold YLK in G;cbn[eval]in G.
destruct(FLOOKUP(locals s)(strlit "n"))as[[[saved]| | ]|]eqn:N;try discriminate G.
destruct(eval s(YeB 24))as[[[current]| | ]|]eqn:C;try discriminate G.
cbn[ValWord word_cmp]in G;rewrite word_lo_w2n in G;destruct(N.ltb_spec(w2n saved)(w2n current));[|injection G as <-;contradiction].
unfold YeB in C;cbn[eval]in C.
destruct(FLOOKUP(locals s)(strlit "t"))as[[[tab]| | ]|]eqn:T.
all:try solve[unfold increment in C;cbn[eval extra.OPT_MMAP]in C;rewrite T in C;discriminate C].
rewrite(Ybc s _ tab _ T)in C;cbn[mem_load mem_load_f ValWord is_wf_shape]in C.
destruct(classical_dec _)as[D|D];[|discriminate C].
destruct(memory s(tab+n2w 24)%w)eqn:Cell;injection C as <-.
exists tab,saved,w;repeat split;assumption.
Qed.
End QbbO.

Module QbyA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QNH.
Import QbbO.
Import QJ.
Definition YgX3(_:exp 64)(_:prog 64):option N:=Some((7+5268402250320)*2^64).
End QbyA.

Module Qwe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QaM.
Lemma binding_return_frame {F} k sh f args q root(start s t:state 64 F)ret :
reached root start(DecCall k sh f args q)s ->
evaluate(DecCall k sh f args q,s)=(Some(panSem.Return ret),t) ->
exists vs b ls rt val z last,
extra.OPT_MMAP(eval s)args=Some vs /\ lookup_code(code s)f vs=Some(b,(ls,rt)) /\
reached root start b(set_locals ls(dec_clock s)) /\
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
reached root start q(set_var k val(set_locals(locals s)z)) /\
evaluate(q,set_var k val(set_locals(locals s)z))=(Some(panSem.Return ret),last) /\ t=YcP s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate].
destruct(clock s=?0)eqn:C;[discriminate|apply N.eqb_neq in C];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[r|]z]eqn:Call;[destruct r|];try discriminate E.
destruct(_ && _)%bool eqn:Sh;[|discriminate];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(q,_))as[r last]eqn:Tail;injection E as -> <-.
assert(Entry:entry_call s f args b ls rt)by(exists vs;auto).
eexists vs,b,ls,rt,_,z,last;split;[reflexivity|];split;[exact L|].
split;[eapply reached_child;[exact R|eapply bound_run;exact Entry]|].
split;[exact Call|];split;[eapply reached_child;[exact R|eapply continuation_run;eassumption]|split;[exact Tail|reflexivity]].
Qed.
Lemma declaration_return_frame {F} k sh e q root(start s t:state 64 F)ret :
reached root start(Dec k sh e q)s -> evaluate(Dec k sh e q,s)=(Some(panSem.Return ret),t) ->
exists v last,eval s e=Some v /\ shape_of v=sh /\ reached root start q(set_var k v s) /\
evaluate(q,set_var k v s)=(Some(panSem.Return ret),last) /\ t=YcP s last k.
Proof.
intros R E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s e)as[v|]eqn:V;[|discriminate];destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|discriminate].
destruct(evaluate(q,_))as[r last]eqn:Body;injection E as -> <-.
exists v,last;split;[reflexivity|];split;[symmetry;exact Sh|];split;[eapply reached_child;[exact R|apply dec_run;assumption]|split;[exact Body|reflexivity]].
Qed.
End Qwe.

Module QdiU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qwe QJ QaM.
Section Trace.
Context {F:Type} (root:prog 64)(start:state 64 F).
Definition Yb7O(p:prog 64):=forall(s t:state 64 F)tab,reached root start p s ->code s=Yi ->
Ya s(strlit "t")tab -> evaluate(p,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists u z,reached root start YaGk u /\Ya u(strlit "t")tab /\ Yl u=Yl s /\
evaluate(YaGk,u)=(Some(panSem.Return(ValWord(n2w 1))),z) /\ Yl z=Yl t.
Lemma YcMB k sh e q:k<>strlit "t" -> Yb7O q -> Yb7O(Dec k sh e q).
Proof.
intros Diff P s t tab Site C T E;destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Site E)as(v & last & _ & _ & R & Run & ->).
apply(P(set_var k v s)last tab R C);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact T|exact Run].
Qed.
Lemma YfH0 k sh f es q args pc rt:k<>strlit "t" -> FLOOKUP Yi f=Some(args,(pc,rt)) ->
@Yag5 F pc -> Yb7O q -> Yb7O(DecCall k sh f es q).
Proof.
intros Diff D Pure P s t tab Site C T E;destruct(binding_return_frame _ _ _ _ _ _ _ _ _ _ Site E)as(vs & b & ls & shape & v & u & z & _ & L & _ & B & R & Run & ->).
unfold lookup_code in L;rewrite C,D in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Te:Ya entry(strlit "t")tab)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence || exact T).
destruct(P entry z tab R(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Te Run)as(v0 & z0 & Next & T0 & Fr & R0 & End).
exists v0,z0;split;[exact Next|];split;[exact T0|split;[lazymatch type of B with evaluate(_,?st)=_=>exact(eq_trans Fr(Pure st u _ C B))end|auto]].
Qed.
Lemma YfH1 g q:Yb7O q -> Yb7O
(Seq(If g(panLang.Return(panLang.Const(n2w 0)))panLang.Skip)q).
Proof.
intros P s t tab Site C T E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]|xs|nm xs]|]eqn:G;try discriminate E;destruct(negb _)eqn:Take in E.
- rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
- rewrite(evaluate_eqn panLang.Skip)in E;refine(P _ _ _ _ C T E);eapply reached_child;[exact Site|apply seq_right_run];rewrite evaluate_eqn;cbn[evaluate_body];rewrite G,Take;rewrite evaluate_eqn;reflexivity.
Qed.
Lemma Yip3 :Yb7O(Yh guestFn_htab_del).
Proof.
apply YcMB;[discriminate|apply YcMB;[discriminate|]].
eapply YfH0;[discriminate| |exact YzV|];[vm_compute;reflexivity|].
apply YfH1,YcMB;[discriminate|].
eapply YfH0;[discriminate| |exact YZc|];[vm_compute;reflexivity|].
apply YfH1,YcMB;[discriminate|apply YcMB;[discriminate|]].
intros s t tab Site C T E;exists s,t;auto.
Qed.
End Trace.
End QdiU.

Module Qbtp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS QdiU Qwe QJ.
Theorem Yksh {F} root(initial s t:state 64 F)tab current:
reached root initial(Yh guestFn_htab_del)s ->code s=Yi -> Ya s(strlit "t")tab -> memaddrs s(tab+n2w 24)%w ->
Yj s tab 24=panSem.Word current -> 0<w2n current ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists(after last:state 64 F)next,reached root initial YafE after /\Yj after tab 24=panSem.Word next /\ w2n next+1=w2n current /\
Ya after(strlit "t")tab /\ evaluate(YafE,after)=(Some(panSem.Return(ValWord(n2w 1))),last) /\ memory last=memory t.
Proof.
intros Site C T Dom Old Pos E;destruct(Yip3 root initial _ _ _ Site C T E)as(u & z & Cu & Tu & Fu & Hit & Fz).
assert(Mu:memory u=memory s)by exact(Yf0i _ _ Fu).
assert(Du:memaddrs u=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fu).
assert(Read:eval u(YeB 24)=Some(ValWord current)).
{ apply(Ydch u tab current Tu);[rewrite Du;exact Dom|unfold Yj;rewrite Mu;exact Old]. }
rewrite YdoQ in Hit,Cu;destruct(declaration_return_frame _ _ _ _ _ _ _ _ _ Cu Hit)as(next & z' & V & _ & Stage & Rest & ->).
cbn[YcMz eval extra.OPT_MMAP]in V;rewrite Read in V;injection V as <-.
lazymatch type of Rest with evaluate(_,?st)=_=>set(start:=st)in Rest end.
assert(Keys:Ya start(strlit "count") (current-n2w 1)%w /\ Ya start(strlit "t")tab).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto. }
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(Y0U,start))as[[r|]x]eqn:Sh in Rest.
{ injection Rest as -> ->;exact(False_ind _(Yih Y0U eq_refl _ _ _ Sh)). }
assert(Kx:Ya x(strlit "count") (current-n2w 1)%w /\ Ya x(strlit "t")tab).
{ split;unfold Ya;[rewrite(Ybl(strlit "count")Y0U eq_refl _ _ _ Sh Logic.I);exact(proj1 Keys)|
rewrite(Ybl(strlit "t")Y0U eq_refl _ _ _ Sh Logic.I);exact(proj2 Keys)]. }
destruct(YcM _ _ _ _ _ _ Rest)as(y & Put & Run).
destruct(YbE x y _(Var Local(strlit "count"))_ _(Ybc x _ _(n2w 24) (proj2 Kx)) (proj1 Kx)Put)as(_ & Stored & _).
exists y,z',(current-n2w 1)%w;split.
{ eapply reached_child;[eapply reached_child;[exact Stage|apply seq_right_run;exact Sh]|apply seq_right_run;exact Put]. }
split;[exact Stored|split].
- rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n current);lia);change(w2n current-1+1=w2n current);lia.
- split;[unfold Ya;rewrite(proj1(QaJ.Ybi _ _ _ _ Put));exact(proj2 Kx)|split;[exact Run|exact(Yf0i _ _ Fz)]].
Qed.
End Qbtp.

Module Qagc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Definition YdoF {F}(s:state 64 F)tab:=w2n(theWord(Yj s tab 24)).
End Qagc.

Module QaIe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Import QcJ Qna Qfk Qkk Qapk Qmj QbN QaP Qabd Qbt QaXB Qazf Qh2.
Lemma Yeqt {F}(s t:state 64 F)tab rv:Ya s(strlit "t")tab ->
memory s(tab+n2w 56)%w=Word(n2w 0) ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
intros Table Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(kb & z1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(nodes & z2 & _ & R2 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R2)as(n & last & Read & Body & ->).
lazymatch type of Read with eval ?st _=_=>set(entry:=st)in * end.
assert(T:Ya entry(strlit "t")tab)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Table).
destruct(Yhm _ _ _ Read)as(w & ->).
pose proof(YbGP entry(strlit "t")tab 56(n2w 0)w T Empty Read)as ->.
lazymatch type of Body with evaluate(Seq(While ?g ?p) ?ret,?st)=_=>set(cur:=st)in *;
assert(Guard:eval cur g=Some(ValWord(n2w 0)))by reflexivity;
assert(Loop:evaluate(While g p,cur)=(None,cur))by(rewrite evaluate_eqn;cbn[evaluate_body];rewrite Guard;reflexivity);
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,Loop in Body;
assert(Nn:Ya cur(strlit "n")(n2w 0))by reflexivity end.
destruct(Yly cur last(Var Local(strlit "n")) (n2w 0)rv Nn Body)as[-> _];reflexivity.
Qed.

Import alist.
Lemma Ydtn {F}(s t:state 64 F)tab rv:code s=Yi ->Ya s(strlit "t")tab ->
memory s(tab+n2w 56)%w=Word(n2w 0) ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return rv),t) ->rv=ValWord(n2w 0).
Proof.
intros C Table Empty Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(klen & z1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride & z2 & _ & R2 & ->).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & pc & ls & rt & val & z & last & Args & L & Search & Tail & ->).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)_=_=>set(entry:=st)in * end.
assert(T:Ya entry(strlit "t")tab)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Table).
cbn[extra.OPT_MMAP eval]in Args;rewrite T in Args;destruct(FLOOKUP(locals entry)(strlit "key"))as[key|];[|discriminate Args];injection Args as <-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code entry)with(code s)in L;rewrite C,Fn in L;destruct(_ && _)%bool in L;[injection L as <- <- <-|discriminate L].
lazymatch type of Search with evaluate(_,?st)=_=>set(callee:=st)in Search end.
assert(Tc:Ya callee(strlit "t")tab)by(unfold callee,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(Yeqt _ _ _ _ Tc Empty Search)as ->.
lazymatch type of Tail with evaluate(Seq(If ?g ?p _) ?q,?st)=_=>set(mid:=st)in *;
destruct(Y3u mid last g p q rv eq_refl Tail)as(w & G & End);
assert(One:eval mid g=Some(ValWord(n2w 1)))by reflexivity;rewrite One in G;injection G as <- end.
change(evaluate(panLang.Return(panLang.Const(n2w 0)),mid)=(Some(panSem.Return rv),last))in End.
exact(proj1(Yly mid last(panLang.Const(n2w 0)) (n2w 0)rv eq_refl End)).
Qed.
End QaIe.

Module QcpQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import byte.
Fixpoint misses_store_words(slot addr:word 64)(xs:list(word_lab 64)):bool:=
match xs with[]=>true|_::tl=>bool_decide(slot<>addr) && misses_store_words slot(addr+bytes_in_word)%w tl end.


Definition store_misses {F} (s:state 64 F)slot a e:=forall addr v,
eval s a=Some(ValWord addr) ->eval s e=Some v ->misses_store_words slot addr(flatten v)=true.
End QcpQ.

Module QdiV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QcpQ.
Fixpoint store_block(p:prog 64):bool:=
match p with
|Seq a b|If _ a b=>store_block a && store_block b
|Dec _ _ _ b=>store_block b
|panLang.Store _ _|panLang.Skip|Assign Local _ _|panLang.Return _=>true
|_=>false end.
End QdiV.

Module Qbjk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QcpQ.
Import QdiV Qagc.
Import byte.
Fixpoint bounded_store_words(slot addr:word 64)(limit:N)(xs:list(word_lab 64)):bool:=
match xs with[]=>true|v::tl=>(negb(bool_decide(slot=addr)) || (w2n(theWord v)<=?limit)) &&
bounded_store_words slot(addr+bytes_in_word)%w limit tl end.
End Qbjk.

Module QbkY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Import Qagc Qapk Qbjk QcpQ.
Theorem YkUG {F} (s t:state 64 F)tab leaf slot test value :
Ya s(strlit "t")tab -> Ya s(strlit "leaf")leaf ->
eval s YbHd=Some(ValWord slot) -> slot=(tab+n2w 24)%w ->
eval s Yahx=Some(ValWord test) -> negb(bool_decide(test=n2w 0))=true ->
evaluate(YafE,s)=(Some(panSem.Return value),t) ->
Yj t tab 56=Word(n2w 0).
Proof.
intros T L A D G Yes E.
change(evaluate(Seq(If Yahx(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaaQ)Ybxt,s)=(Some(panSem.Return value),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E.
cbn[ValWord]in E;rewrite Yes in E.
destruct(evaluate(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s))as[[r|]u]eqn:Put in E.
{ injection E as -> ->;exact(False_ind _(Yih(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))eq_refl _ _ _ Put)). }
destruct(Ybi _ _ _ _ Put)as[Lu Gu].
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite Lu;exact L).
assert(Au:eval u YbHd=Some(ValWord slot))by(unfold YbHd in *;change(eval u(Op Add[Var Local(strlit "nodes");Panop Mul[Var Local(strlit "leaf");panLang.Const(n2w 32)];panLang.Const(n2w 0)])=Some(ValWord slot)) ;cbn[eval extra.OPT_MMAP]in *;rewrite Lu;exact A).
unfold Yj;rewrite(YeZv _ _ _ _ _ _ Tu Le Au E)by(subst slot;frame_offsets).
destruct(YbE _ _ _ _ _ _(Ybc s _ _(n2w 56)T) (eq_refl:eval s(panLang.Const(n2w 0))=_)Put)as(_ & Cell & _);exact Cell.
Qed.

Theorem YkUH {F}(s t:state 64 F)tab test ret:Ya s(strlit "t")tab ->eval s Yahx=Some(ValWord test) ->
test<>n2w 0 ->evaluate(YafE,s)=(Some(panSem.Return ret),t) ->
Yj t tab 24=Yj s tab 24 \/Yj t tab 56=Word(n2w 0).
Proof.
intros T G Nz Run;destruct(Yd0B s t ret Run)as(nodes & leaf & _ & Nodes & Leaf & _).
assert(D:negb(bool_decide(test=n2w 0))=true)by(destruct(bool_decide(test=n2w 0))eqn:B;[apply bool_decide_spec in B;contradiction|reflexivity]).
pose proof(YBj s _ nodes leaf(n2w 0)Nodes Leaf)as Slot.
change(eval s YbHd=Some(ValWord(YbJ nodes leaf(n2w 0))))in Slot.
destruct(classical_dec((tab+n2w 24)%w=YbJ nodes leaf(n2w 0)))as[Hit|Miss].
- right;eapply YkUG;[exact T|exact Leaf|exact Slot|symmetry;exact Hit|exact G|exact D|exact Run].
- left;eapply YgYD;eassumption.
Qed.
End QbkY.

Module QbfA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Import Qagc QaIe Qbjk QbkY Qapk.
Definition Ydty {F}(s:state 64 F):=exists tab,Ya s(strlit "t")tab /\Yj s tab 56=Word(n2w 0).
Definition YbOR {F}(s:state 64 F):N:=if classical_dec(Ydty s)then 1 else YcEm s.
Definition YdH0 {F} root(start:state 64 F):=forall s after z tab next,
reached root start YRj s ->mapped s ->Yal YLK s=true ->
reached truncate_body(dec_clock s)YafE after ->Ya after(strlit "t")tab ->
Yj after tab 24=Word next ->eval after Yahx=Some(ValWord(n2w 0)) ->
evaluate(YafE,after)=(Some(panSem.Return(ValWord(n2w 1))),z) ->
YdoF z tab<=w2n next \/ Yj z tab 56=Word(n2w 0).
Theorem YjN7 {F} root(start:state 64 F):YdH0 root start ->forall s u r finish,
reached root start YRj s ->mapped s ->Yal YLK s=true ->evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YRj,s)=(r,finish) ->r<>Some TimeOut ->YbOR u<YbOR s.
Proof.
intros Protect s u r finish Site M On Body Loop Done.
pose proof On as Cond;unfold Yal in Cond;destruct(eval s YLK)as[[[v]| | ]|]eqn:G;try discriminate Cond.
apply Bool.andb_true_iff in Cond as[NZ Tick];apply Bool.negb_true_iff in Tick;apply N.eqb_neq in Tick.
assert(Pos:v<>n2w 0)by(intro E;subst;discriminate NZ).
destruct(Yhkt s v G Pos)as(tab & saved & current & T & N & Dom & Cell & Above).

destruct(Yd8D truncate_body(dec_clock s) (dec_clock s)u(reached_root _ _) (proj1 M)Body)as(Loc & rv & Call & Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1)))as[E|E];[exact E|exfalso];specialize(Fail E).
apply(Yfd2 YLK truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args & ls & sh & entry & last & RS & L & Fr & _ & Del & End & Arg).
pose proof(f_equal(@memory 64 F)Fr)as Me;change(memory entry=memory s)in Me.
pose proof(f_equal(@memaddrs 64 F)Fr)as De;change(memaddrs entry=memaddrs s)in De.
pose proof(f_equal(@code 64 F)Fr)as Ce;change(code entry=code s)in Ce.
assert(Nonempty:~Ydty s).
{ intros(tab' & T' & Zero);unfold Ya in T';rewrite T in T';injection T' as <-.
pose proof(Ydtn entry last tab _(eq_trans Ce(proj1 M)) (Arg tab T)
ltac:(rewrite Me;exact Zero)Del)as Bad;discriminate Bad. }
unfold YbOR;destruct(classical_dec(Ydty s));[contradiction|].
destruct(classical_dec(Ydty u))as[Empty|Live].
{ unfold YcEm;rewrite(Ydch s tab current T Dom Cell);cbn[ValWord];lia. }
destruct(Yksh truncate_body(dec_clock s)entry last tab current RS(eq_trans Ce(proj1 M)) (Arg tab T)
ltac:(rewrite De;exact Dom)ltac:(unfold Yj;rewrite Me;exact Cell)ltac:(lia)Del)
as(after & z & next & Reach & Stored & Paid & Ta & Tail & Mem).
pose proof(f_equal(@memory 64 F)End)as EndMem;change(memory u=memory last)in EndMem.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Loc;exact T).
assert(NotZero:Yj z tab 56<>Word(n2w 0)).
{ intro H;apply Live;exists tab;split;[exact Tu|unfold Yj in *;rewrite EndMem,<-Mem;exact H]. }
destruct(Yd0B after z _ Tail)as(nodes & leaf & test & _ & _ & RootTest).
assert(Bound:YdoF z tab<=w2n next).
{ destruct(classical_dec(test=n2w 0))as[->|Different].
- destruct(Protect s after z tab next Site M On Reach Ta Stored RootTest Tail);tauto.
- destruct(YkUH after z tab test _ Ta RootTest Different Tail)as[Same|Zero];[unfold YdoF;rewrite Same,Stored;reflexivity|contradiction]. }
destruct(Yj z tab 24)as[actual]eqn:Final;unfold YdoF in Bound;rewrite Final in Bound;cbn[theWord]in Bound.
assert(U:Yj u tab 24=Word actual)by(unfold Yj in *;rewrite EndMem,<-Mem;exact Final).
assert(Du:memaddrs u(tab+n2w 24)%w)by(rewrite(proj1(evaluate_invariants _ _ _ _ Body));exact Dom).
unfold YcEm;rewrite(Ydch u tab actual Tu Du U),(Ydch s tab current T Dom Cell);cbn[ValWord];lia.
Qed.
Theorem YkUV {F} root(start:state 64 F):YdH0 root start ->
Ycj root start YRj(YabR(2^64)).
Proof.
intros Repairs s r t k Site M Run Done Work.
assert(B:k<=7+(7+5268402250320)*YbOR s).
{ eapply(YnI YI YLK truncate_body
(fun st j=>reached root start YRj st /\mapped st /\evaluate(YRj,st)=(r,t) /\j=YbOR st)5268402250320);
[|exact(conj Site(conj M(conj Run eq_refl)))|exact Run|exact Done|exact Work].
intros st j w res u(Reached & Map & Loop & ->)G NZ Tick Body OK;split.
- intros h H;exact(YfNO(dec_clock st)res u h Map Body OK H).
- destruct res as[exit|];[destruct exit;try(unfold YbOR;destruct(classical_dec _);unfold YcEm;lia);exfalso;eapply Yddr;exact Body|].
assert(Zero:(clock st=?0)=false)by(apply N.eqb_neq;lia).
assert(Take:negb(bool_decide(w=n2w 0))=true)by(destruct(bool_decide(w=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(On:Yal YLK st=true)by(unfold Yal;rewrite G;cbn[ValWord];rewrite Take,Zero;reflexivity).
exists(YbOR u);split;[exact(YjN7 root start Repairs st u r t Reached Map On Body Loop Done)|].
split;[eapply reached_child;[exact Reached|eapply while_next_run;[exact G|exact NZ|lia|exact Body|auto]]|].
split;[exact(YP _ _ _ _ Body Map)|split;[|reflexivity]].
change(evaluate(While YLK truncate_body,st)=(r,t))in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite G in Loop;cbn[ValWord]in Loop;rewrite Take,Zero,fix_clock_evaluate,Body in Loop;exact Loop. }
unfold YabR;pose proof(YlDv s);unfold YbOR in B;destruct(classical_dec _);lia.
Qed.
Theorem YkUU {F} root(start:state 64 F):
YdH0 root start ->
Ycj root start(Yh guestFn_htab_truncate)(8+YabR(2^64)).
Proof.
intro D;apply(Y6m root start YgX3(fun _=>None)).
- intros f ps p sh n L Q;discriminate Q.
- change((forall extra,YgX3 YLK truncate_body=Some extra ->Ycj root start YRj(7+extra)) /\True).
split;[intros extra[= <-];exact(YkUV root start D)|exact I].
- vm_compute;reflexivity.
Qed.
End QbfA.

Module QavH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk QiL Qagc QcJ Qna.
Lemma YkNn {F}(s t:state 64 F)a e r:evaluate(panLang.Store a e,s)=(None,t) ->
eval s a=Some(ValWord r) ->exists v,eval s e=Some v.
Proof.
intros E A;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E;
destruct(eval s e)as[v|];[exists v;reflexivity|discriminate E].
Qed.
End QavH.

Module QcTp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qagc Qasd Qbjk Qio.










Definition Yf3W:=match Yc5q with Seq _(Seq p _)=>p|_=>panLang.Skip end.
End QcTp.

Module QLr.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk QiL Qagc QcJ Qna.
Import QavH QcTp Qmj Qfk.
Definition YCi:=word 64 ->word_lab 64.
Definition YOt(mem:YCi)addr(val:word 64):YCi:=combin.UPDATE addr(Word val)mem.
Lemma YbwB {F}(s t:state 64 F)a e addr val:
eval s a=Some(ValWord addr) ->eval s e=Some(ValWord val) ->evaluate(panLang.Store a e,s)=(None,t) ->
memory t=YOt(memory s)addr val.
Proof.
intros A V E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;
cbn[ValWord flatten mem_stores]in E;unfold mem_store in E;destruct(classical_dec _)in E;[injection E as <-;reflexivity|discriminate E].
Qed.
Definition YaJ6(m:YCi)(tab nodes parent grand:word 64):=
if bool_decide(grand=n2w 0)then(tab+n2w 56)%w else
let left:=YbJ nodes grand(n2w 8)in
if bool_decide(theWord(m left)=parent)then left else YbJ nodes grand(n2w 16).
Lemma YkF3 {F}(s t:state 64 F)tab nodes parent grand sib:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "p")parent ->
Ya s(strlit "g")grand ->Ya s(strlit "s")sib ->
evaluate(Yf3W,s)=(None,t) ->memory t=YOt(memory s)(YaJ6(memory s)tab nodes parent grand)sib.
Proof.
intros T N P G S Run;let c:=eval hnf in Yf3W in change(evaluate(c,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite G in Run;cbn[ValWord asm.word_cmp]in Run.
unfold YaJ6;destruct(bool_decide(grand=n2w 0))eqn:E.
- exact(YbwB s t _ _ _ _(Ybc _ _ _(n2w 56)T) (S:eval s(Var Local(strlit "s"))=_)Run).
- lazymatch type of Run with context[If ?guard ?yes ?no]=>change(evaluate(If guard yes no,s)=(None,t))in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;destruct(eval s guard)as[[[w]| |]|]eqn:Read;try discriminate Run end.
lazymatch type of Read with eval _(Cmp _ ?lhs _)=_=>change((match eval s lhs,FLOOKUP(locals s)(strlit "p")with Some(Val(Word x)),Some(Val(Word y))=>Some(ValWord(if bool_decide(x=y)then n2w 1 else n2w 0))|_,_=>None end)=Some(ValWord w))in Read;destruct(eval s lhs)as[[[v]| |]|]eqn:Left;try discriminate Read end.
rewrite P in Read;cbn[ValWord asm.word_cmp]in Read.
pose proof(Yb2V s(strlit "g")nodes grand 8(theWord(memory s(YbJ nodes grand(n2w 8))))_ N G
ltac:(unfold Yfa;destruct(memory s _);reflexivity)Left)as Eq;injection Eq as ->.
destruct(bool_decide(theWord(memory s(YbJ nodes grand(n2w 8)))=parent));injection Read as <-;
[exact(YbwB s t _ _ _ _(YBj s _ nodes grand(n2w 8)N G) (S:eval s(Var Local(strlit "s"))=_)Run)|
exact(YbwB s t _ _ _ _(YBj s _ nodes grand(n2w 16)N G) (S:eval s(Var Local(strlit "s"))=_)Run)].
Qed.
End QLr.

Module Qavq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk QiL Qagc QcJ Qna.
Import QLr QavH QcTp.
Lemma YfGY {F}(s t:state 64 F)a addr tab off:
Ya s(strlit "t")tab ->eval s a=Some(ValWord addr) ->
evaluate(panLang.Store a(YeB off),s)=(None,t) ->
memory t=YOt(memory s)addr(theWord(memory s(tab+n2w off)%w)).
Proof.
intros T A E;destruct(YkNn _ _ _ _ _ E A)as(v & Read);destruct(Yhm _ _ _ Read)as(w & ->).
assert(C:memory s(tab+n2w off)%w=Word(theWord(memory s(tab+n2w off)%w)))by(destruct(memory s _);reflexivity).
pose proof(YbGP s _ tab off _ w T C Read)as ->.
exact(YbwB s t _ _ _ _ A Read E).
Qed.
Definition Yaho(m:YCi)tab nodes parent grand sibling:=
let m1:=YOt m(YbJ nodes sibling(n2w 0))grand in
let m2:=YOt m1(YaJ6 m1 tab nodes parent grand)sibling in
let head:=(tab+n2w 72)%w in let m3:=YOt m2(YbJ nodes parent(n2w 0))(theWord(m2 head))in
YOt m3 head parent.
Theorem YgSw {F}(s t:state 64 F)tab nodes parent grand sibling:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "p")parent ->Ya s(strlit "g")grand ->
Ya s(strlit "s")sibling ->evaluate(Yc5q,s)=(None,t) ->memory t=Yaho(memory s)tab nodes parent grand sibling.
Proof.
intros T N P G S Run;destruct(Ypm _ _ _ _ Run)as(u & First & Body).
destruct(Ypm _ _ _ _ Body)as(v & Second & Next).
destruct(Ypm _ _ _ _ Next)as(z & Third & Last).
pose proof(YbwB _ _ _ _ _ _(YBj s _ nodes sibling(n2w 0)N S)(G:eval s(Var Local(strlit "g"))=_)First)as M1.
pose proof(proj1(Ybi _ _ _ _ First))as Lu.
assert(Lv:forall key,FLOOKUP(locals v)key=FLOOKUP(locals s)key).
{ intros key;lazymatch type of Second with evaluate(?cmd,_)=_=>rewrite(Ybl key cmd eq_refl _ _ _ Second I),Lu;reflexivity end. }
assert(U:forall key w,Ya s key w ->Ya u key w)by(unfold Ya;intros;rewrite Lu;assumption).
pose proof(YkF3 u v tab nodes parent grand sibling(U _ _ T)(U _ _ N)(U _ _ P)(U _ _ G)(U _ _ S)Second)as M2.
assert(V:forall key w,Ya s key w ->Ya v key w)by(unfold Ya;intros;rewrite Lv;assumption).
pose proof(YfGY _ _ _ _ tab 72(V _ _ T) (YBj v _ nodes parent(n2w 0)(V _ _ N)(V _ _ P))Third)as M3.
pose proof(proj1(Ybi _ _ _ _ Third))as Lz.
assert(Z:forall key w,Ya s key w ->Ya z key w)by(unfold Ya;intros;rewrite Lz,Lv;assumption).
pose proof(YbwB _ _ _ _ _ _(Ybc z _ tab(n2w 72)(Z _ _ T))(Z _ _ P:eval z(Var Local(strlit "p"))=_)Last)as M4.
rewrite M4,M3,M2,M1;reflexivity.
Qed.
End Qavq.

Module QatH.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Definition YUz(m:YCi)tab nodes leaf:=
let head:=(tab+n2w 72)%w in YOt(YOt m(YbJ nodes leaf(n2w 0))(theWord(m head)))head leaf.
Lemma Yf05 {F}(s t:state 64 F)tab nodes leaf ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
evaluate(Ybxt,s)=(Some(panSem.Return ret),t) ->memory t=YUz(memory s)tab nodes leaf.
Proof.
intros T N L Run;destruct(YcM _ _ _ _ _ _ Run)as(u & First & Rest).
destruct(YcM _ _ _ _ _ _ Rest)as(z & Second & End).
pose proof(YfGY s u _ _ tab 72 T(YBj s _ nodes leaf(n2w 0)N L)First)as M1.
pose proof(proj1(Ybi _ _ _ _ First))as Lu.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:eval u(Var Local(strlit "leaf"))=Some(ValWord leaf))by(cbn[eval];rewrite Lu;exact L).
pose proof(YbwB u z _ _ _ _(Ybc u _ tab(n2w 72)Tu)Le Second)as M2.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _ <-|discriminate End].
change(memory z=YUz(memory s)tab nodes leaf);rewrite M2,M1;reflexivity.
Qed.
Theorem YjOa {F} (s t:state 64 F)tab nodes leaf p g left right :
Ya s(strlit "t")tab -> Ya s(strlit "nodes")nodes -> Ya s(strlit "leaf")leaf ->
Yfa s nodes leaf 0 p -> Yfa s nodes p 0 g -> Yfa s nodes p 8 left -> Yfa s nodes p 16 right ->
evaluate(YaaQ,s)=(None,t) -> memory t=Yaho(memory s)tab nodes p g(if bool_decide(left=leaf)then right else left).
Proof.
intros T B L Mp Mg Ml Mr E.
destruct(YgSv _ _ _ _ _ _ _ B L Mp Mg Ml E)as(z & R & Mz).
set(pre:=YaRN s p g left)in R.
rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite fix_clock_evaluate in R.
destruct(evaluate(Ydm9,pre))as[[r|]u]eqn:U in R;[discriminate R|].
assert(B0:Ya pre(strlit "nodes")nodes)by(unfold pre,YaRN;repeat(apply Yav;[discriminate|]);exact B).
assert(T0:Ya pre(strlit "t")tab)by(unfold pre,YaRN;repeat(apply Yav;[discriminate|]);exact T).
assert(L0:Ya pre(strlit "leaf")leaf)by(unfold pre,YaRN;repeat(apply Yav;[discriminate|]);exact L).
assert(P0:Ya pre(strlit "p")p)by(unfold pre,YaRN;repeat(apply Yav;[discriminate|]);apply YaS).
assert(G0:Ya pre(strlit "g")g)by(unfold pre,YaRN;apply Yav;[discriminate|apply YaS]).
assert(S0:Ya pre(strlit "s")left)by apply YaS.
pose proof(Yg65 _ _ _ _ _ _ _ B0 P0 L0 S0 Mr U)as ->.
destruct(bool_decide(left=leaf)).
- set(new:=set_var(strlit "s") (ValWord right)pre)in R.
rewrite <-Mz;apply(YgSw new z tab nodes p g right);try(apply Yav;[discriminate|assumption]);[apply YaS|exact R].
- rewrite <-Mz;exact(YgSw pre z tab nodes p g left T0 B0 P0 G0 S0 R).
Qed.

Definition YbTy(m:YCi)tab nodes leaf:=
let index:=fun i off=>theWord(m(YbJ nodes i(n2w off)))in
let parent:=index leaf 0 in let grand:=index parent 0 in let left:=index parent 8 in
let sibling:=if bool_decide(left=leaf)then index parent 16 else left in
YUz(Yaho m tab nodes parent grand sibling)tab nodes leaf.
Theorem YjN9 {F}(s t:state 64 F)tab nodes leaf val:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
eval s Yahx=Some(ValWord(n2w 0)) ->evaluate(YafE,s)=(Some(panSem.Return val),t) ->
memory t=YbTy(memory s)tab nodes leaf.
Proof.
intros T B L Guard E;set(test:=n2w 0:word 64)in Guard;assert(No:negb(bool_decide(test=n2w 0))=false)by reflexivity.
change(evaluate(Seq(If Yahx(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaaQ)Ybxt,s)=(Some(panSem.Return val),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite Guard in E;cbn[ValWord]in E;rewrite No in E.
destruct(evaluate(YaaQ,s))as[[r|]u]eqn:Rep in E.
{ injection E as -> ->;exact(False_ind _(Yih YaaQ eq_refl _ _ _ Rep)). }
pose proof(YjOa _ _ tab nodes leaf _ _ _ _ T B L(YbhC s nodes leaf 0)(YbhC s nodes _ 0)(YbhC s nodes _ 8)(YbhC s nodes _ 16)Rep)as Mid.
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Ybl(strlit "t")YaaQ eq_refl _ _ _ Rep Logic.I);exact T).
assert(Lu:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite(Ybl(strlit "leaf")YaaQ eq_refl _ _ _ Rep Logic.I);exact L).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite(Ybl(strlit "nodes")YaaQ eq_refl _ _ _ Rep Logic.I);exact B).
rewrite(Yf05 u t tab nodes leaf val Tu Bu Lu E),Mid;reflexivity.
Qed.
End QatH.

Module Qav3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Lemma Yxe(m:YCi)slot addr val:slot<>addr ->YOt m addr val slot=m slot.
Proof. intro D;unfold YOt;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
Lemma put_at(m:YCi)addr val:YOt m addr val addr=Word val.
Proof. unfold YOt;rewrite combin.APPLY_UPDATE_THM;destruct(decide _);congruence. Qed.
End Qav3.

Module Qawh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Definition YdRy(m:YCi)nodes leaf:=theWord(m(YbJ nodes leaf(n2w 0))).
Definition YaoJ(m:YCi)nodes leaf parent:=
let left:=theWord(m(YbJ nodes parent(n2w 8)))in
if bool_decide(left=leaf)then theWord(m(YbJ nodes parent(n2w 16)))else left.
End Qawh.

Module QayI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh.
Section RepairValues.
Variable P:word 64 ->Prop.












End RepairValues.
End QayI.

Module Qazh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh QayI.








Section Parents.
Variable P:word 64 ->Prop.






End Parents.
End Qazh.

Module QdiW.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import QayI Qawh QbkY.
Theorem YkUs {F}(s t:state 64 F)tab nodes leaf test ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
eval s Yahx=Some(ValWord test) ->negb(bool_decide(test=n2w 0))=true ->
evaluate(YafE,s)=(Some(panSem.Return ret),t) ->
memory t=YUz(YOt(memory s)(tab+n2w 56)%w(n2w 0))tab nodes leaf.
Proof.
intros T B L G Yes E.
change(evaluate(Seq(If Yahx(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))YaaQ)Ybxt,s)=(Some(panSem.Return ret),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E;rewrite G in E.
cbn[ValWord]in E;rewrite Yes in E.
destruct(evaluate(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)),s))as[[r|]u]eqn:Put in E.
{ injection E as -> ->;exact(False_ind _(Yih(panLang.Store(increment(strlit "t") (n2w 56)) (panLang.Const(n2w 0)))eq_refl _ _ _ Put)). }
destruct(Ybi _ _ _ _ Put)as[Lu Gu].
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite Lu;exact T).
assert(Le:Ya u(strlit "leaf")leaf)by(unfold Ya;rewrite Lu;exact L).
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite Lu;exact B).
rewrite(Yf05 u t tab nodes leaf ret Tu Bu Le E).
rewrite(YbwB s u _ _ _ _(Ybc s _ tab(n2w 56)T) (eq_refl:eval s(panLang.Const(n2w 0))=Some(ValWord(n2w 0)))Put);reflexivity.
Qed.
End QdiW.

Module QazX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Definition YaKZ(m:YCi)nodes order pos last moved:=
if bool_decide(pos=last)then m else YOt(YOt m(Ye8 order pos)moved)(YbJ nodes moved(n2w 16))pos.
Theorem Ylb0 {F} (s t:state 64 F)tab nodes order pos last moved:
Ya s(strlit "t")tab -> Ya s(strlit "nodes")nodes -> Ya s(strlit "pos")pos ->
Ya s(strlit "count")last ->Yaj s tab 48 order ->
memory s(Ye8 order last)=panSem.Word moved ->
evaluate(Y0U,s)=(None,t) ->
memory t=YaKZ(memory s)nodes order pos last moved.
Proof.
intros T B P C[D Ord]Old Run.
destruct(decide(pos=last))as[->|Ne].
{ rewrite(YdCL s last P C)in Run;injection Run as <-;unfold YaKZ;destruct(bool_decide(last=last))eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true)by(apply bool_decide_spec;reflexivity);congruence]. }
rewrite Ye7V,evaluate_eqn in Run;cbn[evaluate_body eval]in Run;rewrite P,C in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(pos=last))eqn:E;[apply bool_decide_spec in E;contradiction|].
change(evaluate(YdXi,s)=(None,t))in Run.
destruct(YdH _ _ _ _ _ _ Run)as(ptr & fin & Read & Next & ->).
change(eval s(YeB 48)=Some ptr)in Read;rewrite(Ydn _ _ _ _ T D Ord)in Read;injection Read as <-.
set(one:=set_var(strlit "order")(ValWord order)s)in *.
destruct(YdH _ _ _ _ _ _ Next)as(v & out & Read & Stores & ->).
assert(Co:Ya one(strlit "count")last)by(apply Yav;[discriminate|exact C]).
change(eval one(panLang.Load One(YcZS(strlit "count")))=Some v)in Read.
cbn[eval]in Read;rewrite(YdIV one order _ last(YaS _ _ _)Co)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate Read.
change(memory one)with(memory s)in Read;rewrite Old in Read;injection Read as <-.
set(two:=set_var(strlit "moved")(ValWord moved)one)in *.
assert(O:Ya two(strlit "order")order)by(apply Yav;[discriminate|apply YaS]).
assert(P2:Ya two(strlit "pos")pos)by(repeat(apply Yav;[discriminate|]);exact P).
assert(B2:Ya two(strlit "nodes")nodes)by(repeat(apply Yav;[discriminate|]);exact B).
rewrite evaluate_eqn in Stores;cbn[Ye7X Y0U YaGk site Yh guestFn_htab_del panLang.body evaluate_body]in Stores;rewrite fix_clock_evaluate in Stores.
change(set_var(strlit "moved")(Val(Word moved))one)with two in Stores.
lazymatch type of Stores with context[evaluate(?q,two)]=>destruct(evaluate(q,two))as[[rr|]u]eqn:First in Stores end;try discriminate Stores.
destruct(YbE two u _(Var Local(strlit "moved"))_ _(YdIV two order _ pos O P2) (YaS _ _ _)First)as(_ & Written & Rest).
pose proof(proj1(Ybi _ _ _ _ First))as L.
assert(Bu:Ya u(strlit "nodes")nodes)by(unfold Ya;rewrite L;exact B2).
assert(Mu:Ya u(strlit "moved")moved)by(unfold Ya;rewrite L;exact(YaS one _ _)).
assert(Pu:Ya u(strlit "pos")pos)by(unfold Ya;rewrite L;exact P2).
destruct(YbE u out _(Var Local(strlit "pos"))_ _(YBj u _ _ _(n2w 16)Bu Mu)Pu Stores)as(_ & Second & Frame).
unfold YaKZ;destruct(bool_decide(pos=last))eqn:Q;[apply bool_decide_spec in Q;contradiction|].
change(memory out=YOt(YOt(memory s)(Ye8 order pos)moved)(YbJ nodes moved(n2w 16))pos).
apply functional_extensionality;intro x;destruct(decide(x=YbJ nodes moved(n2w 16)))as[->|A];[rewrite put_at;exact Second|rewrite Yxe,Frame by exact A].
destruct(decide(x=Ye8 order pos))as[->|B'];[rewrite put_at;exact Written|rewrite Yxe,Rest by exact B';reflexivity].
Qed.
End QazX.

Module QbA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazX.
Definition Y8(m:YCi)tab off:=theWord(m(tab+n2w off)%w).
Definition Ya9B(m:YCi)tab nodes pos last:=
let order:=Y8 m tab 48 in YaKZ m nodes order pos last(theWord(m(Ye8 order last))).
Lemma YdCA {F}(s:state 64 F)tab off v:Ya s(strlit "t")tab ->
eval s(YeB off)=Some v ->memaddrs s(tab+n2w off)%w.
Proof. intros T R;unfold YeB in R;cbn[eval]in R;rewrite(Ybc s _ tab(n2w off)T)in R.
cbn[ValWord mem_load mem_load_f is_wf_shape]in R;destruct(classical_dec _)in R;[assumption|discriminate].
Qed.
Lemma loaded_word(m:YCi)addr:m addr=Word(theWord(m addr)).
Proof. destruct(m addr);reflexivity. Qed.
Theorem Ylb2 {F}(s t:state 64 F)tab nodes pos last:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->
Ya s(strlit "count")last ->evaluate(Y0U,s)=(None,t) ->
memory t=Ya9B(memory s)tab nodes pos last.
Proof.
intros T B P C Run;unfold Ya9B.
destruct(bool_decide(pos=last))eqn:Same.
- apply bool_decide_spec in Same;subst pos;rewrite(YdCL s last P C)in Run;injection Run as <-.
unfold YaKZ;destruct(bool_decide(last=last))eqn:Q;[reflexivity|assert(S:bool_decide(last=last)=true)by(apply bool_decide_spec;reflexivity);congruence].
- assert(D:memaddrs s(tab+n2w 48)%w).
{ pose proof Run as Arm;rewrite Ye7V,evaluate_eqn in Arm;cbn[evaluate_body eval]in Arm;rewrite P,C in Arm;cbn[ValWord word_cmp]in Arm;rewrite Same in Arm.
change(evaluate(YdXi,s)=(None,t))in Arm;destruct(YdH _ _ _ _ _ _ Arm)as(v & u & Read & _).
exact(YdCA s tab 48 v T Read). }
apply(Ylb0 s t tab);try assumption;[split;[exact D|apply loaded_word]|apply loaded_word].
Qed.
End QbA.

Module QazC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QdiW QazX.
Import QbA.
Definition YapW(m:YCi)tab nodes leaf:=
if bool_decide(leaf=Y8 m tab 56)
then YUz(YOt m(tab+n2w 56)%w(n2w 0))tab nodes leaf else YbTy m tab nodes leaf.
Lemma YlqE {F}(s:state 64 F)tab leaf test:Ya s(strlit "t")tab ->Ya s(strlit "leaf")leaf ->
eval s Yahx=Some(ValWord test) ->
test=if bool_decide(leaf=Y8(memory s)tab 56)then n2w 1 else n2w 0.
Proof.
intros T L G;change(eval s(Cmp Equal(Var Local(strlit "leaf"))(YeB 56))=Some(ValWord test))in G.
cbn[eval]in G;rewrite L in G;unfold YeB in G;cbn[eval]in G;rewrite(Ybc s _ tab(n2w 56)T)in G.
cbn[ValWord mem_load mem_load_f is_wf_shape]in G;destruct(classical_dec _)in G;try discriminate.
unfold Y8;destruct(memory s(tab+n2w 56)%w)as[w];cbn[theWord word_cmp]in *;destruct(bool_decide(leaf=w));injection G as <-;reflexivity.
Qed.
Theorem YipF {F}(s t:state 64 F)tab nodes leaf ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "leaf")leaf ->
evaluate(YafE,s)=(Some(panSem.Return ret),t) ->memory t=YapW(memory s)tab nodes leaf.
Proof.
intros T B L E;destruct(Yd0B _ _ _ E)as(_ & _ & test & _ & _ & G).
pose proof(YlqE s tab leaf test T L G)as R;unfold YapW.
destruct(bool_decide(leaf=Y8(memory s)tab 56));subst test.
- exact(YkUs s t _ _ _ _ _ T B L G eq_refl E).
- exact(YjN9 s t _ _ _ _ T B L G E).
Qed.
End QazC.

Module QazY.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Definition Yd9s(m:YCi)tab nodes pos leaf:=
let last:=(Y8 m tab 24-n2w 1)%w in
let shuffled:=Ya9B m tab nodes pos last in
YapW(YOt shuffled(tab+n2w 24)%w last)tab nodes leaf.
Theorem YibM {F}(s t:state 64 F)tab nodes pos leaf ret:
Ya s(strlit "t")tab ->Ya s(strlit "nodes")nodes ->Ya s(strlit "pos")pos ->Ya s(strlit "leaf")leaf ->
evaluate(YaGk,s)=(Some(panSem.Return ret),t) ->memory t=Yd9s(memory s)tab nodes pos leaf.
Proof.
intros T B P L Run;rewrite YdoQ in Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(next & finish & V & Rest & ->).
cbn[YcMz eval extra.OPT_MMAP]in V.
destruct(eval s(YeB 24))as[value|]eqn:Read;[|discriminate V].
assert(D:memaddrs s(tab+n2w 24)%w)by exact(YdCA s tab 24 value T Read).
rewrite(Ydn s tab 24(Y8(memory s)tab 24)T D(loaded_word _ _))in Read;injection Read as <-;injection V as <-.
set(last:=(Y8(memory s)tab 24-n2w 1)%w)in *;set(start:=set_var(strlit "count")(ValWord last)s)in *.
assert(C:Ya start(strlit "count")last)by apply YaS.
assert(T0:Ya start(strlit "t")tab)by(apply Yav;[discriminate|exact T]).
assert(B0:Ya start(strlit "nodes")nodes)by(apply Yav;[discriminate|exact B]).
assert(P0:Ya start(strlit "pos")pos)by(apply Yav;[discriminate|exact P]).
rewrite evaluate_eqn in Rest;cbn[evaluate_body]in Rest;rewrite fix_clock_evaluate in Rest.
destruct(evaluate(Y0U,start))as[[r|]x]eqn:Sh in Rest.
{ injection Rest as -> ->;exact(False_ind _(Yih Y0U eq_refl _ _ _ Sh)). }
pose proof(Ylb2 _ _ _ _ _ _ T0 B0 P0 C Sh)as Mid.
assert(Cx:Ya x(strlit "count")last)by(unfold Ya;rewrite(Ybl(strlit "count")Y0U eq_refl _ _ _ Sh I);exact C).
assert(Tx:Ya x(strlit "t")tab)by(unfold Ya;rewrite(Ybl(strlit "t")Y0U eq_refl _ _ _ Sh I);exact T0).
destruct(YcM _ _ _ _ _ _ Rest)as(y & Put & Tail).
pose proof(YbwB x y _(Var Local(strlit "count"))_ _(Ybc x _ tab(n2w 24)Tx)Cx Put)as Store.
pose proof(proj1(Ybi _ _ _ _ Put))as Ly.
assert(Ty:Ya y(strlit "t")tab)by(unfold Ya;rewrite Ly;exact Tx).
assert(By:Ya y(strlit "nodes")nodes)by(unfold Ya;rewrite Ly,(Ybl(strlit "nodes")Y0U eq_refl _ _ _ Sh I);exact B0).
assert(Ly':Ya y(strlit "leaf")leaf)by(unfold Ya;rewrite Ly,(Ybl(strlit "leaf")Y0U eq_refl _ _ _ Sh I);apply Yav;[discriminate|exact L]).
change(memory finish=Yd9s(memory s)tab nodes pos leaf).
rewrite(YipF _ _ _ _ _ _ Ty By Ly' Tail),Store,Mid;reflexivity.
Qed.
End QazY.

Module Qavi.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Definition YGM(m:YCi)tab leaf:=
let nodes:=Y8 m tab 40 in let pos:=theWord(m(YbJ nodes leaf(n2w 16)))in
Yd9s m tab nodes pos leaf.
Definition YjwA:=Dec(strlit "nodes")One(YeB 40)
(Dec(strlit "pos")One(panLang.Load One(YGC(strlit "leaf")(n2w 16)))YaGk).
Lemma Ykun {F}(s:state 64 F)nodes v:
Ya s(strlit "nodes")nodes ->
eval s(panLang.Load One(YGC(strlit "leaf")(n2w 16)))=Some v ->
exists leaf,Ya s(strlit "leaf")leaf /\ v=ValWord(theWord(memory s(YbJ nodes leaf(n2w 16)))).
Proof.
intros B Read;destruct(FLOOKUP(locals s)(strlit "leaf"))as[[[leaf]| | ]|]eqn:L;
try solve[cbn[YGC eval extra.OPT_MMAP]in Read;rewrite B,L in Read;discriminate].
exists leaf;split;[exact L|];cbn[eval]in Read;rewrite(YBj s _ nodes leaf(n2w 16)B L)in Read.
cbn[ValWord mem_load mem_load_f is_wf_shape]in Read;destruct(classical_dec _)in Read;try discriminate.
destruct(memory s(YbJ nodes leaf(n2w 16)));injection Read as <-;reflexivity.
Qed.


Lemma YjwB {F}(s t:state 64 F)tab:code s=Yi ->Ya s(strlit "t")tab ->
evaluate(YjwA,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists leaf,Ya s(strlit "leaf")leaf /\ memory t=YGM(memory s)tab leaf.
Proof.
intros C T E;destruct(returned_decl _ _ _ _ _ _ _ E)as(ptr & a & Read & Body & ->).
assert(D:memaddrs s(tab+n2w 40)%w)by exact(YdCA s tab 40 ptr T Read).
set(nodes:=Y8(memory s)tab 40).
rewrite(Ydn s tab 40 nodes T D(loaded_word _ _))in Read;injection Read as <-.
set(u:=set_var(strlit "nodes")(ValWord nodes)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(pos & z & Slot & Tail & ->).
destruct(Ykun u nodes pos(YaS _ _ _)Slot)as(leaf & L & ->).
set(w:=theWord(memory u(YbJ nodes leaf(n2w 16))))in *;set(start:=set_var(strlit "pos")(ValWord w)u)in *.
exists leaf;split;[unfold u,Ya in L;cbn[set_var set_locals locals]in L;rewrite FLOOKUP_UPDATE in L;exact L|];change(memory z=YGM(memory s)tab leaf).
apply(YibM start z tab nodes w leaf(ValWord(n2w 1)));try exact Tail;first[apply YaS|apply Yav;[discriminate|first[apply YaS|exact L|apply Yav;[discriminate|exact T]]]].
Qed.
End Qavi.

Module QaAL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import Qasd.
Import Qio Qapk Qagc QcJ Qna.
Import Qavq QLr QavH QiL.
Import QatH.
Import Qav3.
Import Qawh Qazh QawE QayI QaI Qd0 QmG Qav1 QaP.
Import QazC QbA.
Import QazY.
Import Qavi.
Import QcBL QcD QX4.
Theorem Ye5Q {F}(s t:state 64 F)tab:code s=Yi ->Ya s(strlit "t")tab ->
evaluate(Yh guestFn_htab_del,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists(findst z:state 64 F)leaf,Ya findst(strlit "t")tab /\ Yl findst=Yl s /\leaf<>n2w 0 /\
evaluate(Yh guestFn_htab_find_leaf,findst)=(Some(panSem.Return(ValWord leaf)),z) /\memory t=YGM(memory s)tab leaf.
Proof.
intros Code T Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len & last1 & _ & R1 & ->).
destruct(returned_decl _ _ _ _ _ _ _ R1)as(stride & last2 & _ & R2 & ->).
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in * end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ya8 _ _ _ _ _ _ _ _ R2)as(vs & b & ls & rt & val & z & u & A & L & Call & Tail & ->).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb in A;destruct(FLOOKUP(locals before)(strlit "key"));[injection A as <-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite Code,Fn in L;destruct(_ && _)%bool in L;[|discriminate L].
injection L as Bdy Env Shape;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(findst:=st)in * end.
assert(W:exists i,val=ValWord i).
{ destruct val as[[i]|fs|lab fs];[exists i;reflexivity| |];
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body eval set_var set_locals locals]in Tail;rewrite FLOOKUP_UPDATE in Tail;discriminate Tail. }
destruct W as[i ->].
pose proof(YzV findst z _ Code Call)as F1.
assert(Nonzero:i<>n2w 0).
{ intro Zero;subst i.
lazymatch type of Tail with evaluate(_,?st)=_=>set(checked:=st)in Tail end.
assert(ReadZero:Ya checked(strlit "leaf")(n2w 0))by apply YaS.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail.
cbn[evaluate_body eval]in Tail;rewrite ReadZero in Tail;cbn[ValWord word_cmp]in Tail.
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Tail.
rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body eval]in Tail;destruct(_<=?_)in Tail;discriminate Tail. }
apply Ycvj in Tail.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keys & last3 & _ & K & ->).
lazymatch type of K with evaluate(_,?st)=_=>set(keyed:=st)in * end.
assert(Tk:Ya keyed(strlit "t")tab)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Tb).
assert(Ik:Ya keyed(strlit "leaf")i)by(unfold keyed,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(Ya8 _ _ _ _ _ _ _ _ K)as(args & body & env & shape & result & cmp & out & _ & Look & Compare & Body & ->).
assert(Fn2:FLOOKUP Yi(strlit "memeq")=Some([(strlit "a",One);(strlit "b",One);(strlit "n",One)],(Yh guestFn_memeq,One)))by(vm_compute;reflexivity).
assert(Ck:code keyed=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Call);exact Code).
unfold lookup_code in Look;rewrite Ck,Fn2 in Look;destruct(_ && _)%bool in Look;[|discriminate Look].
injection Look as Bdy Env Shape;subst body env shape.
lazymatch type of Compare with evaluate(_,?st)=_=>set(cmpentry:=st)in * end.
pose proof(YZc cmpentry cmp _ Ck Compare)as F2.
apply Ycvj in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(compared:=st)in * end.
assert(Fr:Yl compared=Yl s)by(change(Yl cmp=Yl s);rewrite F2;exact F1).
assert(Mem:memory compared=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(Dom:memaddrs compared=memaddrs s)by exact(f_equal(@memaddrs 64 F)Fr).
assert(Tc:Ya compared(strlit "t")tab)by(apply Yav;[discriminate|exact Tk]).
assert(Ic:Ya compared(strlit "leaf")i)by(apply Yav;[discriminate|exact Ik]).
destruct(YjwB compared out tab(eq_trans(evaluate_code_invariant _ _ _ _ Compare)Ck)Tc Body)as(leaf & Got & Final).
unfold Ya in Got;rewrite Ic in Got;injection Got as <-.
exists findst,z,i;split;[reflexivity|split;[reflexivity|split;[exact Nonzero|split;[exact Call|]]]].
change(memory out=YGM(memory s)tab i);rewrite Mem in Final;exact Final.
Qed.
End QaAL.

Module QcTq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Q2H QFl Qbd Qb3 Qdn Qay Qa5.
Import QgP QiL QOt.
Lemma YgrW {F}(s:state 64 F)nodes i key off:
Ya s(strlit "nodes")nodes ->Ya s key i ->
eval s(panLang.Load One(YGC key(n2w off)))=
if classical_dec(memaddrs s(YbJ nodes i(n2w off)))then Some(ValWord(YjY s nodes i off))else None.
Proof.
intros B I;cbn[eval];rewrite(YBj s key nodes i(n2w off)B I);cbn[ValWord mem_load mem_load_f is_wf_shape].
destruct(classical_dec _)as[Dom|Missing];try reflexivity.
unfold YjY;destruct(memory s _);reflexivity.
Qed.
Lemma YghE {F}(s t:state 64 F)nodes i r:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->evaluate(leaf_body,s)=(r,t) ->r<>Some Error ->
Ykm s nodes i 24(YjY s nodes i 24).
Proof.
intros B I Run Good;split;[apply YbhC|].
pose proof(YgrW s nodes i(strlit "n")24 B I)as Read;destruct(classical_dec _)as[D|Missing];[exact D|].
unfold leaf_body,Yh,guestFn_htab_find_leaf in Run;cbn[panLang.body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;unfold YGC in Read;rewrite Read in Run;injection Run as <- <-;contradiction.
Qed.
Lemma Yhg8 {F} (s t:state 64 F)nodes i off r:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->
evaluate(Assign Local(strlit "n")(panLang.Load One(YGC(strlit "n")(n2w off))),s)=(r,t) ->
YmW r=true -> t=set_var(strlit "n")(ValWord(YjY s nodes i off))s.
Proof. intros B I E Rep;pose proof(YgrW s nodes i(strlit "n")off B I)as Read.
destruct(classical_dec _)in Read;[eapply Ybz5;eassumption|rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Read in E;injection E as <- <-;discriminate Rep].
Qed.
Lemma YhwY {F}(s t:state 64 F)nodes i bits r:
Ya s(strlit "nodes")nodes ->Ya s(strlit "n")i ->Ya s(strlit "keybits")bits ->
evaluate(leaf_body,s)=(r,t) ->YmW r=true ->
YjY s nodes i 24<>bits /\
(t=set_var(strlit "n")(ValWord(YjY s nodes i 8))s \/t=set_var(strlit "n")(ValWord(YjY s nodes i 16))s).
Proof.
intros B I Bits E Repeats;set(b:=YjY s nodes i 24)in *.
assert(Good:r<>Some Error)by(intro R;subst;discriminate Repeats).
destruct(YghE _ _ _ _ _ B I E Good)as[Val Dom].
pose proof(Yar9 s nodes i 24 _ b B I Val Dom)as Rb.
unfold leaf_body,Yh,guestFn_htab_find_leaf in E;cbn[panLang.body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;unfold YGC in Rb;rewrite Rb in E;cbn[shape_of ValWord]in E.
destruct(bool_decide _)in E;[|injection E as <- <-;discriminate Repeats].
set(u:=set_var(strlit "b") (ValWord b)s)in *.
lazymatch type of E with context[evaluate(Seq ?p ?q,?st)]=>destruct(evaluate(Seq p q,st))as[res z]eqn:Body in E end.
injection E as -> <-;rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
assert(Bu:Ya u(strlit "b")b)by apply YaS.
assert(Ku:Ya u(strlit "keybits")bits)by(apply Yav;[discriminate|exact Bits]).
change(set_locals(locals s |+ (strlit "b",ValWord b))s)with u in Body;rewrite Bu,Ku in Body;cbn[ValWord word_cmp]in Body;destruct(bool_decide(b=bits))eqn:Same.
- change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Body;rewrite(evaluate_eqn panLang.Break)in Body;cbn[evaluate_body]in Body.
injection Body as <- <-;discriminate Repeats.
- assert(Diff:b<>bits)by(intro Eq;apply(proj2(bool_decide_spec _))in Eq;congruence).
split;[exact Diff|].
change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in Body.
rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body.
assert(N:Ya u(strlit "nodes")nodes)by(apply Yav;[discriminate|exact B]).
assert(J:Ya u(strlit "n")i)by(apply Yav;[discriminate|exact I]).
destruct(eval u _)as[[[v]|xs|nm xs]|]in Body;try(injection Body as <- <-;discriminate Repeats).
destruct(negb _)in Body.
+ left;pose proof(Yhg8 u z nodes i 8 r N J Body Repeats)as ->;apply YbOn;discriminate.
+ right;pose proof(Yhg8 u z nodes i 16 r N J Body Repeats)as ->;apply YbOn;discriminate.
Qed.
End QcTq.

Module Q80.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Q2H QFl Qbd Qb3 Qdn Qay Qa5.
Import QgP QiL QOt.
Import QbRF QcTq QLr.
Definition Yfz(m:YCi)nodes i off:=theWord(m(YbJ nodes i(n2w off))).
Fixpoint check_lookup_tree(depth:nat)(m:YCi)nodes bits(accept:word 64->bool)i:bool:=
if bool_decide(i=n2w 0)then true else
if bool_decide(Yfz m nodes i 24=bits)then accept i else
match depth with O=>false | S d=>check_lookup_tree d m nodes bits accept(Yfz m nodes i 8) &&
check_lookup_tree d m nodes bits accept(Yfz m nodes i 16)end.
Lemma YhZ1 {F}(s t:state 64 F)nodes bits accept depth i:
Ya s(strlit "nodes")nodes ->Ya s(strlit "keybits")bits ->Ya s(strlit "n")i ->
check_lookup_tree depth(memory s)nodes bits accept i=true ->evaluate(Yzz,s)=(None,t) ->
exists leaf,Ya t(strlit "n")leaf /\(leaf=n2w 0 \/accept leaf=true).
Proof.
remember(clock s)as fuel;revert s i depth Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s i depth -> B K I Check Run;change Yzz with(While(YAG(strlit "n"))leaf_body)in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
cbn[YAG eval]in Run;rewrite I in Run;cbn[ValWord word_cmp]in Run.
destruct(bool_decide(i=n2w 0))eqn:Zero.
{ apply bool_decide_spec in Zero;subst i;injection Run as <-;exists(n2w 0);auto. }
change(negb(bool_decide((n2w 1:word 64)=n2w 0)))with true in Run.
destruct(clock s=?0)eqn:Z in Run;try discriminate Run;apply N.eqb_neq in Z.
destruct(evaluate(leaf_body,dec_clock s))as[res u]eqn:E in Run.
assert(Repeat:YmW res=true ->exists child d,Ya u(strlit "n")child /\Ya u(strlit "nodes")nodes /\Ya u(strlit "keybits")bits /\ check_lookup_tree d(memory u)nodes bits accept child=true).
{ intro Rep;destruct(YhwY(dec_clock s)u _ _ _ _ B I K E Rep)as(Diff & Link).
assert(Other:bool_decide(Yfz(memory s)nodes i 24=bits)=false).
{ destruct(bool_decide(Yfz(memory s)nodes i 24=bits))eqn:Q;[apply bool_decide_spec in Q;exfalso;exact(Diff Q)|reflexivity]. }
destruct depth as[|d];cbn[check_lookup_tree]in Check;rewrite Zero,Other in Check;try discriminate Check.
apply Bool.andb_true_iff in Check as[L H];destruct Link as[->| ->].
all:lazymatch goal with |-context[set_var _(ValWord ?child)_]=>exists child,d end.
all:split;[apply YaS|split;[apply Yav;[discriminate|exact B]|split;[apply Yav;[discriminate|exact K]|first[exact L|exact H]]]]. }
assert(Step:clock u<clock s)by(pose proof(evaluate_clock _ _ _ _ E)as Cl;cbn[dec_clock set_clock clock]in Cl;lia).
destruct res as[r|];[destruct r|];try discriminate Run.
all:try solve[destruct(Repeat eq_refl)as(child & d & J & B' & K' & Ch);exact(IH _ Step u child d eq_refl B' K' J Ch Run)].
injection Run as <-;exists i;split;[unfold Ya;rewrite(YcVY _ _(strlit "n")ltac:(discriminate)E);exact I|right].
pose proof(YdkI(dec_clock s)u _ _ _ _ B I K(YghE(dec_clock s)u _ _ _ B I E ltac:(discriminate))E)as Same.
assert(At:bool_decide(Yfz(memory s)nodes i 24=bits)=true)by(apply bool_decide_spec;exact Same).
destruct depth;cbn[check_lookup_tree]in Check;rewrite Zero,At in Check;exact Check.
Qed.
End Q80.

Module QayJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Q2H QFl Qbd Qb3 Qdn Qay Qa5.
Import QgP QiL QOt.
Import Q80 QbA QmG QX4 QcD Qav QaI.
Lemma YeWK {F}(s:state 64 F)tab off v:
Ya s(strlit "t")tab ->eval s(YeB off)=Some v ->v=ValWord(Y8(memory s)tab off).
Proof.
intros T R;pose proof(YdCA _ _ _ _ T R)as D;rewrite(Ydn s tab off _ T D(loaded_word _ _))in R;injection R as <-;reflexivity.
Qed.
Definition YbDZ depth m tab accept:=
check_lookup_tree depth m(Y8 m tab 40) ((Y8 m tab 0)*n2w 8)%w accept(Y8 m tab 56).
Theorem Yehw {F}(s t:state 64 F)tab ret depth accept:
Ya s(strlit "t")tab ->YbDZ depth(memory s)tab accept=true ->
evaluate(Yh guestFn_htab_find_leaf,s)=(Some(panSem.Return ret),t) ->
exists i,ret=ValWord i /\(i=n2w 0 \/accept i=true).
Proof.
intros T Check E;set(bytes:=Y8(memory s)tab 0);set(nodes:=Y8(memory s)tab 40);set(root:=Y8(memory s)tab 56).
destruct(returned_decl _ _ _ _ _ _ _ E)as(bits & last & Read & Body & ->).
change(eval s YaDs=Some bits)in Read;unfold YaDs in Read;cbn[eval extra.OPT_MMAP]in Read.
destruct(eval s(YeB 0))as[v|]eqn:V;[|discriminate Read].
pose proof(YeWK _ _ _ _ T V)as ->;change(Some(ValWord(bytes*n2w 8)%w)=Some bits)in Read;injection Read as <-.
set(one:=set_var(strlit "keybits")(ValWord(bytes*n2w 8)%w)s)in *.
destruct(returned_decl _ _ _ _ _ _ _ Body)as(ptr & mid & Read & Tail & ->).
change(eval one(YeB 40)=Some ptr)in Read;pose proof(YeWK one tab 40 ptr ltac:(apply Yav;[discriminate|exact T])Read)as ->.
clear Read;change(Y8(memory one)tab 40)with nodes in *;set(two:=set_var(strlit "nodes")(ValWord nodes)one)in *.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(i & fin & Read & Run & ->).
change(eval two(YeB 56)=Some i)in Read;pose proof(YeWK two tab 56 i ltac:(repeat(apply Yav;[discriminate|]);exact T)Read)as ->.
change(Y8(memory two)tab 56)with root in *;set(entry:=set_var(strlit "n")(ValWord root)two)in *.
destruct(Ydl Yzz(panLang.Return(Var Local(strlit "n")))entry fin ret
ltac:(intros a b w R;exact(proj2(Y6X(strlit "t")Yzz eq_refl a b _ R)))Run)as(u & Loop & End).
destruct(YhZ1 entry u nodes(bytes*n2w 8)%w accept depth root
ltac:(apply Yav;[discriminate|apply YaS])ltac:(apply Yav;[discriminate|apply Yav;[discriminate|apply YaS]])
(YaS _ _ _)Check Loop)as(leaf & L & Good).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;rewrite L in End;destruct(_<=?_)in End;[injection End as <- _;exists leaf;auto|discriminate End].
Qed.
End QayJ.

Module QbkZ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Qbd.
Import QOP.
Import QFl QQ Qb3 Qa5 Qay QaH Qf2.
Import QsH QJ QNH.
Import QbbO.
Import QbyA Qil Qbtp QbvR.


Import Qagc QaIe Qbjk QbkY Qapk.
Import QLr QbfA QaAL Qavi QbA.
Import QayJ.
Fixpoint check_rollback_run(passes depth:nat)(m:YCi)tab(saved:word 64):bool:=
if w2n(Y8 m tab 24)<=? w2n saved then true else
match passes with O=>false | S remaining=>YbDZ depth m tab
(fun leaf=>check_rollback_run remaining depth(YGM m tab leaf)tab saved)end.
Lemma YfTm {F}(s:state 64 F)tab saved v:
Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->
eval s YLK=Some(ValWord v) ->v<>n2w 0 ->
(w2n(Y8(memory s)tab 24)<=?w2n saved)=false.
Proof.
intros T N G NZ;destruct(Yhkt s v G NZ)as(tab' & n' & current & T' & N' & Dom & Cell & Above).
unfold Ya in T',N';rewrite T in T';rewrite N in N';injection T' as <-;injection N' as <-.
unfold Y8;unfold Yj in Cell;rewrite Cell;apply N.leb_gt;exact Above.
Qed.
Lemma Yh0r {F}(s u finish:state 64 F)tab saved depth n r:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->Yal YLK s=true ->
evaluate(truncate_body,dec_clock s)=(None,u) ->evaluate(YRj,s)=(r,finish) ->r<>Some TimeOut ->
YbDZ depth(memory s)tab(fun leaf=>check_rollback_run n depth(YGM(memory s)tab leaf)tab saved)=true ->
Ya u(strlit "t")tab /\Ya u(strlit "n")saved /\ check_rollback_run n depth(memory u)tab saved=true.
Proof.
intros M T N On Body Loop Done Checked.
destruct(Yd8D truncate_body(dec_clock s) (dec_clock s)u(reached_root _ _) (proj1 M)Body)as(Loc & rv & Call & Fail).
assert(One:rv=ValWord(n2w 1)).
{ destruct(decide(rv=ValWord(n2w 1)))as[E|E];[exact E|exfalso];specialize(Fail E).
apply(Yfd2 YLK truncate_body s u finish None r On Body eq_refl Loop Done).
rewrite Fail;destruct s;reflexivity. }
subst rv;destruct Call as(args & ls & sh & entry & last & RS & C & Fr & _ & Del & End & Arg).
pose proof(f_equal(@memory 64 F)Fr)as Me;change(memory entry=memory s)in Me.
pose proof(f_equal(@code 64 F)Fr)as Ce;change(code entry=code s)in Ce.
destruct(Ye5Q entry last tab(eq_trans Ce(proj1 M))(Arg tab T)Del)as(findst & z & leaf & Tf & Ff & NZ & Lookup & Result).
pose proof(f_equal(@memory 64 F)Ff:memory findst=memory entry)as Mf.
rewrite <-Me,<-Mf in Checked;destruct(Yehw _ _ _ _ depth _ Tf Checked Lookup)as(i & Val & Good);injection Val as <-.
destruct Good as[Z|Paid];[contradiction|];rewrite Mf in Paid;rewrite <-Result in Paid.
pose proof(f_equal(@memory 64 F)End)as Out;change(memory u=memory last)in Out.
split;[unfold Ya;rewrite Loc;exact T|split;[unfold Ya;rewrite Loc;exact N|rewrite Out;exact Paid]].
Qed.
Theorem YkIc {F}(s t:state 64 F)tab saved passes depth r k:
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "n")saved ->check_rollback_run passes depth(memory s)tab saved=true ->
evaluate(YRj,s)=(r,t) ->r<>Some TimeOut ->source_work YI YRj s=Some k ->
k<=YabR(N.of_nat passes).
Proof.
intros M T N Check Run Done Work;unfold YabR.
eapply(YnI YI YLK truncate_body
(fun st j=>mapped st /\Ya st(strlit "t")tab /\Ya st(strlit "n")saved /\evaluate(YRj,st)=(r,t) /\
exists n,j=N.of_nat n /\check_rollback_run n depth(memory st)tab saved=true)5268402250320);
[|exact(conj M(conj T(conj N(conj Run(ex_intro _ passes(conj eq_refl Check))))))|exact Run|exact Done|exact Work].
intros st j v res u(Map & Tb & Sv & Loop & n & -> & Check0)G NZ Tick Body OK.
pose proof(YfTm st tab saved v Tb Sv G NZ)as Enabled;destruct n as[|n];cbn[check_rollback_run]in Check0;rewrite Enabled in Check0;try discriminate.
split;[intros h H;exact(YfNO(dec_clock st)res u h Map Body OK H)|].
destruct res as[exit|];[destruct exit;try lia;exfalso;eapply Yddr;exact Body|].
assert(Zero:(clock st=?0)=false)by(apply N.eqb_neq;lia).
assert(Take:negb(bool_decide(v=n2w 0))=true)by(destruct(bool_decide(v=n2w 0))eqn:X;[apply bool_decide_spec in X;contradiction|reflexivity]).
assert(On:Yal YLK st=true)by(unfold Yal;rewrite G;cbn[ValWord];rewrite Take,Zero;reflexivity).
destruct(Yh0r st u t tab saved depth n r Map Tb Sv On Body Loop Done Check0)as(Tu & Nu & Ch).
exists(N.of_nat n);split;[lia|split;[exact(YP _ _ _ _ Body Map)|split;[exact Tu|split;[exact Nu|split;[|exists n;auto]]]]].
change(evaluate(While YLK truncate_body,st)=(r,t))in Loop;rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;
rewrite G in Loop;cbn[ValWord]in Loop;rewrite Take,Zero,fix_clock_evaluate,Body in Loop;exact Loop.
Qed.
End QbkZ.

Module QatI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QdQ QaC QT QN QU Qak Qdr Qap Qac QaX Qat QfX Qgn QaP.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QmM Qex QY QaF QcE.
Import asm.
Import QMS Qr7 QaJ QiG.
Import QNk Qg1.
Import Qea.
Import Q2H QFl Qbd Qb3 Qdn Qay Qa5.
Import QgP QiL QOt.
Import QbRF QcTq QLr.
Import QQ QaH Q80 QayJ QbkZ QbA Qavi QsH.
Fixpoint lookup_max(depth:nat)(m:YCi)nodes bits(visit:word 64->option nat)i:option nat:=
if bool_decide(i=n2w 0)then Some O else
if bool_decide(Yfz m nodes i 24=bits)then visit i else
match depth with O=>None | S d=>
match lookup_max d m nodes bits visit(Yfz m nodes i 8),lookup_max d m nodes bits visit(Yfz m nodes i 16)with
|Some lo,Some hi=>Some(Nat.max lo hi) |_,_=>None end end.
Lemma YjyM depth m nodes bits visit accept:
forall i n budget,(forall leaf k,visit leaf=Some k ->(k<=budget)%nat ->accept leaf=true) ->
lookup_max depth m nodes bits visit i=Some n ->(n<=budget)%nat ->check_lookup_tree depth m nodes bits accept i=true.
Proof.
induction depth as[|d IH];intros i n budget Good Run Le;cbn[lookup_max]in Run;cbn[check_lookup_tree];
destruct(bool_decide(i=n2w 0));[reflexivity| |reflexivity|];destruct(bool_decide(Yfz m nodes i 24=bits));try exact(Good i n Run Le);try discriminate Run.
destruct(lookup_max d m nodes bits visit(Yfz m nodes i 8))as[a|]eqn:A;[|discriminate Run].
destruct(lookup_max d m nodes bits visit(Yfz m nodes i 16))as[b|]eqn:B;[|discriminate Run].
injection Run as <-;apply Bool.andb_true_iff;split;[eapply IH;[exact Good|exact A|lia]|eapply IH;[exact Good|exact B|lia]].
Qed.
Fixpoint rollback_pass_bound(fuel depth:nat)(m:YCi)tab(saved:word 64):option nat:=
if w2n(Y8 m tab 24)<=?w2n saved then Some O else
match fuel with O=>None |S remaining=>
option_map S(lookup_max depth m(Y8 m tab 40)((Y8 m tab 0)*n2w 8)%w
(fun leaf=>rollback_pass_bound remaining depth(YGM m tab leaf)tab saved)(Y8 m tab 56))end.
Lemma Yj6g fuel depth:
forall m tab saved n budget,rollback_pass_bound fuel depth m tab saved=Some n ->(n<=budget)%nat ->
check_rollback_run budget depth m tab saved=true.
Proof.
induction fuel as[|fuel IH];intros m tab saved n budget Run Le;cbn[rollback_pass_bound]in Run;
destruct budget as[|budget];cbn[check_rollback_run];destruct(w2n(Y8 m tab 24)<=?w2n saved);try reflexivity;try discriminate Run.
all:destruct(lookup_max depth m _ _ _ _)as[res|]eqn:Res;try discriminate Run;injection Run as <-;try lia.
unfold YbDZ;eapply(YjyM depth m _ _ _ _ _ res budget);[|exact Res|lia].
intros leaf k Recur K;exact(IH _ _ _ _ _ Recur K).
Qed.
End QatI.
