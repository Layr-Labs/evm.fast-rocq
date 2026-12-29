From Candidate Require Import ProofBatch0000 ProofBatch0022 ProofBatch0021 ProofBatch0004 ProofBatch0047 ProofBatch0054 ProofBatch0028 ProofBatch0007 ProofBatch0002 ProofBatch0006 ProofBatch0018 ProofBatch0014 ProofBatch0055 ProofBatch0023 ProofBatch0011 ProofBatch0003 ProofBatch0013 ProofBatch0056 ProofBatch0057 ProofBatch0037 ProofBatch0035 ProofBatch0036 ProofBatch0025 ProofBatch0024 ProofBatch0008 ProofBatch0012 ProofBatch0082 ProofBatch0039 ProofBatch0077 ProofBatch0081 ProofBatch0065 ProofBatch0040 ProofBatch0051 ProofBatch0046 ProofBatch0045 ProofBatch0001 ProofBatch0058 ProofBatch0026 ProofBatch0073 ProofBatch0052 ProofBatch0034 ProofBatch0044 ProofBatch0061 ProofBatch0060 ProofBatch0043 ProofBatch0066 ProofBatch0053 ProofBatch0032 ProofBatch0029 ProofBatch0059 ProofBatch0020 ProofBatch0041 ProofBatch0038 ProofBatch0005 ProofBatch0009 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0010 ProofBatch0067 ProofBatch0062 ProofBatch0063 ProofBatch0064 ProofBatch0072 ProofBatch0078 ProofBatch0074 ProofBatch0070 ProofBatch0071 ProofBatch0049 ProofBatch0042 ProofBatch0050 ProofBatch0079 ProofBatch0076 ProofBatch0019.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit HostMemory.
From InitE.InitE Require Parameters SourceSemantics Challenge NatE Observations SubmissionModel SourceAllocation.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.

Module QTS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdX QbBd QdJ QDS Qiu Qid Q8H QbBp QuB QaQ Q4m QbJ QhP Qo2 Qbd QcF Qbb.
Definition YfK3 f:=YcH f||bool_decide(f=strlit "track_ancestor_access").
Definition YfK4 op:=Yws YfK3 5 op.
Example ancestor_byte_checked:YfK4(n2w 64)=true.
Proof. vm_compute;reflexivity. Qed.
Section AncestorDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variables a b:Qas.table_instance.
Let P:=fun x:state 64 F=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b.

Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start YA s.
Hypothesis Fr:YH ev.
Lemma YfK5 site f args:YfK3 f=true ->YN site f args ->YcE YA s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Stack|Action];[exact(YfJX start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Stack Here)|].
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
assert(D:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ D Look)as(off&_&Of& ->).
set(en:=set_locals ls(dec_clock x))in*.
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
- pose proof L as(_& (hp&old&fresh&warm&Ptr&A&Limit&BsF&TxF&Mf&Top&First&Bs&_) &_).
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
pose proof(YWW en z bs off(n2w 0)ret Bs Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(Gl&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YfK2 en z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte).
+intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yiz 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Off:record_offset row<=72)by lia.
refine(proj2(YWW en z bs off _ ret Bs Of Bound _ Run));rewrite Yq by lia;lia.
+intros addr Above;assert(Away:w2n bs+72<=w2n addr)by lia;exact(proj2(YWW en z bs off addr ret Bs Of Bound(or_intror Away)Run)).
+exact(Yil x en ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 6) (Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run).
Qed.
Theorem YfK6(t:state 64 F)op:
YfK4 op=true ->eval s Yaq=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(YA,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YdDF s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YfK4,Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=Ya0 s op)in*;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YFy _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yk4 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yup YA s P Transport _(YoW _ _ P Transport YfK3 YfK5 Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yil s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.

End AncestorDispatch.
End QTS.

Module QbBq.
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
Local Opaque evaluate Yi guestAst.
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QIf Qrb Qwb Qtn Qcg QaI QbB Qbe QaF Qa4 QCD Q8H QeF QdX QkB QdH QcP Qid QbBV QbBW QbBY QbBZ QbBX Qd1 QlQ Qcx QaU QbBa.
Import SourceSemantics.
Import Q4m Qmz QcQ Qau Qaj QdJ QbBe QbBk QwN QayU QEe.
Definition YfK7(bytes:list nat) {F}(start:state 64 F):Prop:=
forall x y,reached QG.entry_call start Ycg x ->evaluate(start_call,x)=(None,y) ->
exists bs pl rows n bo arr tx log builder msg fence first,
let live:=YlU bs pl rows n bo arr tx log builder msg fence first in
live y/\ forall head,reached QG.entry_call start driver head ->Yl head=Yl y ->
(forall s ep,reached driver head Ybv s ->Ya s(strlit "done")(n2w 1) ->live s ->
evaluate(epilogue_call,s)=(None,ep) ->~YYu s ->live ep) /\
(forall en r z,reached driver head finish_body en ->live en ->
evaluate(finish_body,en)=(r,z) ->Yaf r ->live z) /\
(forall s t(op:word 8),reached driver head YA s ->eval s Yaq=Some(ValWord(w2w op)) ->
List.In(N.to_nat(w2n op))bytes ->~Yf85 s op ->
evaluate(YA,s)=(None,t) ->live s ->live t).
Definition YfK8(bytes:list nat)(done:N):=List.filter(fun i=>negb(N.eqb(N.of_nat i)done))bytes.
End QbBq.

Module QbBr.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ.
Definition YfK9:=YfK8 YfJx 64.
End QbBr.

Module QbBs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdX QbBd QdJ QDS Qiu Qid Q8H Q4m QlH Qo2.
Definition YfKA f:=division_boundary f||bool_decide(f=strlit "trap_with").
Definition YfKB op:=Yws YfKA 5 op.
Section TrapDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variables a b:Qas.table_instance.
Let P:=fun x:state 64 F=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start YA s.
Hypothesis Fr:YH ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yhq=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Lemma YfKC site f args:YfKA f=true ->YN site f args ->YcE YA s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Other|Trap];[exact(YfJY start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr ws Ws Fit site f args Other Here)|].
apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
pose proof En as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C YMR Look)as ->.
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction;exfalso.
- exact(YOS _ _ _ Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yke _(YjP 1) (Yh guestFn_trap_with)ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x))z _ C Run).
Qed.
Theorem YfKD(t:state 64 F)op:
YfKB op=true ->eval s Yaq=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(YA,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YdDF s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YfKB,Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=Ya0 s op)in*;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YFy _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yk4 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yup YA s P Transport _(YoW _ _ P Transport YfKA YfKC Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yil s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.

End TrapDispatch.
Example blobbasefee_checked:YfKB(n2w 74)=true.
Proof. vm_compute;reflexivity. Qed.
End QbBs.

Module QbBt.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz.
Definition YfKE:=YfK8 YfK9 74.
End QbBt.

Module QbBu.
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
Import QN QT QJ Qaf QfF QvJ QBT Qrg QdT.
Import alignment.
Import QFq QE4 Ql8 Qpl Qav QyZ QfE Qex QaO QKm Qow QJo Qrg QfF QvJ QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab Qa1 Qjp QdE QbV QrZ QaS QfO Ql3 QcY QbN Qaj Qau Qah Qaf Qaa Qag Qbv QaM.
Import Qtf QFf Qcz Qai Qgx Qad ProtectedGlobal Qbk.
Import QJv Qck QB0 QbD.

Import QJZ QHP QGn QGg QJM Qao QaT QFl QJL QdJ QzZ QZ QFw QKo QKn QFO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QHl QJZ QJL QFl QayJ.
Definition YfKF:=[seq_second;binding_tail;declaration_tail;seq_second;declaration_tail;seq_second;seq_second;seq_second].
Example add_path_checked:unique_route YfKF(YeUe 10)(Yh guestFn_u256_addmod)(YeUd 10) /\branch_slot_route(strlit "m")YfKF(Yh guestFn_u256_addmod)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfKG {F}(start s:state 64 F):
code start=Yi ->reached QG.entry_call start(YeUd 10)s ->YPb s(strlit "m").
Proof.
intros C At;destruct add_path_checked as(U&Slot).
destruct(YeF _ _ _ _ _ _ U C At)as(v&V&Path).
pose proof(YeUY _ _ _ _ _ _ _ U Slot(YP _ _ C _ _ V)Path)as Same.
destruct Path as(q&u& [= <-] &Edge&_).
assert(Selected:evaluate(YeUa,v)=(None,u))by(inversion Edge;subst;assumption).
destruct(YeUc _ _ Selected)as(j&x&J&D&X).
exists j,x;split;[exact J|split;[cbn[eval]in D|- *;rewrite Same;exact D|exact X]].
Qed.
Definition YfKH(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=Y40 false)|_=>false end.
Example four_division_sites:YeZ YfKH QG.entry_call=[YctR;YeUd 10;YeUd 4;YeUd 16].
Proof. vm_compute;reflexivity. Qed.
Theorem YfKI {F}(start u:state 64 F):code start=Yi ->
reached QG.entry_call start(Ycub false)u ->exists m,Ya u(strlit "m")m/\w2n m<=16/\YPb u(strlit "d").
Proof.
intros C R;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Yf8(Ycuc false)(fun _=>false)(fun f=>bool_decide(f=Y40 false))Decls Parents QG.entry_call start u _ C eq_refl eq_refl R Mark)
as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call&Entry& ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
assert(Mk:YfKH p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];apply bool_decide_spec;reflexivity).
pose proof(Yc5 _ _ _ _ _ C At Mk)as In;rewrite four_division_sites in In;destruct In as[<-|[<-|[<-|[<-|[]]]]].
- change(strlit "digits_divmod"=Y40 false/\ Yazl=args)in Call;destruct Call as[_<-].
destruct(Ydzc st(strlit "b")(n2w 8)_ ls rt(YP _ _ C _ _ At)(YctT _ _ C At)Entry)as(_&L&N);exists(n2w 8);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_<-];destruct(Ydzc st(strlit "m")(n2w 10)_ ls rt(YP _ _ C _ _ At)(YfKG start st C At)Entry)as(_&L&N);exists(n2w 10);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_<-];destruct(Ydzc st(strlit "m")(n2w 4)_ ls rt(YP _ _ C _ _ At)(YeUg true start st C At)Entry)as(_&L&N);exists(n2w 4);split;[exact L|split;[vm_compute;discriminate|exact N]].
- destruct Call as[_<-];destruct(Ydzc st(strlit "m")(n2w 16)_ ls rt(YP _ _ C _ _ At)(YeUg false start st C At)Entry)as(_&L&N);exists(n2w 16);split;[exact L|split;[vm_compute;discriminate|exact N]].
Qed.
End QbBu.

Module QbBv.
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
Import QN QT QJ Qaf QfF QvJ QBT Qrg QdT.
Import alignment.
Import QFq QE4 Ql8 Qpl Qav QyZ QfE Qex QaO QKm Qow QJo Qrg QfF QvJ QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab Qa1 Qjp QdE QbV QrZ QaS QfO Ql3 QcY QbN Qaj Qau Qah Qaf Qaa Qag Qbv QaM.
Import Qtf QFf Qcz Qai Qgx Qad ProtectedGlobal Qbk.
Import QJv Qck QB0 QbD.

Import QJZ QHP QGn QGg QJM Qao QaT QFl QJL QdJ QzZ QZ QFw QKo QKn QFO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QKH QKO QbBu QbBb QdJ QB0 QIB QGn.

Definition add_store de dv:=add_mark add_high_one(panLang.Store de dv)||add_mark add_high_zero(panLang.Store de dv).
Example add_body_checked:effect_body YcSn add_store(returning_tree YeUU 12)(Yh guestFn_u256_addmod)=true.
Proof. vm_compute;reflexivity. Qed.
Example high_add_sites k:YeZ(add_mark(if k:bool then add_high_one else add_high_zero))QG.entry_call=[YeV8(if k then add_high_one else add_high_zero)].
Proof. destruct k;vm_compute;reflexivity. Qed.
Lemma YfKJ {F} k(start s t:state 64 F)ws addr r:
let site:=YeV8(if k:bool then add_high_one else add_high_zero)in
code start=Yi ->reached QG.entry_call start site s ->FLOOKUP(globals s)Yhq=Some(ValWord ws) ->
w2n ws+640<=w2n addr ->evaluate(site,s)=(r,t) ->memory t addr=memory s addr.
Proof.
intros site C At W Bound Run.
pose proof(YeV9 _ start s ws C At W)as U.
set(off:=if k then 64 else 72);set(v:=if k then 1 else 0).
assert(Shape:site=panLang.Store(Op asm.Add[Var Local(strlit "u");Const(n2w off)])(Const(n2w v)))by(destruct k;reflexivity);rewrite Shape in Run.
assert(Ad:eval s(Op asm.Add[Var Local(strlit "u");Const(n2w off)])=Some(ValWord((ws+n2w 424)+n2w off)%w)).
{ apply(Yae5(strlit "u")_ off s _);[destruct k;reflexivity|exact U]. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Ad in Run;cbn[eval ValWord flatten mem_stores]in Run;unfold mem_store in Run.
destruct(classical_dec _)in Run;[injection Run as<- <-|injection Run as<- <-;reflexivity].
cbn[set_memory memory];rewrite combin.APPLY_UPDATE_THM;destruct(decide _)as[Eq|Ne];[|reflexivity].
exfalso;apply(f_equal w2n)in Eq;assert(S:off<=72)by(destruct k;vm_compute;discriminate);pose proof(w2n_lt addr);rewrite !Yq in Eq by(rewrite ?Yq by lia;lia);lia.
Qed.
End QbBv.

Module QbBw.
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
Import QN QT QJ Qaf QfF QvJ QBT Qrg QdT.
Import alignment.
Import QFq QE4 Ql8 Qpl Qav QyZ QfE Qex QaO QKm Qow QJo Qrg QfF QvJ QG QJ Qax Qbl QQ Qql Qan Qj2 Qcb QcT QjX QmN QCl Qu2 QFv QaY Qbx QU QN QT Qaw Qae QbJ Qay Qab Qa1 Qjp QdE QbV QrZ QaS QfO Ql3 QcY QbN Qaj Qau Qah Qaf Qaa Qag Qbv QaM.
Import Qtf QFf Qcz Qai Qgx Qad ProtectedGlobal Qbk.
Import QJv Qck QB0 QbD.

Import QJZ QHP QGn QGg QJM Qao QaT QFl QJL QdJ QzZ QZ QFw QKo QKn QFO.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QKH QbBv QKO QbBu QbBb QdJ QB0 QIB QGn.
Theorem YfKK {F}(en u:state 64 F):code en=Yi ->
reached QG.entry_call en QB0.scan_body u ->exists buf m,Ya u(strlit "u")buf/\Ya u(strlit "m")m/\w2n m<=16.
Proof.
intros C R;destruct(digits_body_origin false)as(Mark&_&Decls&Parents&_).
destruct(Yf8(Ycuc false)(fun _=>false)(fun f=>bool_decide(f=Y40 false))Decls Parents _ en u _ C
(ltac:(reflexivity):excludes_site(YhU(Ycuc false)(fun _=>false))(fun _=>true)QG.entry_call=true)ltac:(reflexivity)R Mark)
as(p&st&At&_& [Bad|(f&args&ls&rt&Name&Call& (vs&Args&Lookup&_) & ->)]);[discriminate Bad|].
apply bool_decide_spec in Name;subst f.
destruct digit_counts_checked as(All&Root);pose proof(YaT _ _ All QG.entry_call _ _ _ C ltac:(reflexivity)At)as Good.
assert(Count:YeUt args=true).
{ destruct p;cbn[YN]in Call;try contradiction;destruct Call as[-> ->];
change(negb(YeUt args)=false)in Good;now apply negb_false_iff in Good. }
destruct(YeUv st args vs Count Args)as(inp&m&d& -> &Cap).
assert(Fn:FLOOKUP Yi(strlit "digits_divmod")=Some(Yazj,(QB0.scan_body,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite(YP _ _ C _ _ At)in Lookup.
destruct(YeUw _ _ _ _ _ _ _ _ Fn Lookup)as(buf&U&L).
exists buf,m;exact(conj U(conj L Cap)).
Qed.
Local Abbreviation Yw1:=(Yh guestFn_u256_addmod).
Theorem YfKL {F}(start en z:state 64 F)ws a rv:
mapped start ->reached QG.entry_call start Yw1 en ->
FLOOKUP(globals en)Yhq=Some(ValWord ws) ->w2n ws+640<=w2n a ->
evaluate(Yw1,en)=(Some(panSem.Return rv),z) ->memory z a=memory en a.
Proof.
intros M Root W Bound Run;pose proof(path_mapped _ _ _ _ M Root)as Me.
assert(Visit:forall p u,reached Yw1 en p u ->reached QG.entry_call start p u)by(intros;eapply Yn;eassumption).
assert(Workspace:forall p u,reached Yw1 en p u ->FLOOKUP(globals u)Yhq=Some(ValWord ws)).
{ intros p u At;rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _(proj1 Me) (eq_refl:keeps_key Yhq YJ7 Yw1=true)At));exact W. }
assert(Front:YbkB Yw1 en a YeUU).
{ intros f vs pc ls rt Ok Look u t v At Body;apply orb_true_iff in Ok as[P|D].
- apply bool_decide_spec in P;subst f;lookup_merge_table_body Look(Yh guestFn_u256_to_digits).
destruct(YeVB start u ws(proj1 M) (Visit _ _ At) (Workspace _ _ At)ltac:(pose proof(w2n_lt a);lia))as(p&Ptr&Fit).
apply(Yae8 _ _ _ digit_offsets u t p a(Some(panSem.Return v))Ptr);[|exact Body].
intros off K Eq;assert(S:off<=56)by(simpl in K;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt a);lia);lia.
- apply orb_true_iff in D as[D|Trap];[|apply bool_decide_spec in Trap;subst f;lookup_merge_table_body Look(Yh guestFn_trap_with);exact(f_equal(fun mem=>mem a)(Yae4 u t _ Body))].
apply bool_decide_spec in D;subst f;lookup_merge_table_body Look(Yh guestFn_digits_divmod).
destruct(YfKK start u(proj1 M)(Visit _ _ At))as(buf&len&U&_).
destruct(YfKI start u(proj1 M)(Visit _ _ At))as(m&L&Cap&N).
exact(YeUK u t ws buf m a v(path_mapped _ _ _ _ Me At) (Workspace _ _ At)U L N Cap Bound Body). }
refine(YbkD _ en a(proj1 Me)YcSn add_store
(returning_tree YeUU 12)(YcSp _ _ en a(proj1 Me)Front 12)(YcSo _ en a)
_ _ add_body_checked _ _ _(reached_root _ _)Run Logic.I).
intros de dv Check u t r At E Good.
apply orb_true_iff in Check as[One|Zero].
- pose proof(Yc5 _ _ _ _ _(proj1 M) (Visit _ _ At)One)as In;rewrite(high_add_sites true)in In;destruct In as[Eq|[]].
pose proof(Workspace _ _ At)as Wu;pose proof(Visit _ _ At)as Full;rewrite<-Eq in E,Full;exact(YfKJ true start u t ws a r(proj1 M)Full Wu Bound E).
- pose proof(Yc5 _ _ _ _ _(proj1 M) (Visit _ _ At)Zero)as In;rewrite(high_add_sites false)in In;destruct In as[Eq|[]].
pose proof(Workspace _ _ At)as Wu;pose proof(Visit _ _ At)as Full;rewrite<-Eq in E,Full;exact(YfKJ false start u t ws a r(proj1 M)Full Wu Bound E).
Qed.
End QbBw.

Module QbBx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdX QbBd QdJ QDS Qiu Qid Q8H Q4m QlH Qo2 QbBw QbBc.
Definition YfKM f:=YcH f||bool_decide(f=strlit "u256_addmod").
Definition YfKN op:=Yws YfKM 5 op.
Section AddmodDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variables a b:Qas.table_instance.
Let P:=fun x:state 64 F=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start YA s.
Hypothesis Fr:YH ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yhq=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Lemma YfKO site f args:YfKM f=true ->YN site f args ->YcE YA s P site f args.
Proof.
intros Check Here;apply orb_true_iff in Check as[Other|Trap];[exact(YfJX start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M Root Fr site f args Other Here)|].
apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
assert(Fn:FLOOKUP Yi(strlit "u256_addmod")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "b",Comb[One;One;One;One]);(strlit "m",Comb[One;One;One;One])],(Yh guestFn_u256_addmod,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(At:reached YA s(Yh guestFn_u256_addmod)en)by(eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact En]).
assert(We:FLOOKUP(globals en)Yhq=Some(ValWord ws))by(rewrite(proj2(Yak _ _ workspace_table_checked _ _ _ _(YP _ _(proj1 M)_ _ Root) (eq_refl:keeps_key Yhq YJ7 YA=true)At));exact Ws).
assert(Gl:globals z=globals en)by(apply fmap_eq_flookup;intro key;exact(YbG key _(Ybx key 8)(Yh guestFn_u256_addmod)ltac:(vm_compute;reflexivity)en z o C Run)).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
apply(YfJU en z ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b Fr Gl Dom Byte);[|exact(Yil x en ev rec _ _ _ _ _ _ _ _ _ _ _ _ a b eq_refl L)].
intros addr Above;destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
- exact(YfKL start en z ws addr ret M(Yn _ _ _ _ _ _ Root At)We ltac:(lia)Run).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 14) (Yh guestFn_u256_addmod)ltac:(vm_compute;reflexivity)en z _ C Run).
Qed.
Theorem YfKP(t:state 64 F)op:
YfKN op=true ->eval s Yaq=Some(ValWord op) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->P s ->evaluate(YA,s)=(None,t) ->P t.
Proof.
intros Check Fetch Low Gap Live Run;pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply(YdDF s t ev rec op bs pl rows n bo arr tx log builder msg fence first a b Fetch Ms Fr Low Gap Live);[|exact Run].
intros z r Body Good.
unfold YfKN,Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
set(en:=Ya0 s op)in*;assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Run)as Dispatch.
pose proof(YFy _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yk4 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(exact(fun x y=>YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b)).
refine(Yup YA s P Transport _(YoW _ _ P Transport YfKM YfKO Ms 5)Ms leaf Check en r z At _ Body _).
- exact(Yil s en ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live).
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction.
Qed.

End AddmodDispatch.
Example addmod_byte_checked:YfKN(n2w 8)=true.
Proof. vm_compute;reflexivity. Qed.
End QbBx.

Module QbBy.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx.
Definition YfKQ:=YfK8 YfKE 8.
End QbBy.

Module QbBz.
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
Import Qpg ProtectedGlobal QmB Qfw Qa3.
Import Qp5 Qpi Qjr QnG Qot QpZ Qo1 QaN QlX QoD Qav Qrl Qo7 Qrd QrD QrE QrO Qqz Qoc Qax Qbl Qan Qj2 Qcb QjX QmN QG QcT Qaj Qau QbN Qla Qlm QiY Qao Qcv Qcs Qaa QfQ QrR Qkh Qiq QpJ QyX Qph QjW QbJ Qr4 Qah QrV Qw0 QxT QkS QaM QfM Qaf QaX Qbe Qyu Qai QxD QbH Qcz Qde Qcn Qam Qmo Qh2.
Definition YfKR(p:prog 64):=match p with Seq(If(Cmp _(Var Local x)(panLang.Const _))_ _)_=>bool_decide(x=strlit "expand_by")|_=>false end.
Example expansion_external:forallb(YaG YfKR YlV)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_after_entry:forallb(YaG YfKR Yje)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfKS {F}(start u:state 64 F):mapped start ->base_addr start=n2w sourceBase ->
YgD start ->reached QG.entry_call start Yc9 u ->Y8 u.
Proof.
intros M B Saved Site;destruct(YgW _ M B(YgY _(proj1 M)Saved))as(Standalone&Pairs).
refine(YkR YfKR start u Yc9 0 expansion_external expansion_after_entry eq_refl eq_refl _ _ _ M B Standalone Pairs eq_refl Site(N.le_0_l _)).
- vm_compute;reflexivity.
- destruct tag;reflexivity.
- intros tag tail;destruct tag;reflexivity.
Qed.
End QbBz.

Module Qx6.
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
Import Qpe Qdy QLa Qcv QK5 QpJ Qxp QLT QmA Qao Qph Qky QLN QaD QY Q8x QbD Qam Qcx Qak Qax QbBz QsU QOU Qh2 QbU QG.
Definition YfKT f:=negb(bool_decide(f=strlit "extend_memory")).
Definition YfKU:=excludes_site YfKR YfKT.
Definition YfKV d:=Ydr YdHo(fst d) ||YaG YfKR YfKT d.
Example expansion_owners_checked:forallb YfKV(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YfKW b:=exists f ps sh,List.In f YdHo/\FLOOKUP Yi f=Some(ps,(b,sh)).
Lemma YfKX(fs:list(funname*(list(varname*shape)*(prog 64*shape))))f ps b sh:
forallb YfKV fs=true ->FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->
Ydr YdHo f=false ->YfKT f=true ->YfKU b=true.
Proof.
intros Checked D Root Allowed;rewrite FLOOKUP_FUPDATE_LIST in D.
destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate];injection D as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in Checked;specialize(Checked _ V).
unfold YfKV,YaG in Checked;cbn[fst snd]in Checked;rewrite Root,Allowed in Checked;exact Checked.
Qed.
Local Opaque guestAst.
Lemma YfKY {F}(s:state 64 F)f args b ls rt:
code s=Yi ->QJ.entry_call s f args b ls rt ->YfKT f=true ->
YfKU b=true \/YfKW b.
Proof.
intros C(vs&_&L&_)Allowed;unfold lookup_code in L;rewrite C in L.
destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as ->_ _|discriminate L].
destruct(Ydr YdHo f)eqn:Root;[right;exists f,ps,sh;split;[now apply Ymc|exact D]|left].
exact(YfKX(functions guestAst)f ps b sh expansion_owners_checked D Root Allowed).
Qed.
Lemma YfKZ {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->
YfKU p=true ->YfKU q=true \/YfKW q.
Proof.
intros C Edge;destruct Edge;unfold YfKU;cbn[excludes_site];intros Q;apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(YfKY _ _ _ _ _ _ C H);destruct kind as[[dst[hd|]]|];try exact Q;destruct hd as[k[sh z]];apply andb_true_iff in Q;tauto.
- apply(YfKY _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem YrP {F}(start u:state 64 F):code start=Yi ->
reached QG.entry_call start Yc9 u ->YdHJ u.
Proof.
intros C Hit.
assert(Paths:forall p s,reached QG.entry_call start p s ->
YfKU p=true \/exists body en,YfKW body/\reached QG.entry_call start body en/\reached body en p s).
{ intros p s Site;induction Site as[|p s q t Site[Outside|(b&en&Price&At&Path)]Edge];[left;reflexivity| |].
- destruct(YfKZ _ _ _ _(YP _ _ C _ _ Site)Edge Outside)as[H|H];[now left|right;exists q,t;split;[exact H|split;[eapply reached_child;eassumption|apply reached_root]]].
- right;exists b,en;split;[exact Price|split;[exact At|eapply reached_child;eassumption]]. }
destruct(Paths _ _ Hit)as[Bad|(b&en& (f&ps&sh&In&Fn) &At&Path)];[discriminate Bad|].
exact(YdHu f ps b sh en u In Fn(YP _ _ C _ _ At)Path).
Qed.
End Qx6.

Module QbC0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdX QbBd QdJ QDS Qiu Qid Q8H Q4m QlH Qo2.
Import asm.
Import QbBs.
Lemma YfKa {F}(s t:state 64 F)r:
Ya s(strlit "expand_by")(n2w 0) ->evaluate(Yh guestFn_extend_memory,s)=(r,t) ->
Yl t=Yl s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[Yh guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold Ya in Zero;rewrite Zero in Run;change(word_cmp Equal(n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;reflexivity.
Qed.
Definition YfKb f:=YfKA f||bool_decide(f=strlit "extend_memory").


Section MemoryDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Variables a b:Qas.table_instance.
Let P:=fun x:state 64 F=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start YA s.
Hypothesis Fr:YH ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yhq=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Grow:forall u z r,reached YA s(Yh guestFn_extend_memory)u ->
~Ya u(strlit "expand_by")(n2w 0) ->P u ->evaluate(Yh guestFn_extend_memory,u)=(r,z) ->Yaf r ->P z.





End MemoryDispatch.
End QbC0.

Module QbC1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdX QbBd QdJ QDS Qiu Qid Q8H Q4m QlH Qo2.
Import asm.
Import QbBs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QdH Qad5 QdX Qcg.

Import QbC0 QbM Qav Qk4 Qbz QbBs Qo2 Q4m QDS Qid.


Section GrowingDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start YA s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yhq=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Geometry:forall u,reached YA s(Yh guestFn_extend_memory)u ->
~Ya u(strlit "expand_by")(n2w 0) ->P u ->
Y8 u/\Qk4.child_arena u rec/\Yad u ev/\
exists amount,Ya u(strlit "expand_by")amount/\w2n(Yaa(memory u)ev 32)+w2n amount+1024<dimword 64.





End GrowingDispatch.
End QbC1.

Module QbC2.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz.
Definition YfKc:=YfK8 YfKQ 81.
End QbC2.

Module QyK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import Qbg Qag QcD QdP Qbw QDT Qbq QaU Qbh Qa8 Qao Qab Qaf Qe2.
Definition Yj3 special allow:=YeR(fun p=>special p||arithmetic_read_only(arithmetic_reader 5)p)(YEy allow).
Local Opaque arithmetic_reader arithmetic_read_only YeR Yi guestAst evaluate.
Section effect_proof.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Variable transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Variable allow:funname->bool.
Hypothesis calls:forall site f args,allow f=true ->YN site f args ->YcE root start P site f args.
Hypothesis mapped_start:mapped start.
Variable special:prog 64->bool.
Hypothesis special_sound:forall p,special p=true ->YdW root start P p.
Lemma YAa p:Yj3 special allow p=true ->YdW root start P p.
Proof using Type*.
intro Check;set(Lift:=fun x:state 64 F=>exists u,P u/\memaddrs u=memaddrs start/\be u=be start/\Yy x=Yy u).
assert(Same:forall x y:state 64 F,Yy y=Yy x ->Lift x ->Lift y).
{ intros x y E(u&Pu&Du&Bu&Eq);exists u;split;[exact Pu|split;[exact Du|split;[exact Bu|exact(eq_trans E Eq)]]]. }
assert(Get:forall x:state 64 F,memaddrs x=memaddrs start ->be x=be start ->Lift x ->P x).
{ intros x D B(u&Pu&Du&Bu&Eq);eapply transfer;[exact Eq|exact(eq_trans D(eq_sym Du))|exact(eq_trans B(eq_sym Bu))|exact Pu]. }
assert(Run:forall q x r t,reached root start q x ->evaluate(q,x)=(r,t) ->memaddrs t=memaddrs start/\be t=be start).
{ intros q x r t At E;pose proof(path_mapped root start q x mapped_start At)as M;pose proof(YQ q x t r E M)as Mt;split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At). }
assert(H:YdW root start Lift p).
{ refine(Yyl root start Lift Same _ _ _ _ p Check).
- intros q Pass x r t At L E Flow;apply orb_true_iff in Pass as[Special|Pass].
+destruct(Run q x r t At E)as(D&B);exists t;refine(conj _(conj D(conj B eq_refl))).
apply(special_sound q Special x r t At);[apply Get;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]|exact E|exact Flow].
+apply(Same x t);[exact(Ydk _(YbQ 5)q Pass x t r(YP _ _(proj1 mapped_start)_ _ At)E)|exact L].
- intros site f args Allowed Here x b ls rt r t At L Enter E Flow.
pose proof(path_mapped _ _ _ _ mapped_start At)as Mx.
apply orb_true_iff in Allowed as[Read|Write].
+destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look.
apply(Same x t);[exact(YbQ 5 f Read vs b ls rt Look(set_locals ls(dec_clock x))t r(proj1 Mx)E)|exact L].
+assert(Px:P x)by(apply Get;[rewrite(proj2 Mx),(proj2 mapped_start);reflexivity|exact(reached_byte_order _ _ _ _ At)|exact L]).
pose proof(calls site f args Write Here x b ls rt r t At Px Enter E Flow)as Pt.
exists t;split;[exact Pt|]. pose proof(YQ _ _ _ _ E(Mx:mapped(set_locals ls(dec_clock x))))as Mt.
split;[rewrite(proj2 Mt),(proj2 mapped_start);reflexivity|split;[rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))));exact(reached_byte_order _ _ _ _ At)|reflexivity]]. }
intros x r t At Px E Flow;destruct(Run p x r t At E)as(D&B);apply(Get t D B).
apply(H x r t At);[exists x;split;[exact Px|split;[rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity|split;[exact(reached_byte_order _ _ _ _ At)|reflexivity]]]|exact E|exact Flow].
Qed.
End effect_proof.
End QyK.

Module QbC3.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx Qh2 Qak QZ QjD QUx Qax QbU Qi3 Qao QdX QdH Qd4 QdL Qbz.
Definition output_body(revert:bool):=Yh(if revert then guestFn_op_revert else guestFn_op_return).
Definition YfKd(a:exp 64):=match a with Op asm.Add[Var Global k;panLang.Const w]=>bool_decide(k=strlit "ev")&&
(bool_decide(w=n2w 104)||bool_decide(w=n2w 120)||bool_decide(w=n2w 128))|_=>false end.
Definition YfKe(p:prog 64):=match p with Store a _=>YfKd a|_=>false end.
Definition YfKf:=Eval vm_compute in grow_preparation 12(source_callees(output_body false)++source_callees(output_body true)).
Definition YfKg:=Ydr YfKf.
Example output_helpers_closed:forallb(YaG YfKe YfKg)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example output_scalar_scope revert:scalar_store_scope YfKe YfKg FEMPTY(output_body revert)=true.
Proof. destruct revert;vm_compute;reflexivity. Qed.
Lemma YfKh a:YfKd a=true ->exists i,(i=104 \/i=120 \/i=128) /\a=Yfn(strlit "ev")i.
Proof.
intro Q;unfold YfKd in Q;repeat first[discriminate Q|match type of Q with context[match ?x with _=>_ end]=>destruct x end].
apply andb_true_iff in Q as(K&W);apply bool_decide_spec in K;subst.
apply orb_true_iff in W as[W|W];[apply orb_true_iff in W as[W|W]|];apply bool_decide_spec in W;subst;[exists 104|exists 120|exists 128];split;[tauto|reflexivity|tauto|reflexivity|tauto|reflexivity].
Qed.
End QbC3.

Module QiR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdX QbBd QdJ QDS Qiu Qid Q8H Q4m QlH Qo2.
Import asm.
Import QbBs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QdH Qad5 QdX Qcg.

Import QbC0 QbM Qav Qk4 Qbz QbBs Qo2 Q4m QDS Qid QbC1 QyK QbC3.
Definition YfKi(rev:bool):=if rev then strlit "op_revert" else strlit "op_return".
Definition YKQ(rev:bool):N:=if rev then 253 else 243.
Definition output_callee rev f:=bool_decide(f=YfKi rev).
Example output_code rev:FLOOKUP Yi(YfKi rev)=Some([],(output_body rev,One)).
Proof. destruct rev;vm_compute;reflexivity. Qed.




Section OutputDispatch.
Context {F:Type}.
Variables start s:state 64 F.
Variables ev rec bs pl rows n bo arr tx log:word 64.
Variable builder:Qar.builder_region.
Variables msg fence first:word 64.
Let P:=fun x:state 64 F=>exists a b,YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Hypothesis M:mapped start.
Hypothesis Root:reached QG.entry_call start YA s.
Hypothesis Fr:YH ev.
Hypothesis Gap:w2n rec+104<=w2n ev.
Variable ws:word 64.
Hypothesis Ws:FLOOKUP(globals s)Yhq=Some(ValWord ws).
Hypothesis Fit:w2n ws+640<=w2n bs.

Hypothesis Geometry:forall u,reached YA s(Yh guestFn_extend_memory)u ->
~Ya u(strlit "expand_by")(n2w 0) ->P u ->
Y8 u/\Qk4.child_arena u rec/\Yad u ev/\
exists amount,Ya u(strlit "expand_by")amount/\w2n(Yaa(memory u)ev 32)+w2n amount+1024<dimword 64.
Section HandlerCalls.
Hypothesis HandlerCalls:forall st g argv,YfKb g=true ->YN st g argv ->YcE YA s P st g argv.




End HandlerCalls.




End OutputDispatch.
End QiR.

Module QbC4.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Definition YfKj(byte:N) {F}(start:state 64 F):=forall s u ev rec bs pl rows n bo arr tx log builder msg fence first a b scratch,
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w byte)) ->
reached YA s Yc9 u ->~Ya u(strlit "expand_by")(n2w 0) ->
YgT u ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
FLOOKUP(globals u)(strlit "scratch_ptr")=Some(ValWord scratch) ->
Yad u ev/\w2n scratch<=w2n rec.








Local Opaque YfK7 YfKj YfKc.
End QbC4.

Module QbC5.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU QEa Qao Qbw QAh QFc QLf QHR Qh2 Q39.

Import QOU.

Import QbC0 Qk3 QbM Qpa Q7E QM7 Qar1 Qar2 Qar3.
Theorem YfKk {F}(v out:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b amount val:
mapped v ->YH ev ->Y8 v ->
Yad v ev ->Ya v(strlit "expand_by")amount ->
w2n(Yaa(memory v)ev 32)+w2n amount+1024<dimword 64 ->
YgT v ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
evaluate(Yc9,v)=(Some(panSem.Return val),out) ->
YgT out ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Mv Ev Arena(fp&Fp&Floor&Length&Cap)Sz Safe(Stack&Driver)Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- exact(Yil v out ev rec bs pl rows n bo arr tx log builder msg fence first a b(YfKa v out _ Sz Expand) (conj Stack Driver)).
- pose proof Stack as(Active&_&_&_&_&_&f&sp&_&_&_&_&_&_&_&Sp&Fp' &Floor' &Ord&Below).
rewrite Fp in Fp';injection Fp' as<-.
apply(Ye3z v out ev rec bs pl rows n bo arr tx log builder msg fence first a b Ev(expansion_arenas v out val Mv Arena Expand)).
+intros key Key;exact(YdGz v out key val Key(proj1 Mv)Expand).
+exact(proj1(evaluate_invariants _ _ _ _ Expand)).
+exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Expand)))).
+set(base:=Yaa(memory v)ev 24)in*;set(len:=Yaa(memory v)ev 32)in*;set(cap:=Yaa(memory v)ev 40)in*.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybp).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybp).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybp).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
*exact(Ye41 v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Active B L C Sz' NZ Floor Within ltac:(lia)Expand).
*exact(Ye44 v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand).
+exact(conj Stack Driver).
Qed.
End QbC5.

Module QbC6.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU QEa Qao Qbw QAh QFc QLf QHR Qh2 Q39.

Import QOU.

Import QbC0 Qk3 QbM Qpa Q7E QM7 Qar1 Qar2 Qar3 Qd8 Qd4 Qar4 QbBz Qx6.
Theorem YfKl input ctxt s0 k v out ev amount rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->reached QG.entry_call start Yc9 v ->
YH ev ->YF v ev ->Ygq v ev ->Yad v ev ->
Ya v(strlit "expand_by")amount ->evaluate(Yc9,v)=(Some(panSem.Return rv),out) ->Yad out ev.
Proof.
intros D start Pairs Hit Ev Active Stack Buf Sz Expand.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(Qaj.YR _ _ _ D)]).
pose proof(path_mapped _ _ _ _ M Hit)as Mv.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(Yen v out ev);[|exact Buf].
pose proof(YfKa v out _ Sz Expand)as E;change(Yy(Yl out)=Yy(Yl v));now rewrite E.
- pose proof(YfKS start v M(Yae _ _ _ D)Pairs Hit)as Arena.
destruct(YrP start v(proj1 M)Hit)as(d&Arg&Small);unfold Ya in Arg;rewrite Sz in Arg;injection Arg as<-.
pose proof Buf as(fp&Fp&Floor&Length&Cap).
destruct Stack as(b&h&c&f&sp&_&_&_&_&_&_&_&Sp&Fp' &Floor' &Ord&Below).
rewrite Fp in Fp';injection Fp' as<-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(Yaa(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=Yaa(memory v)ev 24)in*;set(len:=Yaa(memory v)ev 32)in*;set(cap:=Yaa(memory v)ev 40)in*.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybp).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybp).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybp).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
+exact(Ye47 v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)rv Mv Ev Active Arena B L C Sz' NZ Floor Within ltac:(lia)Expand Buf).
+exact(Ye48 v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp rv Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Buf).
Qed.
End QbC6.

Module QbC7.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QyK QlH QbBs Qpm Qd8 QbC6 QDx QbC3.
Definition YfKm f:=YcH f||bool_decide(f=strlit "trap_with") ||bool_decide(f=strlit "extend_memory").




Section Handler.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:YgD start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start YA s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qar.builder_region.
Variables a b:Qas.table_instance.
Hypothesis Fr:YH ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yad x ev.
Lemma YfKn x y:Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y.
Proof. intros E A B(L&Buf);split;[exact(YdDD x y ev rec bs pl rows n bo arr tx log builder msg fence first a b E A B L)|exact(Yen x y ev E Buf)]. Qed.
Lemma YfKo site f args:YcH f=true ->YN site f args ->YcE YA s P site f args.
Proof.
intros Check Here x p ls rt o z Visit(Live&Buf)En Run Good.
split;[exact(YfJX start s ev rec bs pl rows n bo arr tx log builder msg fence first a b M At Fr site f args Check Here x p ls rt o z Visit Live En Run Good)|].
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M At)Visit)as Mx.
destruct(proj1 Live)as(Ex&_&_&St).
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(Yddj x z f args p ls rt ev o Slot Mx Ex En Run Buf).
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
exact(Yddk(set_locals ls(dec_clock x))z ev o Mx Fr Ex Run Good Buf).
- apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)En)as(-> &Width).
exact(Yddl(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Run Good Buf).
Qed.
Lemma YfKp site f args:YfKm f=true ->YN site f args ->YcE YA s P site f args.
Proof.
intros Check Here;unfold YfKm in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Stack|Trap]|Grow];[exact(YfKo site f args Stack Here)| |].
- apply bool_decide_spec in Trap;subst f;intros x p ls rt o z Visit Live En Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At Visit))as C.
pose proof En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C YMR Found)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
+exact(YOS _ _ _ Run).
+change(tag=strlit "EvmErr")in Good;subst tag.
exact(Yke _(YjP 1) (Yh guestFn_trap_with)ltac:(vm_compute;reflexivity) (set_locals ls(dec_clock x))z _ C Run).
- apply bool_decide_spec in Grow;subst f;intros x p ls rt o z Visit(Live&Buf)En Run Good.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ At Visit))as C.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u)by(eapply reached_child;[exact(Yn _ _ _ _ _ _ At Visit)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact En).
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
+pose proof(YfKS start u M(Yae _ _ _ D)Pairs Hit)as Arena.
destruct(YrP start u(proj1 M)Hit)as(amount&Arg&Small).
split.
*apply(YfKk u z ev rec bs pl rows n bo arr tx log builder msg fence first a b amount rv(path_mapped _ _ _ _ M Hit)Fr Arena Buf Arg);[|exact(Yil x u ev rec bs pl rows n bo arr tx log builder msg fence first a b eq_refl Live)|exact Run].
destruct Arena as(h&fp&sp& (_&Fp&Sp) &_&_&_&Ord&Bound&_).
change(Yad u ev)in Buf;destruct Buf as(f&Fp' &Floor&Len&Cap);rewrite Fp in Fp';injection Fp' as<-.
change(w2n sp<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia.
*destruct(proj1 Live)as(Ex&_&_&St);exact(YfKl input ctxt s0 k u z ev amount rv D Pairs Hit Fr Ex St Buf Arg Run).
+change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _ C Run).
Qed.
End Handler.
End QbC7.

Module QbC8.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx Qh2 Qak QZ QjD QUx Qax QbU Qi3 Qao QdX QdH Qd4 QdL Qbz Qd8 QbM QbC3.
Lemma YfKq {F}(en s t:state 64 F)revert ev i rhs r:
mapped en ->YH ev ->YF s ev ->(i=104 \/i=120 \/i=128) ->
reached(output_body revert)en(Store(Yfn(strlit "ev")i)rhs)s ->
evaluate(Store(Yfn(strlit "ev")i)rhs,s)=(r,t) ->
globals t=globals s/\forall x,Ylw(w2n(ev+n2w i)%w)8 x ->memory t x=memory s x.
Proof.
intros M Fr Ev Off At Run.
assert(Slot:YfKd(Yfn(strlit "ev")i)=true)by(destruct Off as[->|[->| ->]];reflexivity).
assert(Room:w2n ev+280<dimword 64)by(destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top;change(dimword 64)with 18446744073709551616;lia).
assert(I:i+8<=280)by intuition lia.
assert(Width:forall v,eval s rhs=Some v ->8*N.of_nat(List.length(flatten v))<=8).
{ intros v V;destruct(YKg YfKe YfKg output_helpers_closed(output_body revert)FEMPTY(output_scalar_scope revert)en s _ rhs(proj1 M)
ltac:(intros k sh Bad;discriminate Bad)At Slot v V)as(w& ->);cbn;lia. }
exact(YLh _ _ s t r(ev+n2w i)%w 8(Ydx s _ ev i Ev)ltac:(rewrite Yq by lia;lia)Width Run).
Qed.
End QbC8.

Module QbC9.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 QaU Qbw Qao.
Import Qbq QbC7 Qbc Qd8 Qd4 ProtectedGlobal QdH Qbg QaG Qo2 QcK QfU.
Import Ql4 QhP QnA.
Theorem YfKr {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b start size:
YH ev ->w2n(Yaa(memory s)ev 24)<=start ->start+size<=w2n(Yaa(memory s)ev 24)+w2n(Yaa(memory s)ev 32) ->
YN0 s t start size ->memaddrs t=memaddrs s ->be t=be s ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->Yad s ev ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yad t ev.
Proof.
intros Fr From To(G&W)D Byte(Stack&Driver)Buf.
pose proof Buf as(fp&Fp&Floor&Length&Cap).
pose proof Stack as(Ev&Cur&Empty&base&height&cap&other&sp&B&H&C&Rest).
destruct Rest as(Sz&CapS&Bot&Fit&Sp&Fp' &Floor' &Ord&Below);rewrite Fp in Fp';injection Fp' as<-.
set(mem:=Yaa(memory s)ev 24)in*;set(len:=Yaa(memory s)ev 32)in*.
assert(Field:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i I;unfold Yj;apply W;right;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[split|].
- split;[unfold YF;now rewrite G|split;[now rewrite G|split;[unfold Ybh in*;now rewrite G|]]].
exists base,height,cap,fp,sp;rewrite !Field by lia;rewrite G;auto 12.
- apply(YyL s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Driver).
+intros;now rewrite G.
+exact D.
+exact Byte.
+intros x X;apply W;left;lia.
+intros i I;apply Field;cbn in I;intuition lia.
- apply(YiL s t ev);[now rewrite G|intros i I;apply Field;unfold YmJ in I;lia|exact Buf].
Qed.
End QbC9.

Module QbCA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import Qbx QjD Qax Qmd Qbl Qtb Qadt QXn QOU Qrc.
Import alist.
Import QqJ Qnf QqS QoO QlI QJ QbX QZ Qox Qsi QAm QDM Qbu Qadv QB3 QD3 QkY Qti Q5Q QoS QeV Qbl QnL Qbg Qax Qah Qdv Qhw Qc0 Qbn QaF Q4w Qi3 QbU QhR.
Definition wide_body:=Yh guestFn_op_mstore.
Definition wide_args:=[Var Local(strlit "value");Op asm.Add[Ygk 24;Var Local(strlit "s")]]:list(exp 64).
Definition YfKs:=panLang.Call(Some(None,None))(strlit "u256_to_be32")wide_args.
Definition YfKt(p:prog 64):=match p with panLang.Call _ f _=>bool_decide(f=strlit "u256_to_be32")|_=>false end.
Definition YfKu:=Eval vm_compute in grow_preparation 16(map strlit["stack_pop";"charge_with_memory";"sat_word";"pc_add";"u256_to_be32"]).
Definition YfKv:=Ydr YfKu.
Example YfKw:forallb(YaG YfKt YfKv)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example wide_callees:YfKv(strlit "stack_pop")=true/\YfKv(strlit "charge_with_memory")=true/\YfKv(strlit "sat_word")=true/\YfKv(strlit "pc_add")=true/\YfKv(strlit "u256_to_be32")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfKx {F}(s:state 64 F)f args body ls rt q u:code s=Yi ->entry_call s f args body ls rt ->YfKv f=true ->
YfKt q=true ->reached body(set_locals ls(dec_clock s))q u ->False.
Proof.
intros C E A Mq R;pose proof(Yeq YfKt YfKv YfKw s f args body ls rt C E A)as X.
pose proof(YaT YfKt YfKv YfKw body(set_locals ls(dec_clock s))q u C X R)as B.
congruence.
Qed.
Lemma YfKy {F}(s:state 64 F)k sh f args q tg u:code s=Yi ->YfKv f=true ->YfKt tg=true ->
reached(DecCall k sh f args q)s tg u ->
exists val z body ls rt,entry_call s f args body ls rt/\evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\
shape_of val=sh/\reached q(set_var k val(set_locals(locals s)z))tg u.
Proof.
intros C A Mq R;destruct(Ya2 _ _ _ _ R)as[(Eq&_)|(p&st&Step&More)].
{ rewrite<-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;match goal with H:entry_call _ _ _ _ _ _|- _=>exact(YfKx _ _ _ _ _ _ _ _ C H A Mq More)end.
- do 5 eexists;split;[eassumption|split;[eassumption|split;[first[eassumption|reflexivity]|exact More]]].
Qed.
Lemma YfKz {F}(s:state 64 F)f args q tg u:code s=Yi ->YfKv f=true ->bool_decide(f=strlit "u256_to_be32")=false ->YfKt tg=true ->
reached(Seq(panLang.Call(Some(None,None))f args)q)s tg u ->
exists t',evaluate(panLang.Call(Some(None,None))f args,s)=(None,t') /\reached q t' tg u.
Proof.
intros C A N Mq R;destruct(Ya2 _ _ _ _ R)as[(Eq&_)|(p&st&Step&More)].
{ rewrite<-Eq in Mq;discriminate Mq. }
inversion Step;subst.
- exfalso;destruct(Ya2 _ _ _ _ More)as[(Eq&_)|(p' &st' &Step' &More')].
{ rewrite<-Eq in Mq;change(bool_decide(f=strlit "u256_to_be32")=true)in Mq;congruence. }
inversion Step';subst;match goal with H:entry_call _ _ _ _ _ _|- _=>exact(YfKx _ _ _ _ _ _ _ _ C H A Mq More')end.
- exists st;split;assumption.
Qed.
Lemma YfL0 {F}(s t:state 64 F)tg:code s=Yi ->YfKt tg=true ->reached YfKs s tg t ->tg=YfKs/\t=s.
Proof.
intros C Mark R;destruct(Ya2 _ _ _ _ R)as[(<- & <-)|(p&u&Edge&More)];[auto|].
unfold YfKs in Edge;inversion Edge;subst;exfalso;eapply YfKx;[exact C|eassumption|vm_compute;reflexivity|exact Mark|exact More].
Qed.
End QbCA.

Module QbCB.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 Qs4 QoS QnL QeY QGw.
Lemma YfL1 {F}(s t:state 64 F)off size rv:
mapped s ->Ya s(strlit "s")off ->Ya s(strlit "n")size ->
dimword 64<=w2n off+w2n size ->evaluate(YRE,s)=(Some(panSem.Return rv),t) ->
rv=panSem.RStruct[ValWord YjY;ValWord(n2w 0)].
Proof.
intros M Off Size Over Run.
unfold YRE,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YaL4 entry mid off out eq_refl Body)as(endpoint& -> &Min).
assert(Max:endpoint=YjY).
{ destruct(decide(endpoint=YjY))as[Yes|No];[exact Yes|].
destruct(Y9T entry mid off size(ValWord endpoint)eq_refl eq_refl Body ltac:(intro H;injection H as H;contradiction))as(w&Eq&Sum).
pose proof(w2n_lt w);lia. }
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:Ya u(strlit "endp")endpoint)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const YjY))=Some(ValWord(if bool_decide(endpoint=YjY)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
assert(Test:bool_decide(endpoint=YjY)=true)by(now apply bool_decide_spec).
rewrite Test in G;pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Early.
change(Some(panSem.RStruct[ValWord YjY;ValWord(n2w 0)])=Some rv)in Early;now injection Early.
Qed.
Local Opaque YRE.
Lemma YfL2 {F}(s t:state 64 F)a b c d h i j k rv:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
dimword 64<=w2n(Yhy a b c d)+w2n(Yhy h i j k) ->
evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return rv),t) ->
rv=panSem.RStruct[ValWord YjY;ValWord(n2w 0)].
Proof.
intros M Start Size Over E;destruct(decide(Yi6 h i j k=YI1))as[Z|NZ].
{ injection Z as -> -> -> ->;change(w2n(Yhy(n2w 0)(n2w 0)(n2w 0)(n2w 0)))with 0 in Over;pose proof(w2n_lt(Yhy a b c d));lia. }
unfold Yh in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(YdIs s t(strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(Yh guestFn_u256_is_zero)q(Yi6 h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity)eq_refl ltac:(intros en mid out A;exact(YaSi en mid h i j k out A NZ))E)as(u&z&Mu&Du&Lu&Guard)end.
assert(Z:Ya u(strlit "z")(n2w 0))by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(Yi6 a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(YdIt _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v&last&Mv&Dv&Lv&Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(Yi6 h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(YdIt _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w&final&Mw&Dw&Lw&Run).
apply(YfL1 w final(Yhy a b c d)(Yhy h i j k)rv Mw);try assumption.
- unfold Ya;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
- unfold Ya;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End QbCB.

Module QbCC.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import Qs4 Qady Qdt Qay QzH Qii Qac Qbg Qag QbCB Qti Qadl Qr5.
Lemma YfL3 {F}(s t:state 64 F)q rv a b c d h i j k:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
dimword 64<=w2n(Yhy a b c d)+w2n(Yhy h i j k) ->
evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->
exists f dl(mid last:state 64 F),mapped mid/\Yy mid=Yy s/\
locals mid=locals s|+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last/\globals t=globals last/\
f=YjY/\dl=n2w 0.
Proof.
intros M Sa Sz Over Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yg9);(strlit "size",Yg9)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Well in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(V:val=panSem.RStruct[ValWord YjY;ValWord(n2w 0)])by(exact(YfL2 entry z a b c d h i j k val M eq_refl eq_refl Over Body));subst val.
pose proof(Ydk _(YbQ 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists YjY,(n2w 0),mid,u end.
split;[exact(YQ _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;reflexivity]]]]]].
Qed.
Theorem YfL4 {F}(s t:state 64 F)ev base a b c d h i j k rv:
mapped s ->YF s ev ->Ya s(strlit "base")base ->
FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
dimword 64<=w2n(Yhy a b c d)+w2n(Yhy h i j k) ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
globals t=globals s/\forall addr,addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr.
Proof.
intros M Ev Bs Sa Sz Over Run;unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(YfL3 s t _ rv a b c d h i j k M Sa Sz Over Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Max& ->).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&val&z&u&Args&Look&Add&Tail2&Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as<-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
 
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yql _ _ _ _ _ _ Tail2)as(vs2&pc2&ls2&sh2&v2&z2&Ar2&Lr2&Cr2&Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord YjY))as[->|NE];[eexists;reflexivity|].
destruct(Y9T aen z base f val Ha Hb Add NE)as(sum& -> &_);eexists;reflexivity. }
destruct Vw as(tot& ->);injection Ar2 as<-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_&&_)%bool in Lr2;[injection Lr2 as<- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(Ydk _(YbQ 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
destruct(YJV gen z2 ev v2 EvG Cr2)as(Gz2&Mz2).
 
destruct(Yql _ _ _ _ _ _ Tail3)as(vs3&pc3&ls3&sh3&v3&z3&Ar3&Lr3&Cr3&Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as<-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_&&_)%bool in Lr3;[injection Lr3 as<- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
assert(Zero:Ya een(strlit "expand_by")(n2w 0))by reflexivity.
pose proof(YdGL een z3 v3 Zero Cr3)as Frame.
destruct(YdJE _ _ _ _ Tail4)as(Mt&Gt).
split.
- rewrite Gtl,Elast;change(globals u=globals s);rewrite Gt;change(globals z3=globals s);rewrite(f_equal(@globals 64 F)Frame:globals z3=globals z2),Gz2;exact Ggen.
- intros addr A B;rewrite Mtl,Elast;change(memory u addr=memory s addr);rewrite Mt;change(memory z3 addr=memory s addr);rewrite(f_equal(@memory 64 F)Frame:memory z3=memory z2),Mz2 by assumption;now rewrite<-Mgen.
Qed.
End QbCC.

Module QbCD.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QdH QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QdX QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU Qk5 QaN Qbr QkG QEN QbU Qpa QEa Qao Qbw QAh QFc QLf QHR QM7 Qh2 Q39.

Import Qbx QjD Qax Qmd Qbl Qtb Qadt QXn QOU Qrc.
Import alist.
Import QqJ Qnf QqS QoO QlI QJ QbX QZ Qox Qsi QAm QDM Qbu Qadv QB3 QD3 QkY Qti Q5Q QoS QeV Qbl QnL Qbg Qax Qah Qdv Qhw Qc0 Qbn QaF Qbf QhL QeY Q4w QarD QbCA.
Definition YfL5:=match wide_body with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfL6:=match YfL5 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfL7:=match YfL6 with Seq _ q=>q|_=>panLang.Skip end.
Definition YfL8:=match YfL6 with Seq c _=>c|_=>panLang.Skip end.
Definition YfL9:=match YfL7 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfLA:=match YfL9 with Seq _ b=>b|_=>panLang.Skip end.
Example wide_shape:
wide_body=DecCall(strlit "start")quad(strlit "stack_pop")[]YfL5/\
YfL5=DecCall(strlit "value")quad(strlit "stack_pop")[]YfL6/\
YfL6=Seq YfL8 YfL7/\
YfL8=panLang.Call(Some(None,None))(strlit "charge_with_memory")[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(n2w 32);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]] /\
YfL7=DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]YfL9/\
YfL9=Seq YfKs YfLA/\
YfLA=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 1)])(panLang.Return(panLang.Const(n2w 0))).
Proof. vm_compute;repeat split;reflexivity. Qed.

Import Qafw.
Local Opaque evaluate Yi guestAst.
Import QbCC Qbz.
Theorem YfLB {F}(P:word 64->Prop)(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YH ev ->YF e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(Yi6 a b c d)),z) ->w2n(Yhy a b c d)+32<=w2n cur \/ (w2n(Yhy a b c d)+32<=dimword 64+w2n(Yaa(memory e)ev 40) /\ P(Yhy a b c d)))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached wide_body e tg u ->YfKt tg=true ->
tg=YfKs/\exists len offset,Yj u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\(w2n offset+32<=w2n len \/ (heapEnd<=w2n offset/\ w2n offset+32<=dimword 64+w2n(Yaa(memory u)ev 40) /\P offset)).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(Yj e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(Ytu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
destruct wide_shape as(B0&B1&B2&Bc&B3&B4&B5).
destruct wide_callees as(Mp&Mc&Msw&Mpc&_).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Yg9)))by(vm_compute;reflexivity).
 
rewrite B0 in R.
destruct(YfKy e _ _ _ _ _ _ u C Mp Mq R)as(v1&z1&b1&ls1&rt1&E1&Run1&Sh1&R1).
rewrite(entry_body e _ _ _ _ _ _ _ _ C E1 FSP)in Run1.
assert(M1:mapped(set_locals ls1(dec_clock e)))by exact M.
destruct(YEq(set_locals ls1(dec_clock e))z1 ev sp0 v1 Ev
(YeI _ ev 16 sp0 Ev(Ycf _ ev 16 M1 Fr ltac:(lia)eq_refl)S16)Run1)as(G1&C16&Mem1).
set(e1:=set_var(strlit "start")v1(set_locals(locals e)z1))in R1.
assert(Me1:mapped e1)by exact(YQ _ _ _ _ Run1 M1).
assert(Ge1:globals e1=globals e)by exact G1.
assert(Ke1:forall o,o<280 ->o<>16 ->memory e1(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;exact(Mem1 _(Off o 16 Ho ltac:(lia)N)). }
 
rewrite B1 in R1.
assert(C1:code e1=Yi)by exact(proj1 Me1).
destruct(YfKy e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2&z2&b2&ls2&rt2&E2&Run2&Sh2&R2).
rewrite(entry_body e1 _ _ _ _ _ _ _ _ C1 E2 FSP)in Run2.
assert(Ev1:FLOOKUP(globals e1)(strlit "ev")=Some(ValWord ev))by(rewrite Ge1;exact Ev).
assert(M2:mapped(set_locals ls2(dec_clock e1)))by exact Me1.
destruct(YEq(set_locals ls2(dec_clock e1))z2 ev(sp0-n2w 1)%w v2 Ev1
(YeI _ ev 16 _ Ev1(Ycf _ ev 16 M2 Fr ltac:(lia)eq_refl)C16)Run2)as(G2&_&Mem2).
set(e2:=set_var(strlit "value")v2(set_locals(locals e1)z2))in R2.
assert(Me2:mapped e2)by exact(YQ _ _ _ _ Run2 M2).
assert(Ge2:globals e2=globals e)by(transitivity(globals e1);[exact G2|exact Ge1]).
assert(Ke2:forall o,o<280 ->o<>16 ->memory e2(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;transitivity(memory e1(ev+n2w o)%w);[exact(Mem2 _(Off o 16 Ho ltac:(lia)N))|exact(Ke1 o Ho N)]. }
assert(Ls2:FLOOKUP(locals e2)(strlit "start")=Some v1).
{ unfold e2,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
 
rewrite B2,Bc in R2.
assert(C2:code e2=Yi)by exact(proj1 Me2).
destruct(YfKz e2 _ _ _ _ u C2 Mc eq_refl Mq R2)as(e3&Call3&R3).
destruct(call_none _ _ _ _ Call3)as(b&ls&rt&vr&z&Entry&Run& ->).
assert(FCW:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",Yg9);(strlit "size",Yg9)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(YIP v1 Sh1)as(a1&b1' &c1&d1& ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(Yi6 a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(Yi6(n2w 32)(n2w 0)(n2w 0)(n2w 0))).
{ destruct Entry as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ls2 in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C2,FCW in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate Look].
cbn;repeat split;reflexivity. }
destruct Locs as(Lb&Lst&Lsz).
set(en:=set_locals ls(dec_clock e2))in Run.
assert(Men:mapped en)by exact Me2.
assert(Evn:YF en ev)by(unfold YF;change(FLOOKUP(globals e2)(strlit "ev")=Some(ValWord ev));rewrite Ge2;exact Ev).
assert(Kn:forall o,o<280 ->o<>16 ->Yj en ev o=Yj e ev o).
{ intros o Ho N;unfold Yj;exact(Ke2 o Ho N). }
assert(Safe:w2n gas<18446744073709551615 \/
w2n(Yhy a1 b1' c1 d1)+32<=w2n cur \/ (w2n(Yhy a1 b1' c1 d1)+32<=dimword 64+w2n(Yaa(memory e)ev 40) /\ P(Yhy a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs& [= <-] &Look&_).
pose proof(proj1(proj2(YdU4 e(strlit "stack_pop") [] [] (Yh guestFn_stack_pop)Yg9 b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=Yhy a1 b1' c1 d1)in*.
assert(Class:exists len,Yj z ev 32=panSem.Word len/\(w2n off+32<=w2n len \/ (heapEnd<=w2n off/\w2n off+32<=dimword 64+w2n(Yaa(memory z)ev 40) /\P off))).
{ destruct(classic(w2n gas<18446744073709551615 \/w2n off+32<=w2n cur \/w2n off+32<=68719476736))as[Bound|Big].
- destruct(Ye4K en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 32)(n2w 0)(n2w 0)(n2w 0)
Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32)ltac:(rewrite Kn by lia;exact M64)Bound Al Limit Run)as[Zero|(len&Z32&Cov&_)].
{ vm_compute in Zero;discriminate Zero. }
exists len;split;[exact Z32|left;exact Cov].
- destruct Safe as[Low|[Old|[Span Case]]];[tauto|tauto|].
assert(Enough:w2n off+32<=dimword 64+w2n(Yaa(memory z)ev 40)).
{ destruct(N.lt_ge_cases(w2n off+32)(dimword 64))as[Small|Over];[lia|].
destruct(YfL4 en z ev(n2w 3)a1 b1' c1 d1(n2w 32)(n2w 0)(n2w 0)(n2w 0)vr Men Evn Lb Lst Lsz Over Run)as(_&Words).
assert(Same:Yj z ev 40=Yj e ev 40).
{ rewrite<-(Kn 40 ltac:(lia)ltac:(lia));apply Words;apply Off;lia. }
change(w2n off+32<=dimword 64+w2n(theWord(Yj z ev 40)));now rewrite Same. }
destruct(Yj z ev 32)as[len];exists len;split;[reflexivity|right;split;[change heapEnd with 33806089704;lia|auto]]. }
destruct Class as(len&Z32&Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(YQ _ _ _ _ Run Men).
assert(C3:code e3=Yi)by exact(proj1 Me3).
 
rewrite B3 in R3.
destruct(YfKy e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4&z4&b4&ls4&rt4&E4&Run4&Sh4&R4).
assert(FSW:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yg9)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
rewrite(entry_body e3 _ _ _ _ _ _ _ _ C3 E4 FSW)in Run4.
assert(Lv:FLOOKUP ls4(strlit "v")=Some(Yi6 a1 b1' c1 d1)).
{ destruct E4 as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;unfold e3 in Args;cbn[set_locals locals]in Args;rewrite Ls2 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C3,FSW in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate Look].
cbn;reflexivity. }
pose proof(YdIr(set_locals ls4(dec_clock e3))z4 a1 b1' c1 d1 v4 Lv Run4)as ->.
pose proof(Ydk _(YbQ 5)_ sat_read_only(set_locals ls4(dec_clock e3))z4 _ C3 Run4)as Data4.
pose proof(f_equal fst Data4:memory z4=memory e3)as Mz4;pose proof(f_equal snd Data4:globals z4=globals e3)as Gz4.
set(e4:=set_var(strlit "s")(ValWord(Yhy a1 b1' c1 d1))(set_locals(locals e3)z4))in R4.
 
assert(C4:code e4=Yi)by(unfold e4;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run4);exact C3).
rewrite B4 in R4.
assert(Ue:tg=YfKs/\u=e4).
{ destruct(Ya2 _ _ _ _ R4)as[(Eq&_)|(p&st&Step&More)];[rewrite<-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- exact(YfL0 _ _ _ C4 Mq More).
- exfalso;rewrite B5 in More.
assert(Cst:code st=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(YfKz st _ _ _ _ u Cst Mpc eq_refl Mq More)as(t' &_&Rr).
destruct(Ya2 _ _ _ _ Rr)as[(Eq&_)|(p' &st' &Step' &_)];[rewrite<-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(Yhy a1 b1' c1 d1);split].
- unfold Yj;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply YaS|change(memory e4)with(memory z4);rewrite Mz4;exact Cov].
Qed.
End QbCD.

Module Q4A.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ Qbx Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki QtA Qsw QfE Qex Qa1 QaO QoL Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3 QaZ QaB QqL Qbu QdZ QbX Qsc QlW QyN QyS QcH QoO Qoa QEO.
Import alignment.
Import lemmas.
Import list.
Import alist.
Import QiA Qa2 QJ QbX.
Open Scope N_scope.

 
Section Split.
Context {F:Type}(isW:funname->bool)(rb:prog 64)(start:state 64 F).

Lemma act_step b0 e0 p(s:state 64 F)q u:act isW rb start b0 e0 p s ->lchild p s q u ->act isW rb start b0 e0 q u.
Proof.
intros A L;inversion A;subst.
- apply act0;eapply lrs;eassumption.
- eapply act1;try eassumption;eapply lrs;eassumption.
Qed.

Theorem YfLC q(u:state 64 F):reached rb start q u ->
(exists b0 e0,act isW rb start b0 e0 q u) \/
exists b0 e0 p s f args bd ls rt,act isW rb start b0 e0 p s/\YN p f args/\isW f=true/\
QJ.entry_call s f args bd ls rt/\reached bd(set_locals ls(dec_clock s))q u.
Proof.
induction 1 as[|p s q u R IH Step];[left;exists rb,start;apply act0;apply lr0|].
destruct IH as[(b0&e0&A)|(b0&e0&p0&s0&f&args&bd&ls&rt&A&Here&Wf&En&Rb)].
- destruct(YdOJ p s q u Step)as[L|(f&args&ls&rt&Here&En& ->)].
+left;exists b0,e0;exact(act_step b0 e0 p s q u A L).
+destruct(isW f)eqn:Wf.
*right;exists b0,e0,p,s,f,args,q,ls,rt;split;[exact A|split;[exact Here|split;[exact Wf|split;[exact En|apply reached_root]]]].
*left;exists q,(set_locals ls(dec_clock s));eapply act1;[exact A|exact Here|exact Wf|exact En|apply lr0].
- right;exists b0,e0,p0,s0,f,args,bd,ls,rt;split;[exact A|split;[exact Here|split;[exact Wf|split;[exact En|exact(reached_child _ _ _ _ _ _ Rb Step)]]]].
Qed.

Theorem YfLD(a:word 64):
(forall b0 e0 de dv s dst v,act isW rb start b0 e0(panLang.Store de dv)s ->eval s de=Some(ValWord dst) ->eval s dv=Some v ->
misses_words a dst(flatten v)) ->
(forall b0 e0 de dv s dst,act isW rb start b0 e0(StoreByte de dv)s ->eval s de=Some(ValWord dst) ->a<>byte_align dst) ->
(forall b0 e0 p s f args bd ls rt,act isW rb start b0 e0 p s ->YN p f args ->isW f=true ->
QJ.entry_call s f args bd ls rt ->YeW bd(set_locals ls(dec_clock s))a) ->
YeW rb start a.
Proof.
intros Ws Wb Calls;split.
- intros de dv s dst v R D V.
destruct(YfLC _ _ R)as[(b0&e0&A)|(b0&e0&p&s0&f&args&bd&ls&rt&A&Here&Wf&En&Rb)].
+exact(Ws b0 e0 de dv s dst v A D V).
+exact(proj1(Calls b0 e0 p s0 f args bd ls rt A Here Wf En)de dv s dst v Rb D V).
- intros de dv s dst R D.
destruct(YfLC _ _ R)as[(b0&e0&A)|(b0&e0&p&s0&f&args&bd&ls&rt&A&Here&Wf&En&Rb)].
+exact(Wb b0 e0 de dv s dst A D).
+exact(proj2(Calls b0 e0 p s0 f args bd ls rt A Here Wf En)de dv s dst Rb D).
Qed.
End Split.
End Q4A.

Module QQO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import QbU Qao QN QT QJ Qaf Qax Q4A QjD Qa2 QaF.
Lemma YMG {F} mark allow root(start:state 64 F)q u:
forallb(YaG mark allow)(functions guestAst)=true ->
forallb(YaG(fun _=>false)allow)(functions guestAst)=true ->
excludes_site(fun _=>false)allow root=true ->code start=Yi ->
reached root start q u ->mark q=true ->lreach root start q u.
Proof.
intros Marks Calls Root C R Mark;destruct(YM2 _ _ _ _ R)as[L|(site&x&f&args&b&ls&rt&At&Here&En&Inside)];[exact L|].
assert(Scope:excludes_site(fun _=>false)allow site=true).
{ clear -At Root Calls C;induction At;[exact Root|eapply YC7;[exact Calls|exact(YP _ _ C _ _ At)|eassumption|assumption]]. }
assert(A:allow f=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[excludes_site]in Scope.
- repeat match type of Scope with context[match ?v with _=>_ end]=>destruct v end;cbn in Scope;try exact Scope;apply andb_true_iff in Scope;tauto.
- cbn in Scope;repeat match type of Scope with context[match ?v with _=>_ end]=>destruct v end;cbn in Scope;try exact Scope;apply andb_true_iff in Scope;tauto. }
pose proof(YP _ _ C _ _ At)as Cx.
pose proof(Yeq mark allow Marks _ _ _ _ _ _ Cx En A)as Free.
pose proof(YaT mark allow Marks _ _ _ _(Cx:code(set_locals ls(dec_clock x))=Yi)Free(Yac _ _ _ _ Inside))as Bad;congruence.
Qed.
Definition YGO:=Yh guestFn_copy_from_buffer.
Definition YfLE(p:prog 64):=match p with panLang.Call _ f _|panLang.DecCall _ _ f _ _=>bool_decide(f=strlit "buffer_read")|_=>false end.
Definition YfLF:=Eval vm_compute in grow_preparation 16(source_callees YGO).
Definition reader_member:=Ydr YfLF.
Example reader_lexical_scope:
forallb(YaG YfLE reader_member)(functions guestAst)=true/\
forallb(YaG(fun _=>false)reader_member)(functions guestAst)=true/\excludes_site(fun _=>false)reader_member YGO=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfLG {F}(en u:state 64 F)q:code en=Yi ->reached YGO en q u ->YfLE q=true ->lreach YGO en q u.
Proof. destruct reader_lexical_scope as(M&C&B);exact(YMG _ _ _ _ _ _ M C B). Qed.
End QQO.

Module QbCE.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Q7E Qm2 Qpa QQ QaK QadW QaG Qak Qap Qav Qat Qag QG Qbw QaB QbU QEa.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import Qadr QU QT QaZ Qbf Qbn Qc0 QhR QcA Qk7 QaBO Qh2 Qcg QN Qajd Qa0 Qm2 Qhz QZ Qacn QM7 Qaje Qae Qajf QaD.

Import Qbz QY Q39 Qaji Qajh QbM Qajg Qajj Qajk Qajl QaF Qar3.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qab QJ Qao Qaa Qac Qa3 Qah Qum SiteEm Qff QaP.
Import Qar6.
Definition expansion_result_length {F}:=@Qar6.expansion_result_length F.
Theorem YfLH {F}(start s t:state 64 F)ev rv:
mapped start ->reached QG.entry_call start Yc9 s ->YH ev ->YF s ev ->Ydy s ev ->
evaluate(Yc9,s)=(Some(panSem.Return rv),t) ->Ydy t ev.
Proof.
intros M At Fr Ev(len&L&Al)Run.
destruct(YdJw QG.entry_call start s(proj1 M)eq_refl At)as(size&Sz&Bound&Align).
rewrite<-(n2w_w2n len)in L;rewrite<-(n2w_w2n size)in Sz.
pose proof(expansion_result_length s t ev(w2n len)(w2n size)rv(path_mapped _ _ _ _ M At)Fr Ev L Sz Run)as New.
exists(n2w(w2n len+w2n size));split;[exact New|].
rewrite w2n_n2w;change(dimword 64)with 18446744073709551616.
pose proof(N.div_mod(w2n len+w2n size)18446744073709551616 ltac:(discriminate))as E.
pose proof(N.div_mod(w2n len)32 ltac:(discriminate))as Ld;pose proof(N.div_mod(w2n size)32 ltac:(discriminate))as Sd.
pose proof(N.div_mod((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Dm.
pose proof(N.mod_lt((w2n len+w2n size)mod 18446744073709551616)32 ltac:(discriminate))as Range;lia.
Qed.
End QbCE.

Module QbCF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qbh Qa8 QaU Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import QmC QqS PlacedSites Qui Qrw Qgl QjR QkW QkF QbU Qbu Qa3 QiV Qkf QpU Qda Que RunInvCont Qss Qe8 Qon SiteEm Qum Qh2 Qr5 Qtb.
Import QbCE QbM QcA Qbz QM7 Qel QdZ Qsy QrF Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qam Qag Qrc Qig QeY QsU Qc0 Qbn QlI Qa6 Qax Qa2 Qao.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YfLI {F}(e u:state 64 F)q args(ev cur gas:word 64):
mapped e ->YH ev ->YF e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
lreach(Yh guestFn_op_returndatacopy)e q u ->YN q(strlit "memcpy")args ->
Yad u ev ->forall dst src sz,extra.OPT_MMAP(eval u)args=Some[ValWord dst;ValWord src;ValWord sz] ->
w2n(Yaa(memory u)ev 24)<=w2n dst/\w2n dst+w2n sz<=w2n(Yaa(memory u)ev 24)+w2n(Yaa(memory u)ev 32).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Here Buf.
destruct(Yj e ev 16)as[sp0]eqn:S16;destruct(Yj e ev 24)as[mem]eqn:M24;destruct(Yj e ev 40)as[cap]eqn:M40.
destruct(Ytu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold Yh in R;cbn[guestFn_op_returndatacopy body]in R.
 
destruct(YmY _ _ _ _ _ _ _ _ R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "mstart")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
destruct(YIP v1 Sh1)as(a&b&c&d& ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
 
destruct(YmY _ _ _ _ _ _ _ _ R1)as[(-> &_)|(b2&ls2&rt2&v2&z2&En2&E2&Sh2&R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "rstart")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2&S2&G2).
set(s2:=set_var _ _ _)in R2,W2,S2.
 
destruct(YmY _ _ _ _ _ _ _ _ R2)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "size")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3&S3&G3).
destruct(YIP v3 Sh3)as(h&i&j&k& ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "mstart")=Some(quad a b c d)).
{ unfold s3;rewrite YlY by discriminate;unfold s2;rewrite YlY by discriminate;unfold s1;exact(YsI _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(YsI _ _ _ _)).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yg9)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yg9);(strlit "size",Yg9)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
 
destruct(YmY _ _ _ _ _ _ _ _ R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4&Mz4).
destruct(YpX s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yg9)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(Yi6 h i j k))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdIr _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
 
destruct(YmY _ _ _ _ _ _ _ _ R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5&Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d))by(unfold s5,s4;rewrite !YlY by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !YlY by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(Yhy h i j k)))by(unfold s5;rewrite YlY by discriminate;unfold s4;exact(YsI _ _ _ _)).
 
destruct(YmY _ _ _ _ _ _ _ _ R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6&Mz6).
destruct(YpX s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply YdHA in Q6;[|exact(proj1 W5)];destruct Q6 as(fee&dl& -> &Bd).
assert(Cov:fee<>YjY ->Yhy h i j k=n2w 0 \/
w2n(Yhy a b c d)+w2n(Yhy h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5&M5&G5&C24&C32&C40).
refine(YdIu _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6);
[unfold YF;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
 
assert(Gas6:Yj s6 ev 64=panSem.Word gas).
{ unfold Yj,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;
unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;
unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite YlY by discriminate;unfold s5;exact(YsI _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(YsI _ _ _ _)).
 
destruct(YmY _ _ _ _ _ _ _ _ R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7&A7&_&_).
cbn[extra.OPT_MMAP eval]in A7;rewrite Lw6,Lx6 in A7;cbn in A7.
destruct(YpX s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7)as(-> & ->).
injection A7 as<-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yj s7 ev 64=panSem.Word gas)by(unfold Yj,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
 
destruct(lreach_seq _ _ _ _ _ R7)as[(-> &_)|[Rl|(w8&E8&R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8&ls8&rt8&v8&z8&En8&Eb8& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(YpX s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite YsI;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7&M7&G7&C24_7&C32_7&C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Yba(strlit "ev")64)=Some(ValWord gas)).
{ apply(YeI gen ev 64 gas EvG);[exact(Ycf gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(Y2w gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after&_&Debit).
assert(Fin:fee<>YjY).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord YjY))as[Eq|NE].
- injection Eq as ->;change(w2n YjY)with 18446744073709551615 in Debit;lia.
- destruct(Y9T aen z7 xa YjY(ValWord tot)Ha Hb E7 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n YjY)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YJV gen z8 ev v8 EvG Eb8)as(Gz8&Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YQ _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yj,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite YlY by discriminate;exact Lx6).
 
destruct(YmY _ _ _ _ _ _ _ _ R8)as[(-> &_)|(b9&ls9&rt9&v9&z9&En9&E9&Sh9&R9)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s8(strlit "sat_word")_ b9 ls9 rt9(strlit "rs")v9 z9 W8 ltac:(vm_compute;reflexivity)En9 E9)as(W9&Mz9).
set(s9:=set_var _ _ _)in R9,W9.
destruct(YmY _ _ _ _ _ _ _ _ R9)as[(-> &_)|(b10&ls10&rt10&v10&z10&En10&E10&Sh10&R10)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s9(strlit "add_sat")_ b10 ls10 rt10(strlit "endp")v10 z10 W9 ltac:(vm_compute;reflexivity)En10 E10)as(W10&Mz10).
set(s10:=set_var _ _ _)in R10,W10.
assert(Lx10:FLOOKUP(locals s10)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s10,s9;rewrite !YlY by discriminate;exact Lx8).
 
destruct(lreach_seq _ _ _ _ _ R10)as[(-> &_)|[Rl|(w11&E11&R11)]];[notsite Here| |].
{ destruct(YdOL _ _ _ _ _ _ Rl)as[(-> &_)|(gw&_&Rb)];[notsite Here|].
destruct(negb _);apply YMr in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)|subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
apply YdON in E11;subst w11.
 
destruct(lreach_seq _ _ _ _ _ R11)as[(-> &_)|[Rl|(w12&E12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(YpX s10 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W10)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx10;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(Yc9,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W10 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:Yj z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite<-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12 M10 Fr);[unfold YF;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Te:YF z12 ev).
{ unfold YF;rewrite(YdGz een z12(strlit "ev")v12 ltac:(cbn;auto 12)C10 Eb12),Ge;exact Ev. }
set(s12:=set_locals(locals s10)z12)in R12.
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(Yhy h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !YlY by discriminate;unfold s8,s7;cbn[set_locals locals];
rewrite !YlY by discriminate;unfold s6,s5;rewrite !YlY by discriminate;unfold s4;exact(YsI _ _ _ _). }
assert(Lm12:FLOOKUP(locals s12)(strlit "mstart")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s10,s9;rewrite !YlY by discriminate;unfold s8,s7;cbn[set_locals locals];
rewrite !YlY by discriminate;unfold s6;rewrite YlY by discriminate;exact Lm5. }
 
destruct(lreach_seq _ _ _ _ _ R12)as[(-> &_)|[Rl|(w13&E13&R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> &_)|[Rl|(w14&_&Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YMr in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YdOL _ _ _ _ _ _ Rl)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YMr in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YmY _ _ _ _ _ _ _ _ Rb)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&R14)];[notsite Here|].
apply YGK in R14;destruct R14 as(-> & ->).
assert(C12:code s12=Yi)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
destruct(YpX s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm12;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yg9)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(Yi6 a b c d))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdIr _ z14 a b c d v14 FLm E14)as ->.
destruct(YBi s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14&Gz14).
assert(NZ:Yhy h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln12,Z in Gw;vm_compute in Gw;injection Gw as<-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
set(u:=set_var(strlit "ms")(ValWord(Yhy a b c d))(set_locals(locals s12)z14)).
set(mem_now:=Yaa(memory u)ev 24).
assert(U24:Yj u ev 24=panSem.Word mem_now)by apply Ybp.
assert(U32:Yj u ev 32=panSem.Word(cur+dl)%w)by(unfold Yj,u;cbn[memory set_var set_locals];rewrite Mz14;unfold s12;cbn[memory set_locals];exact T32).
assert(Evu:YF u ev)by(unfold YF,u;cbn[globals set_var set_locals];rewrite Gz14;unfold s12;cbn[globals set_locals];exact Te).
change(w2n cur<=2965299200)in Limit.
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[YN]in Here;destruct Here as[_ Ea];subst args.
intros dst src sz A;destruct(mmap3 _ _ _ _ _ _ _ A)as(A1&_&A3).
destruct(YIb _ _ _ _ A1)as(aa1&bb1&L1&B1&Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem_now Evu L1 U24)as Ha1;injection Ha1 as ->.
unfold u in B1;cbn[eval]in B1;rewrite YsI in B1;injection B1 as<-.
unfold u in A3;cbn[eval]in A3;rewrite YlY in A3 by discriminate;rewrite Ln12 in A3;injection A3 as<-.
assert(End:Yaa(memory u)ev 32=(cur+dl)%w)by(unfold Yaa;unfold Yj in U32;rewrite U32;reflexivity).
change(Yad u ev)in Buf;destruct Buf as(ptr&Ptr&BaseLow&Length&Fit);rewrite End,Lw in Length.
assert(Sum:w2n(mem_now+Yhy a b c d)%w=w2n mem_now+w2n(Yhy a b c d)).
{ apply wadd;unfold mem_now;pose proof(w2n_lt ptr);lia. }
rewrite End,Lw;fold mem_now;rewrite Sum;lia.
Qed.
End QbCF.

Module QbCG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Qpm Qd8 Qd4 Qcg QbF QaF QY QQ9 Qa3 QaO Qo2 QaU QN QJ QT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition YfLJ:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr";"scratch_ptr"].
Lemma YfLK {F}(s t:state 64 F)ev rec:
(forall k,List.In k YfLJ ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall off,off<=232 ->Yj t ev off=Yj s ev off) ->YiG s ev rec ->YiG t ev rec.
Proof.
intros Keys Field((Ev&Cur& (w&Ew) &base&ht&cap&fp&sp&B&H&C&Rest) &Buf).
split;[unfold Ya3,YF,Ybh,Ygq|].
- rewrite !Keys by(cbn;tauto);split;[exact Ev|split;[exact Cur|split;[exists w;exact Ew|]]].
exists base,ht,cap,fp,sp;rewrite !Field by lia;exact(conj B(conj H(conj C Rest))).
- apply(YiL s t ev);[apply Keys;cbn;tauto|intros i I;apply Field;unfold YmJ in I;lia|exact Buf].
Qed.
Definition YfLL f:=bool_decide(f=strlit "alloc") ||bool_decide(f=strlit "heap_mark") ||bool_decide(f=strlit "heap_release").
Lemma YfLM f:YfLL f=true ->
returning_memory_reader 6 f=true/\primitive_evm_safe_callee 6 f=true/\
List.forallb(fun k=>preserves_key k 7 f)YfLJ=true.
Proof.
unfold YfLL;rewrite !Bool.orb_true_iff,!bool_decide_spec;
intros[[->| ->]| ->];vm_compute;repeat split;reflexivity.
Qed.
Theorem YfLN {F}(s t:state 64 F)f(vs:list(panSem.v 64))(b:prog 64)ls rt r ev rec:
YfLL f=true ->code s=Yi ->lookup_code Yi f vs=Some(b,(ls,rt)) ->
evaluate(b,s)=(r,t) ->Yaf r ->YiG s ev rec ->YiG t ev rec.
Proof.
intros Built C Found Run Flow;destruct(YfLM _ Built)as(Read&NoErr&K).
apply(YfLK s t ev rec).
- intros key I;exact(Ybx key 7 f((proj1(List.forallb_forall _ _))K key I)vs b ls rt Found s t r C Run).
- destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+intros off _;unfold Yj;set(addr:=(ev+n2w off)%w).
exact(YdXn b s(YiB addr(memory s addr))6 C f vs b ls rt Read Found s t rv(reached_root _ _)Run eq_refl).
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(YjP 6 f NoErr vs b ls rt Found s t ex C Run).
Qed.
End QbCG.

Module QbCH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qbe Qa4 QaL QbB Qcm Qac QaF QGt QbM QaJ.

Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaY Qdn QaX.
Definition dispatch_edges:=Qaqa.dispatch_edges.
Example dispatch_iteration_route:unique_route dispatch_edges(invokes_name(strlit "op_dispatch"))YV YA.
Proof. exact(@Qaqa.dispatch_iteration_route). Qed.
Lemma first_frame_edge {F} p q(s u:state 64 F):
p<>q ->child_run(Seq p q)s p u ->Yl u=Yl s.
Proof. exact(Qaqa.first_frame_edge p q s u). Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):
child_run(Dec k sh e p)s p u ->Yl u=Yl s.
Proof. exact(Qaqa.decl_frame_edge k sh e p s u). Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):
child_run(If g p q)s t u ->Yl u=Yl s.
Proof. exact(Qaqa.if_frame_edge g p q t s u). Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):
follows_route dispatch_edges YV s YA t ->Yl t=Yl s.
Proof. exact(Qaqa.dispatch_route_frame s t). Qed.
End QbCH.

Module QbCI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QtD QEr QDF QCq Qad QbZ.
Import Qa3 QcZ QoQ Qkg Qcg Qbj Qbh QwC QCD QDB QhE Qb8 QiU QDw Qah ProtectedGlobal Qas Qa5 Qfi Qcp.
Import QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 QaF Qm2 QbK QV7 QbJ Qbp QdX QdH Qd4 QbM QbC5 Qh2 QbC0 QcA Qbz Qpm Qd8 QbC6 QDx Q7E QM7 Qar1 Qar2 Qar3 Qx6.
Lemma YfLO {F}(s t:state 64 F)ev rec:
YH ev ->Y8 t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
expansion_memory s t ev ->Ya3 s ev rec ->Ya3 t ev rec.
Proof.
intros Fr(h&fp&top& (Hp&Fp&Top) &_&_&Start&Order&Roof&_)Keys(Heap&High) (Ev&Cur&Empty&Stack).
assert(Field:forall off,List.In off[8;16;168;176;232] ->Yj t ev off=Yj s ev off).
{ intros off I;unfold Yj;apply High;[destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;cbn in I;intuition lia. }
split;[unfold YF;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v&Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base&height&cap&old&sp&B&S&C&Le&Cap&Place&Bound&OldTop&_&_&_&Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as<-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
Qed.
Theorem YfLP {F}(v out:state 64 F)ev rec amount val:
mapped v ->YH ev ->Y8 v ->
Yad v ev ->Ya v(strlit "expand_by")amount ->
w2n(Yaa(memory v)ev 32)+w2n amount+1024<dimword 64 ->
Ya3 v ev rec ->evaluate(Yc9,v)=(Some(panSem.Return val),out) ->Ya3 out ev rec.
Proof.
intros Mv Ev Arena(fp&Fp&Floor&Length&Cap)Sz Safe Stack Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(YhZ v out ev rec);[|exact Stack]. pose proof(YfKa v out _ Sz Expand)as E;change(Yy(Yl out)=Yy(Yl v));now rewrite E.
- pose proof Stack as(Active&_&_&_&_&_&f&sp&_&_&_&_&_&_&_&Sp&Fp' &Floor' &Ord&Below).
rewrite Fp in Fp';injection Fp' as<-.
apply(YfLO v out ev rec Ev(expansion_arenas v out val Mv Arena Expand)).
+intros key Key;exact(YdGz v out key val Key(proj1 Mv)Expand).
+set(base:=Yaa(memory v)ev 24)in*;set(len:=Yaa(memory v)ev 32)in*;set(cap:=Yaa(memory v)ev 40)in*.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybp).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybp).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybp).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
*exact(Ye41 v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)val Mv Ev Active B L C Sz' NZ Floor Within ltac:(lia)Expand).
*exact(Ye44 v out ev
(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp val Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand).
+exact Stack.
Qed.
End QbCI.

Module QbCJ.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QyK QlH QbBs Qd8 QbC6 QbC3.
Import QbC7 QbCI QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.
Section Handler.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:YgD start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start YA s.
Variables ev rec:word 64.
Hypothesis Fr:YH ev.
Let P:=fun x:state 64 HostMemory.HostMemory=>YiG x ev rec.




End Handler.
End QbCJ.

Module QbCK.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCG Qr7 QbCH Qcz Qbe Qcm QbCJ.
Definition Yvx:=Yh guestFn_op_mcopy.
Definition YfLQ(p:prog 64):=match p with
|panLang.Call(Some(None,None))f[dst;src;Var Local n]=>bool_decide(f=strlit "memcpy") &&bool_decide(n=strlit "n") &&
(match dst with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end||
match src with Var Local tmp=>bool_decide(tmp=strlit "tmp")|_=>false end)
|_=>false end.
Lemma YfLR p:YfLQ p=true ->exists args,p=panLang.Call(Some(None,None))(strlit "memcpy")args.
Proof. unfold YfLQ;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v end;try discriminate;rewrite !andb_true_iff;intros((E&_) &_);apply bool_decide_spec in E;subst;eauto. Qed.
Definition YfLS:=Eval vm_compute in grow_preparation 16(source_callees Yvx).
Definition YfLT:=QbU.Ydr YfLS.


Example mcopy_scope:forallb(YaG YfLQ YfLT)(functions guestAst)=true/\
forallb(YaG(fun _=>false)YfLT)(functions guestAst)=true/\excludes_site(fun _=>false)YfLT Yvx=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example mcopy_lookup:FLOOKUP Yi(strlit "op_mcopy")=Some([],(Yvx,One)).
Proof. vm_compute;reflexivity. Qed.
End QbCK.

Module QbCL.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCG Qr7 QbCH Qcz Qbe Qcm QbCJ QbCK Qa3.

Definition YPt:prog 64:=
(DecCall(strlit "mark")One(strlit "heap_mark") []
(DecCall(strlit "tmp")One(strlit "alloc") [(Var Local(strlit "n"))]
(Seq
(Call(Some(None, (None))) (strlit "memcpy") [(Var Local(strlit "tmp")); (Op asm.Add[(panLang.Load One(Op asm.Add[(Var Global(strlit "ev")); (panLang.Const(n2w 24))])); (Var Local(strlit "s"))]); (Var Local(strlit "n"))])
(Seq
(Call(Some(None, (None))) (strlit "memcpy") [(Op asm.Add[(panLang.Load One(Op asm.Add[(Var Global(strlit "ev")); (panLang.Const(n2w 24))])); (Var Local(strlit "d"))]); (Var Local(strlit "tmp")); (Var Local(strlit "n"))])
(Call(Some(None, (None))) (strlit "heap_release") [(Var Local(strlit "mark"))]))))).
Definition YfLU(p:prog 64):=match p with
|DecCall name _ f[]_=>bool_decide(name=strlit "mark") &&bool_decide(f=strlit "heap_mark") &&bool_decide(p=YPt)
|_=>false end.
Lemma YfLV p:YfLU p=true ->p=YPt.
Proof. unfold YfLU;destruct p;try discriminate;match goal with|-context[match ?es with[]=>_|_=>_ end]=>destruct es end;try discriminate;rewrite andb_true_iff;intros(_&E);now apply bool_decide_spec in E. Qed.
End QbCL.

Module QbCM.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QT QJ Qag QaU Qbq QDT.
Open Scope N_scope.
Local Opaque evaluate.

Section local_rules.
Context {F:Type}(post:state 64 F->Prop).
Hypothesis same:forall s t,Yy t=Yy s ->post s ->post t.
Lemma YfLW f args(s t:state 64 F)r:
(forall b ls sh o u,QJ.entry_call s f args b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(o,u) ->
Yaf o ->post u) ->
evaluate(panLang.Call(Some(None,None))f args,s)=(r,t) ->YaW r ->post t.
Proof.
intros Fn E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|injection E as<- <-];exact(same u(set_locals(locals s)u)eq_refl(Fn _ _ _ _ _ Enter B I)).
- injection E as<- <-;match goal with|-post ?endp=>exact(same u endp eq_refl(Fn _ _ _ _ _ Enter B Flow))end.
Qed.
Lemma YfLX key sh f args tail(s t:state 64 F)r:
(forall b ls rt,QJ.entry_call s f args b ls rt ->
(forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaW o ->post z) /\
(forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->post u)) ->
evaluate(DecCall key sh f args tail,s)=(r,t) ->YaW r ->post t.
Proof.
intros Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
destruct(Call b ls rt ltac:(exists vs;auto))as(Tail&Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as<- <-;match goal with|-post ?endp=>exact(same z endp eq_refl(Tail v u z o B Z Flow))end.
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with|-post ?endp=>exact(same u endp eq_refl(Raised exn u B))end.
Qed.
End local_rules.
End QbCM.

Module Q7F.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QuC Qxa QdJ Qjp QdE QhQ QQ QG QN QT Qaj Qau QJ Qad Qae.
Open Scope N_scope.
Definition YfLY(p:prog 64):=match p with
|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")|_=>false end.
Lemma YfLZ:
Ydug YfLY=true/\YfLY YrA=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YfLa input ctxt s0 k en t pl rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YhA start pl ->reached QG.entry_call start YrA en ->
evaluate(YrA,en)=(Some(panSem.Return rv),t) ->
forall a,w2n pl<=w2n a ->memory t a=memory en a.
Proof.
intros D start Dig At Run a Above.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct YfLZ as(Checked&Mark).
destruct(Ydui start en YfLY YrA M(Yae _ _ _ D)
(YGx _ _ D)Checked Mark At)as(ws&Heap&Name&_).
apply(YeQz start en t ws rv M At Name Run).
exact(N.le_trans _ _ _(Dig ws Heap)Above).
Qed.
End Q7F.

Module QbCN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qcg Qoy QtM Qqx Qj8 QgA Qro Qqm QXx Qbg Qde.
Lemma YfLb {F}(origin s t:state 64 F)ev rec a e r:
YH ev ->w2n rec+104<=w2n ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->
(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
Ydw origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->Ydw origin t ev rec.
Proof.
intros Fr Gap A Width((St&Bank&Rc) &Old)E;destruct St as(V&Cur&Empty&Stack).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YLh a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
assert(Fields:forall i,8<=i<=232 ->Yj t ev i=Yj s ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
assert(Watch:forall a,Ye15 ev rec a ->memory t a=memory s a).
{ intros a0[(i&L& ->)|Hi];apply Keep;[left|right];rewrite Off by lia;[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia. }
split;[split;[|split]|].
- unfold Ya3,YF,Ybh in*;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite Gl.
- destruct Rc as(ev' &rec' &E0&C0&_&Low&_&Tag);unfold YF in*;rewrite V in E0;injection E0 as<-;rewrite Cur in C0;injection C0 as<-.
exists ev,rec;unfold YF;rewrite Gl;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Fld:forall i,i<64 ->Yj t rec i=Yj s rec i)by(intros;apply Watch;left;eauto).
destruct Tag as[Root|Safe];[left;now rewrite Fld by lia|right].
change(YYh(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !Fld by lia.
- intros a0 W;rewrite Watch by exact(proj1 W);exact(Old a0 W).
Qed.

Lemma YfLc {F} root(start origin:state 64 F)ev rec(leaf:prog 64->bool)fuel:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->
(forall p,leaf p=true ->YdW root start(fun x=>Ydw origin x ev rec)p) ->
forall p,YeR(fun q=>leaf q||Yef(effect_function YcH fuel)q)
(YEy(effect_function YcH fuel))p=true ->YdW root start(fun x=>Ydw origin x ev rec)p.
Proof.
intros M Fr Gap Special p Check.
set(P:=fun x=>Ydw origin x ev rec).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Yrf origin x y ev rec Eq)).
refine(YdDT root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r y At(L&Seen)Run Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YYV q x y ev rec fuel r Old Mx Fr(proj1 L)(proj1(proj2 L))(proj2(proj2 L))Run Flow)|].
intros a A;exact(eq_trans(Ye17 q x y ev rec fuel r Old Mx Fr Gap L Run Flow a(proj1 A))(Seen a A)).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(YbQ 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(Yrf origin x z ev rec Eq L).
+refine(YoW root start P T YcH _ M fuel site f args Write Here).
intros q fn argv Eff Call x body ls rt r z At(L&Seen)Enter E Flow;split.
*exact(Ye14 root start ev rec M Fr q fn argv Eff Call x body ls rt r z At L Enter E Flow).
*intros a W;exact(proj2(Ye16 root start ev rec a(memory origin a)M Fr Gap(proj1 W)q fn argv Eff Call x body ls rt r z At(conj L(Seen a W))Enter E Flow)).
Qed.
Theorem YfLd {F} conditional(origin s t:state 64 F)ev rec r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ydw origin s ev rec ->
evaluate(jump_body conditional,s)=(r,t) ->YaW r ->Ydw origin t ev rec.
Proof.
intros M Fr Gap L Run Flow.
refine(YfLc _ s origin ev rec jump_dest_write 2 M Fr Gap _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
refine(YfLb origin x y ev rec _ _ res Fr Gap(Ydx x _ ev 0(proj1(proj1(proj1 Live))))_ Live E).
exact(YdDR jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End QbCN.

Module QSN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j.
Theorem YfLe {F} conditional(s t:state 64 F)ev rec:
eval s Yaq=Some(ValWord(n2w(YFl conditional))) ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->Yay s ev rec ->evaluate(YA,s)=(None,t) ->
Ydw s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=Ya0 s(n2w(YFl conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Ydw s z ev rec).
{ intros z r Run Good;destruct(Ye3j conditional)as(Route&Look).
apply(YyN en z _ _ _(fun x=>Ydw s x ev rec)r Route Look eq_refl M
(fun x y=>Yrf s x y ev rec));[|exact Run|exact Good].
intros u o Body Flow;apply(YfLd conditional s(set_locals FEMPTY(dec_clock en))u ev rec o M Fr Gap
(conj Live(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction. }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w(YFl conditional))k(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Keep);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;split.
+exact(Yer u t ev rec(f_equal(@Yy _)End)(Y64 entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(Ye1E entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.
End QSN.

Module QxX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QFh QAf Qcy Qh9 QAC Qy3 QuA QbY QkN QSN QtZ Qj8.
Definition YfLf {F}(s t:state 64 F)k:=YbS s t k \/
exists pc(b:word 8),eval s(Yba(strlit "ev")0)=Some pc/\
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) /\
YpZ(w2n b)=false/\w2n b<>86/\w2n b<>87.



Lemma Ykv {F}(s:state 64 F)pc pc' (b b':word 8):
eval s(Yba(strlit "ev")0)=Some pc ->eval s(Yba(strlit "ev")0)=Some pc' ->
eval(Ybm(Ya5 s)pc)Yaq=Some(ValWord(w2w b)) ->
eval(Ybm(Ya5 s)pc')Yaq=Some(ValWord(w2w b')) ->w2n b=w2n b'.
Proof.
intros P P' B B';rewrite P in P';injection P' as<-;rewrite B in B'.
assert(E:(w2w b:word 64)=w2w b')by(unfold ValWord in B';congruence).
change(n2w(w2n b)=n2w(w2n b'):>word 64)in E;apply(f_equal w2n)in E.
rewrite !w2n_n2w,!N.mod_small in E by(pose proof(w2n_lt b);pose proof(w2n_lt b');change(dimword 8)with 256 in*;change(dimword 64)with 18446744073709551616;lia);exact E.
Qed.
Lemma YfLg {F}(s t:state 64 F)ev rec k:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->
YfFp s t k ->YfLf s t k \/Ydw s t ev rec.
Proof.
intros M Fr Gap L Run Work[Clean|(pc&b&Pc&Fetch&Bad)];[left;now left|].
destruct(N.eq_dec(w2n b)86)as[Plain|N86];[|destruct(N.eq_dec(w2n b)87)as[Cond|N87]].
3:{left;right;exists pc,b;auto. }
all:destruct(YnJ s t k(proj1 M)Run Work)as[Clean|(p&u&byte&j&P&B&Call&W&End&Cost)];[left;now left|].
all:right;pose proof(Ykv s pc p b byte Pc P Fetch B)as Eq.
all:change(eval(Ybm(Ya5 s)p)Yaq=Some(ValWord(n2w(w2n byte))))in B.
all:rewrite<-Eq in B;first[rewrite Plain in B;pose proof(YfLe false _ u ev rec B M Fr Gap L Call)as Live|
rewrite Cond in B;pose proof(YfLe true _ u ev rec B M Fr Gap L Call)as Live].
all:exact(Yrf s u t ev rec(f_equal(@Yy F)End)Live).
Qed.
End QxX.

Module QbCO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qcg Qoy QtM Qqx Qj8 QgA Qro Qqm QXx Qbg Qde QxX Qba Qgn QbCN.
Lemma YFD {F}(s t:state 64 F)ev:
YH ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
forall i,i<=232 ->Yj t ev i=Yj s ev i.
Proof. intros(Lo&Hi&_)Keep i H;apply Keep;rewrite Yq;[lia|change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia]. Qed.
Theorem Y55 {F}(origin s t:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->
Ydw origin s ev rec ->Ydw origin t ev rec.
Proof.
intros Fr Gap G Keep(((V&Cur&Empty&Stack) &Bank&Rc) &Old).
destruct Rc as(ev' &rec' &E0&C0&_&Low&_&Tag);unfold YF in*;rewrite V in E0;injection E0 as<-;rewrite Cur in C0;injection C0 as<-.
pose proof(YFD s t ev Fr Keep)as Fields.
assert(R:forall i,i<64 ->Yj t rec i=Yj s rec i)by(intros;apply Keep;rewrite Yq by(pose proof(w2n_lt ev);lia);lia).
split;[split;[|split]|].
- unfold Ya3,YF,Ybh in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite G.
- exists ev,rec;unfold YF;rewrite G;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite R by lia|right].
change(YYh(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !R by lia.
- intros a W;rewrite Keep;[exact(Old a W)|];destruct W as[[(i&I& ->)|Hi]_];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma YfLh {F}(s t:state 64 F)ev:YH ev ->
(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->spendable t ev=spendable s ev.
Proof. intros Fr Keep;unfold spendable,Qba.Ybi;rewrite !(YFD s t ev Fr Keep)by lia;reflexivity. Qed.
End QbCO.

Module QbCP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL QY QZ QBl QGi Qhz Qgl Qad4 QpU QdH Qd4 Qap Qa6 Qag Qc0 Qbn Qe2 QbM QkW Qbz Qj7 Qba Qgn Qii Qep.
Lemma YfLi {F}(s t:state 64 F)ev r:
mapped s ->YH ev ->YF s ev ->Ygq s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->spendable t ev=spendable s ev.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,i=64 \/i=192 ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;rewrite Yq by(pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,i=64 \/i=192 ->YdD6 ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;apply Ydn in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Slots:forall i,i=64 \/i=192 ->Yj t ev i=Yj s ev i).
{ destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yj;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYb s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdDB s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbUZ s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s). }
unfold spendable,Qba.Ybi;now rewrite !Slots by auto.
Qed.
End QbCP.

Module QVd.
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
Import Qd9 Qsg QY QN QT QU Qb4 QaJ Qac Qbm Qat QaD QGE Qvf QaX Qep Qfa QcZ Qta Qc0 Qba QBW QBX Qbe QFt QGd QjQ Qye QJ QiN.
Import Qa3 ProtectedGlobal Qdh QF9 QFR Qgn.
Import Qf4 Qd3 Qi8 Qjv QbY Qbn QQ QGx Qnu QbF QZ Qak QxS Qii Qap Qa6 QaF.
Local Opaque evaluate Yi.
Lemma YfLj {F}(s t:state 64 F)ev amount rv:
mapped s ->YH ev ->YF s ev ->Ya s(strlit "amount")amount ->
evaluate(Yh guestFn_charge_gas,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n amount=spendable s ev.
Proof.
intros M Fr Ev Amt Run.
destruct(Yj s ev 64)as[before]eqn:R.
assert(D:memaddrs s(ev+n2w 64)%w)by(apply(Ycf _ _ _ M Fr);[lia|reflexivity]).
destruct(Y2w s t ev before amount rv Ev Amt(YeI _ ev _ _ Ev D R)Run)as(after&A&Used).
destruct(YJV s t ev rv Ev Run)as(G&W).
assert(Keep:Yj t ev 192=Yj s ev 192).
{ apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;
rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold spendable,Qba.Ybi;rewrite Keep,R;change(Yj t ev 64=panSem.Word after)in A;rewrite A;lia.
Qed.
Lemma YfLk {F}(s t:state 64 F)ev rv:
YF s ev ->evaluate(Yh guestFn_pc_add,s)=(Some(panSem.Return rv),t) ->
spendable t ev=spendable s ev.
Proof.
intros Ev Run;unfold spendable,Qba.Ybi,Yj.
rewrite(proj1(YaT2 s t ev rv Ev Run)).
rewrite(proj1(YaT1 s t ev rv 192 ltac:(vm_compute;reflexivity)ltac:(discriminate)Ev Run));reflexivity.
Qed.
End QVd.

Module QCY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import Qoy QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y2M)YP5=true.
Proof. vm_compute;reflexivity. Qed.
Import QEo QbCP QVd Qgn Qba Qa6 QjR QeV Qkw QxS.
Definition Yzb f:=existsb(fun k=>bool_decide(f=k))(map strlit["stack_push";"stack_pop";"pc_add"]).
Lemma YfLl {F} root(start:state 64 F)ev rec amount:
mapped start ->YH ev ->forall site f args,Yzb f=true ->YN site f args ->
YcE root start(fun x=>Ya3 x ev rec/\spendable x ev=amount)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit(St&Bal)Enter Body Good.
apply existsb_exists in Check as(k&Member&Id);apply bool_decide_spec in Id;subst k.
assert(Effect:YcH f=true)by(destruct Member as[<-|[<-|[<-|[]]]];reflexivity).
pose proof(path_mapped _ _ _ _ M Visit)as Mx.
assert(Stz:Ya3 z ev rec).
{ exact(proj1(YDi root start x ev rec M Fr site f args Effect Here x p ls rt o z Visit
(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Good)). }
split;[exact Stz|rewrite<-Bal].
set(en:=set_locals ls(dec_clock x))in Body;destruct St as(V&_&_&Stack).
destruct Member as[<-|[<-|[<-|[]]]].
- destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(YfLi en z ev o Mx Fr V Stack Width Body Good).
- assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YCi en ev 16 Mx Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en z ev sp rv V Read Body)as(_&_&Keep).
unfold spendable,Qba.Ybi,Yj;rewrite !Keep by(intro Eq;apply Ydn in Eq;try reflexivity;discriminate).
reflexivity.
+pose proof(YOG en z tag ex(proj1 Mx)Body)as Eq.
unfold spendable,Qba.Ybi,Yj;rewrite(f_equal fst Eq:memory z=memory en);reflexivity.
- assert(D:FLOOKUP Yi(strlit "pc_add")=Some([(strlit "n",One)],(Yh guestFn_pc_add,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+exact(YfLk en z ev rv V Body).
+change(tag=strlit "EvmErr")in Good;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_pc_add)eq_refl en z ex(proj1 Mx)Body).
Qed.
Theorem YfLm {F} stmt(s t:state 64 F)ev rec fuel r:
Yef(effect_function Yzb fuel)stmt=true ->mapped s ->YH ev ->
Ya3 s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->
Ya3 t ev rec/\ spendable t ev=spendable s ev.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>Ya3 x ev rec/\ spendable x ev=spendable s ev).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq _ _(St&Bal);split;[exact(YhZ x y ev rec Eq St)|].
unfold spendable,Qba.Ybi,Yj;rewrite(f_equal fst Eq:memory y=memory x);exact Bal. }
refine(Yup stmt s P Transport _(YoW stmt s P Transport Yzb _ M fuel)M stmt Static s r t(reached_root _ _) (conj Live eq_refl)Run Flow).
exact(YfLl stmt s ev rec(spendable s ev)M Fr).
Qed.
End QCY.

Module QbCQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCO Qj8 QbCN QCY Qgn Qba.
Definition YfLn(p:prog 64):=match p with
|DecCall mark _ f[] (DecCall tmp _ g[panLang.Const w]_)=>bool_decide(mark=strlit "mark") &&bool_decide(tmp=strlit "tmp") &&
bool_decide(f=strlit "heap_mark") &&bool_decide(g=strlit "alloc") &&bool_decide(w=n2w 32)
|_=>false end.
Example calldata_buffer_observed:Ydug YfLn=true/\YfLn YdDX=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfLo input ctxt s0 k s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YdDX s ->evaluate(YdDX,s)=(r,t) ->Yaf r ->
exists u z:state 64 HostMemory.HostMemory,mapped u/\globals u=globals s/\(forall a,scratchStart<=w2n a ->memory u a=memory s a) /\
evaluate(YdDZ,u)=(r,z) /\Yy t=Yy z.
Proof.
intros D start Site Run Good.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Site)as M.
destruct(Ydui start s YfLn _ M0(Yae _ _ _ D)(YGx _ _ D)
(proj1 calldata_buffer_observed)(proj2 calldata_buffer_observed)Site)as(ws&_&_&hp&Hp&_&Hi).
assert(Buf:exists(x last:state 64 HostMemory.HostMemory),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\
w2n hp+32<=w2n Yz/\evaluate(YdDY,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDa s t hp v M Hp Hi Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDc s t hp ex M Hp Hi Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)32/\evaluate(YdDZ,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdDb x last hp hp v Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdDd x last hp hp ex Mx Tmp Mk ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
exists u,z;split;[exact Mu|split;[exact Gl|split;[|exact(conj Tail(eq_trans End Last))]]].
intros a High;rewrite Outside;[now rewrite Mem|right;change(w2n Yz)with scratchStart in Fit;lia].
Qed.
End QbCQ.

Module QRi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import Qoy QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y2M)YP5=true.
Proof. vm_compute;reflexivity. Qed.
Import QEo QbCP QVd Qgn Qba QjR QeV Qkw QCY Qak Qii Qap Qa6 Qgw QaFW QxS QaX Qb4 Qep Qdt.
Definition YfLp(q:prog 64):=match q with panLang.Return _=>true|_=>false end.
Lemma YfLq q:YfLp q=true ->exists a,q=panLang.Return a.
Proof. destruct q;cbn;intros H;try discriminate H;eauto. Qed.
Definition YfLr fuel p:=match Ybsq p with
|Some(exist _(f,(_,q))_)=>if YfLp q then match FLOOKUP Yi f with
|Some(_,(body,_))=>match YaTE body with
|Some(exist _(w,tail)_)=>if Yef(effect_function Yzb fuel)tail then Some w else None
|_=>None end|_=>None end else None|_=>None end.
Definition YfLs fuel(b:word 8):=match Ygc(w2w b:word 64)dispatcher with
|Some(_,Some p)=>YfLr fuel p|_=>None end.

Lemma YfLt {F} f arg pc ls sh rest(s t:state 64 F)rv:
code s=Yi ->lookup_code Yi f[ValWord arg]=Some(pc,(ls,sh)) ->
evaluate(Seq(panLang.Call(Some(None,None))f[panLang.Const arg])rest,s)=(Some(panSem.Return rv),t) ->
exists v u,evaluate(pc,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\
evaluate(panLang.Call(Some(None,None))f[panLang.Const arg],s)=(None,set_locals(locals s)u) /\
evaluate(rest,set_locals(locals s)u)=(Some(panSem.Return rv),t).
Proof.
intros C L E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Call _ _ _))in E|- *;cbn[evaluate_body extra.OPT_MMAP eval]in E|- *;
rewrite C in E|- *;cbn[option.OPTION_BIND]in E|- *;rewrite L in E|- *.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E|- *.
destruct(evaluate(pc,_))as[[r|]u]eqn:B;try discriminate E;destruct r;try discriminate E.
destruct(negb _);[discriminate E|];eauto.
Qed.
Lemma YfLu {F} root(start:state 64 F)w tail(s t:state 64 F)ev rec rv:
(forall(x u:state 64 F)v,reached root start tail x ->mapped x ->YH ev ->Ya3 x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->reached root start(YaTD(strlit "charge_gas")w tail)s ->mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(YaTD(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof.
intros Static At M Fr(V&Cur&Empty&Stack)Run.
destruct(YfLt _ _ _ _ _ _ s t rv(proj1 M)(YaTF w)Run)as(v&x&Charge&Prefix&End).
lazymatch type of Charge with evaluate(_,?st)=_=>set(en:=st)in Charge end.
assert(Amt:Ya en(strlit "amount")w)by(unfold en,Ya;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(YfLj en x ev w v M Fr V Amt Charge)as Pay.
destruct(YJV en x ev v V Charge)as(G&W).
set(paid:=set_locals(locals s)x)in End.
assert(Slots:forall i,In i[8;16;232] ->Yj paid ev i=Yj s ev i).
{ intros i In;apply W;intro Eq;apply(f_equal w2n)in Eq;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;
destruct In as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Placed:Ya3 paid ev rec).
{ change(globals paid=globals s)in G;unfold Ya3,YF,Ybh in*;rewrite G.
split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&sp&cap&fp&top&B&H&C&Rest);exists base,sp,cap,fp,top;rewrite !Slots by(cbn;auto);rewrite G;auto. }
pose proof(Static paid t rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Prefix)) (YQ _ en _ _ Charge M)Fr Placed End)as Eq.
rewrite Eq;exact Pay.
Qed.

Lemma YfLv {F} w tail(s t:state 64 F)ev rec rv:
(forall(x u:state 64 F)v,mapped x ->YH ev ->Ya3 x ev rec ->evaluate(tail,x)=(Some(panSem.Return v),u) ->spendable u ev=spendable x ev) ->mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(YaTD(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof. intros Pay;apply(YfLu(YaTD(strlit "charge_gas")w tail)s w tail s t ev rec rv);[intros x u v _;apply Pay|apply reached_root]. Qed.

Lemma YfLw {F} fuel w tail(s t:state 64 F)ev rec rv:
Yef(effect_function Yzb fuel)tail=true ->mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(YaTD(strlit "charge_gas")w tail,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n w=spendable s ev.
Proof.
intro Check;apply YfLv;intros x u v M Fr St E.
exact(proj2(YfLm tail x u ev rec fuel _ Check M Fr St E Logic.I)).
Qed.

Theorem YfLx {F} fuel b price w(s t:state 64 F)ev rec:
YfLs fuel b=Some w ->mapped s ->YH ev ->Ya3 s ev rec ->
YsU s t(opcode_returned b price) ->spendable t ev+w2n w=spendable s ev.
Proof.
intros Quote M Fr Stack(pc&z&rv&Pc&Fetch&Work&Run&End).
set(en:=Ya0(Ybm(Ya5 s)pc)(w2w b))in Run.
unfold YfLs in Quote;destruct(Ygc _ _)as[[cost[p|]]|]eqn:R;try discriminate Quote.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Route&_);rewrite Route in Run.
unfold YfLr in Quote;destruct(Ybsq p)as[[[f[args q]]Shape]|];[|discriminate Quote].
destruct(YfLp q)eqn:RetQ;[|discriminate Quote].
destruct(YfLq _ RetQ)as(a& ->).
destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn;[|discriminate Quote].
destruct(YaTE body)as[[[amount tail]Code]|];[|discriminate Quote].
destruct(Yef _ tail)eqn:Static;[injection Quote as ->|discriminate Quote].
rewrite Shape in Run;destruct(Yql _ _ _ _ _ _ Run)as(vs&body' &ls&sh' &v&u&Args&Look&Body&Ret).
assert(C:code en=Yi)by exact(proj1 M).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Look)as ->;rewrite Code in Body.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
pose proof(YfLw fuel w tail entry u ev rec v Static M Fr Stack Body)as Pay.
cbn[snd]in Ret.
rewrite evaluate_eqn in Ret;cbn[evaluate_body]in Ret;destruct(eval _ _)in Ret;[destruct(_<=?_)in Ret|];try discriminate Ret;injection Ret as _<-.
change(spendable(Yl t)ev+w2n w=spendable s ev);rewrite End;exact Pay.
Qed.
End QRi.

Module QbCR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import Qoy QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y2M)YP5=true.
Proof. vm_compute;reflexivity. Qed.
Import QEo QbCP QVd Qgn Qba QjR QeV Qkw QCY Qak Qii Qap Qa6 Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg.
Lemma YfLy {F} root(start:state 64 F)key sh tail(s t:state 64 F)ev rec rv:
reached root start(DecCall key sh(strlit "stack_pop")[]tail)s ->mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(DecCall key sh(strlit "stack_pop")[]tail,s)=(Some(panSem.Return rv),t) ->
exists x z:state 64 F,mapped x/\Ya3 x ev rec/\spendable x ev=spendable s ev/\spendable z ev=spendable t ev/\
reached root start tail x/\evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros At M Fr(V&Cur&Empty&St)Run;destruct(binding_return_frame _ _ _ _ _ root start s t rv At Run)as(vs&body&ls&rt&val&mid&last&Args&Look&_&Pop&Site&Body& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YE2 Look)as ->.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct(YCi en ev 16 M Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en mid ev sp val V Read Pop)as(G&_&Cells).
pose proof(YdAb en mid ev(Some(panSem.Return val))M Fr V St Pop Logic.I)as Prev.
lazymatch type of Body with evaluate(_,?st)=_=>set(x:=st)in Body end.
exists x,last;split;[exact(YQ _ en _ _ Pop M)|split].
- unfold Ya3,YF,Ybh in*;change(globals x=globals s)in G;rewrite G;auto.
- assert(Same:spendable mid ev=spendable s ev).
{ unfold spendable,Qba.Ybi,Yj;rewrite !Cells by(intro Eq;apply Ydn in Eq;try reflexivity;discriminate);reflexivity. }
split;[exact Same|split;[|exact(conj Site Body)]].
unfold YcQ;repeat match goal with|-context[match ?x with Some _=>_|None=>_ end]=>destruct x end;reflexivity.
Qed.
Lemma YfLz {F} key sh tail(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(DecCall key sh(strlit "stack_pop")[]tail,s)=(Some(panSem.Return rv),t) ->
exists x z:state 64 F,mapped x/\Ya3 x ev rec/\spendable x ev=spendable s ev/\spendable z ev=spendable t ev/\
evaluate(tail,x)=(Some(panSem.Return rv),z).
Proof.
intros M Fr S Run;destruct(YfLy _ s key sh tail s t ev rec rv(reached_root _ _)M Fr S Run)
as(x&z&Mx&St&B&A&_&E);exists x,z;auto 7.
Qed.
Definition YfM0:=match Yh guestFn_op_blobhash with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Example blobhash_suffix_neutral:Yef(effect_function Yzb 3)YfM0=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YfM1 {F}(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(Yh guestFn_op_blobhash,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros M Fr Stack Run.
change(evaluate(DecCall(strlit "iv")(Comb[One;One;One;One])(strlit "stack_pop")[] (YaTD(strlit "charge_gas")(n2w 3)YfM0),s)=(Some(panSem.Return rv),t))in Run.
destruct(YfLz _ _ _ s t ev rec rv M Fr Stack Run)as(x&z&Mx&Sx&Before&After&Rest).
rewrite<-Before,<-After;exact(YfLw 3(n2w 3)YfM0 x z ev rec rv blobhash_suffix_neutral Mx Fr Sx Rest).
Qed.

Theorem YfM2 {F} f body(b:word 8)price(s t:state 64 F)fee ev rec:
routed_leaf(w2n b)=Some(Yld f) ->lookup_code Yi f(@nil(panSem.v 64))=Some(body,(FEMPTY,One)) ->
(forall(x u:state 64 F)rv,mapped x ->YH ev ->Ya3 x ev rec ->
evaluate(body,x)=(Some(panSem.Return rv),u) ->spendable u ev+fee<=spendable x ev) ->
mapped s ->YH ev ->Ya3 s ev rec ->YsU s t(opcode_returned b price) ->
spendable t ev+fee<=spendable s ev.
Proof.
intros Route Fn Pay M Fr St(pc&z&rv&_&_&_&Run&End).
set(en:=Ya0(Ybm(Ya5 s)pc)(w2w b))in Run.
unfold routed_leaf in Route;destruct(Ygc _ _)as[[cost[p|]]|]eqn:R;try discriminate Route;injection Route as ->.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);rewrite Eq in Run.
destruct(YaT7 f body en z rv(proj1 M)Fn Run)as(v&u&Body&Mem&G).
specialize(Pay(set_locals FEMPTY(dec_clock en))u v M Fr St Body);change(spendable(Yl t)ev+fee<=spendable s ev);rewrite End.
change(spendable z ev+fee<=spendable s ev);unfold spendable,Qba.Ybi,Yj;rewrite Mem;exact Pay.
Qed.

Example blobhash_route:routed_leaf 73=Some(Yld(strlit "op_blobhash")) /\
lookup_code Yi(strlit "op_blobhash")(@nil(panSem.v 64))=Some(Yh guestFn_op_blobhash,(FEMPTY,One)).
Proof. split;[vm_compute;reflexivity|]. unfold lookup_code.
assert(Fn:FLOOKUP Yi(strlit "op_blobhash")=Some([],(Yh guestFn_op_blobhash,One)))by(vm_compute;reflexivity).
rewrite Fn;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem YfM3 {F}(s t:state 64 F)b price ev rec:
w2n b=73 ->mapped s ->YH ev ->Ya3 s ev rec ->YsU s t(opcode_returned b price) ->
spendable t ev+3<=spendable s ev.
Proof.
intros Byte;apply(YfM2(strlit "op_blobhash") (Yh guestFn_op_blobhash)b price s t 3 ev rec);[rewrite Byte;exact(proj1 blobhash_route)|exact(proj2 blobhash_route)|].
intros x u rv M Fr St Body;rewrite(YfM1 x u ev rec rv M Fr St Body);lia.
Qed.
End QbCR.

Module QbCS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import asm.
Import Qj7 Qd4 Qcg Qac Qag QQ QG Qbg Qaf QT QN Qap QZ QY QbF QaF QdL Qbq QaU QeF Qe2 Qeo Qb4 QU Qam QJ Qsg Qaql Qaqo Qaqn Qaqu Qaqq Qaqt Qaqs Qaqr Qaqp Qaqm Q5L QII Qbm Qfa QaJ QGQ Qacq Qdy Qak QiV QaD Qc0 Qao QFt QbD Qaqw Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qgw QRi QCY QHT Qym QCs Qgn Qba QbCR QQ8 Qep.
Definition YfM4 {F} ev rec amount(s:state 64 F):=Ya3 s ev rec/\spendable s ev=amount.
Lemma YfM5 {F}(s t:state 64 F)ev rec amount:Yy t=Yy s ->
YfM4 ev rec amount s ->YfM4 ev rec amount t.
Proof. intros Eq(St&Bal);split;[exact(YhZ s t ev rec Eq St)|].
unfold spendable,Qba.Ybi,Yj;rewrite(f_equal fst Eq:memory t=memory s);exact Bal. Qed.

Lemma YfM6 {F}(s t:state 64 F)ev rec amount a b i j sp r:
mapped s ->YH ev ->eval s a=Some(ValWord i) ->eval s b=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->YfM4 ev rec amount s ->evaluate(Ye2h a b,s)=(r,t) ->
YaW r ->YfM4 ev rec amount t.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;unfold Ye2h in E;
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|];apply(YfM5 u _ ev rec amount eq_refl).
destruct Live as((Ev&Cur&Empty&base&h&cap&fp&top&B&H&C&Size&Limit&Low&Gap&Rest) &Balance).
rewrite Height in H;injection H as<-.
destruct(Ye2X en u ev i j sp base cap v M Fr Ev eq_refl eq_refl Height B Gap Size FitsI FitsJ Body)as(G&W).
assert(Slots:forall i,i<280 ->Yj u ev i=Yj s ev i).
{ intros k Hi;apply W;right;rewrite Yq by(destruct Fr as(_&Max&_);change(w2n ev+280<=2965299200)in Max;change(dimword 64)with 18446744073709551616;lia);lia. }
change(globals u=globals s)in G.
split;[unfold Ya3,YF,Ybh in*;rewrite G;split;[exact Ev|split;[exact Cur|split;[exact Empty|]]]|].
+exists base,sp,cap,fp,top;rewrite !Slots by lia;rewrite G;auto 8.
+unfold spendable,Qba.Ybi;rewrite !Slots by lia;exact Balance.
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Qkw.YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

Lemma YfM7 {F} (exchange:bool)(s t:state 64 F)ev rec v:
mapped s ->YH ev ->Ya3 s ev rec ->
evaluate((if exchange then Ye3F else Ye2r),s)=(Some(panSem.Return v),t) ->
spendable t ev=spendable s ev.
Proof.
intros M Fr St Body.
set(P:=@YfM4 F ev rec(spendable s ev)).
assert(Tail:forall stmt x y r,In stmt[Ye2i;Ye33;Ye3C] ->
mapped x ->YH ev ->P x ->evaluate(stmt,x)=(r,y) ->YaW r ->P y).
{ intros stmt x y r In Mx Field(S&B)E Good.
assert(C:Yef(effect_function Yzb 1)stmt=true)by(destruct In as[<-|[<-|[<-|[]]]];reflexivity).
destruct(YfLm stmt x y ev rec 1 r C Mx Field S E Good)as(Sy&Eq);exact(conj Sy(eq_trans Eq B)). }
assert(Pt:P t).
{ destruct exchange.
all:first[refine(Ye3S ev rec P _ _ Tail _ s t _ M Fr(conj St eq_refl)Body Logic.I)|
refine(Ye3N ev rec P _ _ Tail _ s t _ M Fr(conj St eq_refl)Body Logic.I)].
all:first[exact(fun x(S:P x)=>proj1 S)|exact(fun x y=>YfM5 x y ev rec _)|exact(fun x y a b i j sp r=>YfM6 x y ev rec _ a b i j sp r)]. }
exact(proj2 Pt).
Qed.

Theorem YfM8 {F} exchange(s t:state 64 F)b price ev rec:
w2n b=YKz exchange ->mapped s ->YH ev ->Ya3 s ev rec ->YsU s t(opcode_returned b price) ->
spendable t ev+3<=spendable s ev.
Proof.
intros Byte;destruct(Ye3q exchange)as((cost&R) &Fn).
apply(YfM2(Ye3o exchange)(Ye3p exchange)b price s t 3 ev rec);
[unfold routed_leaf;rewrite Byte,R;reflexivity|exact Fn|].
intros x u rv M Fr St Body.
assert(Run:evaluate(YaTD(strlit "charge_gas")(n2w 3)(if exchange then Ye3F else Ye2r),x)=(Some(panSem.Return rv),u))by(destruct exchange;exact Body).
pose proof(YfLv(n2w 3)_ x u ev rec rv(fun a z v=>YfM7 exchange a z ev rec v)M Fr St Run)as Eq.
change(spendable u ev+3=spendable x ev)in Eq;lia.
Qed.
End QbCS.

Module QbCT.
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
Import SourceSemantics.
Import QJ Qaf Qaa QG QT QN Qaj QQ Qah QaT Qc8 Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QPl Qb5Z Qmz Qbk QcE Qbg Qao QJ Qiu Qo2 QbJ QaU.
Definition YfM9(p:prog 64):=match p with panLang.Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "track_ancestor_access")|_=>false end.
Definition YfMA f:=YeYS f&&negb(bool_decide(f=strlit "op_blockhash") ||bool_decide(f=strlit "op_dispatch")).
Example ancestor_after_init:
forallb(cut_entry Yd3 YfM9 YfMA)(functions guestAst)=true/\
Ye7 Yd3 YfM9 YfMA QG.entry_call=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma YfMB input ctxt s0 k site args x:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YN site(strlit "track_ancestor_access")args ->
exists bs,FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs) /\w2n bs+80<=scratchStart.
Proof.
intros D start At Here;assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Bad:Ye7 Yd3 YfM9 YfMA site=false).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity. }
destruct(Yfm _ _ _(proj1 ancestor_after_init)_ _ _ _ C(proj2 ancestor_after_init)Bad At)as(q&st&K&Reach&From).
pose proof(Yc5 Yd3 _ _ _ _ C Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(YcTC input ctxt s0 k st D Reach)as(hp&Heap&Hi&bs&tab&B&_&_&Gap&Fit&_).
exists bs;split;[rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(YP _ _ C _ _ Reach)(proj2 block_pointer_after_init)From));exact B|change(w2n Yz)with scratchStart in Hi;lia].
Qed.
Theorem YfMC input ctxt s0 k x site args p ls rt r z:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start site x ->YN site(strlit "track_ancestor_access")args ->
QJ.entry_call x(strlit "track_ancestor_access")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->globals z=globals x/\forall a,scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros D start At Site Enter Run Good.
destruct(YfMB input ctxt s0 k site args x D At Site)as(bs&B&Fit).
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _ At)as C.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
destruct Enter as(vs&Args&Look&Tick);rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(off&_&Of& ->);set(en:=set_locals ls(dec_clock x))in*.
destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- split;[exact(proj1(YcwC en z bs off(n2w scratchStart)ret B Of ltac:(change(w2n(n2w scratchStart:word 64))with scratchStart;lia)Run))|].
intros a A;exact(proj2(YcwC en z bs off a ret B Of ltac:(lia)Run)).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yke _(YjP 6) (Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run).
Qed.
End QbCT.

Module QbCU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qcg Qoy QtM Qqx Qj8 QgA Qro Qqm QXx Qbg Qde.
Import SourceSemantics.
Import QuC QbBw QbBb Q7F Qxa QdJ Qjp Qrs Qo2 QaMi Qkw QaS Qaj Qau Qah.
Inductive workspace_arithmetic:=divide_words|multiply_mod|add_mod|blob_price.
Definition arithmetic_kernel op:=Yh(match op with divide_words=>guestFn_u256_divmod|multiply_mod=>guestFn_u256_mulmod|add_mod=>guestFn_u256_addmod|blob_price=>guestFn_calculate_blob_gas_price end).
Definition YfMD(p:prog 64):=match p with
|Seq(If _(panLang.Return(panLang.RStruct _))panLang.Skip) (DecCall _ _ name _ _)=>(bool_decide(name=strlit "u256_lt") ||bool_decide(name=strlit "u256_add_carry"))
|Seq(If _(panLang.Return(panLang.RStruct _))panLang.Skip) (Dec _ _(Op _[Var Global key;_])_)=>bool_decide(key=Yhq)
|DecCall _ _ name _ _=>bool_decide(name=strlit "taylor_exponential")
|_=>false end.
Example arithmetic_head_checked:Ydug YfMD=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YfME wide:YfMD(arithmetic_kernel wide)=true.
Proof. destruct wide;reflexivity. Qed.
Theorem YfMF input ctxt s0 k wide s t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(arithmetic_kernel wide)s ->evaluate(arithmetic_kernel wide,s)=(r,t) ->Yaf r ->
globals t=globals s/\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros D start At Run Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
destruct(Ydui start s YfMD _ M(Yae _ _ _ D)(YGx _ _ D)
arithmetic_head_checked(YfME wide)At)as(ws&_&Ws&hp&_&Fit&Hi).
split.
- apply fmap_eq_flookup;intro key.
exact(YbG key _(Ybx key 8)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t r C Run).
- intros a Above;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+assert(Fits:w2n ws+640<=w2n a)by(change(w2n Yz)with scratchStart in Hi;lia).
destruct wide;[exact(YfJS false start s t ws a rv M At Ws Fits Run)|exact(YfJS true start s t ws a rv M At Ws Fits Run)|exact(YfKL start s t ws a rv M At Ws Fits Run)|exact(YeQz start s t ws rv M At Ws Run a Fits)].
+change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 14)(arithmetic_kernel wide)ltac:(destruct wide;vm_compute;reflexivity)s t _ C Run).
Qed.
End QbCU.

Module QIi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qcg Qoy QtM Qqx Qj8 QgA Qro Qqm QXx Qbg Qde.
Import SourceSemantics.
Import QbCT QbCU QbCO Qaj Qau Qb3 Qj8 QbCN.
Definition YfMG f:=if bool_decide(f=strlit "u256_divmod")then Some divide_words
else if bool_decide(f=strlit "u256_mulmod")then Some multiply_mod
else if bool_decide(f=strlit "u256_addmod")then Some add_mod else if bool_decide(f=strlit "calculate_blob_gas_price")then Some blob_price else None.
Definition YfMH f:=bool_decide(f=strlit "track_ancestor_access") ||match YfMG f with Some _=>true|_=>false end.
Lemma YfMI f op:YfMG f=Some op ->
exists ps rt,FLOOKUP Yi f=Some(ps,(arithmetic_kernel op,rt)).
Proof.
unfold YfMG;repeat match goal with|-context[if bool_decide ?T then _ else _]=>destruct(bool_decide T)eqn:? end;try discriminate;
intro H;injection H as<-;match goal with E:bool_decide(_=_)=true|- _=>apply bool_decide_spec in E;subst f end;vm_compute;eauto.
Qed.
Theorem YfMJ input ctxt s0 k root origin(P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start root origin ->
(forall x z,globals z=globals x ->(forall a,scratchStart<=w2n a ->memory z a=memory x a) ->P x ->P z) ->
forall site f args,YfMH f=true ->YN site f args ->YcE root origin P site f args.
Proof.
intros D start Root Transfer site f args Selected Here x p ls rt r z At Prior Enter E Flow.
unfold YfMH in Selected;apply orb_true_iff in Selected as[Ancestor|Selected].
{ apply bool_decide_spec in Ancestor;subst f;destruct(YfMC input ctxt s0 k x site args p ls rt r z D(Yn _ _ _ _ _ _ Root At)Here Enter E Flow)as(G&W);exact(Transfer x z G W Prior). }
destruct(YfMG f)as[op|]eqn:Kind;[|discriminate].
destruct(YfMI _ _ Kind)as(ps&sh&Fn).
pose proof(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _(Yn _ _ _ _ _ _ Root At))as C.
pose proof Enter as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
assert(Body:reached QG.entry_call start(arithmetic_kernel op)(set_locals ls(dec_clock x))).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact Enter. }
destruct(YfMF input ctxt s0 k op _ z r D Body E Flow)as(G&W).
exact(Transfer x z G W Prior).
Qed.
Definition YfMK f:=YcH f||YfMH f.
Definition YZJ op:=Yws YfMK 5 op.
Example arithmetic_bank_bytes:forallb(fun n=>YZJ(n2w n))[4;5;6;7;8;9;74;64]=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfML input ctxt s0 k s z ev rec op r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start dispatcher s ->YZJ op=true ->Ya s(strlit "op")op ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(dispatcher,s)=(r,z) ->Yaf r ->Ydw s z ev rec.
Proof.
intros D start At Check Arg Fr Gap Live Run Good.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=fun x=>Ydw s x ev rec).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(Yrf s x y ev rec Eq)).
refine(YdAG dispatcher s P T YfMK _ Ms 5 op s z r Check Arg(reached_root _ _) (conj Live(fun _ _=>eq_refl))Run Good).
intros site f args Ch Here;apply orb_true_iff in Ch as[Eff|Ws].
- intros x body ls rt o y Visit(Placed&Seen)Entry Body Good0;split.
+exact(Ye14 dispatcher s ev rec Ms Fr site f args Eff Here x body ls rt o y Visit Placed Entry Body Good0).
+intros a W;exact(proj2(Ye16 dispatcher s ev rec a(memory s a)Ms Fr Gap(proj1 W)site f args Eff Here x body ls rt o y Visit(conj Placed(Seen a W))Entry Body Good0)).
- exact(YfMJ input ctxt s0 k dispatcher s P D At(fun x z=>Y55 s x z ev rec Fr Gap)site f args Ws Here).
Qed.
End QIi.

Module QbCV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qcg Qoy QtM Qqx Qj8 QgA Qro Qqm QXx Qbg Qde.
Import SourceSemantics.
Import QIi QbCO Qaj Qau QCY Qgn Qba QbCS QRi QbCR Qgw.
Definition YfMM:=YeR(Yef(effect_function Yzb 2))(effect_function YfMH 5).
Lemma YfMN input ctxt s0 k p s t ev rec v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start p s ->YfMM p=true ->YH ev ->Ya3 s ev rec ->
evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev=spendable s ev.
Proof.
intros D start At Check Fr Live Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(P:=@YfM4 HostMemory.HostMemory ev rec(spendable s ev)).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y Eq _ _;exact(YfM5 x y _ _ _ Eq)).
assert(W:forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y).
{ intros x y G Keeps((V&Cur&Empty&Stack) &Bal);split;[|rewrite(YfLh x y ev Fr Keeps);exact Bal].
unfold Ya3,YF,Ybh in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !(YFD x y ev Fr Keeps)by lia;now rewrite G. }
refine(proj2(YdDT p s P T _ _ _(YoW p s P T YfMH(YfMJ input ctxt s0 k p s P D At W)Ms 5)Ms p Check s _ t(reached_root _ _) (conj Live eq_refl)Run I)).
intros q Ch x r y Visit(St&Bal)E Flow;destruct(YfLm q x y ev rec 2 r Ch(path_mapped _ _ _ _ Ms Visit)Fr St E Flow)as(A&B);split;[exact A|congruence].
Qed.

Definition YfMO(p:prog 64):option {ksq:varname*shape*prog 64|p=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)}:=
match p as q return option {ksq|q=DecCall(fst(fst ksq))(snd(fst ksq))(strlit "stack_pop")[](snd ksq)} with
|DecCall k sh f[]tail=>match decide(f=strlit "stack_pop")with
|left E=>Some(exist _(k,sh,tail)(f_equal(fun name=>DecCall k sh name[]tail)E))|right _=>None end
|_=>None end.
Fixpoint workspace_charge_quote depth p:option(word 64):=match YaTE p with
|Some(exist _(w,tail)_)=>if YfMM tail then Some w else None
|None=>match depth,YfMO p with S n,Some(exist _(_,tail)_)=>workspace_charge_quote n tail|_,_=>None end end.
Theorem YfMP input ctxt s0 k depth:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
forall p s t v ev rec fee,reached QG.entry_call start p s ->workspace_charge_quote depth p=Some fee ->
YH ev ->Ya3 s ev rec ->evaluate(p,s)=(Some(panSem.Return v),t) ->spendable t ev+w2n fee=spendable s ev.
Proof.
intros D start;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
induction depth as[|n IH];intros p s t v ev rec fee At Check Fr St Run;
pose proof(path_mapped _ _ _ _ M At)as Ms;cbn[workspace_charge_quote]in Check;
destruct(YaTE p)as[[[w tail]Shape]|]eqn:C;try discriminate Check.
1,2:destruct(YfMM tail)eqn:Neutral;[|discriminate Check];injection Check as<-;subst p;
refine(YfLu _ start w tail s t ev rec v _ At Ms Fr St Run);
intros x u rv Reach _ Fm Sx E;exact(YfMN input ctxt s0 k tail x u ev rec rv D Reach Neutral Fm Sx E).
destruct(YfMO p)as[[[[key sh]tail]Shape]|];[|discriminate Check];subst p.
destruct(YfLy _ start key sh tail s t ev rec v At Ms Fr St Run)as(x&z&Mx&Sx&Before&After&Reach&Body).
rewrite<-Before,<-After;exact(IH tail x z v ev rec fee Reach Check Fr Sx Body).
Qed.
End QbCV.

Module QJs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCO Qj8 QCY Qgn Qba QbCQ Qbw Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QbCN QaX Qgw.
Lemma calldata_suffix_exits {F}(s t:state 64 F):evaluate(YdDX,s)<>(None,t).
Proof.
intro E;unfold YdDX in E;cbn[Yh guestFn_op_calldataload body]in E.
destruct(YbUI _ _ _ _ _ s t E)as(vs&p&ls&rt&v&u&z&_&_&_&E1&_).
destruct(YbUI _ _ _ _ _ _ _ E1)as(vs2&p2&ls2&rt2&v2&u2&z2&_&_&_&E2&_).
destruct(Ya4 _ _ _ _ E2)as(mid&_&E3).
destruct(YbUI _ _ _ _ _ _ _ E3)as(vs3&p3&ls3&rt3&v3&u3&z3&_&_&_&E4&_).
lazymatch type of E4 with evaluate(?p,?u)=_=>exact(Yaoy p eq_refl u z3 E4)end.
Qed.

Definition YfMQ:=match Yh guestFn_op_calldataload with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.

Lemma YfMR input ctxt s0 k(P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall x y,Yy y=Yy x ->P x ->P y) ->
(forall x y,globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) ->
(forall u z r,mapped u ->P u ->evaluate(YdDZ,u)=(r,z) ->Yaf r ->P z) ->
YdW QG.entry_call start P YfMQ.
Proof.
intros D start Same Scratch Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
apply YbMd;[exact Same|].
apply YbMe;[exact Same| |].
- intros x body ls rt r z At Px Enter Run Flow;destruct Enter as(vs&_&Look&_);pose proof(path_mapped _ _ _ _ M At)as Mx.
rewrite(proj1 Mx)in Look;apply(Same x z);[exact(YbQ 5(strlit "sat_word")eq_refl vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)Run)|exact Px].
- change(YdW QG.entry_call start P YdDX).
intros x r y At Px Run Flow;destruct r as[o|];[|exfalso;exact(calldata_suffix_exits _ _ Run)].
destruct(YfLo input ctxt s0 k x y(Some o)D At Run Flow)as(u&z&Mu&Gu&Wu&Push&End).
exact(Same z y End(Tail u z _ Mu(Scratch x u Gu Wu Px)Push Flow)).
Qed.

Import QtM Qqx QgA QLg Qj8 QdP QadE QeF Qe2 QbCV.
Lemma Yj7 {F} root(start origin:state 64 F)ev rec site f args:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->YcH f=true ->YN site f args ->
YcE root start(fun x=>Ydw origin x ev rec)site f args.
Proof.
intros M Fr Gap Eff Here x body ls rt r y Visit(Placed&Seen)Entry Body Good;split.
- exact(Ye14 root start ev rec M Fr site f args Eff Here x body ls rt r y Visit Placed Entry Body Good).
- intros a W;exact(proj2(Ye16 root start ev rec a(memory origin a)M Fr Gap(proj1 W)site f args Eff Here x body ls rt r y Visit(conj Placed(Seen a W))Entry Body Good)).
Qed.
Lemma YfMS input ctxt s0 k origin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YH ev ->w2n rec+104<=w2n ev ->
YdW QG.entry_call start(fun x=>Ydw origin x ev rec)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>Ydw origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Ord:forall p,Yef(effect_function YcH 2)p=true ->YdW QG.entry_call start P p).
{ intros p Ch. apply(YfLc _ start origin ev rec(fun _=>false)2 M Fr Gap ltac:(intros q H;discriminate H)).
apply YdDe;exact Ch. }
apply YbMe;[exact(fun s t=>Yrf origin s t ev rec)| |].
- apply(Yj7 _ start origin ev rec _(strlit "stack_pop") []M Fr Gap eq_refl);split;reflexivity.
- apply YbMb.
+apply Ord;vm_compute;reflexivity.
+refine(YfMR input ctxt s0 k P D(fun x y=>Yrf origin x y ev rec) (fun x y=>Y55 origin x y ev rec Fr Gap)_).
intros u z r Mu Seen Push Good;apply(YfLc _ u origin ev rec(fun _=>false)2 Mu Fr Gap ltac:(intros q H;discriminate H)YdDZ ltac:(apply YdDe;vm_compute;reflexivity)u r z(reached_root _ _)Seen Push).
*destruct r;exact Good||contradiction.
Qed.

Lemma YfMT input ctxt s0 k s t ev rec rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_calldataload)s ->mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(Yh guestFn_op_calldataload,s)=(Some(panSem.Return rv),t) ->spendable t ev+3=spendable s ev.
Proof.
intros D start At M Fr St E;set(fee:=YaTD(strlit "charge_gas")(n2w 3)YfMQ).
change(evaluate(DecCall(strlit "start")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(YfLy _ start _ _ fee s t ev rec rv At M Fr St E)as(x&z&Mx&Sx&Bs&Bt&Site&Body).
rewrite<-Bs,<-Bt;refine(YfLu _ start(n2w 3)YfMQ x z ev rec rv _ Site Mx Fr Sx Body).
intros y u v Reach My Fm Sy End;set(P:=@YfM4 HostMemory.HostMemory ev rec(spendable y ev)).
assert(Scratch:forall x1 x2,globals x2=globals x1 ->(forall a,scratchStart<=w2n a ->memory x2 a=memory x1 a) ->P x1 ->P x2).
{ intros x1 x2 G Keeps((V&Cur&Empty&Stack) &Bal);split;[|rewrite(YfLh x1 x2 ev Fr Keeps);exact Bal].
unfold Ya3,YF,Ybh in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !(YFD x1 x2 ev Fr Keeps)by lia;now rewrite G. }
refine(proj2(YfMR input ctxt s0 k P D(fun x z=>YfM5 x z _ _ _)Scratch _ y _ u Reach(conj Sy eq_refl)End I)).
intros w last r Mw(Sw&Bal)Push Good;assert(Flow:YaW r)by(destruct r;exact Good||contradiction).
destruct(YfLm YdDZ w last ev rec 2 r ltac:(vm_compute;reflexivity)Mw Fr Sw Push Flow)as(A&B);split;[exact A|congruence].
Qed.
End QJs.

Module QwH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu.
Lemma Y5a {F}(s t:state 64 F)ev rec op:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->Ydw s z ev rec) ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(grade&W).
destruct(Yhj s t op grade(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Keep);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;split.
+exact(Yer u t ev rec(f_equal(@Yy _)End)(Y64 entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(Ye1E entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.
Theorem YSH input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->YZJ op=true ->
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->Yay s ev rec ->evaluate(YA,s)=(None,t) ->
Ydw s t ev rec.
Proof.
intros D start Root GoodOp Fetch M Fr Gap Live Call.
set(en:=Ya0 s op).
pose proof(YiO _ start s t op(proj1 M)Root Fetch Call)as Reach.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Ydw s z ev rec).
{ intros z r Run Good;exact(YfML input ctxt s0 k en z ev rec op r D Reach GoodOp eq_refl Fr Gap Live Run Good). }
exact(Y5a s t ev rec op Fetch M Fr Gap Action Call).
Qed.
End QwH.

Module QnY.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac QbL Qb4 Qx4 Qa0 QaX Qc4.
Lemma YD3 {F}(s t:state 64 F)k other:
code s=Yi ->evaluate(YV,s)=(None,t) ->source_work YI YV s=Some k ->
YbS s t other ->YbS s t k.
Proof.
intros C E W(w&end_&cost&Selected&Yes&_).
destruct(YahK _ _ _ _ _ _ _ E W)as(v&fin&b& [= <-] &Body&B& -> &K).
destruct(YahQ _ _ _ _ _ Body B)as(mid&j&h&Sel&J&Finish&H& ->).
change(evaluate(YfU,Ya5 s)=(None,mid))in Sel.
rewrite Sel in Selected;injection Selected as<-.
destruct(YahL _ _ _ Sel J)as[(D&Data&Choices)|(pc&u&n&Pc&Call&N& -> & ->)].
- exists mid,fin,h;split;[exact Sel|split;[exact D|split;[exact Data|split;[exact Finish|split;[exact H|split;[reflexivity|]]]]]].
change(k=2+(1+j+h))in K;lia.
- assert(D:Ya u(strlit "done")(n2w 0)).
{ unfold Ya;rewrite(YahS(Ybm(Ya5 s)pc)u n C Call N).
unfold Ybm,Ya5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
lazymatch type of Yes with Ya ?last _ _=>assert(Dl:Ya last(strlit "done")(n2w 0))end.
{ unfold YcQ,Ya;cbn[set_locals set_var locals res_var].
repeat match goal with|- context[match ?x with Some _=>_|None=>_ end]=>destruct x end;
rewrite ?FLOOKUP_UPDATE,?FLOOKUP_DOMSUB;exact D. }
unfold Ya in Yes,Dl;rewrite Dl in Yes;discriminate Yes.
Qed.
End QnY.

Module QnH.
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
Import Qbc QzH QT Qaw QU QZ Qay Qap QaD QN QQ Qdt Qak QaG QaK Qbf.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Qat QaE QhP QaZ QaH QY Qa6 Qqn QeV QEG QEL Qx0 Qc0 QhY Qbm QeX QmG Qc7.

Import QaJ Qwj QcK Qdh Qac Qb4 Qx4 Qa0 QaX QnV Qjo QJ Qaa QbL Qbf QAM QnY Qc4.
Lemma YlR {F} root(start s t:state 64 F)k pc:
code s=Yi ->reached root start YV s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some k ->~YbS s t k ->
eval s(Yba(strlit "ev")0)=Some pc ->
reached root start YA(Ybm(Ya5 s)pc).
Proof.
intros C At Run Work Other Pc;pose proof Run as E.
destruct(YbMQ _ _ _ _ _ _ _ _ At E)as(x&fin& [= <-] &Sq&B& ->).
destruct(Ya4 _ _ _ _ B)as(mid&Left&Right).
assert(Visit:reached root start YfU(Ya5 s))by(eapply reached_child;[exact Sq|apply seq_left_run]).
destruct(YbMR _ _ _ _ Visit Left)as[(D&Data)|(p&u&P0&Path&Call&End)].
- exfalso;apply Other;destruct(YaN YI Ybv mid)as(j&Cost).
apply(YD3 s _ k(12+j)C Run Work).
exists mid,fin,j;split;[exact Left|split;[exact D|split;[exact Data|split;[exact Right|split;[exact Cost|split;[reflexivity|auto]]]]]].
- change(eval s(Yba(strlit "ev")0)=Some p)in P0;rewrite Pc in P0;injection P0 as<-;exact Path.
Qed.
End QnH.

Module QbCW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qcg Qoy QtM Qqx Qj8 QgA Qro Qqm QXx Qbg Qde.
Import SourceSemantics.
Import QbCV QIi QnH Qc4 Qep Qb4 QVd Qgn Qba Qsg Qgw QO6 QXS QDS Qiu Qu5 Qau Qaj Qdt Qay.
Definition YfMU(n:N):=match n with 4=>guestFn_op_div|5=>guestFn_op_sdiv|6=>guestFn_op_mod|7=>guestFn_op_smod|8=>guestFn_op_addmod|64=>guestFn_op_blockhash|74=>guestFn_op_blobbasefee|_=>guestFn_op_mulmod end.
Definition YfMV(n:N):=strlit(match n with 4=>"op_div"|5=>"op_sdiv"|6=>"op_mod"|7=>"op_smod"|8=>"op_addmod"|64=>"op_blockhash"|74=>"op_blobbasefee"|_=>"op_mulmod" end).
Definition YfMW(n:N):word 64:=if n<=?7 then n2w 5 else if n=?74 then n2w 2 else if n=?64 then n2w 20 else n2w 8.
Lemma YfMX n:In n[4;5;6;7;8;9;74;64] ->
(exists cost,Ygc(n2w n)dispatcher=Some(cost,Some(Yld(YfMV n)))) /\
FLOOKUP Yi(YfMV n)=Some([],(Yh(YfMU n),One)) /\
workspace_charge_quote 3(Yh(YfMU n))=Some(YfMW n) /\ 1<=w2n(YfMW n).
Proof. intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]. all:split;[vm_compute;eexists;reflexivity|split;[vm_compute;reflexivity|split;vm_compute;reflexivity||discriminate]].
Qed.

Lemma YfMY {F} root(start s t:state 64 F)f body rv:
code s=Yi ->FLOOKUP Yi f=Some([],(body,One)) ->reached root start(Yld f)s ->
evaluate(Yld f,s)=(Some(panSem.Return rv),t) ->
reached root start body(set_locals FEMPTY(dec_clock s)).
Proof.
intros C Fn At Run;pose proof(Yxk _ _ Fn)as L.
assert(Tick:clock s<>0).
{ destruct(Ydq _ _ _ _ _(Ymh(panLang.Call(Some(None,None))f[])eq_refl)Run)as(u&Call&_).
exact(Yet9 _ _ _ s u Call). }
eapply reached_child;[exact(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))|].
assert(Enter:QJ.entry_call s f[]body FEMPTY One)by(exists[];split;[reflexivity|rewrite C;auto]).
exact(called_run _ _ _ _ _ _ _ Enter).
Qed.

Lemma YfMZ input ctxt s0 k(b:word 8)price s t j ev rec f p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YV s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some j ->~YbS s t j ->
(exists cost,Ygc(w2w b:word 64)dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(p,One)) ->
(forall x u rv,reached QG.entry_call start p x ->mapped x ->Ya3 x ev rec ->
evaluate(p,x)=(Some(panSem.Return rv),u) ->spendable u ev+1<=spendable x ev) ->YH ev ->Ya3 s ev rec ->YsU s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other(cost&R)Fn Pay Fr St(pc&z&rv&Pc&Fetch&Grade&Body&End).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(YlR _ start s t j pc(proj1 Ms)At Run Work Other Pc)as Caller.
destruct(YnJ s t j(proj1 Ms)Run Work)as[Clean|(pc2&u&byte&h&P0&B0&Call&_)];[contradiction|].
rewrite Pc in P0;injection P0 as<-;set(a:=Ybm(Ya5 s)pc)in*;set(en:=Ya0 a(w2w b))in*.
pose proof(YiO _ start a u(w2w b)(proj1 Ms)Caller Fetch Call)as Dispatch.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);rewrite Eq in Body.
pose proof(YfMY _ start en z _ _ rv(proj1 Ms)Fn Leaf Body)as Inner.
destruct(YaT7 _ _ en z rv(proj1 Ms) (Yxk _ _ Fn)Body)as(v&last&E&Mem&G).
pose proof(Pay _ last v Inner Ms St E)as Debit.
change(spendable(Yl t)ev+1<=spendable s ev);rewrite End;change(spendable z ev+1<=spendable s ev).
unfold spendable,Qba.Ybi,Yj;rewrite Mem;exact Debit.
Qed.
Theorem YfMa input ctxt s0 k b price s t j ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YV s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some j ->~YbS s t j ->
In(w2n b)[4;5;6;7;8;9;74;64] ->YH ev ->Ya3 s ev rec ->YsU s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Member Fr.
destruct(YfMX _ Member)as(Route&Fn&Quote&Pos).
apply(YfMZ input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other Route Fn);[|exact Fr].
intros x u rv Inner M St E;pose proof(YfMP input ctxt s0 k 3 D _ x u rv ev rec _ Inner Quote Fr St E);lia.
Qed.
End QbCW.

Module QKI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QJs QwH QbCW Qgw Qu5 QDS Qgn.
Example calldata_nullary_route:
(exists cost,Ygc(n2w 53)dispatcher=Some(cost,Some(Yld(strlit "op_calldataload")))) /\
FLOOKUP Yi(strlit "op_calldataload")=Some([],(Yh guestFn_op_calldataload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.

Lemma YfMb {F}(s t:state 64 F)f r:evaluate(Yld f,s)=(r,t) ->Yaf r ->clock s<>0.
Proof.
intros Run Good Zero;unfold Yld in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
destruct(lookup_code(code s)f[])as[[p[ls sh]]|]in Run;[rewrite Zero in Run|];injection Run as<- <-;contradiction.
Qed.

Import Qbw.
Theorem YfMc input ctxt s0 k s t ev rec(op:word 64)f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
YdW QG.entry_call start(fun x=>Ydw s x ev rec)body ->
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord op) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=Ya0 s op).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
apply(Y5a s t ev rec op Fetch M Fr Gap);[|exact Call].
intros z r Run Good;fold en in Run.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>Ydw s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Yrf s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside(conj Live(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction.
Qed.
Theorem YfMd input ctxt s0 k s t ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 53)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros D start;destruct calldata_nullary_route as(R&Fn).
intros Site Fetch M Fr Gap;exact(YfMc input ctxt s0 k s t ev rec _ _ _ D R Fn(YfMS input ctxt s0 k s ev rec D Fr Gap)Site Fetch M Fr Gap).
Qed.
Theorem YfMe input ctxt s0 k b price s t j ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YV s ->evaluate(YV,s)=(None,t) ->
source_work YI YV s=Some j ->~YbS s t j ->
w2n b=53 ->YH ev ->Ya3 s ev rec ->YsU s t(opcode_returned b price) ->
spendable t ev+1<=spendable s ev.
Proof.
intros D start At Run Work Other Byte Fr;destruct calldata_nullary_route as(Route&Fn).
assert(R:exists cost,Ygc(w2w b:word 64)dispatcher=Some(cost,Some(Yld(strlit "op_calldataload")))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;exact Route. }
apply(YfMZ input ctxt s0 k b price s t j ev rec _ _ D At Run Work Other R Fn);[|exact Fr].
intros x u rv Reach M St E;pose proof(YfMT input ctxt s0 k x u ev rec rv D Reach M Fr St E);lia.
Qed.
End QKI.

Module QbCX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp ProtectedGlobal QbX Qae Qaa.
Import QdB Qak QeV QjR Qkr QkD QY QZ Qhz Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qeo Qkf QbF Qlu Qbq Qag Qj7 QkW QiV.

Import QdH QQC QSo Qmw QdX QUU QU7 QSy QVb QSp QAC Qi8 Qjv Qqi QPs QpU QBl Qad4 QGi Qgl QkM QbA9 QRN QGK Qd4 QdL QBo Qnr Qrb QwR QbI QaG Qce QnO QBk QbZ Qbn.

Import QNm QA5 Qkn Qba Qd9 QJp QLg QkA Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QHT QO6 Qym QtZ Qkw QqE QJg QbAA Qaql QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QwY Qqm QtM Qro Qbz QgA Qqx Qh7 Qbc QQ Qaq QwG QiP QN2 QbP QaS Qad Qa1 Qgw QXS Q0Q Q1a Qah Qcg Qaqc QHS Qaqd QGQ Qzm Qc4 Qb4 Q5f Qb3 QeF QCs Qj8 QN4 Qfb QeZ Qf4 Qgy Qd3 QaJ Qat QaE Qtn Qet QU8 QPM QR3 QeN Qkm QfN.
Open Scope N_scope.

Definition xinvQ {F}(Q:word 64->N->Prop)(ev rec:word 64)tail l(x:state 64 F):=xinv ev rec tail l x/\segQ Q x ev.

Lemma segQ_mem {F}(Q:word 64->N->Prop)(x y:state 64 F)ev:memory y=memory x ->segQ Q x ev ->segQ Q y ev.
Proof.
intros Mem Sq b len(tab&keys&nodes&ord&cap&T&K&N&O&C&R);apply Sq.
unfold Yj in*;rewrite Mem in T,K,N,O,C;exists tab,keys,nodes,ord,cap;unfold Yj;auto 10.
Qed.

Lemma xinvQ_data {F}(Q:word 64->N->Prop)(x y:state 64 F)root stack ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->Yy y=Yy x ->memaddrs y=memaddrs x ->xinvQ Q ev rec tail l x ->xinvQ Q ev rec tail l y.
Proof. intros N D A(X&S);exact(conj(Yhg x y root stack ev rec tail l N D A X)(segQ_mem Q x y ev(f_equal fst D)S)). Qed.

 
Lemma segQ_five {F}(Q:word 64->N->Prop)(s t:state 64 F)ev tab:
Yj s ev 136=panSem.Word tab ->memory t(ev+n2w 136)%w=memory s(ev+n2w 136)%w ->
(forall i,List.In i[32;40;48;80] ->memory t(tab+n2w i)%w=memory s(tab+n2w i)%w) ->segQ Q s ev ->segQ Q t ev.
Proof. intros T K Kh Sq b len R;exact(Sq b len(YBJ s t ev tab b len T K Kh R)). Qed.

 
Lemma segQ_scratch {F}(Q:word 64->N->Prop)(s t:state 64 F)ev rec:
Yct s ev rec ->YH ev ->(forall a,scratchStart<=w2n a ->memory t a=memory s a) ->segQ Q s ev ->segQ Q t ev.
Proof.
intros(tab&keys&nodes&ord&cap&size&stride&T&_&(O1&O2&O3&O4&O5) &_)Fr Keep.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
apply(segQ_five Q s t ev tab T).
- apply Keep;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i I;apply Keep;rewrite Yq by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);nia.
Qed.

Lemma xinv_phraseQ {F}(Q:word 64->N->Prop)stmt(x y:state 64 F)root stack ev rec tail l fuel rr:
nested_frames root stack((ev,rec)::tail) ->Yef(effect_function YcH fuel)stmt=true ->mapped x ->
xinvQ Q ev rec tail l x ->evaluate(stmt,x)=(rr,y) ->YaW rr ->xinvQ Q ev rec tail l y.
Proof.
intros N Checked Mx(Lx&Sq)E Good;split;[exact(YfBA stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good)|].
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YQL x ev rec tail Px)as(hp&Hp).
exact(proj2(stack_phrase_packetQ Q stmt x y root stack ev rec tail l hp fuel rr Checked Mx N Px Hp Sx L88 Plx E Good Sq)).
Qed.

Lemma xinv_caughtQ {F}(Q:word 64->N->Prop)(z t:state 64 F)root stack ev rec tail l exn:
mapped z ->nested_frames root stack((ev,rec)::tail) ->xinvQ Q ev rec tail l z ->
FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(YvR,z)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Mz N(Lz&Sq)Er Handler;split;[exact(YfBH z t root stack ev rec tail l exn Mz N Lz Er Handler)|].
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
destruct(Yhs z t exn(proj1 Mz)Er Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock z))in*.
pose proof Lz as(Sz&Pz&_&_).
pose proof Sz as((Ev&Cur&Empty&_) &_&_).
pose proof(YcD z ev rec Sz)as Rlow.
destruct(YQL z ev rec tail Pz)as(hpz&Hpz).
destruct(exception_keeps_packetQ Q entry u root stack ev rec tail hpz err v N Pz Hpz Mz Empty Ev Cur Rlow Arg Body Sq)as(_&Su).
exact(segQ_mem Q u t ev(f_equal(@memory 64 F)End)Su).
Qed.

Theorem xinv_immediate_suffixQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvQ Q ev rec tail l s ->evaluate(YPn,s)=(r,t) ->Yaf r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size(Live&Sq)Run Good.
destruct(YaM _ _ _ N)as((Fr&Gap&_) &_).
pose proof Live as(Ls&Ps&Pl&L88).
pose proof(YcD s ev rec Ls)as Low.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCN s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCP s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQu,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCO x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCQ x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
change(w2n Yz)with scratchStart in Fit.
assert(KeepU:forall a,(w2n a+8<=w2n hp \/scratchStart<=w2n a) ->memory u a=memory s a).
{ intros a A;rewrite Outside;[now rewrite Mem|destruct A;[left;lia|right;lia]]. }
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Lu:xinv ev rec tail l u).
{ assert(Su:Yay u ev rec).
{ apply(Ye1P s u ev rec Fr Gap Gl);[|exact Ls].
intros addr High;apply KeepU;right;lia. }
pose proof Ps as(Act&Tl&_).
assert(Seg:forall p q b len,List.In(p,q)((ev,rec)::tail) ->Yev s p b len ->forall a,YB b len a ->memory u a=memory s a).
{ intros p q b len In Rs a Cw;apply KeepU;left.
assert(Pp:YBF s p q)by(destruct In as[E|In];[injection E as<- <-;exact(YeK s ev rec Act)|exact(YeK s p q(Tl p q In))]).
destruct(YGR s p q b len a Pp Rs Cw)as(h&H&Lo2&_).
rewrite Hp in H;injection H as<-;exact Lo2. }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall i,i<=232 ->memory u(ev+n2w i)%w=memory s(ev+n2w i)%w)by(intros i I;apply KeepU;right;rewrite Off by lia;lia).
split;[exact Su|split;[|split]].
- apply(YfAb s u root stack ev rec tail hp N Ps Hp(YzT s u M Mu)).
+intros low L;unfold YaJ in*;rewrite Gl;exact L.
+intros a A;apply KeepU;right;lia.
+exact Seg.
- intros b0 c Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Pl b0 c Bb Cc).
- unfold Yj;rewrite Fk by lia;exact L88. }
assert(Flow:YaW r)by(destruct r;exact Good||exact Logic.I).
assert(Squ:segQ Q u ev)by exact(segQ_scratch Q s u ev rec(proj1 Ps)Fr(fun a A=>KeepU a(or_intror A))Sq).
pose proof(xinv_phraseQ Q YQu u z root stack ev rec tail l 2 r N immediate_tail_checked Mu(conj Lu Squ)Tail Flow)as Lz.
apply(xinvQ_data Q z t root stack ev rec tail l N(eq_trans End Last));[|exact Lz].
apply YzT;[exact(YQ _ _ _ _ Tail Mu)|exact(YQ _ _ _ _ Run M)].
Qed.

Lemma xinv_immediate_bodyQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp nbytes r:
mapped s ->nested_frames root stack((ev,rec)::tail) ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
xinvQ Q ev rec tail l s ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->xinvQ Q ev rec tail l t.
Proof.
intros M N Hp Hi Arg Size Live Run Good;rewrite(YbVB s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(xinv_phraseQ Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Good).
- pose proof(xinv_phraseQ Q(push_charge nbytes)s u root stack ev rec tail l 1 _ N(push_charge_checked nbytes)M Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhE s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
exact(xinv_immediate_suffixQ Q u t root stack ev rec tail l hp nbytes r(YQ _ _ _ _ E M)N(eq_trans Ptr Hp)Hi A Size Lu Run Good).
Qed.

Theorem xinv_immediate_dispatchQ {F}(Q:word 64->N->Prop)b(s t:state 64 F)root stack ev rec tail l hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->xinvQ Q ev rec tail l t.
Proof.
intros Range O M N Hp Hi Live Run Good;pose proof(YbtH b Range)as L.
unfold routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtK b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybtd b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(xinv_immediate_bodyQ Q en u root stack ev rec tail l hp _ result M N Hp Hi A Size Live Body G)as Lu.
apply(xinvQ_data Q u t root stack ev rec tail l N End);[|exact Lu].
apply YzT;[exact(YQ _ _ _ _ Body M)|exact(YQ _ _ _ _ Run M)].
Qed.

Theorem xinv_push_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp b:
95<=b<=127 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
xinvQ Q ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Hp Hi Live Call.
set(en:=Ya0 s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;exact(xinv_immediate_dispatchQ Q b en z root stack ev rec tail l hp r Range eq_refl M N Hp Hi Live Run Good). }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- pose proof(Transfer z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Theorem xinv_static_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l op fuel:
Yws YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Live Call;set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvQ Q ev rec tail l z).
{ intros z r Run Flow;unfold Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(xinv_phraseQ Q leaf en z root stack ev rec tail l fuel r N Check M Live Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Import QbA9 QHT.
Theorem swap_dispatch_packetQ {F}(Q:word 64->N->Prop)b(s t:state 64 F)root stack ev rec tail l r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->xinvQ Q ev rec tail l t.
Proof.
intros Range O M N Live Run Flow.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Fe as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
set(P:=fun x:state 64 F=>xinvQ Q ev rec tail l x).
change(P t).
refine(YfAu ev rec P _ _ _ _ b s t r Range O M Fe _ Run Flow).
- intros x y D A H;exact(xinvQ_data Q x y root stack ev rec tail l N D A H).
- intros x((Sx&_) &_);exact(proj1 Sx).
- intros stmt x y fuel rr Checked Mx Fx Lx E Good;exact(xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Good).
- intros x y i j sp rv Mx Fx I J H Li Lj((Sx&Px&Plx&Lx) &Sq)E.
destruct(YQL x ev rec tail Px)as(hp&Hp).
destruct(Ye2b x y ev rec i j sp rv Mx Fx Gap I J H Li Lj Sx E)as(Sy&_).
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h&c&fp&top&B&Hh&C&Size&Limit&Floor&Fit&Top&Fpt&Lo&Order&End).
rewrite H in Hh;injection Hh as<-.
destruct(Ye2X x y ev i j sp b0 c rv Mx Fx Ev I J H B Fit Size Li Lj E)as(G&Keep).
assert(Off:forall k,k<=232 ->w2n(ev+n2w k)%w=w2n ev+k)by(intros k K;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall k,k<=232 ->memory y(ev+n2w k)%w=memory x(ev+n2w k)%w)by(intros k K;apply Keep;unfold Ylw;rewrite Off by lia;lia).
assert(Bk:forall b1 c1,Yj x ev 8=panSem.Word b1 ->Yj x ev 232=panSem.Word c1 ->
(forall l',Yj x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1]. }
destruct(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)as(Py&Sqy).
split;[split;[exact Sy|split;[exact Py|split]]|exact Sqy].
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Fk in Bb,Cc by lia;exact(Plx b1 c1 Bb Cc).
+unfold Yj in*;rewrite Fk by lia;exact Lx.
- exact Live.
Qed.

Theorem swap_byte_packetQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l b:
144<=b<=159 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Range Fetch M N Live Call;set(en:=Ya0 s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvQ Q ev rec tail l z)
by(intros z r Run Good;exact(swap_dispatch_packetQ Q b en z root stack ev rec tail l r Range eq_refl M N Live Run Good)).
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

Lemma xinv_positionsQ {F}(Q:word 64->N->Prop)(x y:state 64 F)root stack ev rec tail l i j sp rv:
nested_frames root stack((ev,rec)::tail) ->mapped x ->Ya x(strlit "i")i ->Ya x(strlit "j")j ->
Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->xinvQ Q ev rec tail l x ->
evaluate(Yh guestFn_stack_swap_positions,x)=(Some(panSem.Return rv),y) ->xinvQ Q ev rec tail l y.
Proof.
intros N Mx I J H Li Lj(Lx0&Sq)E;split;[exact(YfBB x y root stack ev rec tail l i j sp rv N Mx I J H Li Lj Lx0 E)|].
pose proof Lx0 as(Sx&Px&Plx&Lx).
destruct(YQL x ev rec tail Px)as(hp&Hp).
assert(Bk:forall b1 c1,Yj x ev 8=panSem.Word b1 ->Yj x ev 232=panSem.Word c1 ->
(forall l',Yj x ev 88=panSem.Word l' ->w2n l'+24<=w2n b1) \/w2n b1+32*w2n c1<=w2n rec+104).
{ intros b1 c1 Bb Cc;destruct(Plx b1 c1 Bb Cc)as[P1|P1];[left;intros l' L';rewrite Lx in L';injection L' as<-;exact P1|right;exact P1]. }
exact(proj2(swap_keeps_packetQ Q x y root stack ev rec tail i j sp hp rv N Px Hp Mx I J H Li Lj Sx Bk E Sq)).
Qed.

Lemma xinv_positionedQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l left_arg right_arg i j sp r:
nested_frames root stack((ev,rec)::tail) ->mapped s ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
xinvQ Q ev rec tail l s ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaW r ->
xinvQ Q ev rec tail l t.
Proof.
intros N M Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(xinvQ_data Q u(set_locals(locals s)u)root stack ev rec tail l N eq_refl eq_refl).
exact(xinv_positionsQ Q en u root stack ev rec tail l i j sp v N M eq_refl eq_refl Height FitsI FitsJ Live Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

Theorem extended_swap_packetQ {F}(Q:word 64->N->Prop)exchange(s t:state 64 F)root stack ev rec tail l:
eval s Yaq=Some(ValWord(n2w(YKz exchange))) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
xinvQ Q ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Fetch M N Live Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
set(en:=Ya0 s(n2w(YKz exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->xinvQ Q ev rec tail l z).
{ intros z r Run Good;destruct(Ye3q exchange)as(Route&Look).
apply(YfB9 en z _ _ _(xinvQ Q ev rec tail l)r Route Look eq_refl M
(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:xinvQ Q ev rec tail l entry)by exact Live.
destruct exchange;
[refine(YfB8 ev rec(xinvQ Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)|
refine(YfB7 ev rec(xinvQ Q ev rec tail l)_ _ _ _ entry u out M Fe S Body Flow)].
all:first[exact(fun x(w:xinvQ Q ev rec tail l x)=>proj1(proj1(proj1 w)))
|exact(fun x y D A=>xinvQ_data Q x y root stack ev rec tail l N D A)
|exact(fun x y a b i j sp r Mx _ Le Ri H Li Lj Lx E Fl=>xinv_positionedQ Q x y root stack ev rec tail l a b i j sp r N Mx Le Ri H Li Lj Lx E Fl)
|exact(fun stmt x y fuel rr Checked Mx _ Lx E Fw=>xinv_phraseQ Q stmt x y root stack ev rec tail l fuel rr N Checked Mx Lx E Fw)
|idtac].
}
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w(YKz exchange))k(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Lz;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
exact(xinv_caughtQ Q caught t root stack ev rec tail l exn Mz N Lz eq_refl Handler).
Qed.

 
Theorem xinv_extended_bank_byteQ {F}(Q:word 64->N->Prop)(s t:state 64 F)root stack ev rec tail l hp b:
YpZ b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
xinvQ Q ev rec tail l s ->evaluate(YA,s)=(None,t) ->xinvQ Q ev rec tail l t.
Proof.
intros Check Fetch M N Hp Hi Live Call;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(extended_swap_packetQ Q false s t root stack ev rec tail l Fetch M N Live Call).
+exact(extended_swap_packetQ Q true s t root stack ev rec tail l Fetch M N Live Call).
- apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up.
exact(swap_byte_packetQ Q s t root stack ev rec tail l b(conj Lo Up)Fetch M N Live Call).
+apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
exact(xinv_push_byteQ Q s t root stack ev rec tail l hp b(conj A B)Fetch M N Hp Hi Live Call).
*exact(xinv_static_byteQ Q s t root stack ev rec tail l _ 3 Static Fetch M N Live Call).
Qed.
End QbCX.

Module QAt.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import Qcg Q9R Q9S Qae Qad Qe2 QMU QtZ Q92 QCs QRR Qak QVC Qu5 Qb3t Qb3u Qi5 QaR Qcu QeN Qu1 Qbp Qoy QaJ.

 
Lemma YfMf {F}(a out:state 64 F)ev rec(op:word 8)bs tx msg fence first owns:
YeJ a op ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 a ev rec ->
evaluate(YA,a)=(None,out) ->
Y7 a bs tx msg fence first owns ->Y7 out bs tx msg fence first owns/\
(forall k,List.In k Yiy ->FLOOKUP(globals out)k=FLOOKUP(globals a)k).
Proof.
intros Test Fetch Ma Fr Low Gap St Body Rt.
pose proof Rt as(h&old&fresh&warm&H&Ah&Hi&_).
destruct(YFu a out ev rec h op Test Fetch Ma Fr Low Gap St H Hi Body)as(_&K&W).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
assert(Kh:FLOOKUP(globals out)(strlit "heap_ptr")=FLOOKUP(globals a)(strlit "heap_ptr"))by(apply K;vm_compute;tauto).
split;[|exact K].
apply(YFz a out bs tx msg fence first h h owns Rt H);
[unfold Yo in*;rewrite Kh;exact H|exact Ah|lia|apply K;vm_compute;tauto|apply K;vm_compute;tauto|exact Dom|exact Be|exact W].
Qed.

 



Import Qj8 QCs Qtn QbCX QR3 Qet Qqx Qh7 QgA QfN QoN QbP QwG Qzm Qfb Qb3 Qkm.
Lemma YfMg(op:word 8):YpZ(w2n op)=true ->Yesp op.
Proof.
intros C;unfold Yesp;apply orb_true_iff in C as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;right;right;right;right;right;
[exists false|exists true];exact A.
- unfold YdDO in Old;apply orb_true_iff in Old as[Swap|Placed].
+apply andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up;right;right;left;lia.
+unfold YdCe in Placed;apply orb_true_iff in Placed as[Imm|Static].
*apply andb_true_iff in Imm as(A&B);apply N.leb_le in A,B;right;left;lia.
*left;exact Static.
Qed.

 
Theorem YfMh {F}(a out:state 64 F)root stack ev rec tail l hp(op:word 8)bs tx msg fence first:
YpZ(w2n op)=true ->eval a Yaq=Some(ValWord(w2w op)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
xinv ev rec tail l a ->evaluate(YA,a)=(None,out) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Check Fetch M N Hp Hi Live Call(owns&Rt&Res).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&_&_).
pose proof(YcD a ev rec Sx)as Low.
destruct(YfMf a out ev rec op bs tx msg fence first owns(or_introl(YfMg op Check))Fetch M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' &_).
assert(Fetch':eval a Yaq=Some(ValWord(n2w(w2n op))))by exact Fetch.
destruct(xinv_extended_bank_byteQ(Yev a ev)a out root stack ev rec tail l hp(w2n op)Check Fetch' M N Hp Hi
(conj Live(fun b len R=>R))Call)as(_&SqOut).
destruct(Ye3u a out ev rec hp(w2n op)Check Fetch' M Fe Low Gap Hp Hi Sx Call)as(_&Obs).
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r;exact(Res ev rec(or_introl eq_refl)b len(SqOut b len Seg)).
- destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fr).
pose proof Ps as(_&Tl&_).
pose proof(YeK a p r(Tl p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x).
{ intros x X;apply Obs;split;[right;exact X|].
intro Ex;subst x;rewrite Yq in X by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Res p r(or_intror I)b len);apply(YBJ a out p tab' b len Q136);[|intros i Ii|exact Seg].
+apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.
End QAt.

Module QgF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW QiV Qnr QJa QJe QII QK3 QqB Qdy QKy Qa6 QlJ QdL QI8 QjK Qig QIu Qd4 QaK QaD Qbc.
Import asm.
Import lemmas.
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qoy Qj8 QXx Qbg Qde QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.
Import QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QtZ Q6j QdH QQC QSo Qcg Qmw QdX QwY Qqm QUU QU7 QSy QVb QSp Qro QAC QA5 Qi8 Qjv Qqi Qba Qd9 Qbn QPs Qqx QtM QpU QBl Qad4 QGi Qgl QwG Q5f QRN QfN QiP Qkm QN2 QsJ QbP QEo Qoy QdB Qkf QDa QGK QbCN QSN QkM.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

 
Definition cellP {F}(x:state 64 F)(ev rec a:word 64)v:=Y0X x ev rec/\YtZ x ev a/\memory x a=v.
Lemma cellP_data {F}(x y:state 64 F)ev rec a v:Yy y=Yy x ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Eq((Stack&Bank&Record) &Bx&Old);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YhZ x y ev rec Eq Stack)|split;[exact(Ydh3 x y ev rec Eq Bank)|exact(ProofBatch0067.QA5.Ye0u x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Bx base cap Bb Cc)|now rewrite Mem].
Qed.

Theorem Y1v {F}stmt(s t:state 64 F)ev rec fuel r a v:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
YlN ev rec a ->cellP s ev rec a v ->evaluate(stmt,s)=(r,t) ->YaW r ->cellP t ev rec a v.
Proof.
intros Check M Fr Gap Cls Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
exact(Yup stmt s P Transfer _(YoW stmt s P Transfer YcH
(YB6 stmt s ev rec a v M Fr Gap Cls)M fuel)M stmt Check s r t(reached_root _ _)Live Run Flow).
Qed.

Import QaG.
 
Lemma YfMi {F}(s t:state 64 F)a e addr r:
eval s a=Some(ValWord addr) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->evaluate(panLang.Store a e,s)=(r,t) ->
forall x,x<>addr ->memory t x=memory s x.
Proof.
intros A Width E x N.
destruct(eval s e)as[v|]eqn:V.
- destruct(Width v eq_refl)as(w& ->).
destruct r as[r|];[|exact(proj2(proj2(YbH s t a e addr w A V E))x N)].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;cbn[ValWord]in E.
lazymatch type of E with context[mem_stores ?a ?b ?c ?d]=>destruct(mem_stores a b c d)in E end;
first[discriminate E|injection E as _<-;reflexivity].
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A,V in E;injection E as _<-;reflexivity.
Qed.

 
Theorem YfMj {F} conditional(s t:state 64 F)ev rec a v r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->a<>(ev+n2w 0)%w ->
cellP s ev rec a v ->evaluate(jump_body conditional,s)=(r,t) ->YaW r ->cellP t ev rec a v.
Proof.
intros M Fr Gap Cls Out Live Run Flow.
set(P:=fun x:state 64 F=>cellP x ev rec a v).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a v Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Pres:YdW(jump_body conditional)s P(jump_body conditional)).
{ refine(YdDT(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W&Ba&Old);pose proof W as((Ev&_) &_).
assert(A:eval x(Yfn(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(Ydx x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(YdDR jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
destruct(YLh _ _ x y res(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)
ltac:(intros v0 Read;destruct(Width v0 Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
pose proof(YfLb x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy&_).
assert(Fields:forall i,8<=i<=232 ->Yj y ev i=Yj x ev i)by(intros i H;apply Keep;right;rewrite !Off by lia;lia).
split;[exact Wy|split].
*intros base cap Bb Cc;rewrite Fields in Bb,Cc by lia;exact(Ba base cap Bb Cc).
*rewrite(YfMi x y _ _ _ res A Width E a Out);exact Old.
+intros x res y At L E Good;exact(Y1v q x y ev rec 2 res a v Old(path_mapped _ _ _ _ M At)Fr Gap Cls L E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A0&Look&_);rewrite(proj1 Mx)in Look;pose proof(YbQ 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(cellP_data x z ev rec a v Eq L).
+exact(YoW(jump_body conditional)s P T YcH(YB6(jump_body conditional)s ev rec a v M Fr Gap Cls)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

Import Qgy Qd3 QUy Qb3.
 
Theorem YfMk {F} conditional(s t:state 64 F)ev rec a:
eval s Yaq=Some(ValWord(n2w(YFl conditional))) ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->YlN ev rec a ->a<>(ev+n2w 0)%w ->YeC ev rec a ->
cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Out Hand Live Call.
set(en:=Ya0 s(n2w(YFl conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good;destruct(Ye3j conditional)as(Route&Look).
apply(YyN en z _ _ _(fun x=>cellP x ev rec a(memory s a))r Route Look eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros u o Body Flow;apply(YfMj conditional(set_locals FEMPTY(dec_clock en))u ev rec a(memory s a)o M Fr Gap Cls Out Live Body);
destruct o;exact Flow||contradiction. }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w(YFl conditional))k(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
rewrite(f_equal(@memory 64 F)End:memory t=memory u),(Keep a Hand);exact Az.
Qed.

Import QAt Qcu QeN QaR Qet QRN QfN QwG QoN QbP Qkm Qfb Qd4.
 
Theorem YfMl {F} conditional(a out:state 64 F)root stack ev rec tail l bs tx msg fence first:
eval a Yaq=Some(ValWord(n2w(YFl conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->evaluate(YA,a)=(None,out) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Call(owns&Rt&Res).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
set(op:=(n2w(YFl conditional)):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:YeJ a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(YfMf a out ev rec op bs tx msg fence first owns Pr Fop M Fe Low Gap(proj1 Sx)Call Rt)as(Rt' &_).
pose proof(YfLe conditional a out ev rec Fetch M Fe Gap Sx Call)as(_&Obs).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab&keys&nodes&ord&tcap&size&stride&T136&_&(O1&O2&O3&O4&O5) &_&Rord&G&_).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h0&c0&fp&top&B&Hh&C&Size&Limit&Floor&Fit&_).
 
assert(Cell:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->
YlN ev rec x/\x<>(ev+n2w 0)%w/\YeC ev rec x/\YtZ a ev x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x/\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i&I& ->)];[left;apply Off;lia|right;rewrite Yq by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
split;[split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition]|split;[apply Ne;cbn;tauto|split]].
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as<-;rewrite C in Cb;injection Cb as<-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X;destruct(Cell x X)as(K&O&Hd&Ba).
exact(YfMk conditional a out ev rec x Fetch M Fe Gap K O Hd(conj(Sx)(conj Ba eq_refl))Call). }
exists owns;split;[exact Rt'|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(YBJ a out ev tab b len T136);[|intros i Ii|exact Seg].
+apply KeepA;left;reflexivity.
+apply KeepA;right;exists i;auto.
- destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fr).
pose proof Ps as(_&Tl2&_).
pose proof(YeK a p r(Tl2 p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(YBJ a out p tab' b len Q136);[|intros i Ii|exact Seg].
+apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

 
Theorem YfMm {F}(a out:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
(forall owns,Y7 a bs tx msg fence first owns ->Y7 out bs tx msg fence first owns) ->
Yeb a out ev rec ->
(forall x,scratchStart<=w2n x ->YlN ev rec x ->x<>(ev+n2w 0)%w ->YeC ev rec x ->
YtZ a ev x ->memory out x=memory a x) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Live Tables Obs Cells(owns&Rt&Res).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab&keys&nodes&ord&tcap&size&stride&T136&_&(O1&O2&O3&O4&O5) &_&Rord&G&_).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h0&c0&fp&top&B&Hh&C&Size&Limit&Floor&Fit&_).
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x/\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i&I& ->)];[left;apply Off;lia|right;rewrite Yq by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
apply Cells.
- destruct W;nia.
- split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition].
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as<-;rewrite C in Cb;injection Cb as<-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
exists owns;split;[exact(Tables owns Rt)|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(YBJ a out ev tab b len T136);[|intros i Ii|exact Seg].
+apply KeepA;left;reflexivity.
+apply KeepA;right;exists i;auto.
- destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fr).
pose proof Ps as(_&Tl2&_).
pose proof(YeK a p r(Tl2 p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(YBJ a out p tab' b len Q136);[|intros i Ii|exact Seg].
+apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

 
Definition placeP {F}(x:state 64 F)(ev rec l:word 64):=Y0X x ev rec/\YCn x ev rec l/\Yj x ev 88=panSem.Word l.
Lemma placeP_data {F}(x y:state 64 F)ev rec l:Yy y=Yy x ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Eq((Stack&Bank&Record) &Pl&L88);pose proof(f_equal fst Eq:memory y=memory x)as Mem.
split;[split;[exact(YhZ x y ev rec Eq Stack)|split;[exact(Ydh3 x y ev rec Eq Bank)|exact(ProofBatch0067.QA5.Ye0u x y Eq Record)]]|].
split;[intros base cap Bb Cc;unfold Yj in Bb,Cc;rewrite Mem in Bb,Cc;exact(Pl base cap Bb Cc)|unfold Yj in*;now rewrite Mem].
Qed.

Theorem YfMn {F} conditional(s t:state 64 F)ev rec l r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(jump_body conditional,s)=(r,t) ->YaW r ->placeP t ev rec l.
Proof.
intros M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>placeP x ev rec l).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Ne0:forall i,0<i<=232 ->(ev+n2w i)%w<>(ev+n2w 0)%w)by(intros i I E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia).
assert(Pres:YdW(jump_body conditional)s P(jump_body conditional)).
{ refine(YdDT(jump_body conditional)s P T _ _ _ _ M(jump_body conditional)(jump_checked_dest conditional)).
- intros q H;apply orb_true_iff in H as[Chosen|Old].
+intros x res y At L E Good;pose proof(jump_mark_shape q Chosen)as ->.
pose proof L as(W&Pl&L88);pose proof W as((Ev&_) &_).
assert(A:eval x(Yfn(strlit "ev")0)=Some(ValWord(ev+n2w 0)%w))by exact(Ydx x _ ev 0 Ev).
assert(Width:forall v0,eval x(RField 0(Var Local(strlit "dest")))=Some v0 ->exists w,v0=ValWord w)
by exact(YdDR jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Chosen).
pose proof(YfLb x x y ev rec _ _ res Fr Gap A Width(conj W(fun _ _=>eq_refl))E)as(Wy&_).
assert(Fk:forall i,0<i<=232 ->Yj y ev i=Yj x ev i)by(intros i I;unfold Yj;exact(YfMi x y _ _ _ res A Width E _(Ne0 i I))).
split;[exact Wy|split].
*intros base cap Bb Cc;rewrite Fk in Bb,Cc by lia;exact(Pl base cap Bb Cc).
*rewrite Fk by lia;exact L88.
+intros x res y At L E Good;pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof L as(W&Pl&L88).
split;[exact(YYV q x y ev rec 2 res Old Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Good)|].
exact(YfAq q x y ev rec l 2 res Old Mx Fr Gap W Pl L88 E Good).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r0 z At L Enter E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A0&Look&_);rewrite(proj1 Mx)in Look;pose proof(YbQ 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r0(proj1 Mx)E)as Eq.
exact(placeP_data x z ev rec l Eq L).
+exact(YoW(jump_body conditional)s P T YcH(Y3w(jump_body conditional)s ev rec l M Fr Gap)M 2 site f args Write Here). }
exact(Pres s r t(reached_root _ _)Live Run Flow).
Qed.

Theorem YfMo {F} conditional(s t:state 64 F)ev rec l:
eval s Yaq=Some(ValWord(n2w(YFl conditional))) ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->placeP s ev rec l ->evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=Ya0 s(n2w(YFl conditional))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->placeP z ev rec l).
{ intros z r Run Good;destruct(Ye3j conditional)as(Route&Look).
apply(YyN en z _ _ _(fun x=>placeP x ev rec l)r Route Look eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros u o Body Flow;apply(YfMn conditional(set_locals FEMPTY(dec_clock en))u ev rec l o M Fr Gap Live Body);
destruct o;exact Flow||contradiction. }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w(YFl conditional))k(proj1 M)Fetch Call W)
as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yer u t ev rec(f_equal(@Yy _)End)(Y64 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import QGK QPM QiP QoN.
 
Theorem YfMp {F} conditional(a out:state 64 F)root stack ev rec tail l:
eval a Yaq=Some(ValWord(n2w(YFl conditional))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
destruct(YfMo conditional a out ev rec l Fetch M Fe Gap(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&_&R0&_).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp&Hp&Hi).
set(op:=(n2w(YFl conditional)):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by(destruct conditional;exact Fetch).
assert(Pr:YeJ a op)by(left;right;right;right;right;left;exists conditional;destruct conditional;reflexivity).
destruct(YFu a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_&Keys&Wlow).
pose proof(YfLe conditional a out ev rec Fetch M Fe Gap Sx Call)as(_&Obs).
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
 
assert(Kc:forall x,(w2n x+8<=scratchStart \/(w2n rec+104<=w2n x/\w2n x<w2n ev) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
YtZ a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|[X|X]]];
[rewrite Off in X by(cbn in I;intuition lia);lia|rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|[X|X]]];[rewrite R32 in X;lia|rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
apply(YfMk conditional a out ev rec x Fetch M Fe Gap).
- split;[destruct X as[X|[X|[X|X]]];[left;exact X|right;exact(proj1 X)|right;subst x;rewrite Off by lia;lia|right;subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|exact Nr].
- exact(conj Sx(conj Bx eq_refl)).
- exact Call. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
apply Kc;[|exact(Ba x Bm)].
destruct(YfAo a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];auto.
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(YGR a p q b len x(YeK a p q(Tl p q In))Rs Cw)as(h&H&Lo2&_).
unfold Yo in Hp;rewrite Hp in H;injection H as<-;exact(Wlow x Lo2).
Qed.
End QgF.

Module QbCY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQH Qk5 Qaf QaN Qbr QbU Qah Qce QfI Qag QN QT QJ Qf5 Qbu Qgs QZ Qap QaZ QY QuA Qbz.
Open Scope N_scope.
Import Qam QC2 Qat QaE QU Qkl QaMg QwW Qy3 Qba QjD QeJ Q0D QAN Qax Qbl Qao QbX Qa0 ProtectedGlobal Qa3 Qbu Qnu QkY Qii Qaw Qch.
Import asm.
Import panLang.
Import QUx Qao Qak Q0D QAO QaMh Qim Qh2 QaeL Qhw.
Import Parameters.
Theorem YfMq {F}(s:state 64 F) (ev sp addr:word 64):
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->w2n sp<=w2n ev ->w2n ev+280<=scratchEnd ->
w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
(forall p u args,reached Yc9 s p u ->YN p(strlit "memzero")args ->
forall d n,extra.OPT_MMAP(eval u)args=Some[ValWord d;ValWord n] ->w2n d+w2n n<=w2n sp) ->
YeW Yc9 s addr.
Proof.
intros C Ev Ord Roof Above A32 A40 Bounds.
destruct expand_syntax as(Check&Scalar&Globals);destruct expand_helpers_closed as(Closed&Pure).
apply(YbRF YdGp(fun _ _=>false)(fun f=>YdGu f||bool_decide(f=strlit "memzero"))_ _ _ Check).
- intros p u f args b ls rt At Site Allow En;pose proof(YP _ _ C _ _ At)as Cu.
apply orb_true_iff in Allow as[Reader|Zero].
+pose proof(Yeq Y0x YdGu Pure u f args b ls rt Cu En Reader)as Safe.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaT Y0x YdGu Pure _(set_locals ls(dec_clock u))_ st Cu Safe Reach)as Bad;discriminate Bad.
+apply bool_decide_spec in Zero;subst f;apply(YdLv u(strlit "memzero")args b ls rt addr Cu eq_refl En).
intros d n Eval;specialize(Bounds p u args At Site d n Eval);change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;lia.
- intros a e u dst v At Ok D V;destruct(YdGv a e Ok)as(i&I& ->).
pose proof(proj2(Yak _ _(proj1 active_writer_table)_ _ _ _ C Globals At))as G.
rewrite(Ydx u _ ev i(eq_trans G Ev))in D;injection D as<-.
destruct(YKg YdGq YdGs Closed Yc9 FEMPTY Scalar s u _ e C
ltac:(intros k sh Bad;discriminate Bad)At Ok v V)as(w& ->).
split;[destruct I as[->| ->];assumption|exact Logic.I].
- intros a e st dst At Bad;discriminate Bad.
Qed.
End QbCY.

Module QbCZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQH Qk5 Qaf QaN Qbr QbU Qah Qce QfI Qag QN QT QJ Qf5 Qbu Qgs QZ Qap QaZ QY QuA Qbz.
Open Scope N_scope.
Import Qam QC2 Qat QaE QU Qkl QaMg QwW Qy3 Qba QjD QeJ Q0D QAN Qax Qbl Qao QbX Qa0 ProtectedGlobal Qa3 Qbu Qnu QkY Qii Qaw Qch.
Import asm.
Import panLang.
Import QUx Qao Qak Q0D QAO QaMh Qim Qh2 QaeL Qhw.
Import Parameters.
Import QbCY QVd Qba Qgn.

Theorem YfMr {F}(s t:state 64 F)ev mem len cap amount fp sp r:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Ya s(strlit "expand_by")amount ->
Yj s ev 24=Word mem ->Yj s ev 32=Word len ->Yj s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
w2n ev+280<=scratchEnd ->w2n amount<274877906944 ->evaluate(Yc9,s)=(r,t) ->
forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory t addr=memory s addr.
Proof.
intros C Ev X Mem Len Cap Fp Sp Fit Order Count Before Roof Small Run a High A32 A40.
refine(YgR Yc9 s a C _(_,s)(reached_root _ _)eq_refl r t Run).
apply(YfMq s ev sp a C Ev Before Roof High A32 A40).
change scratchEnd with 2965299200 in Roof.
assert(Shape:Yc9=YdIQ)by reflexivity.
rewrite Shape;exact(YdIe s ev mem len cap amount fp sp C Ev X Mem Len Cap Fp Sp Fit Order Count Before ltac:(lia)ltac:(lia)ltac:(lia)).
Qed.
End QbCZ.

Module QbCa.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import Qs4 Qady Qbg Qti QsQ QsM Qhw Qr5 Qii Qak Qr1 Qdt QlI Qc0 Qbn QhR Qh2 QZ.
Local Opaque Yi evaluate.
Import QbCZ QVd Qba Qgn Qar5 QbM Qd8 Q7E QM7 Qa8v Qav.
Theorem YfMs {F}(s t:state 64 F)rv ev(mem len cap fp sp base:word 64)a b c d h i j k:
mapped s ->YH ev ->YF s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
Yj s ev 24=Word mem ->Yj s ev 32=Word len ->Yj s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev/\
(Y8 s ->Yad s ev ->Yad t ev) /\
(Y8 s ->Y8 t) /\
(forall key,List.In key expansion_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
(forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr).
Proof.
intros M Fr Ev Bs Sa Sz Mem Len Cap Fp Sp Fit Order Count Before Run.
destruct(Ytu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(YdJH s t _ rv a b c d h i j k M Sa Sz Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Bd&Ald&Cov).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&val&z&u&Args&Look&Add&Tail2&Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as<-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
 
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yql _ _ _ _ _ _ Tail2)as(vs2&pc2&ls2&sh2&v2&z2&Ar2&Lr2&Cr2&Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord YjY))as[->|NE];[eexists;reflexivity|].
destruct(Y9T aen z base f val Ha Hb Add NE)as(sum& -> &_);eexists;reflexivity. }
destruct Vw as(tot& ->);injection Ar2 as<-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_&&_)%bool in Lr2;[injection Lr2 as<- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(Ydk _(YbQ 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn;reflexivity).
pose proof(YfLj gen z2 ev tot v2(YQ _ aen z _ Add Mm)Fr EvG Amt Cr2)as Debit.
assert(Min:w2n base<=w2n tot).
{ destruct(decide(ValWord tot=ValWord YjY))as[Eq|NE].
- injection Eq as ->;pose proof(w2n_lt base);change(dimword 64)with 18446744073709551616 in*;change(w2n YjY)with 18446744073709551615;lia.
- destruct(Y9T aen z base f(ValWord tot)Ha Hb Add NE)as(sum&Eq&Ext);injection Eq as<-;lia. }
destruct(YJV gen z2 ev v2 EvG Cr2)as(Gz2&Mz2).
 
destruct(Yql _ _ _ _ _ _ Tail3)as(vs3&pc3&ls3&sh3&v3&z3&Ar3&Lr3&Cr3&Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as<-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_&&_)%bool in Lr3;[injection Lr3 as<- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(Yc9,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite<-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YQ _ gen z2 _ Cr2(YQ _ aen z _ Add Mm)).
assert(X:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn;reflexivity).
assert(E:YF een ev)by(unfold YF;now rewrite Ge).
assert(Expand:forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z3 addr=memory een addr).
{ apply(YfMr een z3 ev mem len cap dl fp sp(Some(panSem.Return v3)) (proj1 Me)E X);
try exact Cr3;try assumption;try(rewrite Ge;assumption);
try(unfold Yj;rewrite Ne by auto;assumption);lia. }
assert(Keep:forall o,o=64 \/o=192 ->memory z3(ev+n2w o)%w=memory een(ev+n2w o)%w).
{ intros o Of;apply Expand.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YdJE _ _ _ _ Tail4)as(Mt&Gt).
assert(End:spendable t ev=spendable z2 ev).
{ unfold spendable,Qba.Ybi,Yj;rewrite Mtl,Elast.
change(spendable u ev=spendable z2 ev).
transitivity(spendable z3 ev);unfold spendable,Qba.Ybi,Yj.
- rewrite Mt;reflexivity.
- rewrite !Keep by auto;reflexivity. }
unfold spendable,Qba.Ybi,Yj in Debit;rewrite Mgen in Debit.
split.
- rewrite End;unfold spendable,Qba.Ybi,Yj;lia.
- split.
{ intros Arena Buffer.
apply(Yen z3 t ev).
- unfold Yy;rewrite Mtl,Gtl,Elast;change((memory u,globals u)=(memory z3,globals z3));now rewrite Mt,Gt.
- refine(Ye4A een z3 ev dl v3 fp sp Me Fr E
(YbJU s een(eq_sym Ge)Arena)_ _ Order Before _ X ltac:(lia)Cr3).
+now rewrite Ge.
+now rewrite Ge.
+apply(YiL s een ev);[now rewrite Ge| |exact Buffer].
intros off Offset;apply Ne;exact Offset. }
split.
{ intros Arena;apply(YbJU z3 t).
- rewrite Gtl,Elast;change(globals z3=globals u);now rewrite Gt.
- refine(expansion_arenas een z3 v3 Me _ Cr3);exact(YbJU s een(eq_sym Ge)Arena). }
split.
+intros key Key;rewrite Gtl,Elast;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Gt.
change(FLOOKUP(globals z3)key=FLOOKUP(globals s)key);rewrite(YdGz een z3 key v3 Key(proj1 Me)Cr3);now rewrite Ge.
+intros addr High N32 N40 N64 N184;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Expand by assumption.
change(memory z2 addr=memory s addr);rewrite Mz2 by assumption;now rewrite Mgen.
Qed.

Import QbM Qd4 QcA Qbz.
End QbCa.

Module QbCb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qc2 QbCa Q7E QZ QY Qap QQ QGw QnL QbM Qd4 QcA Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF.
Open Scope N_scope.
Theorem YfMt {F}(s t:state 64 F)rv ev rec base a b c d h i j k:
mapped s ->YH ev ->Yad s ev ->Ya3 s ev rec ->Y8 s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev/\ Yad t ev/\ Ya3 t ev rec.

Proof.
intros M Fr Buf(Ev&Cur&Empty&Stack)
Arena Bs Sa Sz Run.
pose proof Buf as(fp&Fp&Floor&Count&Fit).
destruct Stack as(b0&h0&cap&fp' &top&B&H&C&HCap&Limit&Min&Max&Sp&Fp' &_&Order&Before).
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfMs s t rv ev(Yaa(memory s)ev 24) (Yaa(memory s)ev 32)
(Yaa(memory s)ev 40)fp top base a b c d h i j k M Fr Ev Bs Sa Sz
(Ybp _ _ _) (Ybp _ _ _) (Ybp _ _ _)Fp Sp Fit Order Count Before Run)
as(Debit&Layouts&Arenas&Keys&Words).
destruct(Arenas Arena)as(hp&fp2&sp2& (_&Fp2&Sp2) &_&_&Floor2&Order2&_).
split;[exact Debit|split;[exact(Layouts Arena Buf)|]].
assert(Fields:forall o,List.In o[8;16;232] ->Yj t ev o=Yj s ev o).
{ intros o Ko;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
destruct Ko as[<-|[<-|[<-|[]]]];apply Words;
first[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold Ya3,YF,Ybh in*.
destruct Empty as(ew&Ew).
split;[rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split]].
- exists ew;rewrite Keys by(cbn;auto 9);exact Ew.
- rewrite Keys in Sp2 by(cbn;auto 9);rewrite Sp in Sp2;injection Sp2 as<-.
exists b0,h0,cap,fp2,top;rewrite !Fields by(cbn;auto);repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
Qed.

Corollary YfMu {F}(s t:state 64 F)rv ev rec base a b c d h i j k:
mapped s ->YH ev ->Yad s ev ->Ya3 s ev rec ->Y8 s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev/\ Ya3 t ev rec.

Proof.
intros M Fr Buf St Arena B Sa Sz E.
destruct(YfMt s t rv ev rec base a b c d h i j k M Fr Buf St Arena B Sa Sz E)as(Debit&_&Stack);auto.
Qed.
End QbCb.

Module QbCc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qc2 QbCa Q7E QZ QY Qap QQ QGw QnL QbM Qd4 QcA Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF.
Open Scope N_scope.

Import QbCb Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9.
Theorem YfMv {F}(origin s t:state 64 F)rv ev rec base a b c d h i j k:
mapped s ->YH ev ->Yad s ev ->w2n rec+104<=w2n ev ->Ydw origin s ev rec ->Y8 s ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev/\ Ydw origin t ev rec.


Proof.
intros M Fr Buffer Gap((Stack&Bank&Rc) &Old)Arena Bs Sa Sz Run.
destruct(YfMu s t rv ev rec base a b c d h i j k M Fr Buffer Stack Arena Bs Sa Sz Run)as(Debit&St).
split;[exact Debit|].
destruct Stack as(V&Cur&Empty& (b0&h0&cap&fp&top&_&_&_&_&_&_&_&Sp&Fp&_&Order&Before)).
destruct Buffer as(fp' &Fp' &Floor&Count&Fit);rewrite Fp in Fp';injection Fp' as<-.
destruct(YfMs s t rv ev(Yaa(memory s)ev 24)(Yaa(memory s)ev 32)(Yaa(memory s)ev 40)
fp top base a b c d h i j k M Fr V Bs Sa Sz(Ybp _ _ _)(Ybp _ _ _)(Ybp _ _ _)
Fp Sp Fit Order Count Before Run)as(_&_&_&Keys&Words).
destruct Bank as(base' &capacity&tp&B&C&T&BT&Apart);rewrite Sp in T;injection T as<-.
assert(Room:w2n ev+280<=dimword 64)by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
assert(Watch:forall addr,Ye15 ev rec addr ->memory t addr=memory s addr).
{ intros addr Ob;pose proof(Y9V ev rec addr Gap Ob)as Away;apply Words;
try(apply YTL;[exact Away|exact Room|lia]).
destruct Ob as[(o&Small& ->)|Far];[rewrite Yq by lia|];lia. }
assert(Record:forall o,o<64 ->Yj t rec o=Yj s rec o).
{ intros o H;apply Watch;left;exists o;auto. }
assert(Operands:forall o,o=8 \/o=232 ->Yj t ev o=Yj s ev o).
{ intros o[->| ->];apply Words;first[rewrite Yq by lia;lia|
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia]. }
destruct Rc as(ev' &rec' &V' &Cur' &_&Low&_&Tag);unfold YF in V,V';rewrite V in V';injection V' as<-;rewrite Cur in Cur';injection Cur' as<-.
split;[split;[exact St|split]|].
- exists base',capacity,top;rewrite !Operands by auto;rewrite Keys by(cbn;auto 9);auto.
- exists ev,rec;unfold YF;rewrite !Keys by(cbn;auto 9).
split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite Record by lia|right].
change(YYh(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !Record by lia.
- intros addr Ob;rewrite Watch by exact(proj1 Ob);exact(Old addr Ob).
Qed.
End QbCc.

Module QbCd.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QT QN Qaa QJ QY6 QlH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QqE Qwe Qkw QjB QBF Qag Qac QcD Qa61 Qa0M Qa9d QVz Qbg.
Lemma YfMw {F} key sh f es q fuel:arithmetic_reader fuel f=true ->
@YbO3 F q ->@YbO3 F(DecCall key sh f es q).
Proof.
intros Pure Safe s t x C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|];[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];rewrite C in L.
destruct(clock s=?0);[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r|]z]eqn:B;[destruct r as[| | | |v|tag exn|evt]|];try discriminate E.
- destruct(_&&_)%bool in E;[|discriminate E];destruct(evaluate(q,_))as[o u]eqn:Q in E;injection E as -> <-.
pose proof(Safe(set_var key v(set_locals(locals s)z))u x(eq_trans(evaluate_code_invariant _ _ _ _ B)C)Q)as End.
exact(eq_trans End(YbQ fuel f Pure _ _ _ _ L(set_locals ls(dec_clock s))z _ C B)).
- injection E as -> -> <-;exact(YbQ fuel f Pure _ _ _ _ L(set_locals ls(dec_clock s))z _ C B).
Qed.

Lemma YfMx {F} es q:@YDu F q ->
@YbO3 F(Seq(Call(Some(None,None))(strlit "charge_gas")es)q).
Proof.
intros Safe s t err C E;rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Call _ _ _,s))as[[r|]z]eqn:Call.
- injection E as -> <-.
rewrite evaluate_eqn in Call;cbn[evaluate_body]in Call;destruct(extra.OPT_MMAP _ _)as[vs|]in Call;[|discriminate Call].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L in Call;[|discriminate Call].
destruct(clock s=?0)in Call;[discriminate Call|];rewrite fix_clock_evaluate in Call.
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(evaluate(_,set_locals ls(dec_clock s)))as[[o|]u]eqn:Body in Call;[destruct o|];try discriminate Call.
+destruct(negb _)in Call;discriminate Call.
+injection Call as -> -> <-;exact(YbNC(set_locals ls(dec_clock s))u _ err C Body).
- exfalso;exact(Safe z t err(eq_trans(evaluate_code_invariant _ _ _ _ Call)C)E).
Qed.
Theorem YfMy {F}:@YbO3 F(Yh guestFn_charge_with_memory).
Proof.
apply(YfMw _ _ _ _ _ 12);[vm_compute;reflexivity|].
apply(YfMw _ _ _ _ _ 1);[vm_compute;reflexivity|].
apply YfMx, (YAd _(@Ym7 F 6));vm_compute;reflexivity.
Qed.
End QbCd.

Module QbCe.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qc2 QbCa Q7E QZ QY Qap QQ QGw QnL QbM Qd4 QcA Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF.
Open Scope N_scope.

Import QbCb Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9.

Import QbCc QbCd QhL Qab QeY QJ Qag QaU.
Lemma YfMz {F}(s:state 64 F)args p ls rt:
mapped s ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
p=Yh guestFn_charge_with_memory/\ exists base a b c d h i j k:word 64,
FLOOKUP ls(strlit "base")=Some(ValWord base) /\
FLOOKUP ls(strlit "start")=Some(Yi6 a b c d) /\ FLOOKUP ls(strlit "size")=Some(Yi6 h i j k).
Proof.
intros M(vs&Args&Look&_).
assert(Fn:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",Yg9);(strlit "size",Yg9)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Ok in Look;[injection Look as<- <- <-|discriminate Look].
apply Bool.andb_true_iff in Ok as[_ Shapes];apply bool_decide_spec in Shapes;
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
match goal with H:snd(_,One)=shape_of ?v|- _=>destruct v as[[base]| |];try discriminate H end.
repeat match goal with H:snd(_,Yg9)=shape_of ?v|- _=>
let a:=fresh "a" in let b:=fresh "b" in let c:=fresh "c" in let d:=fresh "d" in
destruct(YIP v(eq_sym H))as(a&b&c&d& ->);clear H end.
split;[reflexivity|];do 9 eexists;repeat split;reflexivity.
Qed.
Lemma YfN0 {F}(origin s t:state 64 F)ev rec args p ls rt r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ydw origin s ev rec ->
Yad s ev ->Y8 s ->QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Ydw origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena Enter Run Flow.
destruct(YfMz s args p ls rt M Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in Run end.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- apply(proj2(YfMv origin entry t rv ev rec base a b c d h i j k M Fr Buf Gap Bank Arena Base Start Size Run)).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Yrf origin s t ev rec(YfMy entry t ex(proj1 M)Run)Bank).
Qed.
Import Qpm Qd8.
Lemma YfN1 {F}(s t:state 64 F)ev rec args p ls rt r:
mapped s ->YH ev ->YiG s ev rec ->Y8 s ->
QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->YiG t ev rec.
Proof.
intros M Fr(St&Buf)Arena Enter Run Flow.
destruct(YfMz s args p ls rt M Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
set(en:=set_locals ls(dec_clock s))in Run.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- destruct(YfMt en t rv ev rec base a b c d h i j k M Fr Buf St Arena Base Start Size Run)as(_&Layout&Stack);split;assumption.
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(Ysm s t ev rec(YfMy en t ex(proj1 M)Run)(conj St Buf)).
Qed.
End QbCe.

Module QN3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import Qoy QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Import QEo QbCP QVd Qgn Qba QjR Qkw Qak Qii Qap Qa6 Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg.

Import QbCb QbM Qav Qa8v QcA Qbz QCY QnL QZ QeV.
Definition YfN2:=match Yh guestFn_op_mload with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YfN3:=match YfN2 with Seq _ q=>q|_=>Skip end.
Lemma YfN4:Yef(effect_function Yzb 8)YfN3=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YfN5 {F}(s t:state 64 F)ev rec rv:
mapped s ->YH ev ->Ya3 s ev rec ->Yad s ev ->Y8 s ->
evaluate(Yh guestFn_op_mload,s)=(Some(panSem.Return rv),t) ->
spendable t ev+3<=spendable s ev.
Proof.
intros M Fr Live Buffer Arena Run.
change(evaluate(DecCall(strlit "start")Yg9(strlit "stack_pop")[]YfN2,s)=(Some(panSem.Return rv),t))in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&val&mid&last&_&Look&Pop&Body& ->).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YE2 Look)as ->.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct Live as(V&Cur&Empty&St).
destruct(YCi en ev 16 M Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en mid ev sp val V Read Pop)as(G&_&Cells).
pose proof(YdAb en mid ev(Some(panSem.Return val))M Fr V St Pop Logic.I)as Prev.
lazymatch type of Body with evaluate(_,?st)=_=>set(x:=st)in Body end.
assert(Gx:globals x=globals s)by exact G.
assert(Sx:Ya3 x ev rec).
{ unfold Ya3,YF,Ybh in*;rewrite Gx;auto. }
assert(Ax:Y8 x)by exact(YbJU s x(eq_sym Gx)Arena).
assert(Mx:mapped x)by exact(YQ _ en _ _ Pop M).
assert(Slots:forall i,List.In i[24;32;40;64;192] ->memory x(ev+n2w i)%w=memory s(ev+n2w i)%w).
{ intros i In;apply Cells;intro Eq;apply Ydn in Eq;
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try reflexivity;discriminate. }
assert(Bx:Yad x ev).
{ unfold Yad,Yaa in*;cbn zeta in*;rewrite Gx,!Slots by(cbn;auto 8);exact Buffer. }
assert(Bal:spendable x ev=spendable s ev).
{ unfold spendable,Qba.Ybi,Yj;rewrite !Slots by(cbn;auto 8);reflexivity. }
destruct(Yql _ _ _ _ _ _ Body)as(args&pc&ls2&sh&v&post&Args&Lookup&Charge&End).
change(evaluate(YfN3,set_locals(locals x)post)=(Some(panSem.Return rv),last))in End.
cbn[extra.OPT_MMAP eval]in Args;change(locals x)with(locals s|+ (strlit "start",val))in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",Yg9);(strlit "size",Yg9)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mx),Fn in Lookup;destruct(_&&_)%bool eqn:Ok in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
apply Bool.andb_true_iff in Ok as[_ Shapes];apply bool_decide_spec in Shapes;
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with H:snd(_,Yg9)=shape_of val|- _=>destruct(YIP val(eq_sym H))as(a&b&c&d& ->)end.
lazymatch type of Charge with evaluate(_,?q)=_=>set(entry:=q)in Charge end.
destruct(YfMu entry post v ev rec(n2w 3)a b c d(n2w 32)(n2w 0)(n2w 0)(n2w 0)
Mx Fr Bx Sx Ax eq_refl eq_refl eq_refl Charge)as(Pay&Placed).
pose proof(YfLm YfN3(set_locals(locals x)post)last ev rec 8 _ YfN4
(YQ _ entry _ _ Charge Mx)Fr Placed End Logic.I)as(_&Eq).
change(spendable last ev=spendable post ev)in Eq.
change(spendable post ev+3<=spendable x ev)in Pay.
change(spendable last ev+3<=spendable s ev);lia.
Qed.

Import Qu5 Qgw Qsg.
Theorem YfN6 {F}(s t:state 64 F)(b:word 8)price ev rec:
w2n b=81 ->mapped s ->YH ev ->Ya3 s ev rec ->Yad s ev ->Y8 s ->
YsU s t(opcode_returned b price) ->spendable t ev+3<=spendable s ev.
Proof.
intros Byte M Fr St Buf Arena(pc&z&rv&Pc&Fetch&Grade&Body&End).
set(en:=Ya0(Ybm(Ya5 s)pc)(w2w b))in Body.
assert(Route:exists cost,Ygc(w2w b:word 64)dispatcher=Some(cost,Some(Yld(strlit "op_mload")))).
{ change(w2w b:word 64)with(n2w(w2n b):word 64);rewrite Byte;vm_compute;eexists;reflexivity. }
destruct Route as(cost&R);destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);rewrite Eq in Body.
assert(Fn:FLOOKUP Yi(strlit "op_mload")=Some([],(Yh guestFn_op_mload,One)))by(vm_compute;reflexivity).
destruct(YaT7 _ _ en z rv(proj1 M) (Yxk _ _ Fn)Body)as(v&last&E&Mem&G).
pose proof(YfN5(set_locals FEMPTY(dec_clock en))last ev rec v M Fr St Buf Arena E)as Debit.
change(spendable(Yl t)ev+3<=spendable s ev);rewrite End;change(spendable z ev+3<=spendable s ev).
unfold spendable,Qba.Ybi,Yj;rewrite Mem;exact Debit.
Qed.
End QN3.

Module QPb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QCY QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QaX QdP QadE QeF Qe2 QbCV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QwH QbCW Qgw Qu5 QDS Qgn Qbw QJs QKI QbCO QgF QkM.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

 
Lemma YfN7 input ctxt s0 k ev rec a v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->scratchStart<=w2n a ->
YdW QG.entry_call start(fun x=>cellP x ev rec a v)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr Gap Cls Sa;set(P:=fun x=>cellP x ev rec a v).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Same:forall x y,Yy y=Yy x ->P x ->P y)by(intros x y E;exact(cellP_data x y ev rec a v E)).
assert(Ord:forall p,Yef(effect_function YcH 2)p=true ->YdW QG.entry_call start P p).
{ intros p Ch x r y At L E Fl;exact(Y1v p x y ev rec 2 r a v Ch(path_mapped _ _ _ _ M At)Fr Gap Cls L E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W&Ba&Old).
split;[exact(proj1(Y55 x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite(YFD x y ev Fr K 8 ltac:(lia))in Bb;rewrite(YFD x y ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
- rewrite K by exact Sa;exact Old. }
apply YbMe;[exact Same| |].
- apply(YB6 _ start ev rec a v M Fr Gap Cls _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbMb.
+apply Ord;vm_compute;reflexivity.
+refine(YfMR input ctxt s0 k P D Same Scr _).
intros u z r Mu Seen Push Good;exact(Y1v YdDZ u z ev rec 2 r a v ltac:(vm_compute;reflexivity)Mu Fr Gap Cls Seen Push ltac:(destruct r;exact Good||contradiction)).
Qed.

Import Qgy Qd3 QUy Qb3 Qbw.
 
Theorem YfN8 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64)f body a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
YdW QG.entry_call start(fun x=>cellP x ev rec a(memory s a))body ->
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord op) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YeC ev rec a ->cellP s ev rec a(memory s a) ->
evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=Ya0 s op).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow||contradiction. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Import QAt Qcu QeN QaR Qet QbP Qfb.
 
Theorem YfN9 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 53)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(YA,a)=(None,out) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Fetch M N Live Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
destruct calldata_nullary_route as(R&Fn).
apply(YfMm a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Rt.
set(op:=(n2w 53):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:YeJ a op)by(left;right;right;right;left;reflexivity).
exact(proj1(YfMf a out ev rec op bs tx msg fence first owns Pr Fop M Fe Low Gap(proj1 Sx)Call Rt)).
- exact(proj2(YfMd input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Out Hand Ba.
exact(YfN8 input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfN7 input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)
Site Fetch M Fe Gap Hand(conj Sx(conj Ba eq_refl))Call).
Qed.

Import QDa QiP QsJ QGK.
 
Lemma YyB {F}(s:state 64 F)ev rec hp a:
YBF s ev rec ->YH ev ->Yo s hp ->Yec s ev a ->
w2n a+8<=w2n hp \/(w2n rec+104<=w2n a/\w2n a<w2n ev/\scratchStart<=w2n a) \/a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A.
pose proof Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
pose proof Order as(O1&O2&O3&O4&O5).
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[right;right;left;reflexivity|right;right;right;reflexivity|].
destruct(Y4Y s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[left;exact H|].
destruct(YfA7 s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];[left;exact H2|right;left;lia].
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-;pose proof(Lh l L88)as Tl.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;left;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

 
Lemma YfNA input ctxt s0 k ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YH ev ->w2n rec+104<=w2n ev ->
YdW QG.entry_call start(fun x=>placeP x ev rec l)(Yh guestFn_op_calldataload).
Proof.
intros D start Fr Gap;set(P:=fun x=>placeP x ev rec l).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Same:forall x y,Yy y=Yy x ->P x ->P y)by(intros x y E;exact(placeP_data x y ev rec l E)).
assert(Ord:forall p,Yef(effect_function YcH 2)p=true ->YdW QG.entry_call start P p).
{ intros p Ch x r y At(W&Pl&L88)E Fl;pose proof(path_mapped _ _ _ _ M At)as Mx.
split;[exact(YYV p x y ev rec 2 r Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(YfAq p x y ev rec l 2 r Ch Mx Fr Gap W Pl L88 E Fl). }
assert(Scr:forall x y,globals y=globals x ->(forall b,scratchStart<=w2n b ->memory y b=memory x b) ->P x ->P y).
{ intros x y G K(W&Pl&L88).
assert(Sl:forall i,i<=232 ->Yj y ev i=Yj x ev i)by exact(YFD x y ev Fr K).
split;[exact(proj1(Y55 x x y ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
- intros base cap Bb Cb;rewrite Sl in Bb,Cb by lia;exact(Pl base cap Bb Cb).
- rewrite Sl by lia;exact L88. }
apply YbMe;[exact Same| |].
- apply(Y3w _ start ev rec l M Fr Gap _(strlit "stack_pop")[]eq_refl);split;reflexivity.
- apply YbMb.
+apply Ord;vm_compute;reflexivity.
+refine(YfMR input ctxt s0 k P D Same Scr _).
intros u z r Mu(W&Pl&L88)Push Good.
assert(Ch:Yef(effect_function YcH 2)YdDZ=true)by(vm_compute;reflexivity).
assert(Fl:YaW r)by(destruct r;exact Good||contradiction).
split;[exact(YYV YdDZ u z ev rec 2 r Ch Mu Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))Push Fl)|].
exact(YfAq YdDZ u z ev rec l 2 r Ch Mu Fr Gap W Pl L88 Push Fl).
Qed.

 
Theorem YfNB input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l(op:word 64)f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
YdW QG.entry_call start(fun x=>placeP x ev rec l)body ->
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord op) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->
evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=Ya0 s op).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep _ o y Inside Live Body);destruct o;exact Flow||contradiction. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yer u t ev rec(f_equal(@Yy _)End)(Y64 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Import QwG QPM QoN QfN QN2.
 
Theorem YfNC input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 53)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->evaluate(YA,a)=(None,out) ->
xinv ev rec tail l out.
Proof.
intros D start Site Fetch M N Live Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
destruct calldata_nullary_route as(R&Fn).
destruct(YfNB input ctxt s0 k a out ev rec l _ _ _ D R Fn(YfNA input ctxt s0 k ev rec l D Fe Gap)Site Fetch M Fe Gap
(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
pose proof Act as(tab0&k0&n0&o0&c0&z0&st0&_&R0&_).
destruct(ready_heap a tab0 k0 n0 o0 c0 z0 st0 R0)as(hp&Hp&Hi).
set(op:=(n2w 53):word 8).
assert(Fop:eval a Yaq=Some(ValWord(w2w op)))by exact Fetch.
assert(Pr:YeJ a op)by(left;right;right;right;left;reflexivity).
destruct(YFu a out ev rec hp op Pr Fop M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_&Keys&Wlow).
pose proof(proj2(YfMd input ctxt s0 k a out ev rec D Site Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B&S&C&Size&Limit&Lw&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(Kc:forall x,((w2n rec+104<=w2n x/\w2n x<w2n ev/\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
YtZ a ev x ->memory out x=memory a x).
{ intros x X Bx.
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
assert(Cls:YlN ev rec x).
{ split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition. }
assert(Hd:YeC ev rec x)by(split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]).
exact(YfN8 input ctxt s0 k a out ev rec _ _ _ x D R Fn(YfN7 input ctxt s0 k ev rec x(memory a x)D Fe Gap Cls Sa)
Site Fetch M Fe Gap Hd(conj Sx(conj Bx eq_refl))Call). }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X];[exact(Wlow x X)|].
pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fit
ltac:(destruct(Pl base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
exact(Kc x X(Ba x Bm)).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(YGR a p q b len x(YeK a p q(Tl p q In))Rs Cw)as(h&H&Lo2&_).
unfold Yo in Hp;rewrite Hp in H;injection H as<-;exact(Wlow x Lo2).
Qed.
End QPb.

Module QbCf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import Qoy QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Import QEo QbCP QVd Qgn Qba QjR Qkw Qak Qii Qap Qa6 Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg.

Import QbCb QbM Qav Qa8v QcA Qbz QCY QnL QZ QeV.

Import QbCe QbCM QadE QN3 QbCN QJs Qj8 Qb3 QgA QdP.
Definition YfND:=match YfN2 with Seq p _=>p|_=>Skip end.
Lemma YfNE {F}(origin x t:state 64 F)ev rec r:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->Ydw origin x ev rec ->
Yad x ev ->Y8 x ->
evaluate(YfN2,x)=(r,t) ->YaW r ->Ydw origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena E Flow.
change(evaluate(Seq YfND YfN3,x)=(r,t))in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
assert(Charge:forall o z,evaluate(YfND,x)=(o,z) ->YaW o ->Ydw origin z ev rec).
{ intros o z;apply(YfLW(fun y=>Ydw origin y ev rec)(fun a b=>Yrf origin a b ev rec)).
intros b ls sh result u Enter Body Good;exact(YfN0 origin x u ev rec _ b ls sh result M Fr Gap Bank Buf Arena Enter Body Good). }
destruct(evaluate(YfND,x))as[[res|]z]eqn:C in E.
- injection E as<- <-;exact(Charge _ z C Flow).
- pose proof(Charge _ z C I)as Bz;pose proof(YQ _ x z _ C M)as Mz.
refine(YfLc YfN3 z origin ev rec(fun _=>false)8 Mz Fr Gap ltac:(intros q H;discriminate H)
YfN3 _ z r t(reached_root _ _)Bz E Flow).
apply YdDe;vm_compute;reflexivity.
Qed.
Theorem YfNF {F}(origin s t:state 64 F)ev rec r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ydw origin s ev rec ->
Yad s ev ->Y8 s ->evaluate(Yh guestFn_op_mload,s)=(r,t) ->
YaW r ->Ydw origin t ev rec.
Proof.
intros M Fr Gap Bank Buf Arena.
change(evaluate(DecCall(strlit "start")Yg9(strlit "stack_pop")[]YfN2,s)=(r,t) ->YaW r ->Ydw origin t ev rec).
apply(YfLX(fun y=>Ydw origin y ev rec)(fun a b=>Yrf origin a b ev rec)).
intros b ls rt Enter;pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YE2 Look)as ->.
set(node:=DecCall(strlit "start")Yg9(strlit "stack_pop")[]YfN2).
split.
- intros v u z o Pop End Flow.
assert(Bu:Ydw origin u ev rec).
{ exact(Yj7 node s origin ev rec node(strlit "stack_pop") []M Fr Gap eq_refl
(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Bank Enter Pop I). }
lazymatch type of End with evaluate(_,?st)=_=>set(x:=st)in End end.
set(en:=set_locals ls(dec_clock s))in Pop.
pose proof(proj1(proj1(proj1 Bank)))as V.
destruct(YCi en ev 16 M Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en u ev sp v V Read Pop)as(G&_&Cells).
assert(Gx:globals x=globals s)by exact G.
assert(Bx:Yad x ev).
{ unfold Yad,Yaa in*;cbn zeta in*;rewrite Gx.
change(memory x)with(memory u);rewrite !Cells by(intro Eq;apply Ydn in Eq;try reflexivity;discriminate);exact Buf. }
exact(YfNE origin x z ev rec o(YQ _ en u _ Pop M)Fr Gap
(Yrf origin u x ev rec eq_refl Bu)Bx(YbJU s x(eq_sym Gx)Arena)End Flow).
- intros ex u Pop;exact(Yj7 node s origin ev rec node(strlit "stack_pop") []M Fr Gap eq_refl
(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Bank Enter Pop eq_refl).
Qed.
End QbCf.

Module QbCg.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU Qdl Qc2 QQ QfG QpB Qzn QdY QnN.
Open Scope N_scope.

Import Parameters SourceSemantics.
Import Qit QZP QaD Qhm Qqb.

Import string.
Import mlstring.
Import QN QT Qg1.
Import Ast.

Import Qx3 Qa1 Qyi Qk2 Qmg Q2U Qc2 QaP QA7 Qeg QBt Qa0 QaD Q15 QaZ Qa1T.
Import backend_common.
Import Qads QdU Qaw Qbf QrF Qmd Qrc Qa61.
Local Opaque Yi evaluate.
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QoS QnL QeY QGw.
Local Opaque YRE.
Import Qs4 Qady Qbg Qti QsQ QsM Qhw Qr5 Qii Qak Qr1 Qdt QlI Qc0 Qbn QhR Qh2 QZ.
Local Opaque Yi evaluate.
Import QbCZ QVd Qba Qgn Qar5 QbM Qd8 Q7E QM7 Qa8v Qav Qar2 Qar3 QbC0 QaJ Qac.
 
Theorem YfNG {F}(s t:state 64 F)rv ev(mem len cap fp sp base:word 64)a b c d h i j k:
mapped s ->YH ev ->YF s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
Yj s ev 24=Word mem ->Yj s ev 32=Word len ->Yj s ev 40=Word cap ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n mem+w2n cap<=w2n fp ->w2n fp<=w2n sp ->w2n len<=w2n cap ->w2n sp<=w2n ev ->
scratchStart<=w2n mem ->Y8 s ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
spendable t ev+w2n base<=spendable s ev/\
(Y8 s ->Yad s ev ->Yad t ev) /\
(Y8 s ->Y8 t) /\
(forall key,List.In key expansion_global_keys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key) /\
(forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->
addr<>(ev+n2w 64)%w ->addr<>(ev+n2w 184)%w ->memory t addr=memory s addr) /\
(forall addr,w2n addr+8<=scratchStart ->memory t addr=memory s addr).
Proof.
intros M Fr Ev Bs Sa Sz Mem Len Cap Fp Sp Fit Order Count Before Floor Arena0 Run.
destruct(Ytu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(YdJH s t _ rv a b c d h i j k M Sa Sz Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Bd&Ald&Cov).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
 
destruct(Ya8 _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&val&z&u&Args&Look&Add&Tail2&Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as<-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
 
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yql _ _ _ _ _ _ Tail2)as(vs2&pc2&ls2&sh2&v2&z2&Ar2&Lr2&Cr2&Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord YjY))as[->|NE];[eexists;reflexivity|].
destruct(Y9T aen z base f val Ha Hb Add NE)as(sum& -> &_);eexists;reflexivity. }
destruct Vw as(tot& ->);injection Ar2 as<-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_&&_)%bool in Lr2;[injection Lr2 as<- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(Ydk _(YbQ 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn;reflexivity).
pose proof(YfLj gen z2 ev tot v2(YQ _ aen z _ Add Mm)Fr EvG Amt Cr2)as Debit.
assert(Min:w2n base<=w2n tot).
{ destruct(decide(ValWord tot=ValWord YjY))as[Eq|NE].
- injection Eq as ->;pose proof(w2n_lt base);change(dimword 64)with 18446744073709551616 in*;change(w2n YjY)with 18446744073709551615;lia.
- destruct(Y9T aen z base f(ValWord tot)Ha Hb Add NE)as(sum&Eq&Ext);injection Eq as<-;lia. }
destruct(YJV gen z2 ev v2 EvG Cr2)as(Gz2&Mz2).
 
destruct(Yql _ _ _ _ _ _ Tail3)as(vs3&pc3&ls3&sh3&v3&z3&Ar3&Lr3&Cr3&Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as<-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_&&_)%bool in Lr3;[injection Lr3 as<- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(Yc9,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite<-Mgen;reflexivity| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YQ _ gen z2 _ Cr2(YQ _ aen z _ Add Mm)).
assert(X:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn;reflexivity).
assert(E:YF een ev)by(unfold YF;now rewrite Ge).
assert(Expand:forall addr,w2n sp<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z3 addr=memory een addr).
{ apply(YfMr een z3 ev mem len cap dl fp sp(Some(panSem.Return v3)) (proj1 Me)E X);
try exact Cr3;try assumption;try(rewrite Ge;assumption);
try(unfold Yj;rewrite Ne by auto;assumption);lia. }
assert(Keep:forall o,o=64 \/o=192 ->memory z3(ev+n2w o)%w=memory een(ev+n2w o)%w).
{ intros o Of;apply Expand.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }

assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z3 addr=memory een addr).
{ pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
destruct(classic(dl=n2w 0))as[Z|NZ].
- subst dl;intros addr _;pose proof(YfKa een z3 _ X Cr3)as Zf.
change(memory(Yl z3)addr=memory(Yl een)addr);rewrite Zf;reflexivity.
- assert(Bm:Yj een ev 24=Word(n2w(w2n mem)))by(rewrite n2w_w2n;unfold Yj;rewrite Ne by auto;exact Mem).
assert(Ln:Yj een ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;unfold Yj;rewrite Ne by auto;exact Len).
assert(Cp:Yj een ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;unfold Yj;rewrite Ne by auto;exact Cap).
assert(Sz':Ya een(strlit "expand_by")(n2w(w2n dl)))by(now rewrite n2w_w2n).
assert(NZ':n2w(w2n dl)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
assert(Ae:Y8 een)by exact(YbJU s een(eq_sym Ge)Arena0).
assert(Fe:FLOOKUP(globals een)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite Ge;exact Fp).
assert(Se:FLOOKUP(globals een)(strlit "scratch_ptr")=Some(ValWord sp))by(rewrite Ge;exact Sp).
destruct(N.le_gt_cases(w2n len+w2n dl)(w2n cap))as[Within|Grow].
+assert(Lim:w2n mem+w2n cap<=w2n ev)by lia.
exact(proj1(Ye41 een z3 ev(w2n mem)(w2n len)(w2n cap)(w2n dl)v3 Me Fr E Bm Ln Cp Sz' NZ' Floor Within Lim Cr3)).
+assert(Safe:w2n len+w2n dl+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exact(proj1(Ye44 een z3 ev(w2n mem)(w2n len)(w2n cap)(w2n dl)fp sp v3 Me Fr E Ae Bm Ln Cp Sz' NZ' Fe Se Order Before Floor Fit Grow Safe Cr3)). }
destruct(YdJE _ _ _ _ Tail4)as(Mt&Gt).
assert(End:spendable t ev=spendable z2 ev).
{ unfold spendable,Qba.Ybi,Yj;rewrite Mtl,Elast.
change(spendable u ev=spendable z2 ev).
transitivity(spendable z3 ev);unfold spendable,Qba.Ybi,Yj.
- rewrite Mt;reflexivity.
- rewrite !Keep by auto;reflexivity. }
unfold spendable,Qba.Ybi,Yj in Debit;rewrite Mgen in Debit.
split.
- rewrite End;unfold spendable,Qba.Ybi,Yj;lia.
- split.
{ intros Arena Buffer.
apply(Yen z3 t ev).
- unfold Yy;rewrite Mtl,Gtl,Elast;change((memory u,globals u)=(memory z3,globals z3));now rewrite Mt,Gt.
- refine(Ye4A een z3 ev dl v3 fp sp Me Fr E
(YbJU s een(eq_sym Ge)Arena)_ _ Order Before _ X ltac:(lia)Cr3).
+now rewrite Ge.
+now rewrite Ge.
+apply(YiL s een ev);[now rewrite Ge| |exact Buffer].
intros off Offset;apply Ne;exact Offset. }
split.
{ intros Arena;apply(YbJU z3 t).
- rewrite Gtl,Elast;change(globals z3=globals u);now rewrite Gt.
- refine(expansion_arenas een z3 v3 Me _ Cr3);exact(YbJU s een(eq_sym Ge)Arena). }
split.
+intros key Key;rewrite Gtl,Elast;change(FLOOKUP(globals u)key=FLOOKUP(globals s)key);rewrite Gt.
change(FLOOKUP(globals z3)key=FLOOKUP(globals s)key);rewrite(YdGz een z3 key v3 Key(proj1 Me)Cr3);now rewrite Ge.
+split.
*intros addr High N32 N40 N64 N184;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Expand by assumption.
change(memory z2 addr=memory s addr);rewrite Mz2 by assumption;now rewrite Mgen.
*intros addr Small;rewrite Mtl,Elast;change(memory u addr=memory s addr).
rewrite Mt;change(memory z3 addr=memory s addr);rewrite Low by exact Small.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
change(memory z2 addr=memory s addr);rewrite Mz2;[now rewrite Mgen| |];
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbCg.

Module Q1X.
Import Base.
Import panSem.
Import Qad QOK QaR.

Theorem Yqu {F}(s:state 64 F)bs tx msg fence first left right:
Y7 s bs tx msg fence first left ->
Y7 s bs tx msg fence first right ->
Y7 s bs tx msg fence first(fun b len=>left b len \/right b len).
Proof.
intros(h&os&fs&ws&H&A&Max&Bs&Tx&Fence&Msg&Top&B&T&O&R&W&Group&Unique&Bounds)
(h' &os' &fs' &ws' &H' &_&_&_&_&_&_&_&_&_&O' &R' &W' &Group' &_&Bounds').
unfold Yo in H';rewrite H in H';injection H' as<-.
assert(Os:os=os').
{ apply(Yvr s h h bs _ os os' O O');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))). }
assert(Fs:fs=fs').
{ apply(Yvr s h h tx _ fs fs' R R');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))). }
assert(Ws:ws=ws').
{ apply(Yvr s h h msg _ ws ws' W W');intros q I.
- exact(proj1(proj1 Group q(in_or_app _ _ _(or_intror I)))).
- exact(proj1(proj1 Group' q(in_or_app _ _ _(or_intror I)))). }
subst os' fs' ws';exists h,os,fs,ws;do 13(split;[assumption|]).
split;[|split;[exact Unique|intros b len[I|I];[apply Bounds|apply Bounds'];assumption]].
split;[|exact(proj2 Group)];intros item I;split;[exact(proj1(proj1 Group item I))|].
intros b len d size[L|R0]Seg;[exact(proj2(proj1 Group item I)b len d size L Seg)|exact(proj2(proj1 Group' item I)b len d size R0 Seg)].
Qed.
End Q1X.

Module QbCh.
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
Import SourceSemantics.
Import QJ Qaf Qaa QG QT QN Qaj QQ Qah QaT Qc8 Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QPl Qb5Z Qmz Qbk QcE Qbg Qao QJ Qiu Qo2 QbJ QaU QeL QayU QT7 Qby Qa9 Qf2 QaS Qca Q8O Qoo QdI QnA Qbx Qau QjC QaO.
Definition Y6m:=match Yh guestFn_op_tload with DecCall _ _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Definition YfNH(p:prog 64):=match p with
|Dec k One(Var Global key) (Seq(panLang.Call _ f[Var Local va;Var Local dest])_)=>
bool_decide(k=strlit "key") &&bool_decide(key=strlit "evm_key_buf") &&bool_decide(f=strlit "u256_to_be32") &&bool_decide(dest=strlit "key")
|_=>false end.
Definition YfNI f:=YeYS f&&
negb(existsb(fun k=>bool_decide(f=k))(map strlit["op_dispatch";"op_sload";"op_sstore";"op_tload";"op_tstore"])).
Example word_key_after_init:
forallb(cut_entry Yd3 YfNH YfNI)(functions guestAst)=true/\
Ye7 Yd3 YfNH YfNI QG.entry_call=true/\
Ye7 Yd3 YfNH YfNI Y6m=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YfNJ input ctxt s0 k s:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Y6m s ->
exists kb sk,FLOOKUP(globals s)Yee=Some(ValWord kb) /\w2n kb+32<=scratchStart/\
w2n sk+52<=scratchStart/\forall p x,reached Y6m s p x ->FLOOKUP(globals x)sk_key=Some(ValWord sk).
Proof.
intros D start Site;assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct word_key_after_init as(Closed&Init&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Init Bad Site)as(q&st&K&Reach&From).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Reach K)as Member;rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
pose proof(YP _ _(proj1 M)_ _ Reach)as Cs.
destruct(YeYW input ctxt s0 k st D Reach)as(bs&kb&Al&B&Key&Space).
destruct(YcTC input ctxt s0 k st D Reach)as(hp&Heap&Hi&base&tab&B0&_&_&Gap&Fit&_).
rewrite B in B0;injection B0 as<-.
destruct(YcSv start st M(Yae _ _ _ D)Reach)as(sk&Sk&hp2&H2&SkEnd&Hi2).
change(w2n Yz)with scratchStart in Hi,Hi2.
exists kb,sk;split;[rewrite(proj2(Yak _ _(proj1(proj2(proj2 evm_startup_checks)))Yem st _ s Cs eq_refl From));exact Key|].
split;[lia|split;[lia|]];intros p x At;destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
rewrite(proj2(Yak _ _ Keeps _ st _ x Cs Stable(Yn _ _ _ _ _ _ From At)));exact Sk.
Qed.
End QbCh.

Module QbCi.
Import Base Classical.
Import list.
Import alist.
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
Import SourceSemantics.
Import QJ Qaf Qaa QG QT QN Qaj QQ Qah QaT Qc8 Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import QPl Qb5Z Qmz Qbk QcE Qao QJ Qiu Qo2 QbJ QaU QeL QayU QT7 Qa9 Qf2 QaS Qca Q8O Qau QjC QaO.
Import Qam QU Ql4 Qa2 QEI Qbq QbCh QdI ProtectedGlobal Qbx Qag Qe2 Qbg QeF Qa0 Qoo QmC QhT QbBf QhP QnA Qkw.
Definition YfNK {F}(x z:state 64 F):=globals z=globals x/\forall a,scratchStart<=w2n a ->memory z a=memory x a.
Lemma YfNL {F} root(start:state 64 F)sk x p ls rt args o z:
mapped start ->w2n sk+52<=scratchStart ->(forall q u,reached root start q u ->FLOOKUP(globals u)(strlit "sk_buf")=Some(ValWord sk)) ->
forall site,reached root start site x ->QJ.entry_call x(strlit "get_transient_storage")args p ls rt ->
YN site(strlit "get_transient_storage")args ->evaluate(p,set_locals ls(dec_clock x))=(o,z) ->Yaf o ->
YfNK x z.
Proof.
intros M Fit Key site Visit En Here Run Good;set(en:=set_locals ls(dec_clock x))in*.
pose proof(YP _ _(proj1 M)_ _ Visit)as C.
assert(D:FLOOKUP Yi(strlit "get_transient_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_get_transient_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C D Look)as ->.
assert(At:reached root start(Yh guestFn_get_transient_storage)en).
{ eapply reached_child;[exact Visit|destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];eapply called_run||eapply bound_run;exact En]. }
set(P:=YfNK x).
assert(T:forall u v,Yy v=Yy u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v E _ _(G&W);split;[rewrite(f_equal snd E:globals v=globals u);exact G|intros a A;rewrite(f_equal fst E:memory v=memory u);auto]. }
set(skcall:=fun f=>bool_decide(f=strlit "sk_make")).
assert(Ch:Yef skcall(Yh guestFn_get_transient_storage)=true)by(vm_compute;reflexivity).
refine(Yup root start P T _ _ M _ Ch en o z At(conj eq_refl(fun _ _=>eq_refl))Run _).
- intros q f argv Selected Calls s b l sh r t Reach(G&W)Entry Body Flow;unfold skcall in Selected;apply bool_decide_spec in Selected;subst f.
pose proof(YP _ _(proj1 M)_ _ Reach)as Cs.
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
destruct Entry as(vv&_&Ll&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cs Fn Ll)as ->.
set(entry:=set_locals l(dec_clock s))in Body;destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
+destruct(Yjp entry t sk ret Cs(Key q s Reach)ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Body)as(Gl&Bytes).
split;[exact(eq_trans Gl G)|intros a A;rewrite Bytes by(right;lia);exact(W a A)].
+change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Yke _(YjP 6) (Yh guestFn_sk_make)ltac:(vm_compute;reflexivity)entry t _ Cs Body).
- destruct o;exact Good||contradiction.
Qed.

Lemma YfNM {F}(e u:state 64 F)q args kb:
FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->lreach Y6m e q u ->YN q(strlit "u256_to_be32")args ->
forall va o,extra.OPT_MMAP(eval u)args=Some[va;ValWord o] ->o=kb.
Proof. intros G R Here;unfold Y6m in R;cbn[Yh guestFn_op_tload body]in R;kb_finish R Here G. Qed.
Lemma YfNN {F}(e x z:state 64 F)q args p ls rt r kb:
code e=Yi ->FLOOKUP(globals e)(strlit "evm_key_buf")=Some(ValWord kb) ->w2n kb+32<=scratchStart ->
lreach Y6m e q x ->YN q(strlit "u256_to_be32")args ->QJ.entry_call x(strlit "u256_to_be32")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->YfNK x z.
Proof.
intros C Kb Fit R Here En Run Flow.
assert(Cu:code x=Yi)by exact(Yc2 _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs&A&L&_);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YfNM e x q args kb Kb R Here v1 o A)as ->.
assert(Ce:code(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord kb]))(dec_clock x))=Yi)by exact Cu.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(Out:Ya entry YOA kb)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(YdP4 entry z kb rv Ce Out ltac:(change(dimword 64)with 18446744073709551616;unfold scratchStart in Fit;lia)Run)as(Gl&W).
split;[exact Gl|intros addr High;apply W;right;lia].
- change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 6) (Yh guestFn_u256_to_be32)ltac:(vm_compute;reflexivity)_ z _ Ce Run).
Qed.
End QbCi.

Module QbCj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F Qau Qaj QdJ Qjp Qrs QbCO QCY Qgn Qba QbCQ Qbw Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QbCN QaX Qgw QtM Qqx QgA QLg Qj8 QdP QadE QeF Qe2 QbCV QJs QbCi QbCh QbBf QhT Qa2 QmC Qag Qbx.
Definition YfNO f:=Yzb f||bool_decide(f=strlit "u256_to_be32") ||bool_decide(f=strlit "get_transient_storage").
Example transient_tail_checked:YeR Ysu YfNO Y6m=true.
Proof. vm_compute;reflexivity. Qed.

Lemma YfNP input ctxt s0 k(P:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(forall x y,Yy y=Yy x ->P x ->P y) ->
(forall x y,YfNK x y ->P x ->P y) ->
(forall s,mapped s ->forall site f args,Yzb f=true ->YN site f args ->YcE Y6m s P site f args) ->
YdW QG.entry_call start P Y6m.
Proof.
intros D start Same Scratch Neutral s r z At Ps E Flow.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YfNJ input ctxt s0 k s D At)as(kb&sk&Kb&Fit&SkFit&Sk).
refine(YfJd Y6m s P(fun x y H _ _=>Same x y H)YfNO _ Ms transient_tail_checked r z Ps E Flow).
intros site f args Ch Here;apply orb_true_iff in Ch as[Ch|Ch].
- apply orb_true_iff in Ch as[Ch|Ch].
+apply Ytg;exact(Neutral s Ms site f args Ch Here).
+apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
exact(Scratch x y(YfNN s x y site args p ls rt o kb(proj1 Ms)Kb Fit Reach Here En Run Good)Px).
- apply bool_decide_spec in Ch;subst f;intros x p ls rt o y Reach Px En Run Good.
exact(Scratch x y(YfNL Y6m s sk x p ls rt args o y Ms SkFit Sk site(Yac _ _ _ _ Reach)En Here Run Good)Px).
Qed.
Lemma YfNQ input ctxt s0 k origin ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YH ev ->w2n rec+104<=w2n ev ->
YdW QG.entry_call start(fun x=>Ydw origin x ev rec)(Yh guestFn_op_tload).
Proof.
intros D start Fr Gap;set(P:=fun x=>Ydw origin x ev rec).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
assert(Ord:forall p,Yef(effect_function YcH 2)p=true ->YdW QG.entry_call start P p).
{ intros p Ch. apply(YfLc _ start origin ev rec(fun _=>false)2 M Fr Gap ltac:(intros q H;discriminate H)).
apply YdDe;exact Ch. }
apply YbMe;[exact(fun s t=>Yrf origin s t ev rec)| |].
- apply(Yj7 _ start origin ev rec _(strlit "stack_pop") []M Fr Gap eq_refl);split;reflexivity.
- apply YbMb.
+apply Ord;vm_compute;reflexivity.
+refine(YfNP input ctxt s0 k P D(fun x y=>Yrf origin x y ev rec)_ _).
*intros x y(G&H);exact(Y55 origin x y ev rec Fr Gap G H).
*intros x Mx site f args Sel Here;apply existsb_exists in Sel as(key&Member&Id);apply bool_decide_spec in Id;subst key.
apply(Yj7 _ x origin ev rec site f args Mx Fr Gap);[destruct Member as[<-|[<-|[<-|[]]]];reflexivity|exact Here].
Qed.
Lemma YfNR input ctxt s0 k s t ev rec rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_op_tload)s ->mapped s ->YH ev ->Ya3 s ev rec ->
evaluate(Yh guestFn_op_tload,s)=(Some(panSem.Return rv),t) ->spendable t ev+100=spendable s ev.
Proof.
intros D start At M Fr St E;set(fee:=YaTD(strlit "charge_gas")(n2w 100)Y6m).
change(evaluate(DecCall(strlit "kv")(Comb[One;One;One;One])(strlit "stack_pop")[]fee,s)=(Some(panSem.Return rv),t))in E.
destruct(YfLy _ start _ _ fee s t ev rec rv At M Fr St E)as(x&z&Mx&Sx&Bs&Bt&Site&Body).
rewrite<-Bs,<-Bt;refine(YfLu _ start(n2w 100)Y6m x z ev rec rv _ Site Mx Fr Sx Body).
intros y u v Reach My Fm Sy End;set(P:=@YfM4 HostMemory.HostMemory ev rec(spendable y ev)).
assert(Scratch:forall x1 x2,globals x2=globals x1 ->(forall a,scratchStart<=w2n a ->memory x2 a=memory x1 a) ->P x1 ->P x2).
{ intros x1 x2 G Keeps((V&Cur&Empty&Stack) &Bal);split;[|rewrite(YfLh x1 x2 ev Fr Keeps);exact Bal].
unfold Ya3,YF,Ybh in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !(YFD x1 x2 ev Fr Keeps)by lia;now rewrite G. }
refine(proj2(YfNP input ctxt s0 k P D(fun x z=>YfM5 x z _ _ _)_ _ y _ u Reach(conj Sy eq_refl)End I)).
- intros st z0(G&H);exact(Scratch st z0 G H).
- intros st Match;exact(YfLl Y6m st ev rec(spendable y ev)Match Fr).
Qed.
End QbCj.

Module QTL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QJs QwH QbCW Qgw Qu5 QDS Qgn QKI QbCj QbCf QN3 QbM Qav.
Theorem YfNS {F}(s t:state 64 F)ev rec:
eval s Yaq=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros Fetch M Fr Gap Live Buf Arena Call.
apply(Y5a s t ev rec(n2w 81)Fetch M Fr Gap);[|exact Call].
set(en:=Ya0 s(n2w 81));intros z r Run Good.
assert(Route:exists c,Ygc(n2w 81)dispatcher=Some(c,Some(Yld(strlit "op_mload"))))by(vm_compute;eexists;reflexivity).
assert(Fn:FLOOKUP Yi(strlit "op_mload")=Some([],(Yh guestFn_op_mload,One)))by(vm_compute;reflexivity).
apply(YyN en z _ _ _(fun x=>Ydw s x ev rec)r Route(Yxk _ _ Fn)eq_refl M(fun x y=>Yrf s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfNF s(set_locals FEMPTY(dec_clock en))y ev rec o M Fr Gap(conj Live(fun _ _=>eq_refl))Buf Arena Body);destruct o;exact Flow||contradiction.
Qed.
End QTL.

Module Q5m.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ QdH QQC QSo Qcg QdX QbBd QdJ Qid Q8H QbBp QaQ Q4m QbJ QhP Qo2 Qbd QcF Qbb QTS QuB QgF QkM QbCO Qd3 Qgy QUy Qb3 Qiu QDS QaJ Qnd Qa9.
Local Example dispatch_keeps_bs:keeps_key(strlit "bs")Ydj YA=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YfNT {F}(start s:state 64 F)ev rec a v bs site f args:
mapped start ->reached QG.entry_call start YA s ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
YfK3 f=true ->YN site f args ->YcE YA s(fun x=>cellP x ev rec a v)site f args.
Proof.
intros M Root Fr Gap Cls Bs Lb Room Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(YB6 YA s ev rec a v Ms Fr Gap Cls site f args Stack Here).
-
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Dd Look)as(off&_&Of& ->).
set(en:=set_locals ls(dec_clock x))in*.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 6)(Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
pose proof(YWW en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G&_).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)
by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(YWW en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W&Ba&Old).
split;[exact(proj1(Y55 x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFD x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFD x z ev Fr K 232 ltac:(lia))in Cb;exact(Ba base cap Bb Cb).
+rewrite(proj2(YWW en z bs off a ret Bx Of Bound Room Run));exact Old.
Qed.

Lemma YfNU {F}(start s:state 64 F)ev rec l bs site f args:
mapped start ->reached QG.entry_call start YA s ->YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
YfK3 f=true ->YN site f args ->YcE YA s(fun x=>placeP x ev rec l)site f args.
Proof.
intros M Root Fr Gap Bs Lb Check Here.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
apply orb_true_iff in Check as[Stack|Action].
- exact(Y3w YA s ev rec l Ms Fr Gap site f args Stack Here).
-
apply bool_decide_spec in Action;subst f;intros x p ls rt o z Visit L En Run Flow.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root Visit))as C.
assert(Dd:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof En as(vs&_&Look&_);rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Dd Look)as(off&_&Of& ->).
set(en:=set_locals ls(dec_clock x))in*.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 6)(Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en z _ C Run). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
pose proof(YWW en z bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Run)as(G&_).
assert(K:forall b,scratchStart<=w2n b ->memory z b=memory x b)
by(intros b B0;assert(X:w2n bs+72<=w2n b)by lia;exact(proj2(YWW en z bs off b ret Bx Of Bound(or_intror X)Run))).
destruct L as(W&Pl&L88).
split;[exact(proj1(Y55 x x z ev rec Fr Gap G K(conj W(fun _ _=>eq_refl))))|split].
+intros base cap Bb Cb;rewrite(YFD x z ev Fr K 8 ltac:(lia))in Bb;rewrite(YFD x z ev Fr K 232 ltac:(lia))in Cb;exact(Pl base cap Bb Cb).
+rewrite(YFD x z ev Fr K 88 ltac:(lia));exact L88.
Qed.

Theorem YfNV {F}(start s t:state 64 F)ev rec a bs op:
mapped start ->reached QG.entry_call start YA s ->YfK4 op=true ->eval s Yaq=Some(ValWord op) ->
YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->YeC ev rec a ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->(w2n a<w2n bs+56 \/w2n bs+72<=w2n a) ->
cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M Root Check Fetch Fr Gap Cls Hand Bs Lb Room Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>cellP x ev rec a(memory s a)).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(cellP_data x y ev rec a(memory s a)Eq)).
set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Body Good.
unfold YfK4,Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YFy _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yk4 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yup YA s P Transport _(YoW _ _ P Transport YfK3
(fun site f args B H=>YfNT start s ev rec a(memory s a)bs site f args M Root Fr Gap Cls Bs Lb Room B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Theorem YfNW {F}(start s t:state 64 F)ev rec l bs op:
mapped start ->reached QG.entry_call start YA s ->YfK4 op=true ->eval s Yaq=Some(ValWord op) ->
YH ev ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
placeP s ev rec l ->evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros M Root Check Fetch Fr Gap Bs Lb Live Call.
pose proof(path_mapped _ _ _ _ M Root)as Ms.
set(P:=fun x:state 64 F=>placeP x ev rec l).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)
by(intros x y Eq _ _;exact(placeP_data x y ev rec l Eq)).
set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->P z).
{ intros z r Body Good.
unfold YfK4,Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
assert(O:Ya en(strlit "op")op)by reflexivity.
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as Dispatch.
pose proof(YFy _ _ _ _ _ _ _ Path O Dispatch)as At.
destruct(Yk4 _ _ _ Path en O)as(_&Eq&_);rewrite Eq in Body.
refine(Yup YA s P Transport _(YoW _ _ P Transport YfK3
(fun site f args B H=>YfNU start s ev rec l bs site f args M Root Fr Gap Bs Lb B H)Ms 5)Ms leaf Check en r z At _ Body _).
- exact Live.
- destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 Ms)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run Ms)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yer u t ev rec(f_equal(@Yy _)End)(Y64 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.


Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA Qdc Qdz Qa5 Qaq QcF QaI QaA QgG Qaz Qbc QkZ QqP QaR Q1X QiD Qbt Qbj QbBo QaW.
 
Lemma YfNX {F}(s t:state 64 F)bs tx msg fence first owns P:
Y7 s bs tx msg fence first owns ->Y7 s bs tx msg fence first P ->P(n2w 88)(w2n bs+80-88) ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[YaF]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)) ->
(forall hp,Yo s hp ->forall addr,w2n bs+80<=w2n addr ->w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
Y7 t bs tx msg fence first owns.
Proof.
intros Ro Rp Pfx Kh Kb Kt Dom Byte Fields W0.
pose proof(Yqu s bs tx msg fence first owns P Ro Rp)as RU.
apply(Yd0 t bs tx msg fence first(fun b len=>owns b len \/P b len)owns(fun b len O=>or_introl O)).
destruct RU as(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold Yo in*;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+destruct Entry as((D&V) &Width&Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(YkD s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
specialize(Away _ _ b len(or_intror Pfx)Seg).
pose proof(YfJz s hp r bs b len Ready Seg Away).
pose proof Ready as(Base&Width&Wide&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' &Pos&End').
apply W;unfold YB in*;lia.
Qed.
Import QuC Qxa QdJ Qjp QdE QhQ QQ QG QN QT Qaj Qau QJ Qad Qae.
Import Parameters.
Import QMU QEo QVC Qe2 QeF Qeo Qoy Qb49 Qj7 Qd4 Qcg Qa3 Qo2 Qiu QY Qap QZ Qbn Qbw Qab Qaa Qac Qag Qak Qat Qam QU Qah ProtectedGlobal QaF QaJ QaX Qaf QaU Qbm Qas Qb4 QaP Qbx Qch Qao.
Import Qb4A.
 
Theorem YfNY {F}(start s t:state 64 F)ev rec op bs:
mapped start ->reached QG.entry_call start YA s ->YfK4 op=true ->
eval s Yaq=Some(ValWord op) ->YH ev ->scratchStart<=w2n rec ->
w2n rec+104<=w2n ev ->Ya3 s ev rec ->FLOOKUP(globals s)(strlit "bs")=Some(ValWord bs) ->w2n bs+80<=scratchStart ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n bs+72<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Site Check Fetch Fr Rec Gap St Bs Lb Call.
pose proof(path_mapped _ _ _ _ M Site)as Ms.
apply(Ye3c s t ev rec _(w2n bs+72)Fetch Ms Fr Rec Gap St);[|exact Call].
pose proof(YiO YA s s t op(proj1 Ms)(reached_root _ _)Fetch Call)as At.
set(P:=fun x=>Ye3a s x ev rec(w2n bs+72)).
intros z r Run Good.
refine(YdAG YA s P
(fun x y D0 _ _=>Ye3b s x y ev rec(w2n bs+72)D0)YfK3 _ Ms 5 op
(Ya0 s op)z r Check eq_refl At(conj St(conj(fun _ _=>eq_refl)(fun _ _ _=>eq_refl)))Run Good).
intros site f args B Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
apply orb_true_iff in B as[Basic|Action].
- destruct(YDi YA s x ev rec Ms Fr site f args Basic Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k0 I=>eq_trans(Ku k0 I)(Kx k0 I))(fun a A B0=>eq_trans(Wu a B0)(Wx a A B0)))).
- apply bool_decide_spec in Action;subst f.
pose proof(YP _ _(proj1 Ms)_ _ Visit)as C.
assert(Dd:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Look&_);rewrite C in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Dd Look)as(off&_&Of& ->).
set(en:=set_locals ls(dec_clock x))in*.
assert(Bx:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs)).
{ change(FLOOKUP(globals x)(strlit "bs")=Some(ValWord bs)).
rewrite(proj2(Yak _ _(proj1 block_pointer_after_init)_ _ _ _(proj1 Ms)dispatch_keeps_bs Visit));exact Bs. }
destruct o as[[| | | |ret|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(Yke _(YjP 6)(Yh guestFn_track_ancestor_access)ltac:(vm_compute;reflexivity)en u _ C Body). }
assert(Bound:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
pose proof(YWW en u bs off(n2w 0)ret Bx Of Bound ltac:(left;change(w2n(n2w 0:word 64))with 0;lia)Body)as(G&_).
assert(Keep:forall a,w2n bs+72<=w2n a ->memory u a=memory x a)by(intros a A;exact(proj2(YWW en u bs off a ret Bx Of Bound(or_intror A)Body))).
assert(Field:forall off0,off0<=232 ->Yj u ev off0=Yj x ev off0).
{ intros off0 H;unfold Yj;apply Keep;destruct Fr as(R&Fit&_);change(w2n ev+280<=2965299200)in Fit.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Gx:globals u=globals x)by exact G.
destruct Sx as(Ex&Cx&Empty&base&h&cap&fp&sp&B0&H&Cap&Rest).
split.
+split;[unfold YF in*;rewrite Gx;exact Ex|split;[rewrite Gx;exact Cx|split]].
*destruct Empty as(w&E);exists w;rewrite Gx;exact E.
*exists base,h,cap,fp,sp;rewrite !Field by lia;rewrite !Gx;auto.
+split;[intros k0 I;rewrite Gx;exact(Kx k0 I)|].
intros a A Bnd;exact(eq_trans(Keep a A)(Wx a A Bnd)).
Qed.

Import QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm Qaq QiP QeN Qet Qfb QbP.
Import SourceSemantics.
 
Lemma YfNZ(ev rec x:word 64):
YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
((w2n rec+104<=w2n x/\w2n x<w2n ev/\scratchStart<=w2n x) \/x=(ev+n2w 88)%w \/x=(ev+n2w 136)%w) ->
YlN ev rec x/\YeC ev rec x/\scratchStart<=w2n x.
Proof.
intros Fe Low Gap X.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;destruct X as[X|[X|X]];
[rewrite Off in X by(cbn in I;intuition lia);lia| |];
apply(f_equal(@w2n 64))in X;rewrite !Off in X by(cbn in I;intuition lia);cbn in I;intuition lia. }
assert(Nr:x<>(rec+n2w 32)%w).
{ intro E;subst x;destruct X as[X|[X|X]];[rewrite R32 in X;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia|apply(f_equal(@w2n 64))in X;rewrite R32,Off in X by lia;lia]. }
assert(Sa:scratchStart<=w2n x)by(destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]).
split;[|split;[split;[intros i I;apply Ne;cbn in I;repeat destruct I as[<-|I];cbn;tauto|exact Nr]|exact Sa]].
split;[right;destruct X as[X|[X|X]];[lia|subst x;rewrite Off by lia;lia|subst x;rewrite Off by lia;lia]|].
intros i I;apply Ne;cbn in I|-*;intuition.
Qed.

 
Theorem YfNa input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->YfK4 op=true ->YZJ op=true ->
eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Site Check Priced Fetch M N Live C Call.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfNW start a out ev rec l bs op Ms Site Check Fetch Fe Gap Bs Lb(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfNY start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
pose proof(proj2(YSH input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Rm:w2n bs+72<=w2n x)by lia.
exact(YfNV start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb(or_intror Rm)(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S1 S2).
Qed.

Import QcF.
 
Theorem YfNb input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l op bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->YfK4 op=true ->YZJ op=true ->
eval a Yaq=Some(ValWord op) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(YA,a)=(None,out) ->
(exists P,Y7 a bs tx msg fence first P/\P(n2w 88)(w2n bs+80-88)) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Site Check Priced Fetch M N Live Call(P&Rp&Pfx)C.
assert(Ms:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfNY start a out ev rec op bs Ms Site Check Fetch Fe Low Gap(proj1 Sx)Bs Lb Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
apply(YfMm a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfNX a out bs tx msg fence first owns P Ro Rp Pfx);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yiz 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(Cls:YlN ev rec x).
{ pose proof Fe as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf.
split;[left;lia|intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(cbn in I;change scratchEnd with 2965299200 in Roof;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia]. }
assert(Hd:YeC ev rec x).
{ pose proof Fe as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
split;[intros i I E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(cbn in I;change(dimword 64)with 18446744073709551616;intuition lia);cbn in I;intuition lia|].
intro E;apply(f_equal(@w2n 64))in E;rewrite Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
assert(Bx:YtZ a ev x)by(intros b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;left;lia).
exact(YfNV start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hd Bs Lb Rm(conj Sx(conj Bx eq_refl))Call).
+intros hp Hp addr A1 A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yz)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
exact(Wint addr ltac:(lia)ltac:(lia)).
- exact(proj2(YSH input ctxt s0 k a out ev rec op D Site Priced Fetch M Fe Gap Sx Call)).
- intros x Sa Cls Ne0 Hand Ba.
assert(Rm:w2n x<w2n bs+56 \/w2n bs+72<=w2n x)by lia.
exact(YfNV start a out ev rec x bs op Ms Site Check Fetch Fe Gap Cls Hand Bs Lb Rm(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Q5m.

Module Qnt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QCY QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QaX QdP QadE QeF Qe2 QbCV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QwH QbCW Qgw Qu5 QDS Qgn Qbw QJs QKI QbCO QgF QkM.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Import QbCP QVd Qgn Qba QjR Qkw Qak Qii Qap Qa6 Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg.

Import Qa8v QcA Qbz QCY QnL QZ QeV.

Import QbCM QadE QN3 QbCN QJs Qj8 Qb3 QgA QdP.

Import QPb QbCf QbCg QbCe QbCb QbCd QbM Qav QkM QgF QtM QEo Q7E Qoy QMU QtZ QBo.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YfNc {F}(s t:state 64 F)ev(P:state 64 F->Prop)r:
mapped s ->YH ev ->YF s ev ->Yad s ev ->Y8 s ->
(forall x y,Yy y=Yy x ->P x ->P y) ->
(forall root site,YN site(strlit "stack_pop")[] ->YcE root s P site(strlit "stack_pop")[]) ->
(forall x args p ls rt o u,mapped x ->P x ->Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->P u) ->
(forall x o z,mapped x ->P x ->evaluate(YfN3,x)=(o,z) ->YaW o ->P z) ->
P s ->evaluate(Yh guestFn_op_mload,s)=(r,t) ->YaW r ->P t.
Proof.
intros M Fr V Buf Arena Same PopR ChR TailR Ps.
change(evaluate(DecCall(strlit "start")Yg9(strlit "stack_pop")[]YfN2,s)=(r,t) ->YaW r ->P t).
apply(YfLX P Same).
intros b ls rt Enter;pose proof Enter as(vs&Args&Look&Tick).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YE2 Look)as ->.
set(node:=DecCall(strlit "start")Yg9(strlit "stack_pop")[]YfN2).
split.
- intros v u z o Pop End Flow.
assert(Pu:P u)by exact(PopR node node(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Ps Enter Pop I).
lazymatch type of End with evaluate(_,?st)=_=>set(x:=st)in End end.
set(en:=set_locals ls(dec_clock s))in Pop.
destruct(YCi en ev 16 M Fr V ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en u ev sp v V Read Pop)as(G&_&Cells).
assert(Gx:globals x=globals s)by exact G.
assert(Bx:Yad x ev).
{ unfold Yad,Yaa in*;cbn zeta in*;rewrite Gx.
change(memory x)with(memory u);rewrite !Cells by(intro Eq;apply Ydn in Eq;try reflexivity;discriminate);exact Buf. }
assert(Px:P x)by exact(Same u x eq_refl Pu).
assert(Mx:mapped x)by exact(YQ _ en u _ Pop M).
assert(Ax:Y8 x)by exact(YbJU s x(eq_sym Gx)Arena).
change(evaluate(Seq YfND YfN3,x)=(o,z))in End.
rewrite(evaluate_eqn(Seq _ _))in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate in End.
assert(Charge:forall o' z',evaluate(YfND,x)=(o',z') ->YaW o' ->P z').
{ intros o' z';apply(YfLW P Same).
intros b' ls' sh result u' Enter' Body Good;exact(ChR x _ b' ls' sh result u' Mx Px Bx Ax Enter' Body Good). }
destruct(evaluate(YfND,x))as[[res|]z']eqn:C in End.
+injection End as<- <-;exact(Charge _ z' C Flow).
+pose proof(Charge _ z' C I)as Pz;pose proof(YQ _ x z' _ C Mx)as Mz.
exact(TailR z' o z Mz Pz End Flow).
- intros ex u Pop;exact(PopR node node(conj eq_refl eq_refl)s _ ls rt _ u(reached_root _ _)Ps Enter Pop eq_refl).
Qed.

 
Lemma YfNd {F}(x u:state 64 F)ev rec args p ls rt o:
mapped x ->YH ev ->Ya3 x ev rec ->Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->
Ya3 u ev rec/\(forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals x)k) /\
(forall top,FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord top) ->forall a,w2n top<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory u a=memory x a) /\
(forall a,w2n a+8<=scratchStart ->memory u a=memory x a).
Proof.
intros M Fr St Buf Arena Enter Run Flow.
destruct(YfMz x args p ls rt M Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
set(entry:=set_locals ls(dec_clock x))in Run.
destruct o as[[| | | |rv|tag ex|evt]|];try contradiction.
- pose proof St as(V&Cur&Empty& (b0&h0&cap&fp&top&_&_&_&_&_&_&_&Sp&Fp&_&Order&Before)).
pose proof Buf as(fp' &Fp' &Floor&Count&Fit);rewrite Fp in Fp';injection Fp' as<-.
destruct(YfMt entry u rv ev rec base a b c d h i j k M Fr Buf St Arena Base Start Size Run)as(_&_&Su).
destruct(YfNG entry u rv ev(Yaa(memory x)ev 24)(Yaa(memory x)ev 32)(Yaa(memory x)ev 40)fp top base a b c d h i j k M Fr V Base Start Size
(Ybp _ _ _)(Ybp _ _ _)(Ybp _ _ _)Fp Sp Fit Order Count Before Floor Arena Run)as(_&_&_&Keys&High&Low).
split;[exact Su|split;[exact Keys|split;[|exact Low]]].
intros top' Sp' addr A N32 N40 N64 N184;rewrite Sp in Sp';injection Sp' as<-;exact(High addr A N32 N40 N64 N184).
- change(tag=strlit "EvmErr")in Flow;subst tag.
pose proof(YfMy entry u ex(proj1 M)Run)as E.
split;[exact(YhZ x u ev rec E St)|split;[intros k0 _;rewrite(f_equal snd E:globals u=globals x);reflexivity|split]].
+intros top _ addr _ _ _ _ _;rewrite(f_equal fst E:memory u=memory x);reflexivity.
+intros addr _;rewrite(f_equal fst E:memory u=memory x);reflexivity.
Qed.

 
Lemma YfNe {F}(x u:state 64 F)(ev rec top:word 64)(q:N):
YH ev ->w2n rec+104<=w2n ev ->w2n top<=w2n rec ->q<=232 ->q<>32 ->q<>40 ->q<>64 ->q<>184 ->
(forall a,w2n top<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->a<>(ev+n2w 64)%w ->a<>(ev+n2w 184)%w ->memory u a=memory x a) ->
Yj u ev q=Yj x ev q.
Proof.
intros Fr Gap Tr Q N32 N40 N64 N184 Hu.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
unfold Yj;apply Hu;[rewrite Off by lia;lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia.
Qed.

Lemma YfNf {F}(e y:state 64 F)ev rec a v o:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad e ev ->Y8 e ->cellP e ev rec a v ->
evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaW o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena Live Run Flow.
refine(YfNc e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live Run Flow).
- intros root site Here;exact(YB6 root e ev rec a v M Fr Gap Cls site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W&Ba&Old)Bx Ax En Ru Fl.
destruct(YfNd x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_&_&Hu&_).
pose proof(proj1(YfN0 x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb&cc&top&Bb&Cc&T&Tr&_).
assert(N64:a<>(ev+n2w 64)%w)by(apply(proj2 Cls);cbn;tauto).
assert(N184:a<>(ev+n2w 184)%w)by(apply(proj2 Cls);cbn;tauto).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
+intros b0 c0 B0 C0;rewrite(YfNe x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YfNe x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
+rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
- intros x o' z Mx L E Fl;exact(Y1v YfN3 x z ev rec 8 o' a v ltac:(vm_compute;reflexivity)Mx Fr Gap Cls L E Fl).
Qed.

Lemma YfNg {F}(e y:state 64 F)ev rec l o:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->placeP e ev rec l ->
evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaW o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena Live Run Flow.
refine(YfNc e y ev _ o M Fr(proj1(proj1(proj1 Live)))Buf Arena(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live Run Flow).
- intros root site Here;exact(Y3w root e ev rec l M Fr Gap site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(W&Pl&L88)Bx Ax En Ru Fl.
destruct(YfNd x u ev rec args p ls rt o' Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_&_&Hu&_).
pose proof(proj1(YfN0 x x u ev rec args p ls rt o' Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb&cc&top&Bb&Cc&T&Tr&_).
split;[exact Wu|split].
+intros b0 c0 B0 C0;rewrite(YfNe x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YfNe x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Pl b0 c0 B0 C0).
+rewrite(YfNe x u ev rec top 88 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T));exact L88.
- intros x o' z Mx(W&Pl&L88)E Fl.
assert(Ch:Yef(effect_function YcH 8)YfN3=true)by(vm_compute;reflexivity).
split;[exact(YYV YfN3 x z ev rec 8 o' Ch Mx Fr(proj1 W)(proj1(proj2 W))(proj2(proj2 W))E Fl)|].
exact(YfAq YfN3 x z ev rec l 8 o' Ch Mx Fr Gap W Pl L88 E Fl).
Qed.


 
Theorem YfNh {F}(s t:state 64 F)ev rec(op:word 64)f body a:
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(Ya0 s op)))=(o,y) ->YaW o ->cellP y ev rec a(memory s a)) ->
eval s Yaq=Some(ValWord op) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YeC ev rec a ->cellP s ev rec a(memory s a) ->
evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros(cost&R)Fn Keep Fetch M Fr Gap Hand Live Call.
set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(YyN en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow||contradiction. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Theorem YfNi {F}(s t:state 64 F)ev rec l(op:word 64)f body:
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
(forall o y,evaluate(body,set_locals FEMPTY(dec_clock(Ya0 s op)))=(o,y) ->YaW o ->placeP y ev rec l) ->
eval s Yaq=Some(ValWord op) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->
evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros(cost&R)Fn Keep Fetch M Fr Gap Live Call.
set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
apply(YyN en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Body);destruct o;exact Flow||contradiction. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yer u t ev rec(f_equal(@Yy _)End)(Y64 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

 
Definition YfNj:=map strlit["heap_ptr";"bs";"ts";"ev";"cur_cont";"evm_empty"].
Definition YRZ {F}(origin x:state 64 F)ev rec:=
Ya3 x ev rec/\(forall k,List.In k YfNj ->FLOOKUP(globals x)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory x a=memory origin a.
Lemma YfNk {F}(origin x y:state 64 F)ev rec:
Yy y=Yy x ->YRZ origin x ev rec ->YRZ origin y ev rec.
Proof.
intros D(St&Kx&W);split;[exact(YhZ x y ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals y=globals x);exact(Kx k In).
- intros a A;rewrite(f_equal fst D:memory y=memory x);exact(W a A).
Qed.
Lemma YfNl k:List.In k YfNj ->List.In k YP5.
Proof. intros I;cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;tauto. Qed.
Lemma YfNm k:List.In k YfNj ->List.In k expansion_global_keys.
Proof. intros I;cbn in I;repeat destruct I as[<-|I];try contradiction;vm_compute;tauto. Qed.
Lemma YfNn {F} root(st origin:state 64 F)ev rec:
mapped st ->YH ev ->forall site f args,YcH f=true ->YN site f args ->
YcE root st(fun x=>YRZ origin x ev rec)site f args.
Proof.
intros M Fr site f args Ch Here x p ls rt o u Visit(Sx&Kx&Wx)Enter Body Flow.
destruct(YDi root st x ev rec M Fr site f args Ch Here x p ls rt o u Visit
(conj Sx(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Flow)as(Su&Ku&Wu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(YfNl k I))(Kx k I))(fun a A=>eq_trans(Wu a A)(Wx a A)))).
Qed.
Lemma YfNo {F}(origin e y:state 64 F)ev rec o:
mapped e ->YH ev ->Yad e ev ->Y8 e ->YRZ origin e ev rec ->
evaluate(Yh guestFn_op_mload,e)=(o,y) ->YaW o ->YRZ origin y ev rec.
Proof.
intros M Fr Buf Arena Live Run Flow.
set(P:=fun x=>YRZ origin x ev rec).
assert(T2:forall x z,Yy z=Yy x ->P x ->P z)by(intros x z E;exact(YfNk origin x z ev rec E)).
assert(T4:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->P x ->P z)by(intros x z E _ _;exact(T2 x z E)).
refine(YfNc e y ev P o M Fr(proj1(proj1 Live))Buf Arena T2 _ _ _ Live Run Flow).
- intros root site Here;exact(YfNn root e origin ev rec M Fr site(strlit "stack_pop")[]eq_refl Here).
- intros x args p ls rt o' u Mx(Sx&Kx&Wx)Bx Ax En Ru Fl.
destruct(YfNd x u ev rec args p ls rt o' Mx Fr Sx Bx Ax En Ru Fl)as(Su&Ku&_&Lu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(YfNm k I))(Kx k I))(fun a A=>eq_trans(Lu a A)(Wx a A)))).
- intros x o' z Mx L E Fl.
assert(Ch:Yef(effect_function YcH 8)YfN3=true)by(vm_compute;reflexivity).
exact(Yup YfN3 x P T4 _(YoW _ _ P T4 YcH(YfNn YfN3 x origin ev rec Mx Fr)Mx 8)Mx _ Ch x o' z(reached_root _ _)L E Fl).
Qed.

Lemma YfNp:(exists c,Ygc(n2w 81)dispatcher=Some(c,Some(Yld(strlit "op_mload")))) /\
FLOOKUP Yi(strlit "op_mload")=Some([],(Yh guestFn_op_mload,One)).
Proof. split;[vm_compute;eexists;reflexivity|vm_compute;reflexivity]. Qed.

Theorem YfNq {F}(s t:state 64 F)ev rec a:
eval s Yaq=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
YlN ev rec a ->YeC ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad s ev ->Y8 s ->cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Call.
destruct YfNp as(Route&Fn).
apply(YfNh s t ev rec(n2w 81)_ _ a Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(YfNf(set_locals FEMPTY(dec_clock(Ya0 s(n2w 81))))y ev rec a(memory s a)o M Fr Gap Cls Ra N32 N40 Buf Arena Live Body Flow).
Qed.

Theorem YfNr {F}(s t:state 64 F)ev rec l:
eval s Yaq=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yad s ev ->Y8 s ->placeP s ev rec l ->evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena Live Call.
destruct YfNp as(Route&Fn).
apply(YfNi s t ev rec l(n2w 81)_ _ Route Fn);[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YfNg(set_locals FEMPTY(dec_clock(Ya0 s(n2w 81))))y ev rec l o M Fr Gap Buf Arena Live Body Flow).
Qed.

Theorem YfNs {F}(s t:state 64 F)ev rec:
eval s Yaq=Some(ValWord(n2w 81)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Ya3 s ev rec ->Yad s ev ->Y8 s ->evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Buf Arena Call;set(en:=Ya0 s(n2w 81))in*.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YRZ s z ev rec).
{ intros z r Run Good;destruct YfNp as(Route&Fn).
apply(YyN en z _ _ _(fun x=>YRZ s x ev rec)r Route(Yxk _ _ Fn)eq_refl M(fun x y=>YfNk s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfNo s(set_locals FEMPTY(dec_clock(Ya0 s(n2w 81))))y ev rec o M Fr Buf Arena(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfNj)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yiy)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.


Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA Qdc Qdz Qa5 QaI QaA QgG Qaz Qbc QkZ QqP QbBo QaR Q1X QiD Qbj Qbt QaW QcF QTL QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm Qaq QiP QeN Qet Qfb QbP Q5m.
Local Opaque Yi guestAst evaluate dispatcher.

 
Theorem YfNt {F}(a out:state 64 F)root stack ev rec tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
(forall owns,Y7 a bs tx msg fence first owns ->Y7 out bs tx msg fence first owns) ->
Yeb a out ev rec ->
(forall x,(w2n x=w2n ev+136 \/(w2n rec+104<=w2n x/\w2n x+8<=w2n ev)) ->scratchStart<=w2n x ->YlN ev rec x ->x<>(ev+n2w 0)%w ->YeC ev rec x ->
YtZ a ev x ->memory out x=memory a x) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros N Live Tables Obs Cells(owns&Rt&Res).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof(proj1 Ps)as(tab&keys&nodes&ord&tcap&size&stride&T136&_&(O1&O2&O3&O4&O5) &_&Rord&G&_).
pose proof(G l L88)as Tl.
pose proof Sx as((Ev&Cur&Empty&Placed) &_&_).
pose proof Placed as(b0&h0&c0&fp&top&B&Hh&C&Size&Limit&Floor&Fit&_).
assert(KeepA:forall x,(x=(ev+n2w 136)%w \/exists i,List.In i[32;40;48;80] /\x=(tab+n2w i)%w) ->memory out x=memory a x).
{ intros x X.
assert(W:(w2n x=w2n ev+136) \/(w2n rec+104<=w2n x/\w2n x+8<=w2n tab+88)).
{ destruct X as[->|(i&I& ->)];[left;apply Off;lia|right;rewrite Yq by(cbn in I;change(dimword 64)with 18446744073709551616;intuition nia);cbn in I;intuition nia]. }
assert(Ne:forall i,List.In i[0;8;16;64;72;104;120;128;160;184;192;232] ->x<>(ev+n2w i)%w).
{ intros i I E;subst x;rewrite Off in W by(cbn in I;intuition lia);cbn in I;intuition lia. }
apply Cells.
- destruct W as[W|W];[left;exact W|right;split;nia].
- destruct W;nia.
- split;[right;destruct W;nia|intros i I;apply Ne;cbn in I|-*;intuition].
- apply Ne;cbn;tauto.
- split;[intros i I;apply Ne;cbn in I|-*;intuition|intro E;subst x;rewrite R32 in W;nia].
- intros base cap Bb Cb;rewrite B in Bb;injection Bb as<-;rewrite C in Cb;injection Cb as<-.
destruct W as[W|W];[right;lia|destruct(Pl b0 c0 B C)as[P1|P1];[left;nia|right;nia]]. }
exists owns;split;[exact(Tables owns Rt)|].
intros p r[E|I]b len Seg.
- injection E as E1 E2;subst p r.
apply(Res ev rec(or_introl eq_refl)b len);apply(YBJ a out ev tab b len T136);[|intros i Ii|exact Seg].
+apply KeepA;left;reflexivity.
+apply KeepA;right;exists i;auto.
- destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fr).
pose proof Ps as(_&Tl2&_).
pose proof(YeK a p r(Tl2 p r I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Fr as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
assert(KH:forall x,w2n ev+280<=w2n x ->memory out x=memory a x)by(intros x X;apply Obs;split;[right;exact X|intro Ex;subst x;rewrite R32 in X;lia]).
apply(Res p r(or_intror I)b len);apply(YBJ a out p tab' b len Q136);[|intros i Ii|exact Seg].
+apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.

 
Lemma YfNu {F}(s t:state 64 F)bs tx msg fence first owns:
Y7 s bs tx msg fence first owns ->
FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr") ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
memaddrs t=memaddrs s ->be t=be s ->
(forall row,List.In row(block_rows++[YaF]) ->Yj t bs(record_offset row)=Yj s bs(record_offset row)) ->
(forall hp,Yo s hp ->forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) ->
Y7 t bs tx msg fence first owns.
Proof.
intros Ro Kh Kb Kt Dom Byte Fields W0.
destruct Ro as(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
pose proof(W0 hp Ptr)as W.
exists hp,old,fresh,warm;split;[unfold Yo in*;now rewrite Kh|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Kb;exact Bs|split;[rewrite Kt;exact Ts|]].
split.
- clear Tx Warm Gr Unique Bounds. revert Fields.
induction Block as[|row item more tail Entry Rest IH];intro Fields;constructor.
+destruct Entry as((D&V) &Width&Stride);split;[split;[rewrite Dom;exact D|rewrite(Fields _(or_introl eq_refl));exact V]|exact(conj Width Stride)].
+apply IH;intros row' In;exact(Fields row' (or_intror In)).
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(YkD s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
pose proof Ready as(Base&Width&Wide&Rep).
destruct(YcA s hp _ _ _ _ Rep Base Wide b len Seg)as(Lo' &Pos&End').
apply W;unfold YB in*;lia.
Qed.

Theorem YfNv(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
eval a Yaq=Some(ValWord(n2w 81)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Yad a ev ->Y8 a ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfNr a out ev rec l Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfNs a out ev rec Fetch M Fe Low Gap(proj1 Sx)Buf Arena Call)as(_&Keys&Wint).
pose proof(proj2(YfNS a out ev rec Fetch M Fe Gap Sx Buf Arena Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(YfNq a out ev rec x Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.

Theorem YfNw(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first:
eval a Yaq=Some(ValWord(n2w 81)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yad a ev ->Y8 a ->evaluate(YA,a)=(None,out) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Call C.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfNs a out ev rec Fetch M Fe Low Gap(proj1 Sx)Buf Arena Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
apply(YfNt a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfNu a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yiz 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yz)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(YfNS a out ev rec Fetch M Fe Gap Sx Buf Arena Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(YfNq a out ev rec x Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Qnt.

Module QP7.
Import Base.
Import words.
Import finite_map.
Import panSem panProps.
Import Ast.
Import Qac QN QT QnL QoS QarD.
Open Scope N_scope.

Definition YfNx(test:N->bool)(r:option(result 64)):bool:=
match r with
|Some(panSem.Return(RStruct[Val(Word a);Val(Word b);Val(Word c);Val(Word d)]))=>
test(w2n(Yhy a b c d))
|_=>false
end.



 



Local Opaque evaluate Yi guestAst.
Lemma YfNy {F}(s:state 64 F)test:
YfNx test(fst(evaluate(Yh guestFn_stack_pop,Yl s)))=true ->
forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return(Yi6 a b c d)),z) ->
test(w2n(Yhy a b c d))=true.
Proof.
intros Check z a b c d Run.
destruct(evaluate(Yh guestFn_stack_pop,Yl s))as[r last]eqn:Test.
destruct r as[r|];[destruct r|];try discriminate Check.
lazymatch type of Test with _=(?res,_) =>
assert(Good:res<>Some panSem.TimeOut)by discriminate;
pose proof(evaluate_add_clock_eq(Yh guestFn_stack_pop)(Yl s)res last(clock(dec_clock s))(conj Test Good))as Lift
end.
change(set_clock(clock(Yl s)+clock(dec_clock s))(Yl s))
with(set_locals FEMPTY(dec_clock s))in Lift.
rewrite Run in Lift;injection Lift as Eq _;subst.
exact Check.
Qed.








Import Parameters.
Import string.
Import mlstring.
Import Qbz QZ QaF.
Definition YfNz {F}(s:state 64 F):N:=
match FLOOKUP(globals s)(strlit "ev")with Some(Val(Word ev))=>w2n(Yaa(memory s)ev 40)|_=>0 end.
Lemma YfO0 {F}(s:state 64 F)ev:
YF s ev ->YfNz s=w2n(Yaa(memory s)ev 40).
Proof. intro Ev;unfold YfNz;rewrite Ev;reflexivity. Qed.
Definition YfO1 {F} wide(s:state 64 F) (cur:word 64):=
YfNx(fun off=>(off+(if wide:bool then 32 else 1)<=?w2n cur) || (off+32<=?dimword 64+YfNz s))
(fst(evaluate(Yh guestFn_stack_pop,Yl s))).
Definition YfO2 {F} wide(s:state 64 F)(cur gas:word 64):=
w2n gas<18446744073709551615 \/ (if wide:bool then YfO1 true s cur=true else True).
Lemma YfO3 {F}(s:state 64 F)ev cur gas:
YF s ev ->
YfO2 true s cur gas ->w2n gas<18446744073709551615 \/ (forall z a b c d,
evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=(Some(panSem.Return(Yi6 a b c d)),z) ->
w2n(Yhy a b c d)+32<=w2n cur \/ (w2n(Yhy a b c d)+32<=dimword 64+w2n(Yaa(memory s)ev 40) /\ True)).
Proof.
intros Ev[Low|Checked];[now left|right;intros z a b c d Run].
pose proof(YfNy s _ Checked z a b c d Run)as Fits.
apply Bool.orb_true_iff in Fits;destruct Fits as[Fits|Fits];apply N.leb_le in Fits;[now left|right;split;[rewrite<-(YfO0 s ev Ev);exact Fits|exact I]].
Qed.
End QP7.

Module QbCk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QQ Qav Qdd QU5 Qiw QKJ QaZ Qaw QU.
Open Scope N_scope.
Import Qay Qag QcD Q8i.
Local Opaque Yi evaluate.

Import QrC Qa0a Qa0L Q4Z Qa0o Qa0X QfR QZ Qa0G QaD Qa0M.

Import Qa0x Qa0y Qae Q7v Q3M Qwl QfU Qo9 Qa11 QaP Qe5 Qa0 Qhm.
Import asm.
Import lemmas.
Import QTv QdY Qdl Qa0W Qit QfG.
Import SourceSemantics.
Import alignment.
Import QzH QbL Qit QJ.
Import SourceSemantics Parameters.
Lemma YfO4 {F} dst rhs(s t:state 64 F)addr:
mapped s ->eval s dst=Some(ValWord addr) ->evaluate(StoreByte dst rhs,s)=(None,t) ->
sourceBase<=w2n addr<heapEnd.
Proof.
intros M A E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite A in E.
destruct(eval s rhs)as[[[v]| | ]|];try discriminate E.
cbn[ValWord]in E;unfold mem_store_byte in E;destruct(memory s(byte_align addr));destruct(classical_dec _)as[D|];try discriminate E.
apply Ya23;rewrite<-(proj2 M);exact D.
Qed.
Lemma YfO5 {F} dst rhs(s t:state 64 F)(base off:word 64):
mapped s ->eval s dst=Some(ValWord(base+off)%w) ->evaluate(StoreByte dst rhs,s)=(None,t) ->
heapEnd<=w2n off ->dimword 64<=w2n base+w2n off.
Proof.
intros M A E High;pose proof(YfO4 _ _ _ _ _ M A E)as(_&Limit).
destruct(N.lt_ge_cases(w2n base+w2n off)(dimword 64))as[Small|Wrap];[|lia].
unfold word_add in Limit;rewrite w2n_n2w,N.mod_small in Limit by exact Small;lia.
Qed.
End QbCk.

Module QbCl.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 QcA Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF.
Open Scope N_scope.

Import Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba.
Import asm.
Import extra.
Import Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk.
Lemma YfO6 {F}(origin en s t:state 64 F)ev rec cur gas q:
mapped en ->YH ev ->YF en ev ->
Yj en ev 32=Word cur ->Yj en ev 64=Word gas ->
YfO2 false en cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached YdJJ en q s ->YdJL q=true ->
w2n rec+104<=w2n ev ->Ydw origin s ev rec ->Yad s ev ->
evaluate(q,s)=(None,t) ->
Ydw origin t ev rec/\Yad t ev/\ spendable t ev=spendable s ev.
Proof.
intros M Fr Ev Len Gas Funds Al Limit At Mark Gap Bank Buf Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ye4O en s q ev cur gas M Fr Ev Len Gas Al Limit At Mark)as(-> &len&off&L32&Off&Bound).
destruct ms_shape as(_&_&_&_&_&_&Store&_);rewrite Store in Run.
set(mem:=Yaa(memory s)ev 24).
assert(B:Yj s ev 24=Word mem)by apply Ybp.
pose proof(YeI s ev 24 mem(proj1(proj1(proj1 Bank)))(Ycf s ev 24 Ms Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[Ygk 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(Ygk 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct Bound as[Bound|Wrap].
2:{ exact(Ye3w origin s t ev rec(mem+off)%w _ _ Fr Gap Bank Buf Dst(Ye3x origin s ev rec off Bank Buf(YfO5 _ _ s t mem off Ms Dst Run Wrap))Run). }
refine(Ye3y origin s t ev rec off _ _ Fr Gap Bank Buf Dst _ Run).
unfold Yaa;unfold Yj in L32;rewrite L32;exact Bound.
Qed.
End QbCl.

Module QDe.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 QcA Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF.
Open Scope N_scope.

Import Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba.
Import asm.
Import extra.
Import Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0.
Import QbCa QbCe QbCd Qa8v QyK QdP QeF Qeo QeV Qbq QaU QbCM QJs Qcg Qbw QD8 Qam Qa3 QbU ProtectedGlobal QiZ QkF Qao Qoy Qd4 Qo2 QQx QN3 Qag.
Definition Yjm {F}(origin x:state 64 F)ev rec:=
Ydw origin x ev rec/\Yad x ev/\Y8 x.
Lemma YDl {F}(origin x y:state 64 F)ev rec:
Yy y=Yy x ->Yjm origin x ev rec ->Yjm origin y ev rec.
Proof.
intros D(B&P&A);split;[exact(Yrf origin x y ev rec D B)|split].
- exact(Yen x y ev D P).
- exact(YbJU x y(eq_sym(f_equal snd D))A).
Qed.

Lemma YfO7 {F}(origin s t:state 64 F)ev rec args p ls rt r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjm origin s ev rec ->
QJ.entry_call s(strlit "charge_with_memory")args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yaf r ->Yjm origin t ev rec.
Proof.
intros M Fr Gap(Bank&Buf&Arena)Enter E Flow.
split;[exact(YfN0 origin s t ev rec args p ls rt r M Fr Gap Bank Buf Arena Enter E Flow)|].
split;[exact(proj2(YfN1 s t ev rec args p ls rt r M Fr(conj(proj1(proj1 Bank))Buf)Arena Enter E Flow))|].
destruct(YfMz s args p ls rt M Enter)as(-> &base&a&b&c&d&h&i&j&k&Base&Start&Size).
set(en:=set_locals ls(dec_clock s))in E.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- destruct Buf as(fp&Fp&Floor&Count&Fit).
destruct Bank as(( (Ev&_&_&b0&h0&cap&other&top&_&_&_&_&_&_&_&Sp&Fp' &_&Ord&Roof) &_) &_).
rewrite Fp in Fp';injection Fp' as<-.
destruct(YfMs en t rv ev(Yaa(memory s)ev 24)(Yaa(memory s)ev 32)(Yaa(memory s)ev 40)
fp top base a b c d h i j k M Fr Ev Base Start Size(Ybp _ _ _)(Ybp _ _ _)(Ybp _ _ _)
Fp Sp Fit Ord Count Roof E)as(_&_&A&_);exact(A Arena).
- change(tag=strlit "EvmErr")in Flow;subst tag.
exact(YbJU en t(eq_sym(f_equal snd(YfMy en t ex(proj1 M)E)))Arena).
Qed.
Definition YfO8 f:=Ydr(map strlit["stack_pop";"pc_add";"charge_with_memory"])f.


Lemma YfO9 {F}(s t:state 64 F)f args p ls rt r:
(f=strlit "stack_pop" \/f=strlit "pc_add") ->mapped s ->Y8 s ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Y8 t.
Proof.
intros Name M(hp&fp&sp& (Hp&Fp&Sp) &Order) (vs&_&L&_)E.
rewrite(proj1 M)in L;exists hp,fp,sp;split;[|exact Order].
assert(K:forall key:mlstring,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->
FLOOKUP(globals t)key=FLOOKUP(globals s)key).
{ intros key In;refine(Ybx key 5 f _ vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)E).
destruct Name as[->| ->];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
unfold YaL;rewrite !K by(cbn;auto);auto.
Qed.

Lemma YfOA {F} root(start origin:state 64 F)ev rec site f args:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->YfO8 f=true ->YN site f args ->
YcE root start(fun x=>Yjm origin x ev rec)site f args.
Proof.
intros M Fr Gap H Here x p ls rt r y At Live Enter E Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply Ymc in H;destruct H as[<-|[<-|[<-|[]]]].
- pose proof Live as(B&Buf&A);split.
+exact(Yj7 root start origin ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r y At B Enter E Flow).
+split;[|exact(YfO9 x y _ args p ls rt r(or_introl eq_refl)Mx A Enter E)].
destruct Enter as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 L)as ->.
exact(Yddk(set_locals ls(dec_clock x))y ev r Mx Fr(proj1(proj1(proj1 B)))E Flow Buf).
- pose proof Live as(B&Buf&A);split.
+exact(Yj7 root start origin ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r y At B Enter E Flow).
+split;[exact(Yddj x y(strlit "pc_add")args p ls rt ev r eq_refl Mx(proj1(proj1(proj1 B)))Enter E Buf)|
exact(YfO9 x y _ args p ls rt r(or_intror eq_refl)Mx A Enter E)].
- exact(YfO7 origin x y ev rec args p ls rt r Mx Fr Gap Live Enter E Flow).
Qed.

Import QbCl QP7.
Lemma YfOB {F}(origin s:state 64 F)ev rec cur gas:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YfO2 false s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
forall q,YdJL q=true ->forall x res y,reached YdJJ s q x ->
Yjm origin x ev rec ->evaluate(q,x)=(res,y) ->YaW res ->
Yjm origin y ev rec/\spendable y ev=spendable x ev.
Proof.
intros M Fr Gap Ev L G Fund Align Roof.
intros q Mark x res y At(B&Buf&A)Step Good.
pose proof(Ye4O s x q ev cur gas M Fr Ev L G Align Roof At Mark)as(Shape&_).
subst q;pose proof Step as Raw;destruct ms_shape as(_&_&_&_&_&_&Store&_);rewrite Store in Step.
assert(NoneRes:res=None).
{ destruct res as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QQx.Ydqj x y rv _ _ Step).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yke _(YjP 0)YdJK eq_refl x y _(proj1(path_mapped _ _ _ _ M At))Raw). }
subst res;destruct(YfO6 origin s x y ev rec cur gas YdJK M Fr Ev
L G Fund Align Roof At Mark Gap B Buf Raw)as(Keep&Layout&GasSame).
split;[|exact GasSame];split;[exact Keep|split;[exact Layout|]].
rewrite(evaluate_eqn(StoreByte _ _))in Step;cbn[evaluate_body]in Step.
repeat match type of Step with context[match ?v with _=>_ end]=>destruct v in Step;try discriminate end;
injection Step as<-;exact A.
Qed.
End QDe.

Module QbCm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 Qd4.
Import Qbg Qui Qgl QeV QjR QkW QkF QbU Qbu Qa3 QiV Qkf QpU Qda Qa6 Qc0 Qbn Que RunInvCont Qon QsM QsQ QsU Qum Qh2 Qr5 Qtb.
Import QmZ SiteEm QrI Qs0 Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qhw Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QlI CoreSites3 QqL QhP Qbc QhY Qsy Qss Qe8 QaU Qs8 Ql4 Qfu Qak QaG QaK Qbf Qoe Qac QJf Qaw QaD QcH Ql5.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
 
Import QnA QbCk Qit QaG Qay QzH Qdt.
Import Parameters.
Lemma YfOC {F}(s t:state 64 F)key w p x tail ret:
mapped s ->Ya s key p ->Ya s w x ->
evaluate(Seq(panLang.Store(Var Local key)(Var Local w))tail,s)=(Some(panSem.Return ret),t) ->
w2n p<heapEnd.
Proof.
intros M A X E;destruct(YcO _ _ _ _ _ _ E)as(u&W&_).
destruct(YbH s u(Var Local key)(Var Local w)p x A X W)as(D&_);rewrite(proj2 M)in D;pose proof(YB5 _ D);lia.
Qed.
Lemma YfOD {F}(s t:state 64 F)key arg p tail ret:
mapped s ->Ya s key p ->key<>strlit "w" ->
evaluate(DecCall(strlit "w")One(strlit "bswap64")[arg]
(Seq(panLang.Store(Var Local key)(Var Local(strlit "w")))tail),s)=(Some(panSem.Return ret),t) ->
w2n p<heapEnd.
Proof.
intros M P Ne E;destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&b&ls&sh&rv&z&u&_&L&Call&Run&_).
assert(Fn:FLOOKUP Yi(strlit "bswap64")=Some([(strlit "x",One)],(Yh guestFn_bswap64,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YaeU _ _ _ Call)as(x& ->).
lazymatch type of Run with evaluate(_,?st)=_=>eapply(YfOC st _ key _ p x);[exact(YQ _ _ _ _ Call M)|apply Yat;[congruence|exact P]|apply YaS|exact Run]end.
Qed.
Lemma YfOE {F} f body(s t:state 64 F)dst value tail ret p:
FLOOKUP Yi f=Some([(strlit "p",One);(strlit "v",One)],(body,One)) ->
mapped s ->eval s dst=Some(ValWord p) ->
(forall(u z:state 64 F)rv,mapped u ->Ya u(strlit "p")p ->evaluate(body,u)=(Some(panSem.Return rv),z) ->w2n p<heapEnd) ->
evaluate(Seq(Call(Some(None,None))f[dst;value])tail,s)=(Some(panSem.Return ret),t) ->w2n p<heapEnd.
Proof.
intros Fn M D Bound E;destruct(Yql _ _ _ _ _ _ E)as(vs&pc&ls&sh&rv&z&Args&L&Call&Run).
cbn[extra.OPT_MMAP]in Args;rewrite D in Args;destruct(eval s value);try discriminate Args;injection Args as<-.
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>exact(Bound en z rv M eq_refl Call)end.
Qed.
Lemma YfOF {F}(s t:state 64 F)p rv:
mapped s ->Ya s(strlit "p")p ->evaluate(Yh guestFn_st_be32,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P E;unfold Yh in E;cbn[guestFn_st_be32 body]in E.
lazymatch type of E with evaluate(Seq(StoreByte ?dst ?v)_,_)=_=>
destruct(Ydq _ _ _ _ _(fun a b r R=>Y0D(StoreByte dst v)eq_refl a b _ R)E)as(u&Write&_);
exact(proj2(YfO4 dst v s u p M P Write))end.
Qed.
Lemma YfOG {F}(s t:state 64 F)p rv:
mapped s ->Ya s(strlit "p")p ->evaluate(Yh guestFn_st_be64,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P Run;cbv[Yh guestFn_st_be64 body]in Run;fold YaeY in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g]=>destruct(eval s g)as[[[v]| | ]|]in Run end;try discriminate Run.
destruct(negb _)in Run.
- destruct(evaluate(YaeY,s))as[[r|]z]eqn:R in Run.
+injection Run as -> ->;exact(YfOD s t(strlit "p")_ p _ rv M P ltac:(discriminate)R).
+exfalso;exact(Yaea _ _ _ _ _ _ _ _ _ R).
- rewrite(evaluate_eqn panLang.Skip)in Run;cbn[evaluate_body]in Run.
eapply(YfOE _ _ s t(Var Local(strlit "p"))_ _ rv p YaeX M P);[intros;eapply YfOF;eassumption|exact Run].
Qed.
Theorem YfOH {F}(s t:state 64 F)p rv:
mapped s ->Ya s YOA p ->evaluate(YdOr,s)=(Some(panSem.Return rv),t) ->w2n p<heapEnd.
Proof.
intros M P E;change(evaluate(Seq YdOs YdOt,s)=(Some(panSem.Return rv),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(YdOs,s))as[o u]eqn:H.
pose proof H as H0;cbv[YdOs YdOr Yh guestFn_u256_to_be32 body]in H0.
rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0.
lazymatch type of H0 with context[eval s ?g]=>destruct(eval s g)as[[[w]| |]|]in H0 end;try(injection H0 as<- <-;discriminate E).
destruct(negb _)in H0.
- change(evaluate(YdP1,s)=(o,u))in H0.
destruct o as[r|];[injection E as -> ->;exact(YfOD s t YOA _ p _ rv M P ltac:(discriminate)H0)|].
exfalso;cbv[YdP1 YdOs YdOr Yh guestFn_u256_to_be32 body]in H0;refine(YdP0 _ _ _ _ _ _ _ _ H0);reflexivity.
- rewrite evaluate_eqn in H0;cbn[evaluate_body]in H0;injection H0 as<- <-.
assert(Fn:FLOOKUP Yi(strlit "st_be64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_be64,One)))by(vm_compute;reflexivity).
eapply(YfOE _ _ s t(Var Local YOA)_ _ rv p Fn M P);[intros;eapply YfOG;eassumption|exact E].
Qed.
End QbCm.

Module QbCn.
Import Base.
Import words.
Import lemmas.
Import Parameters.
Open Scope N_scope.

Lemma YfOI(base off:word 64)cap:
heapEnd<=w2n off ->w2n(base+off)%w<heapEnd ->
w2n off+32<=dimword 64+cap ->w2n(base+off)%w+32<=w2n base+cap.
Proof.
intros Big Mapped Span;pose proof(w2n_lt base)as B;pose proof(w2n_lt off)as O.
unfold word_add in*;rewrite w2n_n2w in*.
destruct(N.lt_ge_cases(w2n base+w2n off)(dimword 64))as[Small|Wrap].
- rewrite N.mod_small in Mapped by exact Small;lia.
- replace(w2n base+w2n off)with((w2n base+w2n off-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
End QbCn.

Module QbCo.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 QcA Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF.
Open Scope N_scope.

Import Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba.
Import asm.
Import extra.
Import Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QDe QbCA QbCD QnA QhP Ql4 Qo2 Qay QaU Qbq Qag.
Local Opaque evaluate Yi guestAst.
Lemma YfOJ {F}(origin s t:state 64 F)ev rec start size:
YH ev ->w2n rec+104<=w2n ev ->Yjm origin s ev rec ->
start+size<=w2n(Yaa(memory s)ev 24)+w2n(Yaa(memory s)ev 40) ->YN0 s t start size ->
Yjm origin t ev rec/\spendable t ev=spendable s ev.
Proof.
intros Fr Gap(Live&Buf&Arena)To(G&W).
pose proof Buf as(fp&Fp&Floor&Length&Fit).
pose proof Live as(((_&_&_&base&height&capacity&other&top&_&_&_&_&_&_&_&Sp&Fp' &_&Ord&_) & (unused&cap&top' &_&_&Sp' &Side&_) &_) &_).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
assert(High:forall a,w2n rec<=w2n a ->memory t a=memory s a)by(intros;apply W;right;lia).
assert(Field:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros;apply High;rewrite Yq;[lia|];destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
split;[split;[exact(Ye3v origin s t ev rec Fr Gap G High Live)|split]|].
- apply(YiL s t ev);[now rewrite G|intros i I;apply Field;unfold YmJ in I;lia|exact Buf].
- exact(Qa8v.YbJU s t(eq_sym G)Arena).
- unfold spendable,Qba.Ybi;rewrite !Field by lia;reflexivity.
Qed.



Import QP7 QbCm QbCn.
Lemma YfOK {F}(origin s:state 64 F)ev rec cur gas:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YfO2 true s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
forall q,YfKt q=true ->forall y r fin,reached wide_body s q y ->
Yjm origin y ev rec ->evaluate(q,y)=(r,fin) ->YaW r ->
Yjm origin fin ev rec/\spendable fin ev=spendable y ev.
Proof.
intros M Fr Gap Ev Len Gas Funds Align Limit q Check y r fin Y Live Body Flow.
destruct(YfLB(fun _=>True)s y q ev cur gas M Fr Ev Len Gas(YfO3 s ev cur gas Ev Funds)Align Limit Y Check)as(-> &len&off&L32&Off&Bound).
pose proof Live as(L&Buf&_).
set(mem:=Yaa(memory y)ev 24).
assert(B:Yj y ev 24=Word mem)by apply Ybp.
pose proof(path_mapped _ _ _ _ M Y)as My.
pose proof(YeI y ev 24 mem(proj1(proj1(proj1 L)))(Ycf y ev 24 My Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval y(Op asm.Add[Ygk 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(Ygk 24)as lhs eqn:Def;assert(R:eval y lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(RunNormal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yke _(YjP 7)YfKs ltac:(vm_compute;reflexivity)y fin _(proj1 My)Body). }
destruct(YbC _ _ _ _ _ Body RunNormal)as(vs&p&ls&rt&rv&endStore&Args&Look&Emit& -> & ->).
assert(Sign:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",quad);(strlit "out",One)],(YdOr,One)))by(vm_compute;reflexivity).
assert(Values:exists v,vs=[v;ValWord(mem+off)%w]).
{ change(extra.OPT_MMAP(eval y)[Var Local(strlit "value");Op asm.Add[Ygk 24;Var Local(strlit "s")]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval y(Var Local(strlit "value")));try discriminate Args;injection Args as<-;eauto. }
destruct Values as(v& ->);unfold lookup_code in Look;rewrite(proj1 My),Sign in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Emit with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(AtOut:Ya entry YOA(mem+off)%w)by(unfold entry,YOA,Ya;cbn;reflexivity).
assert(LenW:Yaa(memory y)ev 32=len)by(unfold Yaa;unfold Yj in L32;rewrite L32;reflexivity).
pose proof(YfOH entry endStore(mem+off)%w rv My AtOut Emit)as MappedDst.
assert(Inside:w2n(mem+off)%w+32<=w2n mem+w2n(Yaa(memory y)ev 40)).
{ destruct Bound as[Inside|(Huge&Span&_)].
- assert(Sum:w2n(mem+off)%w=w2n mem+w2n off).
{ rewrite<-(n2w_w2n off)at 1;apply Yq.
destruct Buf as(fp&_&_&LenOk&CapOk);rewrite LenW in LenOk;unfold mem;pose proof(w2n_lt fp);lia. }
rewrite Sum;destruct Buf as(fp&_&_&LenOk&CapOk);rewrite LenW in LenOk;lia.
- exact(YfOI mem off _ Huge MappedDst Span). }
assert(Fit:w2n(mem+off)%w+32<=dimword 64)by(change Parameters.heapEnd with 33806089704 in MappedDst;change(dimword 64)with 18446744073709551616;lia).
pose proof(YdP4 entry endStore(mem+off)%w rv(proj1 My)AtOut Fit Emit)as Write.
exact(YfOJ origin y(set_locals(locals y)endStore)ev rec _ _ Fr Gap Live Inside Write).
Qed.
End QbCo.

Module QbCp.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import string.
Import mlstring.
Import Ast.
Import QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 QcA Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF.
Open Scope N_scope.

Import Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba.
Import asm.
Import extra.
Import Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QDe QbCA QbCD QnA QhP Ql4 Qo2 Qay QaU Qbq Qag.
Local Opaque evaluate Yi guestAst.
Import QbCo QyK Qbw.
Definition YfOL(wide:bool):=if wide then wide_body else YdJJ.
Definition YfOM(wide:bool):=if wide then YfKt else YdJL.
Definition YfON(wide:bool):word 64:=if wide then n2w 32 else n2w 1.
Definition YfOO wide:=panLang.Call(Some(None,None))(strlit "charge_with_memory")
[panLang.Const(n2w 3);Var Local(strlit "start");panLang.RStruct[panLang.Const(YfON wide);panLang.Const(n2w 0);panLang.Const(n2w 0);panLang.Const(n2w 0)]].
Definition YfOP(wide:bool):=if wide then YfL7 else ms_t3.
Definition YfOQ wide:=Seq(YfOO wide)(YfOP wide).
Definition YfOR wide:=DecCall(strlit "value")quad(strlit "stack_pop")[](YfOQ wide).
Lemma YfOS wide:YfOL wide=DecCall(strlit "start")quad(strlit "stack_pop")[](YfOR wide).
Proof. destruct wide;reflexivity. Qed.
Import QP7.
Lemma YfOT {F} wide(origin s:state 64 F)ev rec cur gas:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YfO2 wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
forall q,YfOM wide q=true ->forall y r fin,reached(YfOL wide)s q y ->
Yjm origin y ev rec ->evaluate(q,y)=(r,fin) ->YaW r ->
Yjm origin fin ev rec/\spendable fin ev=spendable y ev.
Proof. destruct wide;[apply YfOK|apply YfOB]. Qed.



Theorem YfOU {F} wide(origin s t:state 64 F)ev rec cur gas r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjm origin s ev rec ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YfO2 wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate(YfOL wide,s)=(r,t) ->YaW r ->Yjm origin t ev rec.
Proof.
intros M Fr Gap Live L G Fund Align Roof E Flow.
pose proof Live as(Bank&_).
set(P:=fun x=>Yjm origin x ev rec).
refine(YAa(YfOL wide)s P(fun x y D _ _=>YDl origin x y ev rec D)
YfO8(fun q f args=>YfOA _ s origin ev rec q f args M Fr Gap)M(YfOM wide)_
(YfOL wide)ltac:(destruct wide;vm_compute;reflexivity)s r t(reached_root _ _)Live E Flow).
intros q Mark x res y At B Step Good.
exact(proj1(YfOT wide origin s ev rec cur gas M Fr Gap(proj1(proj1(proj1 Bank)))L G Fund Align Roof q Mark x res y At B Step Good)).
Qed.
End QbCp.

Module QE0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe.
Import SourceSemantics.

Import QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QJs QwH QbCW Qgw Qu5 QDS Qgn QKI QbCj QbCf QN3 QbM Qav QDe Q4w QDx Qpm QbCp.
Definition Y5z(wide:bool):N:=if wide then 82 else 83.
Definition YfOV(wide:bool):=if wide then strlit "op_mstore" else strlit "op_mstore8".
Lemma YfOW wide:exists c,Ygc(n2w(Y5z wide))dispatcher=Some(c,Some(Yld(YfOV wide))).
Proof. destruct wide;vm_compute;eexists;reflexivity. Qed.
Lemma YfOX wide:FLOOKUP Yi(YfOV wide)=Some([],(YfOL wide,One)).
Proof. destruct wide;vm_compute;reflexivity. Qed.
Import QP7.
Theorem YfOY {F} wide(s t:state 64 F)ev rec cur gas:
eval s Yaq=Some(ValWord(n2w(Y5z wide))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
YfO2 wide s cur gas ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec/\Yad t ev.
Proof.
intros Fetch M Fr Gap L Buf Arena Len Gas Cap Al Limit Call.
set(en:=Ya0 s(n2w(Y5z wide))).
pose proof(YfOW wide)as Route;pose proof(YfOX wide)as Fn.
assert(Body:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Yjm s z ev rec).
{ intros z r Run Good.
apply(YyN en z _ _ _(fun x=>Yjm s x ev rec)r Route(Yxk _ _ Fn)eq_refl M(fun x y=>YDl s x y ev rec));[|exact Run|exact Good].
intros y o E Flow.
apply(YfOU wide s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o M Fr Gap
(conj(conj L(fun _ _=>eq_refl))(conj Buf Arena))Len Gas Cap Al Limit E).
destruct o;exact Flow||contradiction. }
split.
- apply(Y5a s t ev rec(n2w(Y5z wide))Fetch M Fr Gap);[|exact Call].
intros z r Run Good;exact(proj1(Body z r Run Good)).
- refine(proj2(YdeJ s t ev rec(n2w(Y5z wide))Fetch M Fr Gap(conj(proj1 L)Buf)_ Call)).
intros z r Run Good;destruct(Body z r Run Good)as((Stack&_) &Layout&_);exact(conj(proj1 Stack)Layout).
Qed.

Theorem YfOZ {F} wide(s t:state 64 F)ev rec cur gas:
eval s Yaq=Some(ValWord(n2w(Y5z wide))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec/\Yad t ev.
Proof. intros;eapply(YfOY wide s t ev rec cur gas);eauto;now left. Qed.

Theorem YfOa {F}(s t:state 64 F)ev rec cur gas:
eval s Yaq=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->
w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec/\Yad t ev.
Proof. apply(YfOZ false s t ev rec cur gas). Qed.
End QE0.

Module Qnz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QCY QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QaX QdP QadE QeF Qe2 QbCV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QwH QbCW Qgw Qu5 QDS Qgn Qbw QJs QKI QbCO QgF QkM.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Import QbCP QVd Qgn Qba QjR Qkw Qak Qii Qap Qa6 Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg.

Import Qa8v QcA Qbz QCY QnL QZ QeV.

Import QbCM QadE QN3 QbCN QJs Qj8 Qb3 QgA QdP.

Import QPb QbCf QbCg QbCe QbCb QbCd QbM Qav QkM QgF QtM QEo Q7E Qoy QMU QtZ QBo.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qnt QbCl QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo2 QQx.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma buffer_below_rec {F}(x:state 64 F)ev rec:
Yad x ev ->Yay x ev rec ->
scratchStart<=w2n(Yaa(memory x)ev 24) /\w2n(Yaa(memory x)ev 24)+w2n(Yaa(memory x)ev 32)<=w2n rec.
Proof.
intros(fp&Fp&Floor&Length&Cap)((V&Cur&Empty& (b0&h0&cap&fp' &top&_&_&_&_&_&_&_&Sp&Fp' &_&Order&Before)) & (bb&cc&top' &Bb&Cc&T&Tr&_) &_).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in T;injection T as<-.
split;[exact Floor|lia].
Qed.

 
Lemma YfOb {F}(en s t:state 64 F)ev cur gas q:
mapped en ->YH ev ->YF en ev ->
Yj en ev 32=Word cur ->Yj en ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached YdJJ en q s ->YdJL q=true ->YF s ev ->Yad s ev ->
evaluate(q,s)=(None,t) ->
globals t=globals s/\YdH s t(w2n(Yaa(memory s)ev 24))(w2n(Yaa(memory s)ev 32)).
Proof.
intros M Fr Ev Len Gas G2 Al Limit At Mark Vs Buf Run.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ye4Q en s q ev cur gas M Fr Ev Len Gas G2 Al Limit At Mark)as(-> &len&off&L32&Off&Lt).
destruct ms_shape as(_&_&_&_&_&_&Store&_);rewrite Store in Run.
set(mem:=Yaa(memory s)ev 24).
assert(B:Yj s ev 24=Word mem)by apply Ybp.
pose proof(YeI s ev 24 mem Vs(Ycf s ev 24 Ms Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[Ygk 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(Ygk 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof Buf as(fp&Fp&Floor&Length&Cap).
assert(LenW:Yaa(memory s)ev 32=len)by(unfold Yaa;unfold Yj in L32;rewrite L32;reflexivity).
rewrite LenW in Length.
assert(Sum:w2n(mem+off)%w=w2n mem+w2n off)by(rewrite<-(n2w_w2n off)at 1;apply Yq;pose proof(w2n_lt fp);unfold mem in*;lia).
assert(Range:w2n mem<=w2n(mem+off)%w<w2n mem+w2n(Yaa(memory s)ev 32))by(rewrite Sum,LenW;lia).
destruct(YEE _ _ s t(mem+off)%w(w2n mem)(w2n(Yaa(memory s)ev 32))Dst Range Run)as(_&G&W).
exact(conj G W).
Qed.

 
Lemma YfOc {F}(s t:state 64 F)ev rec origin cur gas(P:state 64 F->Prop)r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
(forall x y,Yy y=Yy x ->P x ->P y) ->
(forall root site f args,YcH f=true ->YN site f args ->YcE root s P site f args) ->
(forall x args p ls rt o u,mapped x ->P x ->Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->P u) ->
(forall x y,globals y=globals x ->YdH x y(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->
Yad x ev ->Yay x ev rec ->Yay y ev rec ->P x ->P y) ->
P s ->Yjm origin s ev rec ->evaluate(YdJJ,s)=(r,t) ->YaW r ->P t.
Proof.
intros M Fr Gap Ev L G G2 Al Roof Same HS HC HW Ps Bs E Flow.
set(Q:=fun x=>P x/\Yjm origin x ev rec).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y D _ _(Px&Bx);exact(conj(Same x y D Px)(YDl origin x y ev rec D Bx))).
assert(Fund:YfO2 false s cur gas)by(left;lia).
refine(proj1(YAa YdJJ s Q T YfO8 _ M YdJL _ YdJJ ltac:(vm_compute;reflexivity)s r t(reached_root _ _)(conj Ps Bs)E Flow)).
- intros site f args H Here x p ls rt o y At(Px&Bx)Enter Run Fl.
split;[|exact(YfOA YdJJ s origin ev rec site f args M Fr Gap H Here x p ls rt o y At Bx Enter Run Fl)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof H as H';apply Ymc in H';destruct H' as[<-|[<-|[<-|[]]]].
+exact(HS YdJJ site(strlit "stack_pop")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+exact(HS YdJJ site(strlit "pc_add")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+exact(HC x args p ls rt o y Mx Px(proj1(proj2 Bx))(proj2(proj2 Bx))Enter Run Fl).
- intros q Mark x res y At(Px&Bx)Step Good.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Bx as(Bk&Buf&A).
pose proof(YfOB origin s ev rec cur gas M Fr Gap Ev L G Fund Al Roof q Mark x res y At Bx Step Good)as(By&_).
destruct(Ye4O s x q ev cur gas M Fr Ev L G Al Roof At Mark)as(Shape&_).
subst q;pose proof Step as Raw;destruct ms_shape as(_&_&_&_&_&_&Store&_);rewrite Store in Step.
assert(NoneRes:res=None).
{ destruct res as[[| | | |rv|tag ex|evt]|];try contradiction;try reflexivity.
- exfalso;exact(QQx.Ydqj x y rv _ _ Step).
- change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
exact(Yke _(YjP 0)YdJK eq_refl x y _(proj1 Mx)Raw). }
subst res.
destruct(YfOb s x y ev cur gas YdJK M Fr Ev L G G2 Al Roof At Mark(proj1(proj1(proj1 Bk)))Buf Raw)as(Gl&W).
split;[exact(HW x y Gl W Buf(proj1 Bk)(proj1(proj1 By))Px)|exact By].
Qed.

 
Lemma YfOd {F}(x u:state 64 F)ev rec a v args p ls rt o:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
cellP x ev rec a v ->Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->cellP u ev rec a v.
Proof.
intros Mx Fr Gap Cls Ra N32 N40(W&Ba&Old)Bx Ax En Ru Fl.
destruct(YfNd x u ev rec args p ls rt o Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_&_&Hu&_).
pose proof(proj1(YfN0 x x u ev rec args p ls rt o Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb&cc&top&Bb&Cc&T&Tr&_).
assert(N64:a<>(ev+n2w 64)%w)by(apply(proj2 Cls);cbn;tauto).
assert(N184:a<>(ev+n2w 184)%w)by(apply(proj2 Cls);cbn;tauto).
assert(Ta:w2n top<=w2n a)by lia.
split;[exact Wu|split].
- intros b0 c0 B0 C0;rewrite(YfNe x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YfNe x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Ba b0 c0 B0 C0).
- rewrite(Hu top T a Ta N32 N40 N64 N184);exact Old.
Qed.
Lemma YfOe {F}(x u:state 64 F)ev rec l args p ls rt o:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->placeP x ev rec l ->Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->placeP u ev rec l.
Proof.
intros Mx Fr Gap(W&Pl&L88)Bx Ax En Ru Fl.
destruct(YfNd x u ev rec args p ls rt o Mx Fr(proj1 W)Bx Ax En Ru Fl)as(_&_&Hu&_).
pose proof(proj1(YfN0 x x u ev rec args p ls rt o Mx Fr Gap(conj W(fun _ _=>eq_refl))Bx Ax En Ru Fl))as Wu.
pose proof(proj1(proj2 W))as(bb&cc&top&Bb&Cc&T&Tr&_).
split;[exact Wu|split].
- intros b0 c0 B0 C0;rewrite(YfNe x u ev rec top 8 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in B0.
rewrite(YfNe x u ev rec top 232 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T))in C0.
exact(Pl b0 c0 B0 C0).
- rewrite(YfNe x u ev rec top 88 Fr Gap Tr ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)(Hu top T));exact L88.
Qed.
Lemma YfOf {F}(origin x u:state 64 F)ev rec args p ls rt o:
mapped x ->YH ev ->YRZ origin x ev rec ->Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->YRZ origin u ev rec.
Proof.
intros Mx Fr(Sx&Kx&Wx)Bx Ax En Ru Fl.
destruct(YfNd x u ev rec args p ls rt o Mx Fr Sx Bx Ax En Ru Fl)as(Su&Ku&_&Lu).
exact(conj Su(conj(fun k I=>eq_trans(Ku k(YfNm k I))(Kx k I))(fun a A=>eq_trans(Lu a A)(Wx a A)))).
Qed.

 
Lemma YfOg {F}(x y:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->
YdH x y(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->
Yad x ev ->Yay x ev rec ->forall q,q<=232 ->Yj y ev q=Yj x ev q.
Proof.
intros Fr Gap W Buf Sx q Q.
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo&Hi).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
unfold Yj;apply W;right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YfOh {F}(x y:state 64 F)ev rec a v:
YH ev ->w2n rec+104<=w2n ev ->w2n rec<=w2n a ->
globals y=globals x ->YdH x y(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->
Yad x ev ->Yay x ev rec ->Yay y ev rec ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Fr Gap Ra G W Buf Sx Sy(_&Ba&Old).
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo&Hi).
pose proof(YfOg x y ev rec Fr Gap W Buf Sx)as Fk.
split;[exact Sy|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Ba b0 c0 B0 C0)|rewrite W by(right;lia);exact Old]].
Qed.
Lemma YfOi {F}(x y:state 64 F)ev rec l:
YH ev ->w2n rec+104<=w2n ev ->
globals y=globals x ->YdH x y(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->
Yad x ev ->Yay x ev rec ->Yay y ev rec ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Fr Gap G W Buf Sx Sy(_&Pl&L88).
pose proof(YfOg x y ev rec Fr Gap W Buf Sx)as Fk.
split;[exact Sy|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by lia;exact(Pl b0 c0 B0 C0)|rewrite Fk by lia;exact L88]].
Qed.
Lemma YfOj {F}(origin x y:state 64 F)ev rec:
globals y=globals x ->YdH x y(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->
Yad x ev ->Yay x ev rec ->Yay y ev rec ->YRZ origin x ev rec ->YRZ origin y ev rec.
Proof.
intros G W Buf Sx Sy(_&Kx&Wx).
destruct(buffer_below_rec x ev rec Buf Sx)as(Lo&Hi).
split;[exact(proj1 Sy)|split;[intros k I;rewrite G;exact(Kx k I)|intros a A;rewrite W by(left;lia);exact(Wx a A)]].
Qed.

Lemma YfOk {F}(e y:state 64 F)ev rec a v cur gas o:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP e ev rec a v ->evaluate(YdJJ,e)=(o,y) ->YaW o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfOc e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YB6 root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfOd x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfOh x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.
Lemma YfOl {F}(e y:state 64 F)ev rec l cur gas o:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP e ev rec l ->evaluate(YdJJ,e)=(o,y) ->YaW o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfOc e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Y3w root e ev rec l M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfOe x u ev rec l args p ls rt o' Mx Fr Gap Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfOi x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.
Lemma YfOm {F}(origin e y:state 64 F)ev rec cur gas o:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yay e ev rec ->Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
YRZ origin e ev rec ->evaluate(YdJJ,e)=(o,y) ->YaW o ->YRZ origin y ev rec.
Proof.
intros M Fr Gap Sx Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfOc e y ev rec e cur gas _ o M Fr Gap(proj1(proj1 Live))L G G2 Al Roof(fun x z E=>YfNk origin x z ev rec E)_ _ _ Live
(conj(conj Sx(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YfNn root e origin ev rec M Fr site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfOf origin x u ev rec args p ls rt o' Mx Fr Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx' Sz Px;exact(YfOj origin x z ev rec Gl W Bx Sx' Sz Px).
Qed.

Theorem YfOn {F}(s t:state 64 F)ev rec a cur gas:
eval s Yaq=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
YlN ev rec a ->YeC ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(YfNh s t ev rec(n2w 83)_ _ a(YfOW false)(YfOX false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(YfOk(set_locals FEMPTY(dec_clock(Ya0 s(n2w 83))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.
Theorem YfOo {F}(s t:state 64 F)ev rec l cur gas:
eval s Yaq=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP s ev rec l ->evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(YfNi s t ev rec l(n2w 83)_ _(YfOW false)(YfOX false));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YfOl(set_locals FEMPTY(dec_clock(Ya0 s(n2w 83))))y ev rec l cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Theorem YfOp {F}(s t:state 64 F)ev rec cur gas:
eval s Yaq=Some(ValWord(n2w 83)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Sx Buf Arena L G G2 Al Roof Call;pose proof(proj1 Sx)as St;set(en:=Ya0 s(n2w 83))in*.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YRZ s z ev rec).
{ intros z r Run Good;pose proof(YfOW false)as Route;pose proof(YfOX false)as Fn.
apply(YyN en z _ _ _(fun x=>YRZ s x ev rec)r Route(Yxk _ _ Fn)eq_refl M(fun x y=>YfNk s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfOm s(set_locals FEMPTY(dec_clock(Ya0 s(n2w 83))))y ev rec cur gas o M Fr Gap Sx Buf Arena L G G2 Al Roof(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfNj)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yiy)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

Import QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP QTL QaR.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QcF QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq Q5m.
 
Theorem YfOq(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
eval a Yaq=Some(ValWord(n2w 83)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Yad a ev ->Y8 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfOo a out ev rec l cur gas Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfOp a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
pose proof(proj2(proj1(YfOa a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call)))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(YfOn a out ev rec x cur gas Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.

Theorem YfOr(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
eval a Yaq=Some(ValWord(n2w 83)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yad a ev ->Y8 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(YA,a)=(None,out) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfOp a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
apply(YfNt a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfNu a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yiz 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yz)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(proj1(YfOa a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call))).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(YfOn a out ev rec x cur gas Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.

Import QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QDe QhP Ql4 Qo2 Qay QaU Qbq Qag QP7 QbCm QbCn QbCD QbCo QbCA QnA.
 
Lemma YfOs {F}(en s t:state 64 F)ev cur gas q r:
mapped en ->YH ev ->YF en ev ->
Yj en ev 32=Word cur ->Yj en ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
reached wide_body en q s ->YfKt q=true ->YF s ev ->Yad s ev ->
evaluate(q,s)=(r,t) ->YaW r ->
globals t=globals s/\YdH s t(w2n(Yaa(memory s)ev 24))(w2n(Yaa(memory s)ev 32)).
Proof.
intros M Fr Ev Len Gas GM Align Limit At Check Vs Buf Body Flow.
destruct(YfLB(fun _=>False)en s q ev cur gas M Fr Ev Len Gas(or_introl GM)Align Limit At Check)as(-> &len&off&L32&Off&Bound).
destruct Bound as[Bound|(_&_& [])].
pose proof(path_mapped _ _ _ _ M At)as My.
set(mem:=Yaa(memory s)ev 24).
assert(B:Yj s ev 24=Word mem)by apply Ybp.
pose proof(YeI s ev 24 mem Vs(Ycf s ev 24 My Fr ltac:(lia)eq_refl)B)as Rmem.
assert(Dst:eval s(Op asm.Add[Ygk 24;Var Local(strlit "s")])=Some(ValWord(mem+off)%w)).
{ remember(Ygk 24)as lhs eqn:Def;assert(R:eval s lhs=Some(ValWord mem))by(subst lhs;exact Rmem).
cbn[eval extra.OPT_MMAP];rewrite R,Off;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
assert(RunNormal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yke _(YjP 7)YfKs ltac:(vm_compute;reflexivity)s t _(proj1 My)Body). }
destruct(YbC _ _ _ _ _ Body RunNormal)as(vs&p&ls&rt&rv&endStore&Args&Look&Emit& -> & ->).
assert(Sign:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",quad);(strlit "out",One)],(YdOr,One)))by(vm_compute;reflexivity).
assert(Values:exists v,vs=[v;ValWord(mem+off)%w]).
{ change(extra.OPT_MMAP(eval s)[Var Local(strlit "value");Op asm.Add[Ygk 24;Var Local(strlit "s")]]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst in Args;destruct(eval s(Var Local(strlit "value")));try discriminate Args;injection Args as<-;eauto. }
destruct Values as(v& ->);unfold lookup_code in Look;rewrite(proj1 My),Sign in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Emit with evaluate(_,?st)=_=>set(entry:=st)in*end.
assert(AtOut:Ya entry YOA(mem+off)%w)by(unfold entry,YOA,Ya;cbn;reflexivity).
assert(LenW:Yaa(memory s)ev 32=len)by(unfold Yaa;unfold Yj in L32;rewrite L32;reflexivity).
pose proof Buf as(fp&Fp&Floor&Length&Cap).
rewrite LenW in Length.
assert(Sum:w2n(mem+off)%w=w2n mem+w2n off)by(rewrite<-(n2w_w2n off)at 1;apply Yq;pose proof(w2n_lt fp);unfold mem in*;lia).
assert(Fit:w2n(mem+off)%w+32<=dimword 64)by(rewrite Sum;pose proof(w2n_lt fp);unfold mem in*;lia).
destruct(YdP4 entry endStore(mem+off)%w rv(proj1 My)AtOut Fit Emit)as(G&W).
split;[exact G|].
intros a A;rewrite LenW in A;apply W;rewrite Sum;unfold mem in*;lia.
Qed.

 
Lemma YfOt {F}(s t:state 64 F)ev rec origin cur gas(P:state 64 F->Prop)r:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YF s ev ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
(forall x y,Yy y=Yy x ->P x ->P y) ->
(forall root site f args,YcH f=true ->YN site f args ->YcE root s P site f args) ->
(forall x args p ls rt o u,mapped x ->P x ->Yad x ev ->Y8 x ->
QJ.entry_call x(strlit "charge_with_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(o,u) ->Yaf o ->P u) ->
(forall x y,globals y=globals x ->YdH x y(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->
Yad x ev ->Yay x ev rec ->Yay y ev rec ->P x ->P y) ->
P s ->Yjm origin s ev rec ->evaluate(wide_body,s)=(r,t) ->YaW r ->P t.
Proof.
intros M Fr Gap Ev L G G2 Al Roof Same HS HC HW Ps Bs E Flow.
set(Q:=fun x=>P x/\Yjm origin x ev rec).
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y)
by(intros x y D _ _(Px&Bx);exact(conj(Same x y D Px)(YDl origin x y ev rec D Bx))).
assert(Fund:YfO2 true s cur gas)by(left;lia).
refine(proj1(YAa wide_body s Q T YfO8 _ M YfKt _ wide_body ltac:(vm_compute;reflexivity)s r t(reached_root _ _)(conj Ps Bs)E Flow)).
- intros site f args H Here x p ls rt o y At(Px&Bx)Enter Run Fl.
split;[|exact(YfOA wide_body s origin ev rec site f args M Fr Gap H Here x p ls rt o y At Bx Enter Run Fl)].
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof H as H';apply Ymc in H';destruct H' as[<-|[<-|[<-|[]]]].
+exact(HS wide_body site(strlit "stack_pop")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+exact(HS wide_body site(strlit "pc_add")args eq_refl Here x p ls rt o y At Px Enter Run Fl).
+exact(HC x args p ls rt o y Mx Px(proj1(proj2 Bx))(proj2(proj2 Bx))Enter Run Fl).
- intros q Mark x res y At(Px&Bx)Step Good.
pose proof Bx as(Bk&Buf&A).
pose proof(YfOK origin s ev rec cur gas M Fr Gap Ev L G Fund Al Roof q Mark x res y At Bx Step Good)as(By&_).
assert(GM:w2n gas<18446744073709551615)by lia.
destruct(YfOs s x y ev cur gas q res M Fr Ev L G GM Al Roof At Mark(proj1(proj1(proj1 Bk)))Buf Step Good)as(Gl&W).
split;[exact(HW x y Gl W Buf(proj1 Bk)(proj1(proj1 By))Px)|exact By].
Qed.

Lemma YfOu {F}(e y:state 64 F)ev rec a v cur gas o:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP e ev rec a v ->evaluate(wide_body,e)=(o,y) ->YaW o ->cellP y ev rec a v.
Proof.
intros M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfOt e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YB6 root e ev rec a v M Fr Gap Cls site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfOd x u ev rec a v args p ls rt o' Mx Fr Gap Cls Ra N32 N40 Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfOh x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.

Lemma YfOv {F}(e y:state 64 F)ev rec l cur gas o:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP e ev rec l ->evaluate(wide_body,e)=(o,y) ->YaW o ->placeP y ev rec l.
Proof.
intros M Fr Gap Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfOt e y ev rec e cur gas _ o M Fr Gap(proj1(proj1(proj1 Live)))L G G2 Al Roof(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live
(conj(conj(proj1 Live)(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(Y3w root e ev rec l M Fr Gap site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfOe x u ev rec l args p ls rt o' Mx Fr Gap Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfOi x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.

Lemma YfOw {F}(origin e y:state 64 F)ev rec cur gas o:
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yay e ev rec ->Yad e ev ->Y8 e ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
YRZ origin e ev rec ->evaluate(wide_body,e)=(o,y) ->YaW o ->YRZ origin y ev rec.
Proof.
intros M Fr Gap Sx Buf Arena L G G2 Al Roof Live Run Flow.
refine(YfOt e y ev rec e cur gas _ o M Fr Gap(proj1(proj1 Live))L G G2 Al Roof(fun x z E=>YfNk origin x z ev rec E)_ _ _ Live
(conj(conj Sx(fun _ _=>eq_refl))(conj Buf Arena))Run Flow).
- intros root site f args Se Here;exact(YfNn root e origin ev rec M Fr site f args Se Here).
- intros x args p ls rt o' u Mx Px Bx Ax En Ru Fl;exact(YfOf origin x u ev rec args p ls rt o' Mx Fr Px Bx Ax En Ru Fl).
- intros x z Gl W Bx Sx' Sz Px;exact(YfOj origin x z ev rec Gl W Bx Sx' Sz Px).
Qed.

Theorem YfOx {F}(s t:state 64 F)ev rec a cur gas:
eval s Yaq=Some(ValWord(n2w 82)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
YlN ev rec a ->YeC ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena L G G2 Al Roof Live Call.
apply(YfNh s t ev rec(n2w 82)_ _ a(YfOW true)(YfOX true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Body Flow;exact(YfOu(set_locals FEMPTY(dec_clock(Ya0 s(n2w 82))))y ev rec a(memory s a)cur gas o M Fr Gap Cls Ra N32 N40 Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Theorem YfOy {F}(s t:state 64 F)ev rec l cur gas:
eval s Yaq=Some(ValWord(n2w 82)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
placeP s ev rec l ->evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Buf Arena L G G2 Al Roof Live Call.
apply(YfNi s t ev rec l(n2w 82)_ _(YfOW true)(YfOX true));[|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Body Flow;exact(YfOv(set_locals FEMPTY(dec_clock(Ya0 s(n2w 82))))y ev rec l cur gas o M Fr Gap Buf Arena L G G2 Al Roof Live Body Flow).
Qed.

Theorem YfOz {F}(s t:state 64 F)ev rec cur gas:
eval s Yaq=Some(ValWord(n2w 82)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Sx Buf Arena L G G2 Al Roof Call;pose proof(proj1 Sx)as St;set(en:=Ya0 s(n2w 82))in*.
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YRZ s z ev rec).
{ intros z r Run Good;pose proof(YfOW true)as Route;pose proof(YfOX true)as Fn.
apply(YyN en z _ _ _(fun x=>YRZ s x ev rec)r Route(Yxk _ _ Fn)eq_refl M(fun x y=>YfNk s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfOw s(set_locals FEMPTY(dec_clock(Ya0 s(n2w 82))))y ev rec cur gas o M Fr Gap Sx Buf Arena L G G2 Al Roof(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfNj)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yiy)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

Theorem YfP0(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
eval a Yaq=Some(ValWord(n2w 82)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Yad a ev ->Y8 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfOy a out ev rec l cur gas Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfOz a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
pose proof(proj2(proj1(YfOZ true a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call)))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
exact(YfOx a out ev rec x cur gas Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.

Theorem YfP1(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
eval a Yaq=Some(ValWord(n2w 82)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yad a ev ->Y8 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=Parameters.scratchEnd ->evaluate(YA,a)=(None,out) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfOz a out ev rec cur gas Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
apply(YfNt a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfNu a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yiz 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yz)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(proj1(YfOZ true a out ev rec cur gas Fetch M Fe Gap Sx Buf Arena Lc Gc ltac:(lia)Alc Rfc Call))).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
exact(YfOx a out ev rec x cur gas Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Qnz.

Module QUX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL QY QZ QBl QGi Qhz Qgl Qad4 QpU QdH Qd4 Qap Qa6 Qag Qc0 Qbn Qe2 QbM QkW Qbz Qj7 Qd8.
Lemma YGm {F}(s t:state 64 F)f args p ls rt ev r:
Ydr Y7C f=true ->mapped s ->YF s ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall i,YmJ i ->Yj t ev i=Yj s ev i.
Proof.
intros Name M Ev Enter Run.
destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Ywf _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[24;32;40] ->Yj t ev i=Yj s ev i).
{ intros i In;assert(Away:forall j,List.In j Y5y ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply Ydn in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YBA p en ev _ _ _(proj1 M)Ev(YyU _ _ Globals) (Ywf _ _ Calls)Check Away)as Safe.
exact(YgR p en _(proj1 M)Safe(p,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
intros i[->|[->| ->]];apply Keep;cbn;auto.
Qed.
Lemma Y3x {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->
evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->forall i,YmJ i ->Yj t ev i=Yj s ev i.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(Yj s ev 16)as[sp]eqn:Sp.
assert(Read:eval s(Yba(strlit "ev")16)=Some(ValWord sp))by(apply(YeI s ev 16 sp Ev);[apply(Ycf s ev 16 M Fr);[lia|reflexivity]|exact Sp]).
destruct(YEq s t ev sp rv Ev Read Run)as(Gl&_&Rest).

intros i I;unfold Yj;apply Rest;intro Eq;apply Ydn in Eq;unfold YmJ in I;change(dimword 64)with 18446744073709551616 in*;intuition lia.
- intros i _;unfold Yj;rewrite(f_equal fst(YOG s t tag ex(proj1 M)Run):memory t=memory s);reflexivity.
Qed.
End QUX.

Module Qi7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QCY QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QaX QdP QadE QeF Qe2 QbCV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QwH QbCW Qgw Qu5 QDS Qgn Qbw QJs QKI QbCO QgF QkM.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Import QbCP QVd Qgn Qba QjR Qkw Qak Qii Qap Qa6 Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg.

Import Qa8v QcA Qbz QCY QnL QZ QeV.

Import QbCM QadE QN3 QbCN QJs Qj8 Qb3 QgA QdP.

Import QPb QbCf QbCg QbCe QbCb QbCd QbM Qav QkM QgF QtM QEo Q7E Qoy QMU QtZ QBo.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qnt QbCl QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo2 QQx.
Local Opaque Yi guestAst evaluate dispatcher.

Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QyK QbBs Qd8 QbC6.
Import QbC7 QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.

Import Qnz QbCg QiR QbC3 QbC8 QbCZ Qar2 Qar3 Qar5 Q7E QM7 QbCI Qii QlH.
Local Opaque Yi guestAst evaluate dispatcher.





Example output_nullary rev:exists c,Ygc(n2w(YKQ rev))dispatcher=Some(c,Some(Yld(YfKi rev))).
Proof. destruct rev;vm_compute;eexists;reflexivity. Qed.

 
Lemma Ypm {F}(u z:state 64 F)ev rec amount rv:
mapped u ->YH ev ->w2n rec+104<=w2n ev ->Y8 u ->Yad u ev ->Yay u ev rec ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->
Yay z ev rec/\Yad z ev/\Y8 z/\
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals u)k) /\
(forall a,w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->memory z a=memory u a) /\
(forall a,w2n a+8<=scratchStart ->memory z a=memory u a).
Proof.
intros M Fr Gap Arena Buf Sx Arg Small Run.
pose proof Sx as(St&Bx&Rx).
pose proof St as(V&Cur&Empty& (b0&h0&cap&fp&top&_&_&_&_&_&_&_&Sp&Fp&_&Order&Before)).
pose proof Buf as(fp' &Fp' &Floor&Length&Cap);rewrite Fp in Fp';injection Fp' as<-.
pose proof Bx as(bb&cc&top' &Bb&Cc&T&Tr&Side);rewrite Sp in T;injection T as<-.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals z)k=FLOOKUP(globals u)k)by(intros k I;exact(YdGz u z k rv I(proj1 M)Run)).
assert(High:forall addr,w2n top<=w2n addr ->addr<>(ev+n2w 32)%w ->addr<>(ev+n2w 40)%w ->memory z addr=memory u addr).
{ apply(YfMr u z ev(Yaa(memory u)ev 24)(Yaa(memory u)ev 32)(Yaa(memory u)ev 40)amount fp top _(proj1 M)V Arg
(Ybp _ _ _)(Ybp _ _ _)(Ybp _ _ _)Fp Sp Cap Order Length Before ltac:(change scratchEnd with 2965299200;lia)Small Run). }
assert(Low:forall addr,w2n addr+8<=scratchStart ->memory z addr=memory u addr).
{ destruct(classic(amount=n2w 0))as[Z|NZ].
- subst amount;intros addr _;pose proof(YfKa u z _ Arg Run)as Zf.
change(memory(Yl z)addr=memory(Yl u)addr);rewrite Zf;reflexivity.
- set(mem:=Yaa(memory u)ev 24)in*;set(len:=Yaa(memory u)ev 32)in*;set(cp:=Yaa(memory u)ev 40)in*.
assert(Bm:Yj u ev 24=Word(n2w(w2n mem)))by(rewrite n2w_w2n;apply Ybp).
assert(Ln:Yj u ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybp).
assert(Cp:Yj u ev 40=Word(n2w(w2n cp)))by(rewrite n2w_w2n;apply Ybp).
assert(Sz':Ya u(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ':n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cp))as[Within|Grow].
+assert(Lim:w2n mem+w2n cp<=w2n ev)by lia.
exact(proj1(Ye41 u z ev(w2n mem)(w2n len)(w2n cp)(w2n amount)rv M Fr V Bm Ln Cp Sz' NZ' Floor Within Lim Run)).
+assert(Safe:w2n len+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
exact(proj1(Ye44 u z ev(w2n mem)(w2n len)(w2n cp)(w2n amount)fp top rv M Fr V Arena Bm Ln Cp Sz' NZ' Fp Sp Order Before Floor Cap Grow Safe Run)). }
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Field:forall q,q<=232 ->q<>32 ->q<>40 ->Yj z ev q=Yj u ev q).
{ intros q Q N1 N2;unfold Yj;apply High;[rewrite Off by lia;lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia. }
assert(Rec:forall o,o<104 ->Yj z rec o=Yj u rec o).
{ intros o O;unfold Yj;assert(Ro:w2n(rec+n2w o)%w=w2n rec+o)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
apply High;[lia|..];intro E;apply(f_equal(@w2n 64))in E;rewrite Ro,Off in E by lia;lia. }
assert(Safe0:w2n(Yaa(memory u)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
split;[split;[|split]|split;[|split;[|split;[exact Keys|split;[intros a A N32 N40;apply High;[lia|exact N32|exact N40]|exact Low]]]]].
- exact(YfLP u z ev rec amount rv M Fr Arena Buf Arg Safe0 St Run).
- exists bb,cc,top;rewrite !Field by lia;rewrite Keys by(vm_compute;tauto);auto.
- destruct Rx as(ev' &rec' &Ae&Cc' &Fe' &Lo' &Gp' &Tag).
unfold YF in V,Ae;rewrite V in Ae;injection Ae as<-;rewrite Cur in Cc';injection Cc' as<-.
exists ev,rec;unfold YF;rewrite !Keys by(vm_compute;tauto).
split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold Yaa in*;change(memory z(rec+n2w 48)%w)with(Yj z rec 48);change(memory z(rec+n2w 56)%w)with(Yj z rec 56).
rewrite !Rec by lia;exact Tw.
- exact(Ye4A u z ev amount rv fp top M Fr V Arena Fp Sp Order Before Buf Arg Small Run).
- exact(expansion_arenas u z rv M Arena Run).
Qed.

 
Definition YQi:=[64;104;120;128;184].
Definition YfP2 {F}(x y:state 64 F)(ev:word 64):=globals y=globals x/\
forall a,(forall i,List.In i YQi ->Ylw(w2n ev+i)8 a) ->memory y a=memory x a.
Lemma YfP3 {F}(x y:state 64 F)ev q:
YH ev ->YfP2 x y ev ->q<=232 ->(forall i,List.In i YQi ->q+8<=i \/i+8<=q) ->Yj y ev q=Yj x ev q.
Proof.
intros Fr(G&W)Q Away;pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
unfold Yj;apply W;intros i I;unfold Ylw;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
destruct(Away i I);[left|right];lia.
Qed.
Lemma YfP4 {F}(x y:state 64 F)ev a:YfP2 x y ev ->w2n a+8<=w2n ev+64 ->memory y a=memory x a.
Proof. intros(G&W)A;apply W;intros i I;unfold Ylw;cbn in I;repeat destruct I as[<-|I];try contradiction;left;lia. Qed.
Lemma YfP5 q:List.In q[8;16;24;32;40;88;168;176;232] ->forall i,List.In i YQi ->q+8<=i \/i+8<=q.
Proof. intros Q i I;cbn in Q,I;repeat destruct Q as[<-|Q];try contradiction;repeat destruct I as[<-|I];try contradiction;lia. Qed.
Lemma YfP6 {F}(x y:state 64 F)ev rec:YH ev ->YfP2 x y ev ->Ya3 x ev rec ->Ya3 y ev rec.
Proof.
intros Fr K Stack;pose proof K as(G&_).
pose proof Stack as(Ev&Cur&Empty&base&height&cap&fp&top&B&H&C&Rest).
assert(Keep:forall j,j=8 \/j=16 \/j=232 \/j=168 \/j=176 ->Yj y ev j=Yj x ev j).
{ intros j J;apply(YfP3 x y ev j Fr K);[destruct J as[->|[->|[->|[->| ->]]]];lia|apply YfP5;cbn;destruct J as[->|[->|[->|[->| ->]]]];tauto]. }
split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold Ybh in*;now rewrite G|]]].
exists base,height,cap,fp,top;rewrite !Keep by intuition;rewrite G;tauto.
Qed.
Lemma YfP7 {F}(x y:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->YfP2 x y ev ->Yay x ev rec ->Yay y ev rec.
Proof.
intros Fr Gap K(St&Bx&Rx);pose proof K as(G&W).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Rec:forall o,o<104 ->Yj y rec o=Yj x rec o).
{ intros o O;unfold Yj;apply(YfP4 x y ev _ K);rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(YfP6 x y ev rec Fr K St)|split].
- destruct Bx as(bb&cc&top&Bb&Cc&T&Tr&Side);exists bb,cc,top.
rewrite(YfP3 x y ev 8 Fr K ltac:(lia)(YfP5 8 ltac:(cbn;tauto))),(YfP3 x y ev 232 Fr K ltac:(lia)(YfP5 232 ltac:(cbn;tauto))),G;auto.
- destruct Rx as(ev' &rec' &Ae&Cc' &Fe' &Lo' &Gp' &Tag);exists ev',rec'.
pose proof St as(V&Cur&_).
unfold YF in V,Ae|-*;rewrite V in Ae;injection Ae as<-;rewrite Cur in Cc';injection Cc' as<-.
rewrite G;split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold Yaa in*;change(memory y(rec+n2w 48)%w)with(Yj y rec 48);change(memory y(rec+n2w 56)%w)with(Yj y rec 56).
rewrite !Rec by lia;exact Tw.
Qed.
Lemma YfP8 {F}(x y:state 64 F)ev:YH ev ->YfP2 x y ev ->Yad x ev ->Yad y ev.
Proof.
intros Fr K Buf;pose proof K as(G&_).
apply(YiL x y ev);[rewrite G;reflexivity| |exact Buf].
intros i I;unfold YmJ in I;apply(YfP3 x y ev i Fr K);[destruct I as[->|[->| ->]];lia|apply YfP5;cbn;destruct I as[->|[->| ->]];tauto].
Qed.
Lemma YfP9 {F}(x y:state 64 F)ev:YfP2 x y ev ->Y8 x ->Y8 y.
Proof. intros(G&_)A;exact(YbJU x y(eq_sym G)A). Qed.
Lemma YfPA {F}(x y:state 64 F)ev rec a v:
YH ev ->w2n rec+104<=w2n ev ->(forall i,List.In i YQi ->Ylw(w2n ev+i)8 a) ->
YfP2 x y ev ->cellP x ev rec a v ->cellP y ev rec a v.
Proof.
intros Fr Gap Out K(W&Ba&Old);pose proof K as(G&Wk).
split;[exact(YfP7 x y ev rec Fr Gap K W)|split;[|rewrite(Wk a Out);exact Old]].
intros b0 c0 B0 C0;rewrite(YfP3 x y ev 8 Fr K ltac:(lia)(YfP5 8 ltac:(cbn;tauto)))in B0.
rewrite(YfP3 x y ev 232 Fr K ltac:(lia)(YfP5 232 ltac:(cbn;tauto)))in C0;exact(Ba b0 c0 B0 C0).
Qed.
Lemma YfPB {F}(x y:state 64 F)ev rec l:
YH ev ->w2n rec+104<=w2n ev ->YfP2 x y ev ->placeP x ev rec l ->placeP y ev rec l.
Proof.
intros Fr Gap K(W&Pl&L88).
split;[exact(YfP7 x y ev rec Fr Gap K W)|split].
- intros b0 c0 B0 C0;rewrite(YfP3 x y ev 8 Fr K ltac:(lia)(YfP5 8 ltac:(cbn;tauto)))in B0.
rewrite(YfP3 x y ev 232 Fr K ltac:(lia)(YfP5 232 ltac:(cbn;tauto)))in C0;exact(Pl b0 c0 B0 C0).
- rewrite(YfP3 x y ev 88 Fr K ltac:(lia)(YfP5 88 ltac:(cbn;tauto)));exact L88.
Qed.
Lemma YfPC {F}(origin x y:state 64 F)ev rec:
YH ev ->YfP2 x y ev ->YRZ origin x ev rec ->YRZ origin y ev rec.
Proof.
intros Fr K(St&Kx&Wx);pose proof K as(G&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf.
split;[exact(YfP6 x y ev rec Fr K St)|split;[intros k I;rewrite G;exact(Kx k I)|]].
intros a A;rewrite(YfP4 x y ev a K ltac:(lia));exact(Wx a A).
Qed.

Import Qx6 QUX QDe.
Definition Y91 f:=bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "trap_with") ||bool_decide(f=strlit "extend_memory").
Example out_bnd_checked rev:Yj3 YfKe(effect_function Y91 5)(output_body rev)=true.
Proof. destruct rev;vm_compute;reflexivity. Qed.
Lemma YfPD {F}(s t:state 64 F)f args p ls rt r:
(f=strlit "stack_pop" \/f=strlit "charge_gas") ->mapped s ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name M(vs&_&L&_)E key In;rewrite(proj1 M)in L.
refine(Ybx key 5 f _ vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)E).
destruct Name as[->| ->];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.

 
Lemma YfPE {F}(start e y:state 64 F)(rev:bool)(ev rec:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcE(output_body rev)e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,YfP2 x z ev ->P x ->P z) ->
P e ->Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(output_body rev,e)=(o,y) ->YaW o ->P y.
Proof.
intros Cs Root M Fr Gap Same HS HE HK Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjm e x ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDl e x z ev rec D Bx))).
assert(ObsOut:forall a,YNB ev rec a ->forall i,List.In i YQi ->Ylw(w2n ev+i)8 a).
{ intros a([(off&L& ->)|Hi] &_)i I;unfold Ylw;cbn in I.
- left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
- right;repeat destruct I as[<-|I];try contradiction;lia. }
assert(KQ:forall x z,YfP2 x z ev ->Q x ->Q z).
{ intros x z K(Px& (Bk&Bf&Ba)).
split;[exact(HK x z K Px)|split;[split;[exact(YfP7 x z ev rec Fr Gap K(proj1 Bk))|]|split;[exact(YfP8 x z ev Fr K Bf)|exact(YfP9 x z ev K Ba)]]].
intros a A;rewrite(proj2 K a(ObsOut a A));exact(proj2 Bk a A). }
refine(proj1(YAa(output_body rev)e Q T _(YoW _ _ Q T Y91 _ M 5)M YfKe _(output_body rev)(out_bnd_checked rev)e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Y91 in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfPD x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7(output_body rev)e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(YfPD x z _ args p ls rt r(or_intror eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7(output_body rev)e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px& (Bk&Bf&Ba))Body Fl.
destruct q;try discriminate Mark.
destruct(YfKh _ Mark)as(i&Off& ->).
destruct(YfKq e x z rev ev i _ r M Fr(proj1(proj1(proj1 Bk)))Off At Body)as(G&W).
apply(KQ x z);[|exact(conj Px(conj Bk(conj Bf Ba)))].
split;[exact G|intros a A;apply W].
assert(Ii:List.In i YQi)by(cbn;destruct Off as[->|[->| ->]];tauto).
rewrite Yq by(change(dimword 64)with 18446744073709551616;destruct Off as[->|[->| ->]];lia);exact(A i Ii).
Qed.


 
Theorem YfPF input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec(op:word 64)f body a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
(forall o y,reached QG.entry_call start body(set_locals FEMPTY(dec_clock(Ya0 s op))) ->evaluate(body,set_locals FEMPTY(dec_clock(Ya0 s op)))=(o,y) ->YaW o ->cellP y ev rec a(memory s a)) ->
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord op) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YeC ev rec a ->cellP s ev rec a(memory s a) ->
evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Hand Live Call.
set(en:=Ya0 s op).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)).
{ intros z r Run Good.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>cellP x ev rec a(memory s a))r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>cellP_data x y ev rec a(memory s a)));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Inside Body);destruct o;exact Flow||contradiction. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.

Theorem YfPG input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l(op:word 64)f body:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
FLOOKUP Yi f=Some([],(body,One)) ->
(forall o y,reached QG.entry_call start body(set_locals FEMPTY(dec_clock(Ya0 s op))) ->evaluate(body,set_locals FEMPTY(dec_clock(Ya0 s op)))=(o,y) ->YaW o ->placeP y ev rec l) ->
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord op) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->placeP s ev rec l ->
evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start(cost&R)Fn Keep Root Fetch M Fr Gap Live Call.
set(en:=Ya0 s op).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->placeP z ev rec l).
{ intros z r Run Good.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en f[]body FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start body(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>placeP x ev rec l)r(ex_intro _ cost R)Lookup eq_refl M
(fun x y=>placeP_data x y ev rec l));[|exact Run|exact Good].
intros y o Body Flow;apply(Keep o y Inside Body);destruct o;exact Flow||contradiction. }
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yer u t ev rec(f_equal(@Yy _)End)(Y64 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.

Lemma YfPH {F}(start e y:state 64 F)(rev:bool)ev rec a v o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
(forall i,List.In i YQi ->Ylw(w2n ev+i)8 a) ->
Yad e ev ->Y8 e ->cellP e ev rec a v ->
evaluate(output_body rev,e)=(o,y) ->YaW o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Run Flow.
refine(YfPE start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YB6 _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros x z K Px;exact(YfPA x z ev rec a v Fr Gap Out K Px).
Qed.
Lemma YfPI {F}(start e y:state 64 F)(rev:bool)ev rec l o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->placeP e ev rec l ->
evaluate(output_body rev,e)=(o,y) ->YaW o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Live Run Flow.
refine(YfPE start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y3w _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W&Pl&L88)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros x z K Px;exact(YfPB x z ev rec l Fr Gap K Px).
Qed.
Lemma YfPJ {F}(start origin e y:state 64 F)(rev:bool)ev rec o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yay e ev rec ->Yad e ev ->Y8 e ->
YRZ origin e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaW o ->YRZ origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Live Run Flow.
refine(YfPE start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>YfNk origin x z ev rec E)_ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(YfNn _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0&Ku0&Wu0)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&Kz&_&Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(YfNm k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros x z K Px;exact(YfPC origin x z ev rec Fr K Px).
Qed.


Theorem YfPK input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec a:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w(YKQ rev))) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->YeC ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->(forall i,List.In i YQi ->Ylw(w2n ev+i)8 a) ->
Yad s ev ->Y8 s ->cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Out Buf Arena Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPF input ctxt s0 k s t ev rec(n2w(YKQ rev))(YfKi rev)(output_body rev)a D(output_nullary rev)(output_code rev));
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfPH start _ y rev ev rec a(memory s a)o Cs Inside M Fr Gap Cls Ra N32 N40 Out Buf Arena Live Body Flow).
Qed.
Theorem YfPL input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec l:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w(YKQ rev))) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yad s ev ->Y8 s ->placeP s ev rec l ->
evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPG input ctxt s0 k s t ev rec l(n2w(YKQ rev))(YfKi rev)(output_body rev)D(output_nullary rev)(output_code rev));
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfPI start _ y rev ev rec l o Cs Inside M Fr Gap Buf Arena Live Body Flow).
Qed.

Theorem YfPM input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w(YKQ rev))) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Call;pose proof(proj1 Sx)as St;set(en:=Ya0 s(n2w(YKQ rev)))in*.
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YRZ s z ev rec).
{ intros z r Run Good;destruct(output_nullary rev)as(cost&R);pose proof(output_code rev)as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(YfKi rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>YRZ s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YfNk s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfPJ start s(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Sx Buf Arena(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfNj)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yiy)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy HostMemory.HostMemory)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

 
Lemma YfPN {F}(start origin e y:state 64 F)(rev:bool)ev rec o:
panSem.code start=Yi ->reached QG.entry_call start(output_body rev)e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->
Ydw origin e ev rec ->evaluate(output_body rev,e)=(o,y) ->YaW o ->Ydw origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Live Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YfPE start e y rev ev rec _ o Cs Root M Fr Gap(fun x z E=>Yrf origin x z ev rec E)_ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Yj7 _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0&Ob)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros x z K(Sx&Ob);split;[exact(YfP7 x z ev rec Fr Gap K Sx)|].
intros a A;rewrite(proj2 K a).
+exact(Ob a A).
+intros i I;unfold Ylw;cbn in I;destruct A as([(off&L& ->)|Hi] &_).
*left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);repeat destruct I as[<-|I];try contradiction;lia.
*right;repeat destruct I as[<-|I];try contradiction;lia.
Qed.
Theorem YfPO input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(rev:bool)ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w(YKQ rev))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Call;set(en:=Ya0 s(n2w(YKQ rev))).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y5a s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct(output_nullary rev)as(cost&R);pose proof(output_code rev)as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(YfKi rev)[](output_body rev)FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start(output_body rev)(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>Ydw s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Yrf s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfPN start s(set_locals FEMPTY(dec_clock en))y rev ev rec o Cs Inside M Fr Gap Buf Arena(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction.
Qed.

Import QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import SourceSemantics.
 
Theorem YfPP input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(rev:bool)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w(YKQ rev))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Yad a ev ->Y8 a ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfPL input ctxt s0 k a out rev ev rec l D Root Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfPM input ctxt s0 k a out rev ev rec D Root Fetch M Fe Low Gap Sx Buf Arena Call)as(_&Keys&Wint).
pose proof(proj2(YfPO input ctxt s0 k a out rev ev rec D Root Fetch M Fe Gap Sx Buf Arena Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfPK input ctxt s0 k a out rev ev rec x D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.

Theorem YfPQ input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(rev:bool)root stack ev rec tail l bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w(YKQ rev))) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yad a ev ->Y8 a ->evaluate(YA,a)=(None,out) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Call C.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfPM input ctxt s0 k a out rev ev rec D Root Fetch M Fe Low Gap Sx Buf Arena Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
apply(YfNt a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfNu a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yiz 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yz)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(YfPO input ctxt s0 k a out rev ev rec D Root Fetch M Fe Gap Sx Buf Arena Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfPK input ctxt s0 k a out rev ev rec x D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Out Buf Arena(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Qi7.

Module QbCq.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF.
Definition YMF:=Yh guestFn_op_returndatacopy.
Definition YfPR(p:prog 64):=match p with
|panLang.Call(Some(None,None))f(Op asm.Add[_;Var Local v]::_)=>bool_decide(f=strlit "memcpy") &&bool_decide(v=strlit "ms")
|_=>false end.
Lemma YfPS p:YfPR p=true ->exists args,p=panLang.Call(Some(None,None))(strlit "memcpy")args.
Proof. unfold YfPR;repeat match goal with|-context[match ?v with _=>_ end]=>destruct v end;try discriminate;rewrite andb_true_iff;intros(E&_);apply bool_decide_spec in E;subst;eauto. Qed.
Definition YfPT:=Eval vm_compute in grow_preparation 16(source_callees YMF).
Definition YfPU:=QbU.Ydr YfPT.
Example rdc_scope:forallb(YaG YfPR YfPU)(functions guestAst)=true/\
forallb(YaG(fun _=>false)YfPU)(functions guestAst)=true/\excludes_site(fun _=>false)YfPU YMF=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Example rdc_lookup:FLOOKUP Yi(strlit "op_returndatacopy")=Some([],(YMF,One)).
Proof. vm_compute;reflexivity. Qed.
Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:YgD start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start YA s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qar.builder_region.
Variables a b:Qas.table_instance.
Hypothesis Fr:YH ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yad x ev.
Let transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=
YfKn ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,YfKm g=true ->YN st g argv ->YcE YA s P st g argv:=
@YfKp input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(Yaa(memory s)ev 64)<=200000000.
Hypothesis Aligned:Ydy s ev.




End Dispatch.
End QbCq.

Module QbCr.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qap QZ QbC9 QU QdX QqB QbM QdH QaF QQ Qbz QcA.
Import list.
Import alist.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Theorem YfPV {F}(u t:state 64 F)args b ls rt rv ev rec bs pl rows n bo arr tx log builder msg fence first a z:
code u=Yi ->YH ev ->entry_call u(strlit "buffer_read")args b ls rt ->
(forall vs o sz,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(Yaa(memory u)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(Yaa(memory u)ev 24)+w2n(Yaa(memory u)ev 32)) ->
YgT u ev rec bs pl rows n bo arr tx log builder msg fence first a z ->Yad u ev ->
evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a z/\Yad t ev.
Proof.
intros Cu Fr En Ok Live Buf Run.
assert(Db:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],
(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_|- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_|- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v|- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.

destruct(Ok _ _ _ Av eq_refl eq_refl)as(From&To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp&_&Floor&Len&Cap).
eapply(YfKr inner t ev rec bs pl rows n bo arr tx log builder msg fence first a z _ _ Fr From To).
- apply(YbVG inner t w w0 w2 w1 rv);[exact Cu| | | | | | |exact Run];
try(unfold inner,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity);
pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia.
- exact(proj1(evaluate_invariants _ _ _ _ Run)).
- exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))).
- exact(Yil u inner ev rec bs pl rows n bo arr tx log builder msg fence first a z eq_refl Live).
- exact Buf.
Qed.
End QbCr.

Module QbCs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO QoL Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qbh Qa8 QaU Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import QmC QqS PlacedSites Qui Qrw Qgl QjR QkW QkF QbU Qbu Qa3 QiV Qkf QpU Qda Que RunInvCont Qss Qe8 Qon SiteEm Qum Qh2 Qr5 Qtb.
Import QbCE QbM QcA Qbz QM7 Qel QdZ Qsy QrF Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qam Qag Qrc Qig QeY QsU Qc0 Qbn QlI Qa6 Qax Qa2 Qao.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Theorem YfPW {F}(e u:state 64 F)q args bs(ev cur gas:word 64):
mapped e ->YH ev ->YF e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
lreach(Yh guestFn_copy_from_buffer)e q u ->YN q(strlit "buffer_read")args ->
Yad u ev ->forall vs dst sz,extra.OPT_MMAP(eval u)args=Some vs ->
nth_error vs 4=Some(ValWord dst) ->nth_error vs 3=Some(ValWord sz) ->
w2n(Yaa(memory u)ev 24)<=w2n dst/\w2n dst+w2n sz<=w2n(Yaa(memory u)ev 24)+w2n(Yaa(memory u)ev 32).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit Lb R Here Buf.
destruct(Yj e ev 16)as[sp0]eqn:S16;destruct(Yj e ev 24)as[mem]eqn:M24;destruct(Yj e ev 40)as[cap]eqn:M40.
destruct(Ytu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
pose proof(off_ne ev Fr)as NO.
assert(W0:Wst ev mem cur cap(globals e)e)by(split;[exact(proj1 M)|split;[exact M|repeat split;assumption]]).
unfold Yh in R;cbn[guestFn_copy_from_buffer body]in R.
 
destruct(YmY _ _ _ _ _ _ _ _ R)as[(-> &_)|(b1&ls1&rt1&v1&z1&En1&E1&Sh1&R1)];[notsite Here|].
destruct(W_pop ev mem cur cap _ e b1 ls1 rt1(strlit "mstart")v1 z1 sp0 W0 Fr Ev S16 En1 E1)as(W1&S1&G1).
destruct(YIP v1 Sh1)as(a&b&c&d& ->).
set(s1:=set_var _ _ _)in R1,W1,S1.
 
destruct(YmY _ _ _ _ _ _ _ _ R1)as[(-> &_)|(b2&ls2&rt2&v2&z2&En2&E2&Sh2&R2)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s1 b2 ls2 rt2(strlit "dstart")v2 z2 _ W1 Fr Ev S1 En2 E2)as(W2&S2&G2).
set(s2:=set_var _ _ _)in R2,W2,S2.
 
destruct(YmY _ _ _ _ _ _ _ _ R2)as[(-> &_)|(b3&ls3&rt3&v3&z3&En3&E3&Sh3&R3)];[notsite Here|].
destruct(W_pop ev mem cur cap _ s2 b3 ls3 rt3(strlit "size")v3 z3 _ W2 Fr Ev S2 En3 E3)as(W3&S3&G3).
destruct(YIP v3 Sh3)as(h&i&j&k& ->).
set(s3:=set_var _ _ _)in R3,W3,S3.
assert(Lm3:FLOOKUP(locals s3)(strlit "mstart")=Some(quad a b c d)).
{ unfold s3;rewrite YlY by discriminate;unfold s2;rewrite YlY by discriminate;unfold s1;exact(YsI _ _ _ _). }
assert(Lz3:FLOOKUP(locals s3)(strlit "size")=Some(quad h i j k))by(unfold s3;exact(YsI _ _ _ _)).
assert(Dsat:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yg9)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
assert(Dc1:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yg9);(strlit "size",Yg9)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
 
destruct(YmY _ _ _ _ _ _ _ _ R3)as[(-> &_)|(b4&ls4&rt4&v4&z4&En4&E4&Sh4&R4)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s3(strlit "sat_word")_ b4 ls4 rt4(strlit "n")v4 z4 W3 ltac:(vm_compute;reflexivity)En4 E4)as(W4&Mz4).
destruct(YpX s3 _ _ b4 ls4 rt4 _ _ _[quad h i j k](proj1 W3)Dsat En4 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lz3;reflexivity))as(-> & ->).
assert(FLv:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yg9)],[quad h i j k]))(dec_clock s3)))(strlit "v")=Some(Yi6 h i j k))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdIr _ z4 h i j k v4 FLv E4)as ->.
set(s4:=set_var _ _ _)in R4,W4.
 
destruct(YmY _ _ _ _ _ _ _ _ R4)as[(-> &_)|(b5&ls5&rt5&v5&z5&En5&E5&Sh5&R5)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s4(strlit "words_of")_ b5 ls5 rt5(strlit "w")v5 z5 W4 ltac:(vm_compute;reflexivity)En5 E5)as(W5&Mz5).
destruct v5 as[[wv]|fs5|nm5 fs5];try discriminate Sh5.
set(s5:=set_var _ _ _)in R5,W5.
assert(Lm5:FLOOKUP(locals s5)(strlit "mstart")=Some(quad a b c d))by(unfold s5,s4;rewrite !YlY by discriminate;exact Lm3).
assert(Lz5:FLOOKUP(locals s5)(strlit "size")=Some(quad h i j k))by(unfold s5,s4;rewrite !YlY by discriminate;exact Lz3).
assert(Ln5:FLOOKUP(locals s5)(strlit "n")=Some(ValWord(Yhy h i j k)))by(unfold s5;rewrite YlY by discriminate;unfold s4;exact(YsI _ _ _ _)).
 
destruct(YmY _ _ _ _ _ _ _ _ R5)as[(-> &_)|(b6&ls6&rt6&v6&z6&En6&E6&Sh6&R6)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s5(strlit "extend_memory_cost1")_ b6 ls6 rt6(strlit "x")v6 z6 W5 ltac:(vm_compute;reflexivity)En6 E6)as(W6&Mz6).
destruct(YpX s5 _ _ b6 ls6 rt6 _ _ _[quad a b c d;quad h i j k](proj1 W5)Dc1 En6 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm5,Lz5;reflexivity))as(-> & ->).
pose proof E6 as Q6;apply YdHA in Q6;[|exact(proj1 W5)];destruct Q6 as(fee&dl& -> &Bd).
assert(Cov:fee<>YjY ->Yhy h i j k=n2w 0 \/
w2n(Yhy a b c d)+w2n(Yhy h i j k)<=w2n cur+w2n dl).
{ destruct W5 as(C5&M5&G5&C24&C32&C40).
refine(YdIu _ z6 ev cur a b c d h i j k fee dl(M5:mapped(set_locals _(dec_clock s5)))Fr _ C32 Al _ _ E6);
[unfold YF;cbn[globals set_locals dec_clock set_clock];rewrite G5;exact Ev|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity|
cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]. }
set(s6:=set_var _ _ _)in R6,W6.
 
assert(Gas6:Yj s6 ev 64=panSem.Word gas).
{ unfold Yj,s6;cbn[memory set_var set_locals];rewrite Mz6;unfold s5;cbn[memory set_var set_locals];rewrite Mz5;
unfold s4;cbn[memory set_var set_locals];rewrite Mz4;unfold s3;cbn[memory set_var set_locals];rewrite G3;
unfold s2;cbn[memory set_var set_locals];rewrite G2;unfold s1;cbn[memory set_var set_locals];rewrite G1;exact M64. }
assert(Lw6:FLOOKUP(locals s6)(strlit "w")=Some(ValWord wv))by(unfold s6;rewrite YlY by discriminate;unfold s5;exact(YsI _ _ _ _)).
assert(Lx6:FLOOKUP(locals s6)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s6;exact(YsI _ _ _ _)).
 
destruct(YmY _ _ _ _ _ _ _ _ R6)as[(-> &_)|(b7&ls7&rt7&v7&z7&En7&E7&Sh7&R7)];[notsite Here|].
destruct(W_reader ev mem cur cap _ s6(strlit "add_sat")_ b7 ls7 rt7(strlit "cost")v7 z7 W6 ltac:(vm_compute;reflexivity)En7 E7)as(W7&Mz7).
assert(Dadd:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
pose proof En7 as(vs7&A7&_&_).
assert(Lb6:FLOOKUP(locals s6)(strlit "base")=Some(ValWord bs))by(unfold s6,s5,s4,s3,s2,s1;rewrite !YlY by discriminate;exact Lb).
pose proof A7 as A7o;cbn[extra.OPT_MMAP eval]in A7;rewrite Lb6,Lw6,Lx6 in A7;cbn in A7.
destruct(YpX s6 _ _ b7 ls7 rt7 _ _ _ vs7(proj1 W6)Dadd En7 A7o)as(-> & ->).
injection A7 as<-.
lazymatch type of E7 with evaluate(_,?en)=_=>set(aen:=en)in E7 end.
assert(Hb:Ya aen(strlit "b")fee)by(unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ha:exists xa,Ya aen(strlit "a")xa)by(eexists;unfold aen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct Ha as(xa&Ha).
destruct v7 as[[tot]|fs7|nm7 fs7];try discriminate Sh7.
set(s7:=set_var _ _ _)in R7,W7.
assert(Gas7:Yj s7 ev 64=panSem.Word gas)by(unfold Yj,s7;cbn[memory set_var set_locals];rewrite Mz7;exact Gas6).
 
destruct(lreach_seq _ _ _ _ _ R7)as[(-> &_)|[Rl|(w8&E8&R8)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E8)as(b8&ls8&rt8&v8&z8&En8&Eb8& ->).
assert(Dcg:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
destruct(YpX s7 _ _ b8 ls8 rt8 _ _ _[ValWord tot](proj1 W7)Dcg En8 ltac:(cbn[extra.OPT_MMAP eval];unfold s7;rewrite YsI;reflexivity))as(-> & ->).
lazymatch type of Eb8 with evaluate(_,?en)=_=>set(gen:=en)in Eb8 end.
destruct W7 as(C7&M7&G7&C24_7&C32_7&C40_7).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(unfold gen;cbn[globals set_locals dec_clock set_clock];rewrite G7;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(Ld:eval gen(Yba(strlit "ev")64)=Some(ValWord gas)).
{ apply(YeI gen ev 64 gas EvG);[exact(Ycf gen ev 64(M7:mapped gen)Fr ltac:(lia)eq_refl)|exact Gas7]. }
destruct(Y2w gen z8 ev gas tot v8 EvG Amt Ld Eb8)as(after&_&Debit).
assert(Fin:fee<>YjY).
{ intro Ff;subst fee;destruct(decide(ValWord tot=ValWord YjY))as[Eq|NE].
- injection Eq as ->;change(w2n YjY)with 18446744073709551615 in Debit;lia.
- destruct(Y9T aen z7 xa YjY(ValWord tot)Ha Hb E7 NE)as(sum&Es&Ex);injection Es as<-.
change(w2n YjY)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(YJV gen z8 ev v8 EvG Eb8)as(Gz8&Mz8).
set(s8:=set_locals(locals s7)z8)in R8.
assert(W8:Wst ev mem cur cap(globals e)s8).
{ split;[unfold s8;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb8);exact C7|].
split;[exact(YQ _ _ _ _ Eb8(M7:mapped gen))|].
split;[unfold s8;cbn[globals set_locals];rewrite Gz8;exact G7|].
unfold Yj,s8;cbn[memory set_locals];rewrite !Mz8 by(apply NO;lia);repeat split;assumption. }
assert(Lx8:FLOOKUP(locals s8)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord dl]))by(unfold s8,s7;cbn[set_locals locals];rewrite YlY by discriminate;exact Lx6).
 
destruct(lreach_seq _ _ _ _ _ R8)as[(-> &_)|[Rl|(w12&E12&R12)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
destruct(call_none _ _ _ _ E12)as(b12&ls12&rt12&v12&z12&En12&Eb12& ->).
assert(Dem:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
destruct(YpX s8 _ _ b12 ls12 rt12 _ _ _[ValWord dl](proj1 W8)Dem En12 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lx8;reflexivity))as(-> & ->).
lazymatch type of Eb12 with evaluate(_,?en)=_=>set(een:=en)in Eb12 end.
change(evaluate(Yc9,een)=(Some(panSem.Return v12),z12))in Eb12.
destruct W8 as(C10&M10&G10&C24_10&C32_10&C40_10).
assert(Ge:globals een=globals e)by exact G10.
assert(Amount:Ya een(strlit "expand_by")dl)by(unfold een,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
assert(T32:Yj z12 ev 32=panSem.Word(cur+dl)%w).
{ rewrite<-(n2w_w2n cur),<-(n2w_w2n dl),word_add_n2w.
eapply(expansion_result_length een z12 ev(w2n cur)(w2n dl)v12 M10 Fr);[unfold YF;rewrite Ge;exact Ev|now rewrite n2w_w2n|now rewrite n2w_w2n|exact Eb12]. }
assert(Te:YF z12 ev).
{ unfold YF;rewrite(YdGz een z12(strlit "ev")v12 ltac:(cbn;auto 12)C10 Eb12),Ge;exact Ev. }
set(s12:=set_locals(locals s8)z12)in R12.
assert(Ln12:FLOOKUP(locals s12)(strlit "n")=Some(ValWord(Yhy h i j k))).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];
rewrite !YlY by discriminate;unfold s6,s5;rewrite !YlY by discriminate;unfold s4;exact(YsI _ _ _ _). }
assert(Lm12:FLOOKUP(locals s12)(strlit "mstart")=Some(quad a b c d)).
{ unfold s12;cbn[set_locals locals];unfold s8,s7;cbn[set_locals locals];
rewrite !YlY by discriminate;unfold s6;rewrite YlY by discriminate;exact Lm5. }
 
destruct(lreach_seq _ _ _ _ _ R12)as[(-> &_)|[Rl|(w13&E13&R13)]];[notsite Here| |].
2:{ destruct(lreach_seq _ _ _ _ _ R13)as[(-> &_)|[Rl|(w14&_&Rr)]];[notsite Here|apply lreach_plain in Rl;subst q;notsite Here|].
apply YMr in Rr;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YdOL _ _ _ _ _ _ Rl)as[(-> &_)|(gw&Gw&Rb)];[notsite Here|].
destruct(negb(bool_decide(gw=n2w 0)))eqn:Nz.
2:{ apply YMr in Rb;[subst q;notsite Here|(let r0:=fresh in let w0:=fresh in let L0:=fresh in intros r0 w0 L0;inversion L0)]. }
destruct(YmY _ _ _ _ _ _ _ _ Rb)as[(-> &_)|(b14&ls14&rt14&v14&z14&En14&E14&Sh14&R14)];[notsite Here|].
assert(C12:code s12=Yi)by(unfold s12;cbn[code set_locals];rewrite(evaluate_code_invariant _ _ _ _ Eb12);exact C10).
destruct(YpX s12 _ _ b14 ls14 rt14 _ _ _[quad a b c d]C12 Dsat En14 ltac:(cbn[extra.OPT_MMAP eval];rewrite Lm12;reflexivity))as(-> & ->).
assert(FLm:FLOOKUP(locals(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "v",Yg9)],[quad a b c d]))(dec_clock s12)))(strlit "v")=Some(Yi6 a b c d))
by(cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
pose proof(YdIr _ z14 a b c d v14 FLm E14)as ->.
destruct(YBi s12 z14(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C12 En14 E14)as(Mz14&Gz14).
set(s14:=set_var(strlit "ms")_ _)in R14.
assert(C14:code s14=Yi)by(unfold s14;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E14);exact C12).
destruct(YmY _ _ _ _ _ _ _ _ R14)as[(-> &_)|(b15&ls15&rt15&v15&z15&En15&E15&Sh15&R15)];[notsite Here|].
destruct(YBi s14 z15(strlit "sat_word")_ _ _ _ _ ltac:(vm_compute;reflexivity)C14 En15 E15)as(Mz15&Gz15).
apply YGK in R15;destruct R15 as(-> & ->).
set(u:=set_var(strlit "ds")v15(set_locals(locals s14)z15)).
assert(NZ:Yhy h i j k<>n2w 0).
{ intro Z;cbn[eval]in Gw;rewrite Ln12,Z in Gw;vm_compute in Gw;injection Gw as<-;vm_compute in Nz;discriminate Nz. }
destruct(Cov Fin)as[Z|Le];[contradiction|].
set(mem_now:=Yaa(memory u)ev 24).
assert(U24:Yj u ev 24=panSem.Word mem_now)by apply Ybp.
assert(U32:Yj u ev 32=panSem.Word(cur+dl)%w)by(unfold Yj,u;cbn[memory set_var set_locals];rewrite Mz15;unfold s14;cbn[memory set_var set_locals];rewrite Mz14;unfold s12;cbn[memory set_locals];exact T32).
assert(Evu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(unfold u;cbn[globals set_var set_locals];rewrite Gz15;unfold s14;cbn[globals set_var set_locals];rewrite Gz14;unfold s12;cbn[globals set_locals];exact Te).
assert(Lnu:FLOOKUP(locals u)(strlit "n")=Some(ValWord(Yhy h i j k)))by(unfold u;rewrite YlY by discriminate;unfold s14;rewrite YlY by discriminate;exact Ln12).
assert(Lmu:FLOOKUP(locals u)(strlit "ms")=Some(ValWord(Yhy a b c d)))by(unfold u;rewrite YlY by discriminate;unfold s14;exact(YsI _ _ _ _)).
assert(Cu:code u=Yi)by(unfold u;cbn[code set_var set_locals];rewrite(evaluate_code_invariant _ _ _ _ E15);exact C14).
change(w2n cur<=2965299200)in Limit.
assert(Lw:w2n(cur+dl)%w=w2n cur+w2n dl)by(apply wadd;change(dimword 64)with 18446744073709551616;lia).
cbn[YN]in Here;destruct Here as[_ Ea];subst args.
intros vs o sz Av N4 N3.
destruct(mmap_nth _ _ _ 3 _ Av eq_refl)as(y3&Y3&Ea3);rewrite N3 in Y3;injection Y3 as<-.
destruct(mmap_nth _ _ _ 4 _ Av eq_refl)as(y4&Y4&Ea4);rewrite N4 in Y4;injection Y4 as<-.
cbn[eval]in Ea3;rewrite Lnu in Ea3;injection Ea3 as<-.
destruct(YIb _ _ _ _ Ea4)as(aa1&bb1&L1&B1&Ed);injection Ed as ->.
pose proof(ev_load _ ev 24 _ mem_now Evu L1 U24)as Ha1;injection Ha1 as ->.
cbn[eval]in B1;rewrite Lmu in B1;injection B1 as<-.
assert(End:Yaa(memory u)ev 32=(cur+dl)%w)by(unfold Yaa;unfold Yj in U32;rewrite U32;reflexivity).
change(Yad u ev)in Buf;destruct Buf as(ptr&Ptr&BaseLow&Length&Fit);rewrite End,Lw in Length.
assert(Sum:w2n(mem_now+Yhy a b c d)%w=w2n mem_now+w2n(Yhy a b c d)).
{ apply wadd;unfold mem_now;pose proof(w2n_lt ptr);lia. }
rewrite End,Lw;fold mem_now;rewrite Sum;lia.
Qed.
End QbCs.

Module QbCt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QdH Qad5 QdX Qcg Qgw Q8H Qsg QD8 QQO.
Definition copy_leaf(src len:exp 64):prog 64:=Seq(panLang.Call(Some(None,None))(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len])(panLang.Return(panLang.Const(n2w 0))).
Example copy_lookup:FLOOKUP Yi(strlit "copy_from_buffer")=Some([(strlit "base",One);(strlit "buf",One);(strlit "buf_len",One)],(YGO,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YfPX {F}(s t:state 64 F)src len r(P:state 64 F->Prop):
(forall x y,Yl y=Yl x ->P x ->P y) ->code s=Yi ->
(forall ls z o,entry_call s(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len]YGO ls One ->
Ya(set_locals ls(dec_clock s))(strlit "base")(n2w 3) ->evaluate(YGO,set_locals ls(dec_clock s))=(o,z) ->Yaf o ->P z) ->
evaluate(copy_leaf src len,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Frame C Body Run Flow;unfold copy_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
remember[panLang.Const(n2w 3);src;len]as args.
destruct(extra.OPT_MMAP(eval s)args)as[vs|]eqn:A;[|injection Run as<- <-;contradiction].
assert(Vals:exists x y,vs=[ValWord(n2w 3);x;y]).
{ subst args;cbn[extra.OPT_MMAP eval]in A;destruct(eval s src), (eval s len);try discriminate A;injection A as<-;eauto. }
destruct Vals as(x&y& ->).
unfold lookup_code in Run;rewrite C,copy_lookup in Run.
destruct(_&&_)%bool eqn:Ok in Run;[|injection Run as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
lazymatch type of Run with context[evaluate(YGO,set_locals ?ls(dec_clock s))]=>set(l:=ls)in*end.
assert(En:entry_call s(strlit "copy_from_buffer")[panLang.Const(n2w 3);src;len]YGO l One).
{ exists[ValWord(n2w 3);x;y];split;[now subst args|split;[unfold lookup_code;rewrite C,copy_lookup,Ok;reflexivity|exact Tick]]. }
subst args.
assert(Base:Ya(set_locals l(dec_clock s))(strlit "base")(n2w 3))by reflexivity.
destruct(evaluate(YGO,set_locals l(dec_clock s)))as[[o|]u]eqn:Inner;[|injection Run as<- <-;contradiction].
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body l u _ En Base Inner Logic.I)].
- injection Run as<- <-;eapply(Frame u);[reflexivity|exact(Body l u _ En Base Inner Flow)].
Qed.
End QbCt.

Module QbCu.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qe2 QQO QbCr QbCs Qa2.




Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:YgD start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start YA s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qar.builder_region.
Variables a b:Qas.table_instance.
Hypothesis Fr:YH ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yad x ev.
Let transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=
YfKn ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,YfKm g=true ->YN st g argv ->YcE YA s P st g argv:=
@YfKp input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(Yaa(memory s)ev 64)<=200000000.
Hypothesis Aligned:Ydy s ev.


End Dispatch.
End QbCu.

Module QTj.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QbCu QbCt QQO.
Definition Y2A(data:bool):word 64:=if data then n2w 55 else n2w 57.
Definition copy_name(data:bool):=if data then strlit "op_calldatacopy" else strlit "op_codecopy".
Definition YfPY(data:bool):=Yh(if data then guestFn_op_calldatacopy else guestFn_op_codecopy).
Definition YfPZ(base:exp 64)(off:N):exp 64:=panLang.Load One(Op asm.Add[base;panLang.Const(n2w off)]).
Definition YfPa(data:bool):=if data then YfPZ(Var Local(strlit "msg"))88 else Ygk 48.
Definition YfPb(data:bool):=if data then YfPZ(Var Local(strlit "msg"))96 else Ygk 56.
Example copy_lookup_handler data:FLOOKUP Yi(copy_name data)=Some([],(YfPY data,One)).
Proof. destruct data;vm_compute;reflexivity. Qed.
Section Dispatch.
Context {input:InputBlob} {ctxt:list(stcname*struct_info)} {s0:state 64 HostMemory.HostMemory} {k:N}.
Let start:=set_clock k s0.
Hypothesis D:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0.
Hypothesis M:mapped start.
Hypothesis Pairs:YgD start.
Variable s:state 64 HostMemory.HostMemory.
Hypothesis At:reached QG.entry_call start YA s.
Variables ev rec bs pl rows n bo arr tx log msg fence first:word 64.
Variable builder:Qar.builder_region.
Variables a b:Qas.table_instance.
Hypothesis Fr:YH ev.
Let P:=fun(x:state 64 HostMemory.HostMemory)=>YgT x ev rec bs pl rows n bo arr tx log builder msg fence first a b/\Yad x ev.
Let transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y:=
YfKn ev rec bs pl rows n bo arr tx log msg fence first builder a b.
Let calls:forall st g argv,YfKm g=true ->YN st g argv ->YcE YA s P st g argv:=
@YfKp input ctxt s0 k D M Pairs s At ev rec bs pl rows n bo arr tx log msg fence first builder a b Fr.
Hypothesis Funds:w2n(Yaa(memory s)ev 64)<=200000000.
Hypothesis Aligned:Ydy s ev.






End Dispatch.
End QTj.

Module Qng.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg Qwk QadF.
Import SourceSemantics.
Import Qxa Q7F QdJ Qjp Qrs QCY QbCQ Qbg QRl Qa0 Ql5 Qqn QbCS QRi QbCR QaX QdP QadE QeF Qe2 QbCV QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg QgA QkA Qfb Qcz Qai QcO QbB QG Qaf Qau Qa4 Qaj Qcm Qav Qbe QHT QO6 QN4 QCs Qym Qkw QqE QJg Qtn Qj8 QbCN QtZ Q6j QIi Qiu QwH QbCW Qgw Qu5 QDS Qgn Qbw QJs QKI QbCO QgF QkM.
Local Opaque Yi guestAst evaluate dispatcher.
Open Scope N_scope.

Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qnr QlJ.
Import QBl Qgl Qcg Qbu Qd4 ProtectedGlobal QbF.
Import QbCP QVd Qgn Qba QjR Qkw Qak Qii Qap Qa6 Qgw QaFW QxS QaX Qb4 Qep Qdt QRi Qaw QD8 QQ8 Qsg QaD Qyg.

Import Qa8v QcA Qbz QCY QnL QZ QeV.

Import QbCM QadE QN3 QbCN QJs Qj8 Qb3 QgA QdP.

Import QPb QbCf QbCg QbCe QbCb QbCd QbM Qav QkM QgF QtM QEo Q7E Qoy QMU QtZ QBo.
Local Opaque Yi guestAst evaluate dispatcher.

Import Qnt QbCl QDe QbCp QE0 QyK QN QT QU Qc2 Q7E QZ QY Qap QQ QGw QnL QbM Qd4 Qbz Qgn Qav Qcg QbF QaZ Qa6 Qii QaG QaF Qj8 QgA Qh7 Qqx Qro Qb3 Qqm Qd9 Qd8 Qbc Qba Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QP7 QbCk.
Import words alignment.
Import lemmas.
Import asm.
Import extra.
Import QbCl Qo2 QQx.
Local Opaque Yi guestAst evaluate dispatcher.

Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Q4m QyK QlH QbBs Qd8 QbC6 QbC3.
Import QbC7 QbCI QDx Qpm Qbg QlJ Qkf QiV QkW Qd4 Qa3 Qj7 ProtectedGlobal QbF.

Import Parameters.
Import QT QN QJ Qap QZ QbC9 QU QdX QdI Qo0 QhP QqB QbM QdH QaF QQ Qbz QcA.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0 QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe QG QT QN QQ QbF QY Qe3 QdQ Qr6 QaF Qb7 QaL QJ Qaf Qaa Qi2 Qbe Qcm Qat QaE Qa4 QbZ Qbn QnO QGe Qac QaB Qay Qam QU QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qai.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 QbC2 QiR QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8 QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qa0 Qu5 Qak Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff Qel Qa2 QjD.

Import Qi7 Qnz Qo0 QdI QbCq QbCF QQO.
Local Opaque Yi guestAst evaluate dispatcher.

 
Lemma YfPc {F}(u t:state 64 F)args b ls rt rv ev:
panSem.code u=Yi ->entry_call u(strlit "memcpy")args b ls rt ->
(forall o src sz,extra.OPT_MMAP(eval u)args=Some[ValWord o;ValWord src;ValWord sz] ->
w2n(Yaa(memory u)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(Yaa(memory u)ev 24)+w2n(Yaa(memory u)ev 32)) ->
Yad u ev ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->
globals t=globals u/\YdH u t(w2n(Yaa(memory u)ev 24))(w2n(Yaa(memory u)ev 32)).
Proof.
intros Cu En Ok Buf Run.
assert(Db:FLOOKUP Yi(strlit "memcpy")=Some([(strlit "dst",One);(strlit "src",One);(strlit "n",One)],
(Yh guestFn_memcpy,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_|- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_|- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v|- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
destruct(Ok _ _ _ Av)as(From&To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp&_&Floor&Len&Cap).
assert(W:YdH inner t(w2n w1)(w2n w)).
{ apply(YW9 inner t w1(w2n w)rv);[reflexivity|now rewrite n2w_w2n| | |exact Run];
pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia. }
split;[exact(YNx inner t _ Cu Run)|intros a A;apply W;lia].
Qed.

 
Lemma Y5g {F}(origin x y:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->globals y=globals x ->(forall a,w2n rec<=w2n a ->memory y a=memory x a) ->
Yjm origin x ev rec ->Yjm origin y ev rec.
Proof.
intros Fr Gap G Up(((St&Bx&Rx) &Ob) &Buf&A).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Field:forall q,q<=232 ->Yj y ev q=Yj x ev q)
by(intros q Q;unfold Yj;apply Up;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
assert(Rec:forall o,o<104 ->Yj y rec o=Yj x rec o)
by(intros o O;unfold Yj;apply Up;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
split;[split;[split;[|split]|]|split].
- pose proof St as(Ev&Cur&Empty&base&height&cap&fp&top&B&H&C&Rest).
split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold Ybh in*;now rewrite G|]]].
exists base,height,cap,fp,top;rewrite !Field by lia;rewrite G;tauto.
- destruct Bx as(bb&cc&top&Bb&Cc&T&Tr&Side);exists bb,cc,top;rewrite !Field by lia;rewrite G;auto.
- destruct Rx as(ev' &rec' &Ae&Cc' &Fe' &Lo' &Gp' &Tag).
pose proof St as(V&Cur&_).
unfold YF in V,Ae;rewrite V in Ae;injection Ae as<-;rewrite Cur in Cc';injection Cc' as<-.
exists ev,rec;unfold YF;rewrite G.
split;[exact V|split;[exact Cur|split;[exact Fe'|split;[exact Lo'|split;[exact Gp'|]]]]].
destruct Tag as[T16|Tw];[left;rewrite Rec by lia;exact T16|right].
unfold Yaa in*;change(memory y(rec+n2w 48)%w)with(Yj y rec 48);change(memory y(rec+n2w 56)%w)with(Yj y rec 56).
rewrite !Rec by lia;exact Tw.
- intros a([(off&L& ->)|Hi] &N);rewrite Up;[exact(Ob _(conj(or_introl(ex_intro _ off(conj L eq_refl)))N))| |exact(Ob a(conj(or_intror Hi)N))|lia].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- apply(YiL x y ev);[rewrite G;reflexivity| |exact Buf].
intros i I;apply Field;unfold YmJ in I;lia.
- exact(YbJU x y(eq_sym G)A).
Qed.


Import Qx6 QUX QDe QlH Qii QbCI.
Definition YVL f:=bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "pc_add") ||
bool_decide(f=strlit "trap_with") ||bool_decide(f=strlit "extend_memory").
Example rdc_copy_checked:Yj3 YfPR(effect_function YVL 5)YMF=true.
Proof. vm_compute;reflexivity. Qed.
Lemma copy_keys {F}(s t:state 64 F)f args p ls rt r:
(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->mapped s ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name M(vs&_&L&_)E key In;rewrite(proj1 M)in L.
refine(Ybx key 5 f _ vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)E).
destruct Name as[->|[->| ->]];destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.

 
Lemma YfPd {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(ev rec:word 64)(P:state 64 F->Prop)o:
Yj3 mark(effect_function YVL 5)body=true ->
panSem.code start=Yi ->reached QG.entry_call start body e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcE body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->Yjm e x ev rec ->evaluate(q,x)=(r,z) ->YaW r ->
globals z=globals x/\YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32))) ->
(forall x z,globals z=globals x ->YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->
Yad x ev ->Yay x ev rec ->Yay z ev rec ->P x ->P z) ->
P e ->Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(body,e)=(o,y) ->YaW o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjm e x ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDl e x z ev rec D Bx))).
refine(proj1(YAa body e Q T _(YoW _ _ Q T YVL _ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YVL in B;repeat rewrite orb_true_iff in B;destruct B as[[[[Pop|Chg]|Pca]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjm e z ev rec)by(apply(Y5g e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.


 
Lemma YfPe {F}(e:state 64 F)ev cur gas:
mapped e ->YH ev ->YF e ev ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
forall q,YfPR q=true ->forall x r z,reached YMF e q x ->Yad x ev ->evaluate(q,x)=(r,z) ->YaW r ->
globals z=globals x/\YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)).
Proof.
intros Mx Fr Ev Len Gas FundsU Align Limit q Check y r fin Y Buf Body Flow.
destruct rdc_scope as(Scope&Closed&Root).
pose proof(YMG _ _ _ _ _ _ Scope Closed Root(proj1 Mx)Y Check)as Lex.
destruct(YfPS q Check)as(args& ->).
pose proof(YfLI e y(panLang.Call(Some(None,None))(strlit "memcpy")args)args ev cur gas Mx Fr Ev Len Gas FundsU Align Limit Lex(conj eq_refl eq_refl)Buf)as Span.
pose proof(YP _ _(proj1 Mx)_ _ Y)as Cy.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yke _(YjP 6)(panLang.Call(Some(None,None))(strlit "memcpy")args)ltac:(vm_compute;reflexivity)y fin _ Cy Body). }
destruct(YbC _ _ _ _ _ Body Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
destruct(call_none _ _ _ _ Body)as(p&ls&rt&rv&out&En&Copy& ->).
destruct(YfPc y out args p ls rt rv ev Cy En Span Buf Copy)as(G&W).
exact(conj G W).
Qed.
Example rdc_nullary:exists c,Ygc(n2w 62)dispatcher=Some(c,Some(Yld(strlit "op_returndatacopy"))).
Proof. vm_compute;eexists;reflexivity. Qed.

Lemma YfPf {F}(start e y:state 64 F)ev rec a v cur gas o:
panSem.code start=Yi ->reached QG.entry_call start YMF e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->cellP e ev rec a v ->
evaluate(YMF,e)=(o,y) ->YaW o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(YfPd start e y YMF YfPR ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YB6 _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros q Mark x r z At Bx Body Fl;exact(YfPe e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfOh x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.

Lemma YfPg {F}(start e y:state 64 F)ev rec l cur gas o:
panSem.code start=Yi ->reached QG.entry_call start YMF e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->placeP e ev rec l ->
evaluate(YMF,e)=(o,y) ->YaW o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(YfPd start e y YMF YfPR ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y3w _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W&Pl&L88)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros q Mark x r z At Bx Body Fl;exact(YfPe e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfOi x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.

Lemma YfPh {F}(start origin e y:state 64 F)ev rec cur gas o:
panSem.code start=Yi ->reached QG.entry_call start YMF e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yay e ev rec ->Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
YRZ origin e ev rec ->evaluate(YMF,e)=(o,y) ->YaW o ->YRZ origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
refine(YfPd start e y YMF YfPR ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>YfNk origin x z ev rec E)_ _ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(YfNn _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0&Ku0&Wu0)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&Kz&_&Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(YfNm k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros q Mark x r z At Bx Body Fl;exact(YfPe e ev cur gas M Fr(proj1(proj1 Live))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfOj origin x z ev rec Gl W Bx Sx Sz Px).
Qed.

Lemma YfPi {F}(start origin e y:state 64 F)ev rec cur gas o:
panSem.code start=Yi ->reached QG.entry_call start YMF e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
Ydw origin e ev rec ->evaluate(YMF,e)=(o,y) ->YaW o ->Ydw origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YfPd start e y YMF YfPR ev rec _ o rdc_copy_checked Cs Root M Fr Gap(fun x z E=>Yrf origin x z ev rec E)_ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Yj7 _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0&Ob)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros q Mark x r z At Bx Body Fl;exact(YfPe e ev cur gas M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc q Mark x r z At(proj1(proj2 Bx))Body Fl).
- intros x z Gl W Bx Sx Sz Px;split;[exact Sz|intros a A;rewrite W;[exact(proj2 Px a A)|right]].
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo&Hi);destruct A as([(off&L& ->)|Hi'] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.


Theorem YfPj input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec a cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 62)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->YeC ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad s ev ->Y8 s ->cellP s ev rec a(memory s a) ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPF input ctxt s0 k s t ev rec(n2w 62)(strlit "op_returndatacopy")YMF a D rdc_nullary rdc_lookup);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Hand|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfPf start _ y ev rec a(memory s a)cur gas o Cs Inside M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.

Theorem YfPk input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec l cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(n2w 62)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yad s ev ->Y8 s ->placeP s ev rec l ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Live Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPG input ctxt s0 k s t ev rec l(n2w 62)(strlit "op_returndatacopy")YMF D rdc_nullary rdc_lookup);
[|exact Root|exact Fetch|exact M|exact Fr|exact Gap|exact Live|exact Call].
intros o y Inside Body Flow;exact(YfPg start _ y ev rec l cur gas o Cs Inside M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Body Flow).
Qed.

Theorem YfPl input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call;pose proof(proj1 Sx)as St;set(en:=Ya0 s(n2w 62))in*.
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YRZ s z ev rec).
{ intros z r Run Good;destruct rdc_nullary as(cost&R);pose proof rdc_lookup as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YMF FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YMF(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>YRZ s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>YfNk s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfPh start s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body);destruct o;exact Flow||contradiction. }
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfNj)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yiy)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy HostMemory.HostMemory)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

Theorem YfPm input ctxt s0 k(s t:state 64 HostMemory.HostMemory)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->
eval s Yaq=Some(ValWord(n2w 62)) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->Yad s ev ->Y8 s ->Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call;set(en:=Ya0 s(n2w 62)).
pose proof(YiO _ start s t _(proj1 M)Root Fetch Call)as Dispatch.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y5a s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Run Good;change(evaluate(dispatcher,en)=(r,z))in Run;destruct rdc_nullary as(cost&R);pose proof rdc_lookup as Fn.
pose proof(YFy _ _ _ _ _ start en R eq_refl Dispatch)as Leaf.
pose proof(Yxk _ _ Fn)as Lookup.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Eq&_);pose proof Run as LeafRun;rewrite Eq in LeafRun.
assert(Enter:QJ.entry_call en(strlit "op_returndatacopy")[]YMF FEMPTY One).
{ exists[];split;[reflexivity|split;[rewrite(proj1(M:mapped en));exact Lookup|exact(YfMb en z _ r LeafRun Good)]]. }
assert(Inside:reached QG.entry_call start YMF(set_locals FEMPTY(dec_clock en))).
{ eapply reached_child;[exact(reached_child _ _ _ _ _ _ Leaf(seq_left_run _ _ _))|exact(called_run _ _ _ _ _ _ _ Enter)]. }
apply(YyN en z _ _ _(fun x=>Ydw s x ev rec)r(ex_intro _ cost R)Lookup eq_refl M(fun x y=>Yrf s x y ev rec));[|exact Run|exact Good].
intros y o Body Flow;apply(YfPi start s(set_locals FEMPTY(dec_clock en))y ev rec cur gas o Cs Inside M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(fun _ _=>eq_refl))Body);destruct o;exact Flow||contradiction.
Qed.

Import QwH QIi QPb QwG QPM QoN QfN QN2 QGK Qkm QiP QeN Qet Qfb QbP.

Import Qbs QaV Qgo Qai QfD Qg5 QgX.
Import QN QT QJ Qaf QaN Qeq QcG Qe0 Qfh QcU Qdu QbO Qbv QdN QaS Qdx QcY ProtectedGlobal Qby Qco Qax.
Import Qa9 Qf2 QbH QfC Qa1 QQ Qaa Qdb Qfs Qf1 Qdi QeB Qbx QaY Qa7 Qad Qae Qao QbN Qaj QcT Qey Qbd QbQ Qd2 QaQ QaH Qdp QG Qc6 QdS QeK QcC Qek Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qa5 Qbt QaI QaA Qbj QgG Qaz Qbc QkZ QqP QbBo Qaq QcF QaR Qnt Q5m.
Import SourceSemantics.
Import Qi7.

 
Theorem YfPn input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 62)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Yad a ev ->Y8 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfPk input ctxt s0 k a out ev rec l cur gas D Root Fetch M Fe Gap Buf Arena(conj Sx(conj Pl L88))Lc Gc Gc2 Alc Rfc Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfPl input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
pose proof(proj2(YfPm input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfPj input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj(Ba x Bm)eq_refl))Lc Gc Gc2 Alc Rfc Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.

Theorem YfPo input ctxt s0 k(a out:state 64 HostMemory.HostMemory)root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(n2w 62)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yad a ev ->Y8 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YA,a)=(None,out) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfPl input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
apply(YfNt a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfNu a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yiz 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yz)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(YfPm input ctxt s0 k a out ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfPj input ctxt s0 k a out ev rec x cur gas D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena(conj Sx(conj Ba eq_refl))Lc Gc Gc2 Alc Rfc Call).
- exact C.
Qed.


Import list.
Import alist.
Import extra.
Import QbCr QqB QbCs QbCt QbCu QTj.
 
Lemma YfPp {F}(u t:state 64 F)args b ls rt rv ev:
panSem.code u=Yi ->QJ.entry_call u(strlit "buffer_read")args b ls rt ->
(forall vs o sz,extra.OPT_MMAP(eval u)args=Some vs ->nth_error vs 4=Some(ValWord o) ->nth_error vs 3=Some(ValWord sz) ->
w2n(Yaa(memory u)ev 24)<=w2n o/\w2n o+w2n sz<=w2n(Yaa(memory u)ev 24)+w2n(Yaa(memory u)ev 32)) ->
Yad u ev ->evaluate(b,set_locals ls(dec_clock u))=(Some(panSem.Return rv),t) ->
globals t=globals u/\YdH u t(w2n(Yaa(memory u)ev 24))(w2n(Yaa(memory u)ev 32)).
Proof.
intros Cu En Ok Buf Run.
assert(Db:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],
(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_).
unfold lookup_code in L;rewrite Cu,Db in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_|- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_|- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v|- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
destruct(Ok _ _ _ Av eq_refl eq_refl)as(From&To).
lazymatch type of Run with evaluate(_,?st)=_=>set(inner:=st)in Run end.
pose proof Buf as(fp&_&Floor&Len&Cap).
assert(R:globals t=globals inner/\YdH inner t(w2n w)(w2n w0)).
{ apply(YbVG inner t w w0 w2 w1 rv);[exact Cu| | | | | | |exact Run];
try(unfold inner,Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity);
pose proof(w2n_lt fp);change scratchStart with 2952790016 in Floor;lia. }
destruct R as(G&W);split;[exact G|intros a A;apply W;lia].
Qed.
Lemma YfPq {F}(e:state 64 F)ev cur gas bs:
mapped e ->YH ev ->YF e ev ->
Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
forall site args x p ls rt r z,reached YGO e site x ->YN site(strlit "buffer_read")args ->Yad x ev ->
QJ.entry_call x(strlit "buffer_read")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
globals z=globals x/\YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)).
Proof.
intros Me Fr Ev Len Gas Fu Al Lim Base site args x p ls rt r z Y Here Buf En Body Flow.
assert(Mark:YfLE site=true)by(destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];reflexivity).
pose proof(YfLG e x site(proj1 Me)Y Mark)as Lex.
pose proof(YfPW e x site args bs ev cur gas Me Fr Ev Len Gas Fu Al Lim Base Lex Here Buf)as Span.
pose proof(YP _ _(proj1 Me)_ _ Y)as Cy.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YfPp x z args p ls rt rv ev Cy En Span Buf Body).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
assert(Sig:FLOOKUP Yi(strlit "buffer_read")=Some([(strlit "buf",One);(strlit "buf_len",One);(strlit "start",One);(strlit "size",One);(strlit "out",One)],(Yh guestFn_buffer_read,One)))by(vm_compute;reflexivity).
destruct En as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _ Cy Sig Found)as ->.
exact(Yke _(YjP 6)(Yh guestFn_buffer_read)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _ Cy Body).
Qed.

Definition YfPr(w:mlstring)f:=YVL f||bool_decide(f=w).
Example reader_checked:Yj3(fun _=>false)(effect_function(YfPr(strlit "buffer_read"))5)YGO=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YfPs {F}(start e y:state 64 F)(body:prog 64)(mark:prog 64->bool)(w:mlstring)(ev rec:word 64)(P:state 64 F->Prop)o:
Yj3 mark(effect_function(YfPr w)5)body=true ->
panSem.code start=Yi ->reached QG.entry_call start body e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcE body e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall q,mark q=true ->forall x r z,reached body e q x ->Yjm e x ev rec ->evaluate(q,x)=(r,z) ->YaW r ->
globals z=globals x/\YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32))) ->
(forall site args x p ls rt r z,reached body e site x ->YN site w args ->Yjm e x ev rec ->
QJ.entry_call x w args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->
globals z=globals x/\YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32))) ->
(forall x z,globals z=globals x ->YdH x z(w2n(Yaa(memory x)ev 24))(w2n(Yaa(memory x)ev 32)) ->
Yad x ev ->Yay x ev rec ->Yay z ev rec ->P x ->P z) ->
P e ->Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(body,e)=(o,y) ->YaW o ->P y.
Proof.
intros Check Cs Root M Fr Gap Same HS HE HM HW HB Pe Se Be Ae Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjm e x ev rec).
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)
by(intros x z D _ _(Px&Bx);exact(conj(Same x z D Px)(YDl e x z ev rec D Bx))).
refine(proj1(YAa body e Q T _(YoW _ _ Q T(YfPr w)_ M 5)M mark _ body Check e o y(reached_root _ _)
(conj Pe(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae)))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba))Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold YfPr,YVL in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Pop|Chg]|Pca]|Trap]|Grow]|Wr].
+apply bool_decide_spec in Pop;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_introl eq_refl)Mx Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Chg;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_introl eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Pca;subst f.
pose proof(copy_keys x z _ args p ls rt r(or_intror(or_intror eq_refl))Mx Enter Body)as K.
split;[exact(HS site(strlit "pc_add")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[|split]].
*exact(Yj7 body e e ev rec site(strlit "pc_add")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Sp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[exact Sz|]|exact(conj Bz Az)]].
intros a A;rewrite(Hz a).
-- exact(proj2 Bk a A).
-- destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
+apply bool_decide_spec in Wr;subst f.
destruct(HW site args x p ls rt r z At Here(conj Bk(conj Bf Ba))Enter Body Fl)as(G&W).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjm e z ev rec)by(apply(Y5g e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact(conj Bk(conj Bf Ba))]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
- intros q Mark x r z At(Px&Bx)Body Fl.
destruct(HM q Mark x r z At Bx Body Fl)as(G&W).
pose proof Bx as(Bk&Bf&Ba).
destruct(buffer_below_rec x ev rec Bf(proj1 Bk))as(Lo&Hi).
assert(Bz:Yjm e z ev rec)by(apply(Y5g e x z ev rec Fr Gap G);[intros a A;apply W;right;lia|exact Bx]).
split;[exact(HB x z G W Bf(proj1 Bk)(proj1(proj1 Bz))Px)|exact Bz].
Qed.

Lemma YfPt {F}(start e y:state 64 F)ev rec a v cur gas bs o:
panSem.code start=Yi ->reached QG.entry_call start YGO e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->w2n rec<=w2n a ->a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->
Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->cellP e ev rec a v ->
evaluate(YGO,e)=(o,y) ->YaW o ->cellP y ev rec a v.
Proof.
intros Cs Root M Fr Gap Cls Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(YfPs start e y YGO(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>cellP_data x z ev rec a v E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(YB6 _ e ev rec a v M Fr Gap Cls site f args Se Here).
- intros u z amount rv Mu(W&Ba&Old)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->| ->];lia);destruct Q as[->| ->];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Ba b0 c0 B0 C0)|rewrite(Hz a Ra N32 N40);exact Old]].
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfPq e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfOh x z ev rec a v Fr Gap Ra Gl W Bx Sx Sz Px).
Qed.

Lemma YfPu {F}(start e y:state 64 F)ev rec l cur gas bs o:
panSem.code start=Yi ->reached QG.entry_call start YGO e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->placeP e ev rec l ->
evaluate(YGO,e)=(o,y) ->YaW o ->placeP y ev rec l.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(YfPs start e y YGO(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>placeP_data x z ev rec l E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Y3w _ e ev rec l M Fr Gap site f args Se Here).
- intros u z amount rv Mu(W&Pl&L88)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Fk:forall q,q=8 \/q=232 \/q=88 ->Yj z ev q=Yj u ev q).
{ intros q Q;unfold Yj;apply Hz;[rewrite Off by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia|..];
intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by(destruct Q as[->|[->| ->]];lia);destruct Q as[->|[->| ->]];lia. }
split;[exact Sz|split;[intros b0 c0 B0 C0;rewrite Fk in B0,C0 by auto;exact(Pl b0 c0 B0 C0)|rewrite Fk by auto;exact L88]].
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfPq e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfOi x z ev rec l Fr Gap Gl W Bx Sx Sz Px).
Qed.

Lemma YfPv {F}(start origin e y:state 64 F)ev rec cur gas bs o:
panSem.code start=Yi ->reached QG.entry_call start YGO e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yay e ev rec ->Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
YRZ origin e ev rec ->evaluate(YGO,e)=(o,y) ->YaW o ->YRZ origin y ev rec.
Proof.
intros Cs Root M Fr Gap Se Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
refine(YfPs start e y YGO(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>YfNk origin x z ev rec E)_ _ _ _ _ Live Se Buf Arena Run Flow).
- intros site f args Sf Here;exact(YfNn _ e origin ev rec M Fr site f args Sf Here).
- intros u z amount rv Mu(Su0&Ku0&Wu0)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&Kz&_&Lz).
exact(conj(proj1 Sz)(conj(fun k I=>eq_trans(Kz k(YfNm k I))(Ku0 k I))(fun a A=>eq_trans(Lz a A)(Wu0 a A)))).
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfPq e ev cur gas bs M Fr(proj1(proj1 Live))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;exact(YfOj origin x z ev rec Gl W Bx Sx Sz Px).
Qed.

Lemma YfPw {F}(start origin e y:state 64 F)ev rec cur gas bs o:
panSem.code start=Yi ->reached QG.entry_call start YGO e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->Yad e ev ->Y8 e ->Yj e ev 32=Word cur ->Yj e ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->FLOOKUP(locals e)(strlit "base")=Some(ValWord bs) ->
Ydw origin e ev rec ->evaluate(YGO,e)=(o,y) ->YaW o ->Ydw origin y ev rec.
Proof.
intros Cs Root M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Base Live Run Flow.
pose proof Fr as(Pf&Roof&_);change(scratchStart<=w2n ev)in Pf;change scratchEnd with 2965299200 in Roof.
refine(YfPs start e y YGO(fun _=>false)(strlit "buffer_read")ev rec _ o reader_checked Cs Root M Fr Gap(fun x z E=>Yrf origin x z ev rec E)_ _ _ _ _ Live(proj1 Live)Buf Arena Run Flow).
- intros site f args Se Here;exact(Yj7 _ e origin ev rec site f args M Fr Gap Se Here).
- intros u z amount rv Mu(Su0&Ob)Su Bu Au Arg Small Body.
destruct(Ypm u z ev rec amount rv Mu Fr Gap Au Bu Su Arg Small Body)as(Sz&_&_&_&Hz&_).
split;[exact Sz|intros a A;rewrite(Hz a);[exact(Ob a A)|..]].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros q Mark;discriminate Mark.
- intros site args x p ls rt r z At Here Bx Enter Body Fl;exact(YfPq e ev cur gas bs M Fr(proj1(proj1(proj1 Live)))Lc Gc Gc2 Alc Rfc Base site args x p ls rt r z At Here(proj1(proj2 Bx))Enter Body Fl).
- intros x z Gl W Bx Sx Sz Px;split;[exact Sz|intros a A;rewrite W;[exact(proj2 Px a A)|right]].
destruct(buffer_below_rec x ev rec Bx Sx)as(Lo&Hi);destruct A as([(off&L& ->)|Hi'] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
Qed.


 
Theorem YfPx {F}(s t:state 64 F)ev rec(op:word 64)a:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YeC ev rec a ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->cellP z ev rec a(memory s a)) ->
evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Fetch M Fr Gap Hand Action Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(proj2(Action z _ Run Logic.I))).
- destruct(Action z _ Run eq_refl)as(Lz&_&Az);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
rewrite(f_equal(@memory 64 _)End:memory t=memory u),(Keep2 a Hand);exact Az.
Qed.
Theorem YfPy {F}(s t:state 64 F)ev rec l(op:word 64):
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->placeP z ev rec l) ->
evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros Fetch M Fr Gap Action Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t op kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Pz&Lxz);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof Lz as((Ev&Cur&Empty&_) &_&_).
destruct(YnI entry u ev rec err v[]eq_refl Mz Empty Ev Cur Fr Gap Arg Body)as(_&Keep2).
pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Mem:memory t=memory u)by exact(f_equal(@memory 64 _)End).
assert(Fk:forall q,List.In q[8;88;232] ->memory u(ev+n2w q)%w=memory entry(ev+n2w q)%w).
{ intros q K;apply Keep2;split.
- intros i I E;apply(f_equal(@w2n 64))in E;destruct K as[<-|[<-|[<-|[]]]];destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia.
- intro E;apply(f_equal(@w2n 64))in E;rewrite Off,R32 in E by(destruct K as[<-|[<-|[<-|[]]]];lia);destruct K as[<-|[<-|[<-|[]]]];lia. }
split;[exact(Yer u t ev rec(f_equal(@Yy _)End)(Y64 entry u ev rec err v Mz Fr Gap Lz Arg Body))|].
split.
+intros b1 c1 Bb Cc;unfold Yj in Bb,Cc;rewrite Mem,Fk in Bb,Cc by(cbn;auto);exact(Pz b1 c1 Bb Cc).
+unfold Yj;rewrite Mem,Fk by(cbn;auto);exact Lxz.
Qed.
Theorem YfPz {F}(s t:state 64 F)ev rec(op:word 64):
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->YRZ s z ev rec) ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap Transfer Call;set(en:=Ya0 s op)in*.
assert(Ex:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YfNj)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Op:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k Yiy)
by(intros k I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
destruct(YaN YI YA s)as(kk&W).
destruct(Yhj s t _ kk(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K0&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K0 key(Ex key I))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key(Op key I))(Keys key(Ex key I))).
+intros a Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Small)).
Qed.

 
Lemma YfQ0 {F}(s t:state 64 F)(data:bool)(P:state 64 F->Prop)z r:
mapped s ->eval s Yaq=Some(ValWord(Y2A data)) ->evaluate(YA,s)=(None,t) ->
(forall x y,Yl y=Yl x ->P x ->P y) ->
(forall e o y,Yl e=Yl s ->reached YA s YGO e ->Ya e(strlit "base")(n2w 3) ->
evaluate(YGO,e)=(o,y) ->Yaf o ->P y) ->
evaluate(dispatcher,Ya0 s(Y2A data))=(r,z) ->Yaf r ->P z.
Proof.
intros M Fetch Call Frame BodyR Step Flow.
pose proof(YiO YA s s t _(proj1 M)(reached_root _ _)Fetch Call)as Dispatch.
set(en:=Ya0 s(Y2A data))in*.
assert(Route:exists cost,Ygc(Y2A data)dispatcher=Some(cost,Some(Yld(copy_name data))))by(destruct data;eexists;reflexivity).
assert(Look:lookup_code Yi(copy_name data)(@nil(panSem.v 64))=Some((YfPY data),(FEMPTY,One)))by exact(Yxk _ _(copy_lookup_handler data)).
assert(LeafRule:forall v o' last,Yl v=Yl s ->reached YA s(copy_leaf(YfPa data)(YfPb data))v ->
evaluate(copy_leaf(YfPa data)(YfPb data),v)=(o',last) ->Yaf o' ->P last).
{ intros v o' last Same Hv Run' Fl'.
eapply(YfPX v last _ _ o' P Frame(YP _ _(proj1 M)_ _ Hv));[|exact Run'|exact Fl'].
intros ls fin' out En Base Body' Good'.
apply(BodyR(set_locals ls(dec_clock v))out fin' Same);[|exact Base|exact Body'|exact Good'].
eapply reached_child;[eapply reached_child;[exact Hv|apply seq_left_run]|eapply called_run;exact En]. }
apply(Ye3m en z(Y2A data)(copy_name data)(YfPY data)r P Frame Route Look eq_refl M);[|exact Step|exact Flow].
intros fin o Tick Body Good.
assert(Entry:QJ.entry_call en(copy_name data)[](YfPY data)FEMPTY One)
by(exists[];split;[reflexivity|split;[rewrite(proj1 M:panSem.code en=Yi);exact Look|exact Tick]]).
destruct Route as(cost&R);pose proof(YFy _ _ _ _ _ _ _ R(eq_refl:Ya en(strlit "op")(Y2A data))Dispatch)as Leaf.
set(u:=set_locals FEMPTY(dec_clock en))in*.
assert(Hit:reached YA s(YfPY data)u)by(eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|eapply called_run;exact Entry]).
destruct data.
- change(evaluate(Dec(strlit "msg")One(Ygk 112)(copy_leaf(YfPa true)(YfPb true)),u)=(o,fin))in Body.
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;destruct(eval u(Ygk 112))as[v|]eqn:Val;[|injection Body as<- <-;contradiction].
destruct(bool_decide _)eqn:Sh;[apply bool_decide_spec in Sh|injection Body as<- <-;contradiction].
lazymatch type of Body with context[evaluate(?q,?st)]=>destruct(evaluate(q,st))as[r' last]eqn:Body2 end;injection Body as<- <-.
lazymatch goal with|-P ?dest=>apply(Frame last dest eq_refl)end.
apply(LeafRule(set_var(strlit "msg")v u)r' last eq_refl);[|exact Body2|exact Good].
eapply reached_child;[exact Hit|apply dec_run;[exact Val|exact Sh]].
- exact(LeafRule u o fin eq_refl Hit Body Good).
Qed.

 
Ltac copy_entry_facts s e ev Same Buf Arena:=
let MG:=fresh "MG" in let Gs:=fresh "Gs" in
assert(MG:Yy e=Yy s)by exact(f_equal(@Yy _)Same);
assert(Gs:forall q,Yj e ev q=Yj s ev q)by(intros q;unfold Yj;rewrite(f_equal fst MG:memory e=memory s);reflexivity);
let Be:=fresh "Be" in let Ae:=fresh "Ae" in
assert(Be:Yad e ev)by exact(Yen s e ev MG Buf);
assert(Ae:Y8 e)by exact(YbJU s e(eq_sym(f_equal snd MG))Arena).

Theorem YfQ1 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec a cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(Y2A data)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->YlN ev rec a ->YeC ev rec a ->w2n rec<=w2n a ->
a<>(ev+n2w 32)%w ->a<>(ev+n2w 40)%w ->Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
cellP s ev rec a(memory s a) ->evaluate(YA,s)=(None,t) ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Gap Cls Hand Ra N32 N40 Buf Arena Lc Gc Gc2 Alc Rfc Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPx s t ev rec _ a Fetch M Fr Gap Hand);[|exact Call].
intros z r Step Flow.
apply(YfQ0 s t data _ z r M Fetch Call(fun x y E=>cellP_data x y ev rec a(memory s a)(f_equal(@Yy _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaW o)by(destruct o;exact Good||contradiction).
exact(YfPt start e y ev rec a(memory s a)cur gas(n2w 3)o Cs(Yn _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Cls Ra N32 N40 Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(cellP_data s e ev rec a(memory s a)MG Live)Body Fl).
Qed.
Theorem YfQ2 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec l cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(Y2A data)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
placeP s ev rec l ->evaluate(YA,s)=(None,t) ->placeP t ev rec l.
Proof.
intros D start Root Fetch M Fr Gap Buf Arena Lc Gc Gc2 Alc Rfc Live Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPy s t ev rec l _ Fetch M Fr Gap);[|exact Call].
intros z r Step Flow.
apply(YfQ0 s t data _ z r M Fetch Call(fun x y E=>placeP_data x y ev rec l(f_equal(@Yy _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaW o)by(destruct o;exact Good||contradiction).
exact(YfPu start e y ev rec l cur gas(n2w 3)o Cs(Yn _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(placeP_data s e ev rec l MG Live)Body Fl).
Qed.
Theorem YfQ3 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(Y2A data)) ->
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Yay s ev rec ->Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros D start Root Fetch M Fr Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(YfPz s t ev rec _ Fetch M Fr Low Gap);[|exact Call].
intros z r Step Flow.
apply(YfQ0 s t data _ z r M Fetch Call(fun x y E=>YfNk s x y ev rec(f_equal(@Yy _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaW o)by(destruct o;exact Good||contradiction).
exact(YfPv start s e y ev rec cur gas(n2w 3)o Cs(Yn _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap
(Yer s e ev rec MG Sx)Be Ae ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base
(YfNk s s e ev rec MG(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl))))Body Fl).
Qed.
Theorem YfQ4 input ctxt s0 k(s t:state 64 HostMemory.HostMemory)(data:bool)ev rec cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA s ->eval s Yaq=Some(ValWord(Y2A data)) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->Yad s ev ->Y8 s ->
Yj s ev 32=Word cur ->Yj s ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->
evaluate(YA,s)=(None,t) ->Ydw s t ev rec.
Proof.
intros D start Root Fetch M Fr Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call.
assert(Cs:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
apply(Y5a s t ev rec _ Fetch M Fr Gap);[|exact Call].
intros z r Step Flow.
apply(YfQ0 s t data _ z r M Fetch Call(fun x y E=>Yrf s x y ev rec(f_equal(@Yy _)E)));[|exact Step|exact Flow].
intros e o y Same Hit Base Body Good.
copy_entry_facts s e ev Same Buf Arena.
assert(Fl:YaW o)by(destruct o;exact Good||contradiction).
exact(YfPw start s e y ev rec cur gas(n2w 3)o Cs(Yn _ _ _ _ _ _ Root Hit)(path_mapped _ _ _ _ M Hit)Fr Gap Be Ae
ltac:(rewrite Gs;exact Lc)ltac:(rewrite Gs;exact Gc)Gc2 Alc Rfc Base(Yrf s s e ev rec MG(conj Sx(fun _ _=>eq_refl)))Body Fl).
Qed.

 
Theorem YfQ5 input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(data:bool)root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(Y2A data)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Yad a ev ->Y8 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YA,a)=(None,out) ->xinv ev rec tail l out.
Proof.
intros D start Root Fetch M N Live C Buf Arena Lc Gc Gc2 Alc Rfc Call.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&Pl&L88).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns&Rt&Res).
pose proof Rt as(hp&old&fresh&warm&Hp&Al&Hi&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfQ2 input ctxt s0 k a out data ev rec l cur gas D Root Fetch M Fe Gap Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Pl L88))Call)as(Wo&Plo&L88o).
split;[exact Wo|split;[|exact(conj Plo L88o)]].
pose proof Ps as(Act&Tl&_).
destruct(YfQ3 input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
pose proof(proj2(YfQ4 input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call))as Obs.
pose proof Sx as((Ev&Cur&Empty&St) &Bank&Rx).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(R32:w2n(rec+n2w 32)%w=w2n rec+32)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall x,(w2n x+8<=w2n base \/w2n base+32*w2n cap<=w2n x) ->YtZ a ev x).
{ intros x X b c Bb Cc;rewrite B0 in Bb;injection Bb as<-;rewrite C0 in Cc;injection Cc as<-;exact X. }
assert(Seg:forall p r b len,List.In(p,r)((ev,rec)::tail) ->Yev a p b len ->forall x,YB b len x ->
w2n bs+72<=w2n x/\w2n x+8<=scratchStart).
{ intros p r b len I Rs x Cw.
destruct(Res p r I b len Rs)as(_&Mb).
assert(Pp:YBF a p r)by(destruct I as[E|I];[injection E as<- <-;exact(YeK a ev rec Act)|exact(YeK a p r(Tl p r I))]).
destruct(YGR a p r b len x Pp Rs Cw)as(h&H&Lo2&Hb).
unfold Yo in Hp;rewrite Hp in H;injection H as<-.
unfold YB in Cw;split;lia. }
apply(YR5 a out root stack ev rec tail hp N Ps Hp).
- exact(proj1(evaluate_invariants _ _ _ _ Call)).
- intros low(h&H&Bd);exists h;rewrite(Keys(strlit "heap_ptr")ltac:(vm_compute;tauto));exact(conj H Bd).
- intros x A.
destruct(YyB a ev rec hp x(YeK a ev rec Act)Fe Hp A)as[X|X].
+destruct(YJo a ev rec hp x(YeK a ev rec Act)Fe Hp A X)as(b&len&Rs&Cw).
destruct(Seg ev rec b len(or_introl eq_refl)Rs x Cw)as(S1&S2);exact(Wint x S2).
+pose proof(YRj a ev rec base(w2n cap)hp(YeK a ev rec Act)Fe Hp Lw Fitb
ltac:(destruct(Pl base cap B0 C0)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])x A)as Bm.
destruct(YfNZ ev rec x Fe Low Gap X)as(Cls&Hd&Sa).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct X as[X|[->| ->]];(split;[|split;intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia]);rewrite ?Off by lia;lia. }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct X as[X|[->| ->]];rewrite ?Off by lia;repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfQ1 input ctxt s0 k a out data ev rec x cur gas D Root Fetch M Fe Gap Cls Hd(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj(Ba x Bm)eq_refl))Call).
- intros x A;apply Obs;split;[right;exact A|intro E;subst x;rewrite R32 in A;lia].
- intros p q b len In Rs x Cw.
destruct(Seg p q b len(or_intror In)Rs x Cw)as(S1&S2);exact(Wint x S2).
Qed.

Theorem copy_reserved input ctxt s0 k(a out:state 64 HostMemory.HostMemory)(data:bool)root stack ev rec tail l bs tx msg fence first cur gas:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->eval a Yaq=Some(ValWord(Y2A data)) ->mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
Yad a ev ->Y8 a ->
Yj a ev 32=Word cur ->Yj a ev 64=Word gas ->w2n gas<=200000000 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(YA,a)=(None,out) ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->Ycp out bs tx msg fence first((ev,rec)::tail).
Proof.
intros D start Root Fetch M N Live Buf Arena Lc Gc Gc2 Alc Rfc Call C.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&_&_&_).
pose proof(YcD a ev rec Sx)as Low.
pose proof C as(owns0&Rt0&_).
pose proof Rt0 as(hp0&_&_&_&Hp0&_&Hi0&BT&TF&FM&MF&FH&Bs&_).
change(w2n Yz)with scratchStart in Hi0.
assert(Lb:w2n bs+80<=scratchStart)by lia.
destruct(YfQ3 input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Low Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)as(_&Keys&Wint).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
pose proof Sx as((Ev&Cur&Empty&St) &_&_).
pose proof St as(base&sp&cap&fp&top&B0&S&C0&Size&Limit&Lw&Fitb&_).
assert(Bnd:w2n bs+80<dimword 64)by(pose proof(w2n_lt Yz)as Hl;change(w2n Yz)with scratchStart in Hl;lia).
apply(YfNt a out root stack ev rec tail l bs tx msg fence first N Live).
- intros owns Ro.
apply(YfNu a out bs tx msg fence first owns Ro);
[apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|apply Keys;vm_compute;tauto|exact Dom|exact Be| |].
+intros row In;unfold Yj.
assert(Range:record_offset row<=48 \/record_offset row=72)by(apply in_app_or in In as[Old|[<-|[]]];[pose proof(Yiz 56 block_rows eq_refl row Old);left;lia|right;reflexivity]).
assert(Wx:w2n(bs+n2w(record_offset row))%w=w2n bs+record_offset row)by(apply Yq;lia).
set(x:=(bs+n2w(record_offset row))%w)in*.
assert(X8:w2n x+8<=scratchStart)by lia.
exact(Wint x X8).
+intros hp Hp addr A2.
pose proof Ro as(h&_&_&_&H&_&Hi&_);change(w2n Yz)with scratchStart in Hi.
unfold Yo in Hp,H;rewrite H in Hp;injection Hp as<-.
assert(X8:w2n addr+8<=scratchStart)by lia.
exact(Wint addr X8).
- exact(proj2(YfQ4 input ctxt s0 k a out data ev rec cur gas D Root Fetch M Fe Gap Sx Buf Arena Lc Gc Gc2 Alc Rfc Call)).
- intros x Wx Sa Cls Ne0 Hand Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ra:w2n rec<=w2n x/\x<>(ev+n2w 32)%w/\x<>(ev+n2w 40)%w).
{ destruct Wx as[Wx|Wx];(split;[lia|split;intro E;apply(f_equal(@w2n 64))in E;rewrite Off in E by lia;lia]). }
assert(Out:forall i,List.In i YQi ->Ylw(w2n ev+i)8 x).
{ intros i I;unfold Ylw;cbn in I;destruct Wx as[Wx|Wx];repeat destruct I as[<-|I];try contradiction;lia. }
exact(YfQ1 input ctxt s0 k a out data ev rec x cur gas D Root Fetch M Fe Gap Cls Hand(proj1 Ra)(proj1(proj2 Ra))(proj2(proj2 Ra))Buf Arena Lc Gc Gc2 Alc Rfc(conj Sx(conj Ba eq_refl))Call).
- exact C.
Qed.
End Qng.

Module QCd.
Import Base.
Import words.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5 QbBT.

Import QbBe.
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
Import QaA Qnr QaJ QiV QeF Qap QZ Qab Qps Qb4 QaX Qjo QaD QIC Qag Qbm Qeo.
Import Parameters.
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 Qck QaT QcP QbH QbB Qr7 Qao Qax QaY Qdn QQe Qcx QdO QpG QbC Qix QQI QhE QAR Qd1 Qdh Qb4 QkB QDO Qeu QfF QdT Qnm Qah Qce Qqc QBF QjB Qbi Qbh QlQ.
Import SourceSemantics.
Import QlQ Qde Qcn QrV Qaj Qau Qai.
Local Opaque guestAst.


Import QbBn QTS QbBq Qaj Qau QcQ QQ QbBr QbBs Qmz QbBt QbBx QbBy QbBz Qx6 QbC1 Qh2 QOU QbM QbC0 Qav Qk4 Qbz QbC2 QiR.
Import HostMemory.
Import QbC4 QbC5 Qo2 QaU Qbw Qao Qiu Q8H QbC7 QbC8 QbC3 QyK QDx Qpm Qd8.
Import lemmas.
Import QbC9 Ql4 QhL QeY QbCA QbCD Qhw Qu5 Qbn Qc0 QcA QhR QXd Qgw Qsg QD8 QJg QDS Q4w Q6l QM7 Qbz Qff QQO Qel Qa2 QjD QbCF QbCK QbCG QbCJ QbCH Qcz Qbe Qcm Qr7 Qad Qon Qe8 QqL Qaf QbCL Qbq Qd4 Qbu QfF QQ9.

Import QsP QT QU QIT Qa0 Qa1 QaP QaG Qgs QfU QaD QbL QaZ Qdt QcK QaB QaN QQ Qa8g QFQ Qay Qip QtG Qa8h Qo0 Qbc Qow QcX.
Import Qex QQt Qa5o Qa5n ProtectedGlobal Qa3 QzH Qak QaK QZ.
Import QfE Qaw Qa8i QN Qsw QBT QFA Qdy Qfo Qam Qul QPr QaO Qae Qhq QdI QyZ.

Import alignment.
Import Q3F Qcb Qan QyZ QfE.
Local Opaque Yi guestAst evaluate dispatcher.

 
Definition YfQ6:=match Yh guestFn_op_keccak with
|DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Seq _ q)))))))=>q
|_=>panLang.Skip end.
Definition YfQ7(p:prog 64):=match p with
|DecCall name _ f[]_=>bool_decide(name=strlit "mark") &&bool_decide(f=strlit "heap_mark") &&bool_decide(p=YfQ6)
|_=>false end.
Lemma YfQ8 p:YfQ7 p=true ->p=YfQ6.
Proof. unfold YfQ7;destruct p;try discriminate;match goal with|-context[match ?es with[]=>_|_=>_ end]=>destruct es end;try discriminate;rewrite andb_true_iff;intros(_&E);now apply bool_decide_spec in E. Qed.

 
Lemma YfQ9 {F}(s t:state 64 F)src len dst st pad out n a:
code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->
FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->
eval s dst=Some(ValWord out) ->eval s len=Some(ValWord n) ->aligned 3 st ->aligned 3 pad ->
w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->
(w2n a+8<=w2n st \/w2n st+200<=w2n a) ->(w2n a+8<=w2n pad \/w2n pad+136<=w2n a) ->(w2n a+8<=w2n out \/w2n out+32<=w2n a) ->
evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->memory t a=memory s a.
Proof.
intros C St Pad D L As Ap F1 F2 Fit R1 R2 R3 E.
apply(Ybmm s t src len dst st pad out n C St Pad D L As Ap F1 F2 Fit E(YiB a(memory s a))).
- unfold YxW,Yij,Yny;cbn[YiB cells];repeat split;intros x Eq Over;subst x;lia.
- reflexivity.
Qed.


Import QbCM QRl Qfo Qdy QbJ Qaw Qae QlJ Qhw Qr5 QFU Qel QbCG Qa1.
Lemma seq_split {F}(p q:prog 64)(s t:state 64 F)r:evaluate(Seq p q,s)=(r,t) ->
(exists m,evaluate(p,s)=(None,m) /\evaluate(q,m)=(r,t)) \/(r<>None/\evaluate(p,s)=(r,t)).
Proof.
intro E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
destruct(evaluate(p,s))as[[rr|]m]eqn:Pe;[right;injection E as<- <-;split;[discriminate|reflexivity]|left;exists m;split;[reflexivity|exact E]].
Qed.

 
Definition YfQA:=match YfQ6 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfQB:=match YfQA with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfQC:=match YfQB with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfQD:=match YfQC with Seq p _=>p|_=>panLang.Skip end.
Definition YfQE:=match YfQC with Seq _ q=>q|_=>panLang.Skip end.
Definition YfQF:=match YfQE with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YfQG:=match YfQF with Seq p _=>p|_=>panLang.Skip end.
Definition YfQH:=match YfQF with Seq _ q=>q|_=>panLang.Skip end.
Definition YfQI:=match YfQH with Seq p _=>p|_=>panLang.Skip end.
Definition YfQJ:=match YfQH with Seq _ q=>q|_=>panLang.Skip end.
Definition kt_pc:=match YfQJ with Seq p _=>p|_=>panLang.Skip end.
Definition kt_ret:=match YfQJ with Seq _ q=>q|_=>panLang.Skip end.
Example kt_shapes:
YfQF=Seq YfQG YfQH/\YfQH=Seq YfQI YfQJ/\YfQJ=Seq kt_pc kt_ret/\
YfQG=panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")] /\
kt_ret=panLang.Return(panLang.Const(n2w 0)) /\
(exists args,YfQI=panLang.Call(Some(None,None))(strlit "stack_push")args) /\
(exists args,kt_pc=panLang.Call(Some(None,None))(strlit "pc_add")args).
Proof. cbv;repeat split;eexists;reflexivity. Qed.

 
Definition YQB {F}(root:prog 64)(e0:state 64 F)(R:state 64 F->Prop)f:=forall y args b ls sh o u,R y ->
QJ.reached root e0(panLang.Call(Some(None,None))f args)y ->QJ.entry_call y f args b ls sh ->
evaluate(b,set_locals ls(dec_clock y))=(o,u) ->Yaf o ->R u.
 
Lemma YfQK {F}(R:state 64 F->Prop)(RS:forall a b,Yy b=Yy a ->R a ->R b)root e0 key sh f args tail(s t:state 64 F)r:
QJ.reached root e0(DecCall key sh f args tail)s ->
(forall b ls rt,QJ.entry_call s f args b ls rt ->
(forall v u z o,evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) ->
QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)) ->
evaluate(tail,set_var key v(set_locals(locals s)u))=(o,z) ->YaW o ->R z) /\
(forall ex u,evaluate(b,set_locals ls(dec_clock s))=(Some(Exception(strlit "EvmErr")ex),u) ->R u)) ->
evaluate(DecCall key sh f args tail,s)=(r,t) ->YaW r ->R t.
Proof.
intros At Call E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in E;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;contradiction|apply N.eqb_neq in Tick];rewrite fix_clock_evaluate in E.
assert(Enter:QJ.entry_call s f args b ls rt)by(exists vs;auto).
destruct(Call b ls rt Enter)as(Tail&Raised).
destruct(evaluate(b,_))as[[res|]u]eqn:B in E;[destruct res as[| | | |v|tag exn|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Sh in E;[|injection E as<- <-;contradiction];apply andb_true_iff in Sh as(S&T);apply bool_decide_spec in S,T.
assert(AtT:QJ.reached root e0 tail(set_var key v(set_locals(locals s)u)))
by(eapply QJ.reached_child;[exact At|eapply QJ.continuation_run;eassumption]).
destruct(evaluate(tail,_))as[o z]eqn:Z in E;injection E as<- <-;match goal with|-R ?endp=>exact(RS z endp eq_refl(Tail v u z o B AtT Z Flow))end.
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag;match goal with|-R ?endp=>exact(RS u endp eq_refl(Raised exn u B))end.
Qed.

 
Lemma YfQL {F}(y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F):
(forall a b,Yy b=Yy a ->R a ->R b) ->
YQB root e0 R(strlit "stack_push") ->YQB root e0 R(strlit "pc_add") ->
R y ->QJ.reached root e0 YfQH y ->evaluate(YfQH,y)=(r,z) ->YaW r ->R z.
Proof.
intros RS RPush RPc Ry At Run Flow.
destruct kt_shapes as(_&Ept&Epc&_&Eret& (pa&Epush) & (ca&Epca)).
rewrite Ept in Run,At;pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_left_run _ _ _))as AtP;rewrite Epush in AtP.
destruct(seq_split _ _ _ _ _ Run)as[(m&P1&Rest)|(Nn&P1)].
- assert(Rm:R m).
{ rewrite Epush in P1;apply(YfLW R RS(strlit "stack_push")pa y m None);[|exact P1|exact Logic.I].
intros b ls sh o u En E Fl;exact(RPush y pa b ls sh o u Ry AtP En E Fl). }
pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtR;rewrite Epc in Rest,AtR.
pose proof(QJ.reached_child _ _ _ _ _ _ AtR(QJ.seq_left_run _ _ _))as AtC;rewrite Epca in AtC.
destruct(seq_split _ _ _ _ _ Rest)as[(m2&P2&Last)|(Nn2&P2)].
+assert(Rm2:R m2).
{ rewrite Epca in P2;apply(YfLW R RS(strlit "pc_add")ca m m2 None);[|exact P2|exact Logic.I].
intros b ls sh o u En E Fl;exact(RPc m ca b ls sh o u Rm AtC En E Fl). }
rewrite Eret in Last;destruct(YdJE _ _ _ _ Last)as(Mz&Gz).
apply(RS m2 z);[unfold Yy;rewrite Mz,Gz;reflexivity|exact Rm2].
+rewrite Epca in P2;apply(YfLW R RS(strlit "pc_add")ca m z r);[|exact P2|exact Flow].
intros b ls sh o u En E Fl;exact(RPc m ca b ls sh o u Rm AtC En E Fl).
- rewrite Epush in P1;apply(YfLW R RS(strlit "stack_push")pa y z r);[|exact P1|exact Flow].
intros b ls sh o u En E Fl;exact(RPush y pa b ls sh o u Ry AtP En E Fl).
Qed.


Import Qay Qo2.
 
Definition kkept(hp0 a:word 64):=(w2n YG<=w2n a/\w2n a+8<=w2n hp0) \/w2n hp0+32<=w2n a.
 
Lemma YfQM {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q:
panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Yo x hp0 ->w2n hp0+32<=w2n Yz ->
globals y=globals x|+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n Yz ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yy b=Yy a ->R a ->R b) ->
YQB root e0 R(strlit "stack_push") ->YQB root e0 R(strlit "pc_add") ->
QJ.reached root e0 YfQF y ->evaluate(YfQF,y)=(r,z) ->YaW r ->R z.
Proof.
intros Cy Mk Hp HL32 Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_shapes as(Ev&_&_&Erel&_&_&_).
rewrite Ev in Run,At;destruct(seq_split _ _ _ _ _ Run)as[(m&P1&Rest)|(Nn&P1)].
- pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtN.
rewrite Erel in P1;destruct(YbVK y m hp0 Cy Mk P1)as(_&Mm&Gm).
assert(Rm:R m).
{ apply RB;[exact HL32| |].
- apply fmap_eq_flookup;intro key;rewrite Gm,Gy,!FLOOKUP_UPDATE.
destruct(decide(strlit "heap_ptr"=key))as[<-|Nk];[unfold Yo in Hp;rewrite Hp;reflexivity|reflexivity].
- intros a A;rewrite Mm;exact(Ky a A). }
exact(YfQL m z r R root e0 RS RPush RPc Rm AtN Rest Flow).
- rewrite Erel in P1.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yke _(YjP 6)(panLang.Call(Some(None,None))(strlit "heap_release")[Var Local(strlit "mark")])ltac:(vm_compute;reflexivity)y z _ Cy P1). }
destruct(YbC _ _ _ _ _ P1 Normal)as(_&_&_&_&_&_&_&_&_&Er&_).
exfalso;exact(Nn Er).
Qed.


Import Qo2 Qbg.
 
Lemma YfQN {F} name args b ls sh(y u:state 64 F)ex:primitive_evm_safe_callee 6 name=true ->panSem.code y=Yi ->
QJ.entry_call y name args b ls sh ->evaluate(b,set_locals ls(dec_clock y))=(Some(Exception(strlit "EvmErr")ex),u) ->False.
Proof.
intros S C(vs&_&L&_)E;rewrite C in L.
exact(YjP 6 name S vs b ls sh L(set_locals ls(dec_clock y))u ex C E).
Qed.
Example kt_read_shape:exists sh args,YfQE=DecCall(strlit "v")sh(strlit "u256_from_be")args YfQF.
Proof. cbv;do 2 eexists;reflexivity. Qed.
Example u256_safe:primitive_evm_safe_callee 6(strlit "u256_from_be")=true.
Proof. vm_compute;reflexivity. Qed.
Example u256_reader:arithmetic_reader 5(strlit "u256_from_be")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YfQO {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q:
panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Yo x hp0 ->w2n hp0+32<=w2n Yz ->
globals y=globals x|+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n Yz ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yy b=Yy a ->R a ->R b) ->
YQB root e0 R(strlit "stack_push") ->YQB root e0 R(strlit "pc_add") ->
QJ.reached root e0 YfQE y ->evaluate(YfQE,y)=(r,z) ->YaW r ->R z.
Proof.
intros Cy Mk Hp HL32 Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_read_shape as(sh&args&Eh);rewrite Eh in Run,At.
revert Run Flow;apply(YfQK R RS root e0(strlit "v")sh(strlit "u256_from_be")args YfQF y z r At);intros b ls rt Enter;split.
2:{ intros ex u E;exfalso;exact(YfQN _ _ _ _ _ y u ex u256_safe Cy Enter E). }
intros v u z1 o Rd AtT Tail Fl.
destruct(YBi y u(strlit "u256_from_be")_ _ _ _ _ u256_reader Cy Enter Rd)as(Mu&Gu).
apply(YfQM x(set_var(strlit "v")v(set_locals(locals y)u))z1 o R root e0 hp0 q);try assumption.
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Rd);exact Cy.
- cbn[set_var set_locals globals];rewrite Gu;exact Gy.
- intros a A;cbn[set_var set_locals memory];rewrite Mu;exact(Ky a A).
Qed.


Import ProtectedGlobal Qay Qhw.
 
Lemma YfQP {F}(s t:state 64 F)args r:panSem.code s=Yi ->
evaluate(discard "keccak256" args,s)=(r,t) ->globals t=globals s.
Proof.
intros C E;apply fmap_eq_flookup;intro key.
assert(K:routine_keeps_global key 8(strlit "keccak256")=true)by(vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(YvW key 8)(discard "keccak256" args)K s t r C E).
Qed.
Example kt_hash_shape:YfQC=Seq YfQD YfQE/\
exists src,YfQD=discard "keccak256"[src;Var Local(strlit "n");Var Local(strlit "out")].
Proof. cbv;split;[reflexivity|eexists;reflexivity]. Qed.

 
Lemma YfQQ {F}(y:state 64 F)src b ls rt:panSem.code y=Yi ->
QJ.entry_call y(strlit "keccak256")[src;Var Local(strlit "n");Var Local(strlit "out")]b ls rt ->exists nv,Ya y(strlit "n")nv.
Proof.
intros Cu(vs&Av&L&_).
assert(Dk:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(Yur,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Cu,Dk in L.
destruct(_&&_)%bool eqn:Acc in L;[clear L|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst.
destruct v2 as[[nv]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
exists nv;unfold Ya.
cbn[extra.OPT_MMAP]in Av;destruct(eval y src)in Av;[|discriminate Av].
cbn[eval]in Av;destruct(FLOOKUP(locals y)(strlit "n"))as[w|]eqn:N in Av;[|discriminate Av].
destruct(FLOOKUP(locals y)(strlit "out"))in Av;[|discriminate Av].
rewrite N;injection Av;intros;subst;reflexivity.
Qed.

 
Lemma YfQR {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q st pad:
panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Ya y(strlit "out")hp0 ->
Yo x hp0 ->w2n YG<=w2n hp0 ->w2n hp0+32<=w2n Yz ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->
globals y=globals x|+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n Yz ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yy b=Yy a ->R a ->R b) ->
YQB root e0 R(strlit "stack_push") ->YQB root e0 R(strlit "pc_add") ->
QJ.reached root e0 YfQC y ->evaluate(YfQC,y)=(r,z) ->YaW r ->R z.
Proof.
intros Cy Mk Mo Hp Hf Fit St Pad As Ap Sp Pf Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_hash_shape as(Es&src&Eh);rewrite Es in Run,At.
destruct(seq_split _ _ _ _ _ Run)as[(m&P1&Rest)|(Nn&P1)].
- pose proof(QJ.reached_child _ _ _ _ _ _ At(QJ.seq_right_run _ _ _ _ P1))as AtN.
rewrite Eh in P1.
pose proof(call_none _ _ y m P1)as(b0&ls0&rt0&v0&z00&En0&_);destruct(YfQQ y src b0 ls0 rt0 Cy En0)as(nv&Mn).
pose proof(YfQP y m _ None Cy P1)as Gm.
assert(Sty:FLOOKUP(globals y)(strlit "keccak_st")=Some(ValWord st)).
{ rewrite Gy,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;intro E;discriminate E|exact St]. }
assert(Pady:FLOOKUP(globals y)(strlit "keccak_pad")=Some(ValWord pad)).
{ rewrite Gy,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[exfalso;revert E;vm_compute;intro E;discriminate E|exact Pad]. }
assert(Fr:w2n YG=2701132496)by reflexivity.
assert(HLv:w2n Yz=2952790016)by reflexivity.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
assert(Km:forall a,kkept hp0 a ->memory m a=memory y a).
{ intros a A;unfold kkept in A.
apply(YfQ9 y m src(Var Local(strlit "n"))(Var Local(strlit "out"))st pad hp0 nv a Cy Sty Pady Mo Mn As Ap);
[lia|lia|lia|lia|lia|lia|exact P1]. }
destruct(call_none _ _ y m P1)as(b&ls&rt&v&z0&En&Ev& ->).
refine(YfQO x(set_locals(locals y)z0)z r R root e0 hp0 q _ _ Hp Fit _ _ RB RS RPush RPc AtN Rest Flow).
+cbn[set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Ev);exact Cy.
+exact Mk.
+rewrite Gm;exact Gy.
+intros a A;rewrite(Km a A);exact(Ky a A).
- rewrite Eh in P1;exfalso.
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yke _(YjP 6)(discard "keccak256"[src;Var Local(strlit "n");Var Local(strlit "out")])ltac:(vm_compute;reflexivity)y z _ Cy P1). }
destruct(YbC _ _ _ _ _ P1 Normal)as(_&_&_&_&_&_&_&_&_&Er&_).
exact(Nn Er).
Qed.


Import Qam.
Example kt_bind_shapes:
(exists sh args,YfQB=DecCall(strlit "s")sh(strlit "sat_word")args YfQC) /\
(exists sh,YfQA=DecCall(strlit "out")sh(strlit "alloc")[panLang.Const(n2w 32)]YfQB) /\
(exists sh,YfQ6=DecCall(strlit "mark")sh(strlit "heap_mark")[]YfQA).
Proof. cbv;split;[|split];repeat eexists;reflexivity. Qed.
Example kt_callee_facts:primitive_evm_safe_callee 6(strlit "sat_word")=true/\arithmetic_reader 5(strlit "sat_word")=true/\
primitive_evm_safe_callee 6(strlit "alloc")=true/\primitive_evm_safe_callee 6(strlit "heap_mark")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

 
Lemma YfQS {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 q st pad:
panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->Ya y(strlit "out")hp0 ->
Yo x hp0 ->w2n YG<=w2n hp0 ->w2n hp0+32<=w2n Yz ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->
globals y=globals x|+ (strlit "heap_ptr",ValWord q) ->(forall a,kkept hp0 a ->memory y a=memory x a) ->
(forall y',w2n hp0+32<=w2n Yz ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yy b=Yy a ->R a ->R b) ->
YQB root e0 R(strlit "stack_push") ->YQB root e0 R(strlit "pc_add") ->
QJ.reached root e0 YfQB y ->evaluate(YfQB,y)=(r,z) ->YaW r ->R z.
Proof.
intros Cy Mk Mo Hp Hf Fit St Pad As Ap Sp Pf Gy Ky RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as((sh&args&E) &_);destruct kt_callee_facts as(Safe&Rd&_).
rewrite E in Run,At;revert Run Flow;apply(YfQK R RS root e0(strlit "s")sh(strlit "sat_word")args YfQC y z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(YfQN _ _ _ _ _ y u ex Safe Cy Enter Ex). }
intros v u z1 o Ev AtT Tail Fl.
destruct(YBi y u(strlit "sat_word")_ _ _ _ _ Rd Cy Enter Ev)as(Mu&Gu).
refine(YfQR x(set_var(strlit "s")v(set_locals(locals y)u))z1 o R root e0 hp0 q st pad _ Mk Mo Hp Hf Fit St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Ev);exact Cy.
- cbn[set_var set_locals globals];rewrite Gu;exact Gy.
- intros a A;cbn[set_var set_locals memory];rewrite Mu;exact(Ky a A).
Qed.

 
Lemma YfQT {F}(x y z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 st pad:
panSem.code y=Yi ->Ya y(strlit "mark")hp0 ->
Yo x hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yz ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->
globals y=globals x ->memory y=memory x ->
(forall y',w2n hp0+32<=w2n Yz ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yy b=Yy a ->R a ->R b) ->
YQB root e0 R(strlit "stack_push") ->YQB root e0 R(strlit "pc_add") ->
QJ.reached root e0 YfQA y ->evaluate(YfQA,y)=(r,z) ->YaW r ->R z.
Proof.
intros Cy Mk Hp Hf Hlim St Pad As Ap Sp Pf Gy My RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as(_& (sh&E) &_);destruct kt_callee_facts as(_&_&Safe&_).
rewrite E in Run,At;revert Run Flow;apply(YfQK R RS root e0(strlit "out")sh(strlit "alloc")[panLang.Const(n2w 32)]YfQB y z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(YfQN _ _ _ _ _ y u ex Safe Cy Enter Ex). }
intros v u z1 o Al AtT Tail Fl.
pose proof Enter as(vs&Args&Look&_);rewrite Cy in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Look)as(bytes& -> &Arg& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as Eb;subst bytes.
destruct(YdT(set_locals ls(dec_clock y))u(n2w 32)v Cy Arg Al)as(h&Orig&Room&Limit& -> &Mem&G).
assert(Eh:h=hp0).
{ unfold Yo in Hp;rewrite<-Gy in Hp;change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h))in Orig;rewrite Hp in Orig;injection Orig as Eq;exact(eq_sym Eq). }
subst h.
assert(W32:w2n(n2w 32:word 64)=32)by reflexivity.
assert(HL:w2n Yz=2952790016)by reflexivity.
assert(Dw:dimword 64=18446744073709551616)by reflexivity.
pose proof(Room Hlim)as R0;rewrite W32 in R0.
refine(YfQS x(set_var(strlit "out")(ValWord hp0)(set_locals(locals y)u))z1 o R root e0 hp0(Yab hp0(n2w 32))st pad _ Mk _ Hp Hf _ St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- cbn[set_var set_locals panSem.code];rewrite(evaluate_code_invariant _ _ _ _ Al);exact Cy.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- lia.
- cbn[set_var set_locals globals];rewrite G;exact(f_equal(fun g=>g|+ (strlit "heap_ptr",ValWord(Yab hp0(n2w 32))))Gy).
- intros a _;cbn[set_var set_locals memory];rewrite Mem;change(memory y a=memory x a);rewrite My;reflexivity.
Qed.

 
Lemma YfQU {F}(x z:state 64 F)r(R:state 64 F->Prop)(root:prog 64)(e0:state 64 F)hp0 st pad:
panSem.code x=Yi ->
Yo x hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yz ->
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->
(forall y',w2n hp0+32<=w2n Yz ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->R y') ->
(forall a b,Yy b=Yy a ->R a ->R b) ->
YQB root e0 R(strlit "stack_push") ->YQB root e0 R(strlit "pc_add") ->
QJ.reached root e0 YfQ6 x ->evaluate(YfQ6,x)=(r,z) ->YaW r ->R z.
Proof.
intros Cx Hp Hf Hlim St Pad As Ap Sp Pf RB RS RPush RPc At Run Flow.
destruct kt_bind_shapes as(_&_& (sh&E));destruct kt_callee_facts as(_&_&_&Safe).
rewrite E in Run,At;revert Run Flow;apply(YfQK R RS root e0(strlit "mark")sh(strlit "heap_mark")[]YfQA x z r At);intros b ls rt Enter;split.
2:{ intros ex u Ex;exfalso;exact(YfQN _ _ _ _ _ x u ex Safe Cx Enter Ex). }
intros v u z1 o Mkr AtT Tail Fl.
pose proof Enter as(vs&_&Look&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ Cx YOn Look)as ->.
destruct(YlZ(set_locals ls(dec_clock x))u(Var Global(strlit "heap_ptr"))hp0 v Hp Mkr)as(-> & ->).
refine(YfQT x(set_var(strlit "mark")(ValWord hp0)(set_locals(locals x)(empty_locals(set_locals ls(dec_clock x)))))z1 o R root e0 hp0 st pad _ _ Hp Hf Hlim St Pad As Ap Sp Pf _ _ RB RS RPush RPc AtT Tail Fl).
- exact Cx.
- unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction N;reflexivity].
- reflexivity.
- reflexivity.
Qed.


Import Qi7.
 
Definition Yrh:=Yh guestFn_op_keccak.
Lemma YfQV:Yj3 YfQ7(effect_function Y91 5)Yrh=true.
Proof. vm_compute;destruct excluded_middle_informative;[reflexivity|exfalso;apply n;reflexivity]. Qed.


 
Definition kkeys:=map strlit["heap_ptr";"frame_mem_ptr";"scratch_ptr";"keccak_st";"keccak_pad"].
Lemma YfQW {F}(s t:state 64 F)f args p ls rt r:
(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->
panSem.code s=Yi ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key kkeys ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros Name C(vs&_&L&_)E key In;rewrite C in L.
refine(Ybx key 8 f _ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct Name as[->|[->| ->]];destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
Qed.
 
Lemma YfQX {F}(s t:state 64 F)args p ls rt r:
panSem.code s=Yi ->QJ.entry_call s(strlit "extend_memory")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["keccak_st";"keccak_pad"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C(vs&_&L&_)E key In;rewrite C in L.
refine(Ybx key 8(strlit "extend_memory")_ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct In as[<-|[<-|[]]];vm_compute;reflexivity.
Qed.


Import QbK QnG Qgl.
 
Lemma YfQY {F}(s t:state 64 F)ret:mapped s ->Y8 s ->
evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->Y8 t.
Proof. intros M A E;exact(YvZ walk_helpers YbGj(Yh guestFn_stack_push)ltac:(vm_compute;reflexivity)s t _ M A E Logic.I). Qed.
 
Lemma YfQZ {F}(s t:state 64 F)args p ls rt r:
panSem.code s=Yi ->QJ.entry_call s(strlit "stack_push")args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall key,List.In key(map strlit["heap_ptr";"keccak_st";"keccak_pad"]) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C(vs&_&L&_)E key In;rewrite C in L.
refine(Ybx key 8(strlit "stack_push")_ vs p ls rt L(set_locals ls(dec_clock s))t r C E).
destruct In as[<-|[<-|[<-|[]]]];vm_compute;reflexivity.
Qed.


Import Qeo Qd8 QUX QJs QyK Qng Qj8 Qb3 Qh2 QZ QbM Qx6 QeF Qi7 Qab Qbw Qaa QD8 QDe QlH Qav.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate dispatcher.
 
Lemma YfQa {F}(start e y:state 64 F)(ev rec hp0 st pad:word 64)(P:state 64 F->Prop)o:
panSem.code start=Yi ->reached QG.entry_call start Yrh e ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->scratchStart<=w2n rec ->
(forall x z,Yy z=Yy x ->P x ->P z) ->
(forall site f args,YcH f=true ->YN site f args ->YcE Yrh e P site f args) ->
(forall u z amount rv,mapped u ->P u ->Yay u ev rec ->Yad u ev ->Y8 u ->
Ya u(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Yc9,u)=(Some(panSem.Return rv),z) ->P z) ->
(forall x z,w2n hp0+32<=w2n Yz ->globals z=globals x ->(forall a,kkept hp0 a ->memory z a=memory x a) ->
Yay x ev rec ->Yay z ev rec ->P x ->P z) ->
Yo e hp0 ->w2n YG<=w2n hp0 ->w2n hp0<=w2n Yz ->
FLOOKUP(globals e)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals e)(strlit "keccak_pad")=Some(ValWord pad) ->
aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n pad ->w2n pad+136<=w2n YG ->
P e ->Yay e ev rec ->Yad e ev ->Y8 e ->
evaluate(Yrh,e)=(o,y) ->YaW o ->P y.
Proof.
intros Cs Root M Fr Gap Rlo Same HS HE HT He Hf Hlim Ste Pde As Ap Sp Pf Pe Se Be Ae Run Flow.
pose proof Fr as(Pf0&Roof&_);change(scratchStart<=w2n ev)in Pf0;change scratchEnd with 2965299200 in Roof.
set(Q:=fun x=>P x/\Yjm e x ev rec/\Yo x hp0/\
FLOOKUP(globals x)(strlit "keccak_st")=Some(ValWord st) /\FLOOKUP(globals x)(strlit "keccak_pad")=Some(ValWord pad)).
assert(T2:forall x z,Yy z=Yy x ->Q x ->Q z).
{ intros x z D(Px&Bx&Hx&Sx&Dx);pose proof(f_equal snd D:globals z=globals x)as G.
split;[exact(Same x z D Px)|split;[exact(YDl e x z ev rec D Bx)|]].
unfold Yo in*;rewrite G;exact(conj Hx(conj Sx Dx)). }
assert(T:forall x z,Yy z=Yy x ->memaddrs z=memaddrs x ->be z=be x ->Q x ->Q z)by(intros x z D _ _;exact(T2 x z D)).
refine(proj1(YAa Yrh e Q T _(YoW _ _ Q T Y91 _ M 5)M YfQ7 _ Yrh YfQV e o y(reached_root _ _)
(conj Pe(conj(conj(conj Se(fun _ _=>eq_refl))(conj Be Ae))(conj He(conj Ste Pde))))Run Flow)).
- intros site f args B Here x p ls rt r z At(Px& (Bk&Bf&Ba) &Hx&Sx&Dx)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1 Bk)))as Vx.
unfold Y91 in B;repeat rewrite orb_true_iff in B;destruct B as[[[Pop|Chg]|Trap]|Grow].
+apply bool_decide_spec in Pop;subst f.
pose proof(YfQW x z _ args p ls rt r(or_introl eq_refl)(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "stack_pop")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 Yrh e e ev rec site(strlit "stack_pop")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))z ev r Mx Fr Vx Body Fl).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Chg;subst f.
pose proof(YfQW x z _ args p ls rt r(or_intror(or_introl eq_refl))(proj1 Mx)Enter Body)as K.
split;[exact(HS site(strlit "charge_gas")args eq_refl Here x p ls rt r z At Px Enter Body Fl)|split;[split;[|split]|]].
*exact(Yj7 Yrh e e ev rec site(strlit "charge_gas")args M Fr Gap eq_refl Here x p ls rt r z At Bk Enter Body Fl).
*apply(YiL x z ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YGm x z(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
*destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
*unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hx(conj Sx Dx)).
+apply bool_decide_spec in Trap;subst f.
pose proof Enter as(vs&_&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YMR Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;exfalso.
*exact(YOS _ _ _ Body).
*change(tag=strlit "EvmErr")in Fl;subst tag.
exact(Yke _(YjP 1)(Yh guestFn_trap_with)ltac:(vm_compute;reflexivity)(set_locals ls(dec_clock x))z _(proj1 Mx)Body).
+apply bool_decide_spec in Grow;subst f.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
pose proof(YfQX x z args Yc9 ls rt r(proj1 Mx)Enter Body)as Ks.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
*destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u z ev rec amount rv Mu Fr Gap Ba Bf(proj1 Bk)Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
split;[exact(HE u z amount rv Mu(Same x u eq_refl Px)(proj1 Bk)Bf Ba Arg Small Body)|split;[split;[split;[exact Sz|]|exact(conj Bz Az)]|]].
-- intros a A;rewrite(Hz a);[exact(proj2 Bk a A)|..].
++destruct A as([(off&L0& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|lia].
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
++intro E;destruct A as([(off&L0& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
-- unfold Yo in*;rewrite Kz by(vm_compute;tauto);rewrite !Ks by(cbn;tauto);exact(conj Hx(conj Sx Dx)).
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u z _(proj1 Mx)Body).
- intros q Check x r z At(Px&Bx&Hx&Sx&Dx)Body Fl;apply YfQ8 in Check;subst q.
pose proof(path_mapped _ _ _ _ M At)as Mx;pose proof(proj1 Mx)as Cx.
assert(HLv:w2n Yz=2952790016)by reflexivity.
change scratchStart with 2952790016 in Rlo.
assert(RB:forall y',w2n hp0+32<=w2n Yz ->globals y'=globals x ->(forall a,kkept hp0 a ->memory y' a=memory x a) ->Q y').
{ intros y' L32 Gy Ky.
assert(Bz:Yjm e y' ev rec)by(apply(Y5g e x y' ev rec Fr Gap Gy);[intros a A;apply Ky;right;lia|exact Bx]).
split;[exact(HT x y' L32 Gy Ky(proj1(proj1 Bx))(proj1(proj1 Bz))Px)|split;[exact Bz|]].
unfold Yo in*;rewrite Gy;exact(conj Hx(conj Sx Dx)). }
assert(RPush:YQB Yrh e Q(strlit "stack_push")).
{ unfold YQB;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "stack_push")args)(strlit "stack_push")args)by exact(conj eq_refl eq_refl).
pose proof(HS _(strlit "stack_push")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)as Pu.
pose proof(Yj7 Yrh e e ev rec _(strlit "stack_push")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0)as Bku.
pose proof(YfQZ y0 u args b ls sh o0(proj1 My)Enter Body0)as K.
assert(Kf:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals y0)(strlit "frame_mem_ptr")).
{ pose proof Enter as(vs&_&L&_);rewrite(proj1 My)in L.
assert(Kc:preserves_key(strlit "frame_mem_ptr")8(strlit "stack_push")=true)by(vm_compute;reflexivity).
exact(Ybx(strlit "frame_mem_ptr")8(strlit "stack_push")Kc vs b ls sh L(set_locals ls(dec_clock y0))u o0(proj1 My)Body0). }
destruct(YCU y0 args b ls sh(proj1 My)Enter)as(-> &Width).
pose proof(proj1(proj1 Bk))as(Vy&_&_&Sty).
pose proof(Yddl(set_locals ls(dec_clock y0))u ev o0 My Fr Vy Sty Width Body0 Fl0 Bf)as Bfu.
destruct o0 as[[| | | |rv|tag ex|evt]|];try contradiction Fl0.
- split;[exact Pu|split;[split;[exact Bku|split;[exact Bfu|exact(YfQY(set_locals ls(dec_clock y0))u rv My Ba Body0)]]|]].
unfold Yo in*;rewrite !K by(cbn;tauto);exact(conj Hy(conj Sy Dy)).
- change(tag=strlit "EvmErr")in Fl0;subst tag.
destruct Sty as(base&sp&cap&fp&top&B8&S16&C232&Le& (Pos&Le1024) &_).
destruct(YO3(set_locals ls(dec_clock y0))u ev sp cap ex My Fr Vy S16 C232 Le Le1024 Body0)as(_&_&Eq).
exact(T2 y0 u Eq(conj Py(conj(conj Bk(conj Bf Ba))(conj Hy(conj Sy Dy))))). }
assert(RPc:YQB Yrh e Q(strlit "pc_add")).
{ unfold YQB;intros y0 args b ls sh o0 u Qy AtP Enter Body0 Fl0.
destruct Qy as(Py& (Bk&Bf&Ba) &Hy&Sy&Dy).
pose proof(path_mapped _ _ _ _ M AtP)as My.
assert(Here:YN(panLang.Call(Some(None,None))(strlit "pc_add")args)(strlit "pc_add")args)by exact(conj eq_refl eq_refl).
pose proof(YfQW y0 u _ args b ls sh o0(or_intror(or_intror eq_refl))(proj1 My)Enter Body0)as K.
split;[exact(HS _(strlit "pc_add")args eq_refl Here y0 b ls sh o0 u AtP Py Enter Body0 Fl0)|split;[split;[|split]|]].
- exact(Yj7 Yrh e e ev rec _(strlit "pc_add")args M Fr Gap eq_refl Here y0 b ls sh o0 u AtP Bk Enter Body0 Fl0).
- apply(YiL y0 u ev);[apply K;unfold kkeys;cbn;tauto| |exact Bf].
exact(YGm y0 u(strlit "pc_add")args b ls sh ev o0 ltac:(vm_compute;reflexivity)My(proj1(proj1(proj1 Bk)))Enter Body0).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(unfold kkeys;cbn;tauto);auto.
- unfold Yo in*;rewrite !K by(unfold kkeys;cbn;tauto);exact(conj Hy(conj Sy Dy)). }
exact(YfQU x z r Q Yrh e hp0 st pad Cx Hx Hf Hlim Sx Dx As Ap Sp Pf RB T2 RPush RPc At Body Fl).
Qed.
End QCd.

Module QbCv.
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

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qaa.
Import Qf4 Qak QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat Qbq QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9 Qqx QtM QEo Qoy QdB Qkf Qeo QxW QV9 QcZ Qav Qk4 QZ Qag QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QRN QN2 QfN QiP QoN QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad Qae Qa3 QDa QGK QdL Qb3 Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 QgA QwG QkM Q5f QeN Qkm.

Open Scope N_scope.

Import Qu1 QVx QeN QfN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

 
Definition YfQb {F}(en:state 64 F)(hp0:word 64)bs tx msg owns a:=exists old fresh warm,
List.Forall2(YaR en bs)(block_rows++[YaF])old/\
List.Forall2(YaR en tx)tx_rows fresh/\List.Forall2(YaR en msg)message_access_rows warm/\
YcY en hp0 owns((old++fresh)++warm) /\Yh9 bs tx msg((old++fresh)++warm)a.

Lemma YfQc {F}(en:state 64 F)hp0 bs tx msg fence first owns:
Y7 en bs tx msg fence first owns ->Yo en hp0 ->
forall a,YfQb en hp0 bs tx msg owns a ->w2n a+8<=w2n hp0.
Proof.
intros(h&old0&fresh0&warm0&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr0&Unique&Bounds)Ptr.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
intros a(old&fresh&warm&B0&T0&W0&Gr& [B|[T|[Msg|(r&b&n&I&Seg&Cell)]]]);unfold YB in*;try lia.
destruct(proj1(proj1 Gr r I))as(Base&Width&Wide&Live).
destruct(YcA en hp0 _ _ _ _ Live Base Wide b n Seg)as(_&_&End);lia.
Qed.

 
Lemma YfQd {F}(en x:state 64 F)hp0 stop bs tx msg fence first frames owns:
Y7 en bs tx msg fence first owns ->
(forall p r,List.In(p,r)frames ->forall b len,Yev en p b len ->owns b len/\w2n msg+176<=w2n b) ->
(forall p r,List.In(p,r)frames ->Yct en p r) ->
Yo en hp0 ->Yo x stop ->aligned 3 stop ->w2n hp0<=w2n stop<=w2n Yz ->
FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs x=memaddrs en ->be x=be en ->
(forall a,YfQb en hp0 bs tx msg owns a ->memory x a=memory en a) ->
(forall p r,List.In(p,r)frames ->forall tab,Yj en p 136=panSem.Word tab ->
memory x(p+n2w 136)%w=memory en(p+n2w 136)%w/\forall i,List.In i[32;40;48;80] ->memory x(tab+n2w i)%w=memory en(tab+n2w i)%w) ->
Ycp x bs tx msg fence first frames.
Proof.
intros Rt Res Full H0 Hx Al Span BG TG Dom Be Kl Five.
exists owns;split.
- apply(Yeya en x bs tx msg fence first hp0 stop owns Rt H0 Hx Al Span BG TG Dom Be).
intros o f w B T W G a A;apply Kl;exists o,f,w;auto.
- intros p r I b len Seg.
destruct(Full p r I)as(tab&keys&nodes&ord&cap&size&stride&P136&_).
destruct(Five p r I tab P136)as(K136&Kh).
exact(Res p r I b len(YBJ en x p tab b len P136 K136 Kh Seg)).
Qed.
End QbCv.

Module Qyx.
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

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qaa.
Import Qf4 Qak QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat Qbq QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9 Qqx QtM QEo Qoy QdB Qkf Qeo QxW QV9 QcZ Qav Qk4 QZ Qag QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QRN QN2 QfN QiP QoN QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad Qae Qa3 QDa QGK QdL Qb3 Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 QgA QwG QkM Q5f QeN Qkm.

Open Scope N_scope.

Import QR3 QEo QkM QwG QPM Qet Qbw Q0Z Qu1 QeN QoN QEk QaR Qbp Qae QbJ Qaw Qjd QCd Qo2.
Local Opaque Yi guestAst evaluate.

 
Lemma YfQe {F}(x y:state 64 F)root stack ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->memory y=memory x ->memaddrs y=memaddrs x ->
(forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->
(forall low,YaJ low(globals x) ->YaJ low(globals y)) ->
xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N Mem Dom Gk Grow(Sx&Px&Plx&L88).
destruct(YQL x ev rec tail Px)as(hp&Hp).
split;[|split;[apply(YR5 x y root stack ev rec tail hp N Px Hp Dom Grow);intros;rewrite Mem;reflexivity|]].
- unfold Yay,Y0W,Ya3,YF,Ybh,Ygq,Yuo,Yj in*.
rewrite !Gk by(intro E;discriminate E);rewrite ?Mem;exact Sx.
- unfold YCn,Yj in*;rewrite ?Mem;exact(conj Plx L88).
Qed.

 




Import Qel Qbg Qng Qd8 QtM Qav QUX QJs QyK Qj8 Qb3 Qh2 QZ QbM Qx6 QeF Qi7 Qab Qaa QD8 QDe QlH.
Local Opaque Yi guestAst evaluate.
 
Lemma reader_invocation {F} root(start:state 64 F)(Q:state 64 F->Prop)f:
arithmetic_reader 5 f=true ->(forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->Q x ->Q y) ->
mapped start ->forall site args,YN site f args ->YcE root start Q site f args.
Proof.
intros Rd Same M site args Here x p ls rt r t At Qx Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YBi x t f args p ls rt r Rd(proj1 Mx)Enter Body)as(Mt&Gt).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
apply(Same x t);[unfold Yy;rewrite Mt,Gt;reflexivity|exact Dom|exact Be|exact Qx].
Qed.
Lemma YfQf:arithmetic_reader 5(strlit "extend_memory_cost1")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma Yvs {F} root(start:state 64 F)ev rec:
mapped start ->YH ev ->forall site f args,(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->YN site f args ->
YcE root start(fun x=>Yay x ev rec/\Yad x ev/\Y8 x)site f args.
Proof.
intros M Fr site f args Name Here x p ls rt r t At(Sx&Bf&Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(Se:YcH f=true)by(destruct Name as[->|[->| ->]];reflexivity).
pose proof(Ye14 root start ev rec M Fr site f args Se Here x p ls rt r t At Sx Enter Body Fl)as St.
pose proof(copy_keys x t f args p ls rt r Name Mx Enter Body)as K.
pose proof(proj1(proj1 Sx))as Vx.
split;[exact St|split].
- apply(YiL x t ev);[apply K;cbn;tauto| |exact Bf].
destruct Name as[->|[->| ->]].
+pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YE2 Look)as ->.
exact(Y3x(set_locals ls(dec_clock x))t ev r Mx Fr Vx Body Fl).
+exact(YGm x t(strlit "charge_gas")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
+exact(YGm x t(strlit "pc_add")args p ls rt ev r ltac:(vm_compute;reflexivity)Mx Vx Enter Body).
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) &Order);exists hp,fp,sp;split;[|exact Order].
unfold YaL;rewrite !K by(cbn;auto);auto.
Qed.


Import Qfb.
Local Opaque Yi guestAst evaluate.
Lemma YfQg:arithmetic_reader 5(strlit "require_not_static")=true.
Proof. vm_compute;reflexivity. Qed.

 
Lemma YfQh {F}(start e:state 64 F)body rootf stack ev rec tail l bs tx msg fence first:
panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->nested_frames rootf stack((ev,rec)::tail) ->
forall site args,YN site(strlit "extend_memory")args ->
YcE body e(fun x=>(xinv ev rec tail l x/\Ycp x bs tx msg fence first((ev,rec)::tail)) /\Yad x ev/\Y8 x)
site(strlit "extend_memory")args.
Proof.
intros Cs Root M N site args Here x p ls rt r t At((Lx& (owns&Rt&Res)) &Bf&Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
destruct(YQL x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&Asep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcD x ev rec Sx)as Low.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,(w2n a+8<=scratchStart \/(w2n rec<=w2n a/\(w2n a<w2n ev \/(w2n ev+48<=w2n a)))) ->memory t a=memory x a).
{ intros a[A|(A&B)];[exact(Lz a A)|apply Hz;[exact A|..]];intro E;subst a;rewrite Off in B by lia;lia. }
assert(Kh:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros kk I;apply Kz;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Owned:forall a,Yec x ev a ->memory t a=memory x a).
{ intros a A;apply Keep.
destruct(YfAo x ev rec hp a(YeK x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];
[left;exact X|right;split;[lia|left;exact(proj2 X)]|right;rewrite Off by lia;split;[lia|right;lia]|right;rewrite Off by lia;split;[lia|right;lia]]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply Keep;right;split;[lia|right;lia]).
assert(Grow:forall low,YaJ low(globals x) ->YaJ low(globals t)).
{ intros low(h&H&B);exists h;rewrite(Kh(strlit "heap_ptr")(or_introl eq_refl));exact(conj H B). }
split;[split;[split;[exact Sz|split]|]|exact(conj Bz Az)].
- apply(YR5 x t rootf stack ev rec tail hp N Px Hp Dom Grow Owned KH).
intros pp q b len In Rs a Cw.
destruct(YGR x pp q b len a(YeK x pp q(Tl pp q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yz)with scratchStart in Hb.
apply Keep;left;lia.
- unfold YCn,Yj in*;rewrite !Hz by first[rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia];exact(conj Plx L88).
- pose proof Rt as(h&old&fresh&warm&H&Ah&Hi&_).
exists owns;split.
+apply(YFz x t bs tx msg fence first h h owns Rt H);
[unfold Yo in*;rewrite(Kh _(or_introl eq_refl));exact H|exact Ah|lia
|exact(Kh _(or_intror(or_introl eq_refl)))|exact(Kh _(or_intror(or_intror(or_introl eq_refl))))|exact Dom|exact Be|].
intros a A;apply Lz;change(w2n Yz)with scratchStart in Hi;lia.
+intros pp q[E|I]b len Seg.
*injection E as E1 E2;subst pp q.
pose proof Act as(tab&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
pose proof Order as(O1&O2&O3&O4&O5).
apply(Res ev rec(or_introl eq_refl)b len);apply(YBJ x t ev tab b len P136);[|intros i Ii|exact Seg].
-- apply Owned;left;exists tab;split;[exact P136|right;left;reflexivity].
-- apply Owned;left;exists tab;split;[exact P136|right;right;left].
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
*destruct(Ylv _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(YeK x pp q(Tl pp q I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
apply(Res pp q(or_intror I)b len);apply(YBJ x t pp tab' b len Q136);[|intros i Ii|exact Seg].
-- apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
-- apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.


 
Lemma YfQi {F} root(start:state 64 F)ev:
mapped start ->forall site args,YN site(strlit "alloc")args ->
YcE root start(fun x=>Yad x ev/\Y8 x)site(strlit "alloc")args.
Proof.
intros M site args Here x p ls rt r t At(Bf&Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfQN _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Look)as(bytes& -> &Arg& ->).
destruct(YdT(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h&Orig&Room&Limit&_&Mem&G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord h))in Orig.
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction Nk;exact(eq_sym E)|reflexivity]. }
assert(Gq:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yab h bytes))).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
split.
- apply(YiL x t ev);[apply Gk;intro E;discriminate E|intros i _;unfold Yj;rewrite Mem;reflexivity|exact Bf].
- destruct Ba as(hp&fp&sp& (Hp&Fp&Spp) & (O1&O2&O3&O4&O5&A1&A2&A3)).
rewrite Orig in Hp;injection Hp as<-.
change(w2n Yz)with scratchStart in Room,Limit.
pose proof(Room O2)as Up.
exists(Yab h bytes),fp,sp;split;[split;[exact Gq|split;[rewrite Gk by(intro E;discriminate E);exact Fp|rewrite Gk by(intro E;discriminate E);exact Spp]]|].
repeat split;try lia;[exact(Ylo h bytes)|exact A2|exact A3].
Qed.
End Qyx.

Module QbCw.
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

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qaa.
Import Qf4 Qak QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat Qbq QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9 Qqx QtM QEo Qoy QdB Qkf Qeo QxW QV9 QcZ Qav Qk4 QZ Qag QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QRN QN2 QfN QiP QoN QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad Qae Qa3 QDa QGK QdL Qb3 Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 QgA QwG QkM Q5f QeN Qkm.

Open Scope N_scope.

Import Qu1 QVx QeN QfN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

Import QR3 QEo QkM QwG QPM Qet Qbw QoN QEk QbCv Q0Z Qyx.
Local Opaque Yi guestAst evaluate.

 
Definition YfQj {F}(en x:state 64 F)(frames:list(word 64*word 64)):=forall p r,List.In(p,r)frames ->forall tab,Yj en p 136=panSem.Word tab ->
memory x(p+n2w 136)%w=memory en(p+n2w 136)%w/\forall i,List.In i[32;40;48;80] ->memory x(tab+n2w i)%w=memory en(tab+n2w i)%w.
Definition YfQk {F}(en x:state 64 F)hp0 bs tx msg owns(frames:list(word 64*word 64)):=
(forall a,YfQb en hp0 bs tx msg owns a ->memory x a=memory en a) /\YfQj en x frames.

 
Lemma YfQl {F} root(start en:state 64 F)rootf stack ev rec tail l hp0 bs tx msg fence first owns:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yo en hp0 ->
forall site f args,YcH f=true ->YN site f args ->
YcE root start(fun x=>xinv ev rec tail l x/\YfQk en x hp0 bs tx msg owns((ev,rec)::tail))site f args.
Proof.
intros M N Ren H0 site f args Se Here x p ls rt r t At(Lx& (Fl&Ff))Enter Body Fl0.
split;[exact(YfIo root start rootf stack ev rec tail l M N site f args Se Here x p ls rt r t At Lx Enter Body Fl0)|].
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YQL x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&_).
pose proof Sx as((Ev&Cur&Empty&Stk) &Bank&Rx).
pose proof Stk as(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Fit&Hpt&Lo&Floor&Ordered&Top).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
destruct(YDi root start x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl0)as(_&_&Words).
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ba:forall a,(w2n a+8<=w2n base \/w2n base+32*w2n cap<=w2n a) ->YtZ x ev a).
{ intros a X b c Bb Cc;rewrite B in Bb;injection Bb as<-;rewrite C in Cc;injection Cc as<-;exact X. }
assert(KeepC:forall a,YlN ev rec a ->YtZ x ev a ->memory t a=memory x a).
{ intros a K A;exact(proj2(proj2(YB6 root start ev rec a(memory x a)M Fe Gap K site f args Se Here x p ls rt r t At(conj Sx(conj A eq_refl))Enter Body Fl0))). }
assert(Kc:forall a,(w2n a+8<=scratchStart \/(w2n rec+104<=w2n a/\(w2n a<w2n ev \/w2n ev+280<=w2n a))) ->YlN ev rec a).
{ intros a[X|(X&Y)];split;[left;exact X| |right;exact X|];intros i I E;subst a;
destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite Off in*by lia;lia. }
assert(Owned:forall a,Yec x ev a ->memory t a=memory x a).
{ intros a A.
pose proof(YRj x ev rec base(w2n cap)hp(YeK x ev rec Act)Fe Hp Low Fit
ltac:(destruct(Plx base cap B C)as[P|P];[left;intros l' L';rewrite L88 in L';injection L' as<-;exact P|right;exact P])a A)as Bm.
apply KeepC;[|exact(Ba a Bm)].
destruct(YfAo x ev rec hp a(YeK x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]].
+apply Kc;left;exact X.
+apply Kc;right;split;[exact(proj1 X)|left;exact(proj2 X)].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia].
+split;[right;rewrite Off by lia;lia|intros i I E;apply(f_equal(@w2n 64))in E;destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];rewrite !Off in E by lia;lia]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply KeepC;[apply Kc;right;split;[lia|right;exact A]|apply Ba;right;lia]).
pose proof Ren as(h0&_&_&_&H0' &_&Hi0&_).
unfold Yo in H0,H0';rewrite H0 in H0';injection H0' as<-.
change(w2n Yz)with scratchStart in Hi0.
split.
- intros a A;rewrite(Words a ltac:(pose proof(YfQc en hp0 bs tx msg fence first owns Ren H0 a A);lia));exact(Fl a A).
- intros pp q I tab T;destruct(Ff pp q I tab T)as(K136&Kh).
assert(Tx:Yj x pp 136=panSem.Word tab)by(unfold Yj in*;rewrite K136;exact T).
destruct I as[E|I].
+injection E as E1 E2;subst pp q.
pose proof Act as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
rewrite Tx in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
split;[rewrite<-K136;apply Owned;left;exists tab;split;[exact Tx|right;left;reflexivity]|].
intros i Ii;rewrite<-(Kh i Ii);apply Owned;left;exists tab;split;[exact Tx|right;right;left].
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+destruct(Ylv _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(YeK x pp q(Tl pp q I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
rewrite Tx in Q136;injection Q136 as<-.
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
split;[rewrite<-K136;apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;rewrite<-(Kh i Ii);apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.


Lemma YfQm {F}(en x y:state 64 F)hp0 bs tx msg owns frames:
memory y=memory x ->YfQk en x hp0 bs tx msg owns frames ->YfQk en y hp0 bs tx msg owns frames.
Proof. intros Mem(Fl&Ff);split;[intros a A;rewrite Mem;exact(Fl a A)|intros p r I tab T;rewrite !Mem;exact(Ff p r I tab T)]. Qed.

 
Lemma frozen_frame {F}(en x y:state 64 F)hp0 bs tx msg fence first owns frames:
Y7 en bs tx msg fence first owns ->Yo en hp0 ->
(forall p r,List.In(p,r)frames ->YH p/\Yct en p r) ->
(forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->
YfQk en x hp0 bs tx msg owns frames ->YfQk en y hp0 bs tx msg owns frames.
Proof.
intros Ren H0 Fr Keep(Fl&Ff);split.
- intros a A;rewrite Keep by(left;exact(YfQc en hp0 bs tx msg fence first owns Ren H0 a A));exact(Fl a A).
- intros p r I tab T;destruct(Ff p r I tab T)as(K136&Kh).
destruct(Fr p r I)as(Fp&Pk).
pose proof Pk as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
rewrite T in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof Fp as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n p)in Pf.
split;[rewrite Keep by(right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia);exact K136|].
intros i Ii;rewrite Keep by(right;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia);exact(Kh i Ii).
Qed.


Import Qel Qbg Qng Qd8 QUX QtM Qav QJs QyK Qj8 Qb3 Qh2 QZ QbM Qx6 QeF Qi7 Qab Qaa QD8 QDe QlH Qfb Qo2 QCd Qae QbJ Qaw Qjd Qbp.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.
 
Lemma YfQn {F}(start e en:state 64 F)body rootf stack ev rec tail l hp0 bs tx msg fence first owns:
panSem.code start=Yi ->reached QG.entry_call start body e ->mapped e ->nested_frames rootf stack((ev,rec)::tail) ->
Y7 en bs tx msg fence first owns ->Yo en hp0 ->
forall site args,YN site(strlit "extend_memory")args ->
YcE body e(fun x=>(xinv ev rec tail l x/\YfQk en x hp0 bs tx msg owns((ev,rec)::tail)) /\Yad x ev/\Y8 x)
site(strlit "extend_memory")args.
Proof.
intros Cs Root M N Ren H0 site args Here x p ls rt r t At((Lx& (Fz&Ff)) &Bf&Ba)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
set(u:=set_locals ls(dec_clock x))in*.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
pose proof Lx as(Sx&Px&Plx&L88).
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&Kz&Hz&Lz).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
destruct(YQL x ev rec tail Px)as(hp&Hp).
pose proof Px as(Act&Tl&Asep).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(YcD x ev rec Sx)as Low.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Keep:forall a,(w2n a+8<=scratchStart \/(w2n rec<=w2n a/\(w2n a<w2n ev \/(w2n ev+48<=w2n a)))) ->memory t a=memory x a).
{ intros a[A|(A&B)];[exact(Lz a A)|apply Hz;[exact A|..]];intro E;subst a;rewrite Off in B by lia;lia. }
assert(Kh:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->FLOOKUP(globals t)k=FLOOKUP(globals x)k)
by(intros kk I;apply Kz;destruct I as[<-|[<-|[<-|[]]]];vm_compute;tauto).
assert(Owned:forall a,Yec x ev a ->memory t a=memory x a).
{ intros a A;apply Keep.
destruct(YfAo x ev rec hp a(YeK x ev rec Act)Fe Hp A)as[X|[X|[->| ->]]];
[left;exact X|right;split;[lia|left;exact(proj2 X)]|right;rewrite Off by lia;split;[lia|right;lia]|right;rewrite Off by lia;split;[lia|right;lia]]. }
assert(KH:forall a,w2n ev+280<=w2n a ->memory t a=memory x a)by(intros a A;apply Keep;right;split;[lia|right;lia]).
assert(Grow:forall low,YaJ low(globals x) ->YaJ low(globals t)).
{ intros low(h&H&B);exists h;rewrite(Kh(strlit "heap_ptr")(or_introl eq_refl));exact(conj H B). }
split;[split;[split;[exact Sz|split]|]|exact(conj Bz Az)].
- apply(YR5 x t rootf stack ev rec tail hp N Px Hp Dom Grow Owned KH).
intros pp q b len In Rs a Cw.
destruct(YGR x pp q b len a(YeK x pp q(Tl pp q In))Rs Cw)as(h&_&Lo2&Hb).
change(w2n Yz)with scratchStart in Hb.
apply Keep;left;lia.
- unfold YCn,Yj in*;rewrite !Hz by first[rewrite Off by lia;lia|intro E;apply(f_equal(@w2n 64))in E;rewrite !Off in E by lia;lia];exact(conj Plx L88).
- pose proof Ren as(h0&_&_&_&H0' &_&Hi0&_).
unfold Yo in H0,H0';rewrite H0 in H0';injection H0' as<-.
change(w2n Yz)with scratchStart in Hi0.
split.
+intros a A;rewrite(Lz a ltac:(pose proof(YfQc en hp0 bs tx msg fence first owns Ren H0 a A);lia));exact(Fz a A).
+intros pp q I tab T;destruct(Ff pp q I tab T)as(K136&Kh5).
assert(Tx:Yj x pp 136=panSem.Word tab)by(unfold Yj in*;rewrite K136;exact T).
destruct I as[E|I].
*injection E as E1 E2;subst pp q.
pose proof Act as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&_).
rewrite Tx in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
split;[rewrite<-K136;apply Owned;left;exists tab;split;[exact Tx|right;left;reflexivity]|].
intros i Ii;rewrite<-(Kh5 i Ii);apply Owned;left;exists tab;split;[exact Tx|right;right;left].
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
*destruct(Ylv _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(YeK x pp q(Tl pp q I))as(tab' &ok&on&oo&oc&size' &stride' &Q136&_&Order' &_&Rb' &_).
rewrite Tx in Q136;injection Q136 as<-.
pose proof Order' as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roof' &_);change scratchEnd with 2965299200 in Roof'.
split;[rewrite<-K136;apply KH;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;rewrite<-(Kh5 i Ii);apply KH;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia.
Qed.


Import QPb QN2 Qkm.
Local Opaque Yi guestAst evaluate.
 
Lemma YfQo {F}(en x y:state 64 F)root stack ev rec tail l hp0:
nested_frames root stack((ev,rec)::tail) ->Yo en hp0 ->Yt5 en ev rec tail ->
YfQj en x((ev,rec)::tail) ->globals y=globals x ->memaddrs y=memaddrs x ->
(forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->
xinv ev rec tail l x ->xinv ev rec tail l y.
Proof.
intros N H0 Pen Five G Dom Keep(Sx&Px&Plx&L88).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcD x ev rec Sx)as Low.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(KS:forall a,scratchStart<=w2n a ->memory y a=memory x a)by(intros a A;apply Keep;right;exact A).
split;[exact(Ye1P x y ev rec Fe Gap G(fun a A=>KS a ltac:(lia))Sx)|split].
- destruct(YQL x ev rec tail Px)as(hp&Hp).
pose proof Pen as(ActE&TlE&_).
pose proof Px as(Act&Tl&_).
apply(YR5 x y root stack ev rec tail hp N Px Hp Dom).
+intros low L;unfold YaJ in*;rewrite G;exact L.
+intros a A.
pose proof ActE as(tabE&ke&ne&oe&ce&se&ste&PE&_).
destruct(Five ev rec(or_introl eq_refl)tabE PE)as(K136&Kh).
assert(Tx:Yj x ev 136=panSem.Word tabE)by(unfold Yj in*;rewrite K136;exact PE).
pose proof Act as(tab0&keys&nodes&ord&cp&size&stride&P136&_&Order&Own&_).
rewrite Tx in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
destruct A as[(tab&T&D)|(l0&Lw&i&Ii& ->)].
*rewrite Tx in T;injection T as<-.
destruct D as[->|[->|[(Lo1&Hi1)|(nds&cpp&Cb&N40&C80&Lo2&Hi2)]]].
-- apply KS;rewrite Off by lia;lia.
-- apply KS;rewrite Off by lia;lia.
-- apply KS;lia.
-- assert(OwnE:Yec en ev a).
{ left;exists tabE;split;[exact PE|right;right;right;exists nds,cpp].
split;[exact Cb|split;[|split;[|split;[exact Lo2|exact Hi2]]]];unfold Yj in*.
- rewrite<-(Kh 40 ltac:(cbn;tauto));exact N40.
- rewrite<-(Kh 80 ltac:(cbn;tauto));exact C80. }
destruct(YyB en ev rec hp0 a(YeK en ev rec ActE)Fe H0 OwnE)as[X|[X|[->| ->]]].
++apply Keep;left;exact X.
++apply KS;lia.
++apply KS;rewrite Off by lia;lia.
++apply KS;rewrite Off by lia;lia.
*destruct Own as(l1&data&count&c&L1&_&Sl&Lp&_).
rewrite Lw in L1;injection L1 as<-.
apply KS;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
+intros a A;apply KS;lia.
+intros pp q b len In Rs a Cw.
pose proof(TlE pp q In)as Pq.
pose proof Pq as(tq&kq&nq&oq&cq&sq&stq&Q136&_).
destruct(Five pp q(or_intror In)tq Q136)as(K136&Kh).
pose proof(YBJ en x pp tq b len Q136 K136 Kh Rs)as RsE.
destruct(YGR en pp q b len a(YeK en pp q Pq)RsE Cw)as(h&Hh&Lo&Hi).
unfold Yo in H0;rewrite H0 in Hh;injection Hh as<-.
apply Keep;left;lia.
- unfold YCn,Yj in*;rewrite !KS by(rewrite Off by lia;lia);exact(conj Plx L88).
Qed.

Lemma YfQp {F}(x y:state 64 F)ev:
YH ev ->globals y=globals x ->(forall a,scratchStart<=w2n a ->memory y a=memory x a) ->
Yad x ev ->Y8 x ->Yad y ev/\Y8 y.
Proof.
intros Fe G KS Bf Ba.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
split;[apply(YiL x y ev);[rewrite G;reflexivity| |exact Bf]|unfold Y8,YaL in*;rewrite G;exact Ba].
intros i I;unfold Yj;apply KS;unfold YmJ in I;rewrite Yq by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End QbCw.

Module Q5t.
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

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qaa.
Import Qf4 Qak QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat Qbq QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9 Qqx QtM QEo Qoy QdB Qkf Qeo QxW QV9 QcZ Qav Qk4 QZ Qag QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QRN QN2 QfN QiP QoN QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad Qae Qa3 QDa QGK QdL Qb3 Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 QgA QwG QkM Q5f QeN Qkm.

Open Scope N_scope.

Import Qu1 QVx QeN QfN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

Import QR3 QEo QkM QwG QPM Qet Qbw QoN QEk QbCv Q0Z Qyx.
Local Opaque Yi guestAst evaluate.

Import QbCw ProtectedGlobal.
Import Qbz Qro Qfb.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

 
Lemma YfQq {F}(s t:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->
(forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
(forall i,i<=232 ->memory t(ev+n2w i)%w=memory s(ev+n2w i)%w) ->
(forall off,off<64 ->memory t(rec+n2w off)%w=memory s(rec+n2w off)%w) ->
Yay s ev rec ->Yay t ev rec.
Proof.
intros(Lo&Roof&_)Gap Kg Mev Mrec((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i)by(intros i Small;unfold Yj;apply Mev;exact Small).
assert(Gev:FLOOKUP(globals t)(strlit "ev")=FLOOKUP(globals s)(strlit "ev"))by(apply Kg;cbn;tauto).
assert(Gcur:FLOOKUP(globals t)(strlit "cur_cont")=FLOOKUP(globals s)(strlit "cur_cont"))by(apply Kg;cbn;tauto).
assert(Gemp:FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty"))by(apply Kg;cbn;tauto).
assert(Gsp:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr"))by(apply Kg;cbn;tauto).
assert(Gfp:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr"))by(apply Kg;cbn;tauto).
split;[|split].
- split;[unfold YF;now rewrite Gev|split;[now rewrite Gcur|split;[unfold Ybh in*;now rewrite Gemp|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gsp,Gfp;exact Facts.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gsp;exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite Gev,Gcur;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yj t rec off=Yj s rec off)by(intros off Small;unfold Yj;apply Mrec;exact Small).
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Yaa in*.
change(YYh(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !K by lia.
Qed.

 
Definition YfQr:=map strlit["ev";"cur_cont";"evm_empty";"scratch_ptr";"frame_mem_ptr";"bs";"ts"].
Lemma YfQs {F}(s t:state 64 F)r key:panSem.code s=Yi ->List.In key YfQr ->
evaluate(Yh guestFn_log_append,s)=(r,t) ->FLOOKUP(globals t)key=FLOOKUP(globals s)key.
Proof.
intros C In E.
assert(K:ProtectedGlobal.globals_check key(routine_keeps_global key 8)(Yh guestFn_log_append)=true)
by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];vm_compute;reflexivity).
exact(ProtectedGlobal.globals_check_sound key _(YvW key 8)_ K s t r C E).
Qed.


Import Qb9y Qy0 QLI QaO QDa QEk QbA1 Qdo QbAY QbAZ Qf0 QfN QGK QN2 Qkm QoN QPb.
Local Opaque Yi guestAst evaluate.

 
Definition YfQt {F}(en:state 64 F)hp0 bs tx msg owns(tail:list(word 64*word 64))a:=
YfQb en hp0 bs tx msg owns a \/exists p r b len,List.In(p,r)tail/\Yev en p b len/\YB b len a.
 
Definition YfQu {F}(en s:state 64 F)ev hp0 bs tx msg owns tail:=forall l data count cap,
Yj s ev 88=panSem.Word l ->Yfa s l data count cap ->w2n data+8*cap<=w2n l ->w2n data<scratchStart ->
w2n data+8*cap<=scratchStart/\forall a,YfQt en hp0 bs tx msg owns tail a ->w2n a+8<=w2n data \/w2n data+8*cap<=w2n a.

Lemma YfQv {F}(en:state 64 F)hp0 bs tx msg fence first owns ev rec tail:
Y7 en bs tx msg fence first owns ->Yo en hp0 ->Yt5 en ev rec tail ->
forall a,YfQt en hp0 bs tx msg owns tail a ->w2n a+8<=w2n hp0.
Proof.
intros Ren H0 Pen a[A|(p&r&b&len&In&Rs&Cw)];[exact(YfQc en hp0 bs tx msg fence first owns Ren H0 a A)|].
pose proof Pen as(_&TlE&_).
destruct(YGR en p r b len a(YeK en p r(TlE p r In))Rs Cw)as(h&Hh&Lo&Hi).
unfold Yo in H0;rewrite H0 in Hh;injection Hh as<-;exact Lo.
Qed.


 
Definition YfQw {F}(en s:state 64 F)ev rec tab hp0 bs tx msg owns tail a:=
YxS s tab ev a \/(exists off,off<64/\a=(rec+n2w off)%w) \/YfQt en hp0 bs tx msg owns tail a \/w2n ev<=w2n a.

Lemma YfQx {F}(en s:state 64 F)ev rec tail hp0 bs tx msg fence first owns tab:
YH ev ->scratchStart<=w2n rec ->Y7 en bs tx msg fence first owns ->Yo en hp0 ->Yt5 en ev rec tail ->
Yct s ev rec ->Yj s ev 136=panSem.Word tab ->
YfQu en s ev hp0 bs tx msg owns tail ->
YiX s ev(YfQw en s ev rec tab hp0 bs tx msg owns tail).
Proof.
intros Fe Rlo Ren H0 Pen Pk T Apart.
pose proof Ren as(h0&_&_&_&H0' &_&Hi0&_).
unfold Yo in H0,H0';rewrite H0 in H0';injection H0' as<-.
change(w2n Yz)with scratchStart in Hi0.
pose proof(YfQv en hp0 bs tx msg fence first owns ev rec tail Ren H0 Pen)as Below.
destruct Pk as(tab0&keys&nodes&ord&cap&size&stride&P136&Rd&Order&Own&Rb&Lh&Cl).
rewrite T in P136;injection P136 as<-.
pose proof Order as(O1&O2&O3&O4&O5).
destruct Own as(l&data&count&c&L88&Words&Sl&Lp&Pos&Fit&Span&Disj).
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof(Lh l L88)as Lt.
pose proof(w2n_lt l)as Ll.
exists l,data,count,c;split;[exact L88|split;[exact Words|split;[exact Sl|split;[exact Lp|split;[exact Pos|split;[exact Fit|split;[exact Span|]]]]]]].
assert(Ro:forall off,off<64 ->w2n(rec+n2w off)%w=w2n rec+off)by(intros off O;apply Yq;change(dimword 64)with 18446744073709551616 in*;lia).
assert(Lo:forall i,List.In i[0;8;16] ->w2n(l+n2w i)%w=w2n l+i)by(intros i I;apply Yq;cbn in I;change(dimword 64)with 18446744073709551616 in*;intuition lia).
destruct(N.lt_ge_cases(w2n data)scratchStart)as[Hd|Sd].
- destruct(Apart l data count c L88 Words Span Hd)as(DEnd&DSep).
intros a X W;destruct W as[(i&Ii& ->)|(Dlo&Dhi)];destruct X as[D|[(off&Off&E)|[Hf|Hev]]].
+exact(Disj _ D(or_introl(ex_intro _ i(conj Ii eq_refl)))).
+apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
+pose proof(Below _ Hf)as B;rewrite Lo in B by assumption;lia.
+rewrite Lo in Hev by assumption;cbn in Ii;intuition lia.
+exact(Disj a D(or_intror(conj Dlo Dhi))).
+subst a;rewrite Ro in*by assumption;lia.
+destruct(DSep a Hf)as[X|X];lia.
+lia.
- assert(Small:c<dimword 64)by lia.
destruct(Cl l data c L88(proj1 Words)(proj2(proj2 Words))Small)as(S1&_).
pose proof(S1 Sd)as Td.
intros a X W;destruct W as[(i&Ii& ->)|(Dlo&Dhi)];destruct X as[D|[(off&Off&E)|[Hf|Hev]]].
+exact(Disj _ D(or_introl(ex_intro _ i(conj Ii eq_refl)))).
+apply(f_equal(@w2n 64))in E;rewrite Lo,Ro in E by assumption;lia.
+pose proof(Below _ Hf)as B;rewrite Lo in B by assumption;lia.
+rewrite Lo in Hev by assumption;cbn in Ii;intuition lia.
+exact(Disj a D(or_intror(conj Dlo Dhi))).
+subst a;rewrite Ro in*by assumption;lia.
+pose proof(Below _ Hf);lia.
+lia.
Qed.


Import Qiw Qd8 Qav Q0Z QbM QRN Qet QwG QPM.
Local Opaque Yi guestAst evaluate.
 
Lemma YfQy {F}(en s t:state 64 F)root stack ev rec tail l hp0 bs tx msg fence first owns entry cursor rv:
nested_frames root stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yo en hp0 ->Yt5 en ev rec tail ->
mapped s ->Ya s(strlit "e")ev ->Ya s(strlit "log")entry ->Yo s cursor ->w2n hp0<=w2n cursor ->w2n cursor<=w2n Yz ->aligned 3 cursor ->
xinv ev rec tail l s ->Yad s ev ->Y8 s ->YfQk en s hp0 bs tx msg owns((ev,rec)::tail) ->
YfQu en s ev hp0 bs tx msg owns tail ->
evaluate(Yh guestFn_log_append,s)=(Some(panSem.Return rv),t) ->
(forall a,(exists off,off<64/\a=(rec+n2w off)%w) \/w2n ev<=w2n a ->memory t a=memory s a) /\
xinv ev rec tail l t/\Yad t ev/\Y8 t/\YfQk en t hp0 bs tx msg owns((ev,rec)::tail) /\
(forall k,List.In k YfQr ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\memaddrs t=memaddrs s/\be t=be s/\
exists stop,Yo t stop/\aligned 3 stop/\w2n cursor<=w2n stop<=w2n Yz.
Proof.
intros N Ren H0 Pen M E Log Hc Hge Lim Ac(Sx&Px&Plx&L88)Bf Ba(Fz&Ff)Apart Run.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof(YcD s ev rec Sx)as Rlo.
pose proof Fe as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Px as(Act&Tl&Asep).
pose proof Act as(tab&keys&nodes&ord&cp&size&stride&P136&Rd&Order&Own&Rb&Lh&Cl).
pose proof Order as(O1&O2&O3&O4&O5).
pose proof Ren as(h0&_&_&_&H0' &_&Hi0&_).
unfold Yo in H0,H0';rewrite H0 in H0';injection H0' as<-.
change(w2n Yz)with scratchStart in Hi0,Lim.
pose proof(YfQv en hp0 bs tx msg fence first owns ev rec tail Ren H0 Pen)as Below.
set(P:=YfQw en s ev rec tab hp0 bs tx msg owns tail).
assert(Band:forall a,P a ->w2n a+8<=w2n cursor \/scratchStart<=w2n a).
{ intros a[[->|[->|B]]|[(off&O& ->)|[Hf|Hev]]].
- right;rewrite Off by lia;lia.
- right;rewrite Off by lia;lia.
- destruct(Y4Y s ev cursor tab keys nodes ord cp size stride Hc Rd Order a B)as[X|X];[left;exact X|right;exact(proj1 X)].
- right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- left;pose proof(Below a Hf);lia.
- right;lia. }
assert(Hbig:YiX s ev P)by exact(YfQx en s ev rec tail hp0 bs tx msg fence first owns tab Fe Rlo Ren H0 Pen Act P136 Apart).
assert(P88:P(ev+n2w 88)%w)by(right;right;right;rewrite Off by lia;lia).
change scratchStart with(w2n Yz)in Lim.
destruct(Yf9u s t ev entry cursor rv P M Fe Hc Lim Band P88 Hbig E Log Run)as(_&Keep).
assert(Kev:forall a,w2n ev<=w2n a ->memory t a=memory s a)by(intros a A;apply Keep;right;right;right;exact A).
assert(Kg:forall k,List.In k YfQr ->FLOOKUP(globals t)k=FLOOKUP(globals s)k)by(intros k I;exact(YfQs s t _ k(proj1 M)I Run)).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Be&_).
 
assert(Al0:YaJ(w2n cursor)(globals s))by(exists cursor;split;[exact Hc|lia]).
destruct(YfAB(w2n cursor)s t _ M Al0 Run Logic.I)as(stop&Hst&Lo1&Hi1).
destruct Own as(l0&data&count&c&L0&Words&Sl&Lp&Pos&Fit&Span&_).
assert(Fls:YF0 s ev l0 cursor(fun _=>False)).
{ exists data,count,c;split;[exact Hc|split;[change scratchStart with(w2n Yz);exact Lim|split;[exact Words|split;[exact Pos|split;[exact Fit|split;[exact Sl|split;[exact Lp|split;[exact Span|intros a[]]]]]]]]]. }
destruct(YfDi s t ev entry l0 cursor rv(fun _=>False)M ltac:(change scratchEnd with 2965299200;lia)E Log L0 Fls Run)as(stop' &Fl' &_&_&Alg&_).
pose proof Fl' as(d' &n' &c' &Hst' &_).
unfold Yo in Hst';rewrite Hst in Hst';injection Hst' as<-.
pose proof(Alg Ac)as Ast.
assert(Grow:forall low,YaJ low(globals s) ->YaJ low(globals t)).
{ intros low(h&Hh&L1&U1);exists stop;split;[exact Hst|unfold Yo in Hc;rewrite Hc in Hh;injection Hh as<-;lia]. }
assert(Kfive:forall pp q,List.In(pp,q)((ev,rec)::tail) ->forall tp,Yj s pp 136=panSem.Word tp ->
memory t(pp+n2w 136)%w=memory s(pp+n2w 136)%w/\forall i,List.In i[32;40;48;80] ->memory t(tp+n2w i)%w=memory s(tp+n2w i)%w).
{ intros pp q I tp T.
destruct I as[Eq|I].
- injection Eq as E1 E2;subst pp q;rewrite P136 in T;injection T as<-.
split;[apply Kev;rewrite Off by lia;lia|].
intros i Ii;apply Keep;left;right;right;left.
rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);cbn in Ii;intuition lia.
- destruct(Ylv _ _ _ _ _ N pp q I)as(Above&Frq).
pose proof(YeK s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_&Oq&_&Rq&_).
rewrite T in Q136;injection Q136 as<-.
pose proof Oq as(Q1&Q2&Q3&Q4&Q5).
pose proof Frq as(_&Roofq&_);change scratchEnd with 2965299200 in Roofq.
split;[apply Kev;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|].
intros i Ii;apply Kev;rewrite Yq by(cbn in Ii;change(dimword 64)with 18446744073709551616;intuition lia);lia. }
split;[intros a[A|A];[apply Keep;right;left;exact A|exact(Kev a A)]|].
split;[split;[|split;[split;[|split]|split]]|].
- apply(YfQq s t ev rec Fe Gap);[intros k I;apply Kg;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];cbn;tauto|intros i I;apply Kev;rewrite Off by lia;lia| |exact Sx].
intros off O;apply Keep;right;left;exists off;split;[exact O|reflexivity].
- exact(YfAL s t ev rec entry cursor rv Act M Fe Hc Lim E Log Run).
- intros pp q I;apply(Ynl s t pp q(Tl pp q I)Dom Grow).
intros a A.
destruct(Ylv _ _ _ _ _ N pp q I)as(Above&Frq).
destruct(YQL s ev rec tail Px)as(hps&Hps).
pose proof(YeK s pp q(Tl pp q I))as(tq0&ok0&on0&oo0&oc0&sz0&st0&Q0&_&Oq0&_&Rq0&_).
pose proof Oq0 as(Q01&Q02&Q03&Q04&Q05).
pose proof Hps as Hq;unfold Yo in Hq,Hc;rewrite Hc in Hq;injection Hq as<-.
destruct(YyB s pp q cursor a(YeK s pp q(Tl pp q I))Frq Hps A)as[X|[X|[->| ->]]].
+destruct(YJo s pp q cursor a(YeK s pp q(Tl pp q I))Frq Hps A X)as(b&len&Rs&Cw).
pose proof(Tl pp q I)as(tq&ok&on&oo&oc&sz&st&Q136&_).
pose proof Pen as(_&TlE&_).
pose proof(TlE pp q I)as(te&ke&ne&oe&ce&se&ste&QE&_).
destruct(Ff pp q(or_intror I)te QE)as(K136&Kh).
apply Keep;right;right;left;right;exists pp,q,b,len;split;[exact I|split;[|exact Cw]].
apply(YBJ en s pp te b len QE K136 Kh Rs).
+apply Kev;lia.
+apply Kev;pose proof Frq as(Fq&Rq' &_);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+apply Kev;pose proof Frq as(Fq&Rq' &_);change(scratchStart<=w2n pp)in Fq;change scratchEnd with 2965299200 in Rq';
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros tb sd T Sd Small pp q b len I Seg a Cw.
assert(Tb:Yj s ev 136=panSem.Word tb)by(unfold Yj in*;rewrite<-(Kev(ev+n2w 136)%w ltac:(rewrite Off by lia;lia));exact T).
rewrite P136 in Tb;injection Tb as<-.
assert(Hdr:forall i,i<88 ->Yj t tab i=Yj s tab i).
{ intros i I0;unfold Yj;apply Keep;left;right;right;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(YfAK s t tab sd a Hdr).
assert(T8:Yj s tab 8=panSem.Word(n2w sd))by(rewrite<-Hdr by lia;exact Sd).
pose proof(YeK s pp q(Tl pp q I))as(tq&ok&on&oo&oc&sz&st&Q136&_).
destruct(Kfive pp q(or_intror I)tq Q136)as(K136&Kh).
exact(Asep tab sd P136 T8 Small pp q b len I(YBJ s t pp tq b len Q136 K136 Kh Seg)a Cw).
- intros b0 c0 B0 C0;apply Plx;unfold Yj in*;[rewrite<-(Kev(ev+n2w 8)%w ltac:(rewrite Off by lia;lia));exact B0|rewrite<-(Kev(ev+n2w 232)%w ltac:(rewrite Off by lia;lia));exact C0].
- unfold Yj in*;rewrite Kev by(rewrite Off by lia;lia);exact L88.
- split;[apply(YiL s t ev);[apply Kg;cbn;tauto|intros i I;unfold Yj;apply Kev;unfold YmJ in I;rewrite Off by lia;lia|exact Bf]|].
split.
+destruct Ba as(hb&fb&sb& (Hb&Fb&Sb) & (A1&A2&A3&A4&A5&A6&A7&A8)).
rewrite Hc in Hb;injection Hb as<-.
exists stop,fb,sb;split;[split;[exact Hst|split;[rewrite Kg by(cbn;tauto);exact Fb|rewrite Kg by(cbn;tauto);exact Sb]]|].
change(w2n Yz)with scratchStart in Hi1;repeat split;try lia;assumption.
+split;[split;[intros a A;rewrite Keep by(right;right;left;left;exact A);exact(Fz a A)|]|].
*intros pp q I tp T;destruct(Ff pp q I tp T)as(K136&Kh).
assert(Ts:Yj s pp 136=panSem.Word tp)by(unfold Yj in*;rewrite K136;exact T).
destruct(Kfive pp q I tp Ts)as(J136&Jh).
split;[rewrite J136;exact K136|intros i Ii;rewrite Jh by exact Ii;exact(Kh i Ii)].
*split;[exact Kg|split;[exact Dom|split;[exact Be|exists stop;split;[exact Hst|split;[exact Ast|lia]]]]].
Qed.
End Q5t.

Module QbCx.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QxK Qzs QT QcH Qan1 Qaf QJ QaS Qan2 Qaa QN Qa2.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).

Import finite_map.
Import QbAJ QaAD QUx Qpr Qax QjD QbU QU.
Definition YfQz:=Eval vm_compute in grow_preparation 16(source_callees log_body).
Definition YfR0:=Ydr YfQz.
Definition YfR1:YbQy:=FEMPTY|+ (strlit "ntopics",One).
Lemma YfR2:
forallb(YaG YfBv YfR0)(functions guestAst)=true/\
scalar_store_scope YfBv YfR0 YfR1 log_body=true.
Proof. vm_compute;split;reflexivity. Qed.

Theorem YfR3 {F}(en st:state 64 F)nt addr rhs:
code en=Yi ->Ya en(strlit "ntopics")nt ->
reached log_body en(Store addr rhs)st ->YfBv(Store addr rhs)=true ->
forall v,eval st rhs=Some v ->exists w,v=ValWord w.
Proof.
intros C Nt R Mark;destruct YfR2 as(Closed&Scopes).
apply(YKg _ _ Closed _ _ Scopes en st addr rhs C);[|exact R|exact Mark].
intros k sh Look;unfold YfR1 in Look;rewrite FLOOKUP_UPDATE in Look.
destruct(decide _)as[E|N];[subst k;injection Look as<-;unfold YIQ,Ya in*;rewrite Nt;reflexivity|discriminate Look].
Qed.



Import QdL.
Import Parameters.
Theorem YfR4 {F}(en st z:state 64 F)nt floor off rhs r:
code en=Yi ->YaJ floor(globals en) ->Ya en(strlit "ntopics")nt ->
lreach log_body en(Store(increment(strlit "log")off)rhs)st ->w2n off<=32 ->
evaluate(Store(increment(strlit "log")off)rhs,st)=(r,z) ->
globals z=globals st/\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory st a.
Proof.
intros C A Nt At Off Run.
assert(Test:YfBv(Store(increment(strlit "log")off)rhs)=true).
{ change((true&& (w2n off<=?32))%bool=true);cbn;apply N.leb_le;exact Off. }
destruct(YfBx en st floor _ C A At Test)as(base&Ptr&_).
pose proof(Ybd st _ base off Ptr)as Read.
destruct(YfBz en st floor off rhs _ C A At Off Read)as(Low&High).
destruct(YLh _ _ st z r _ 8 Read
ltac:(change scratchStart with 2952790016 in High;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Val;destruct(YfR3 en st nt _ _ C Nt(Yac _ _ _ _ At)Test v Val)as(w& ->);cbn;lia)Run)as(G&W).
split;[exact G|intros a Side;apply W;unfold Ylw;lia].
Qed.
End QbCx.

Module QbCy.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QxK Qzs QT QcH Qan1 Qaf QJ QaS Qan2 Qaa QN Qa2.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).

Import QbCx QbAJ QyK Qax QbU.
Definition YfR5(p:prog 64):bool:=YfBv p||match p with
|panLang.Call(Some(None,None))f[Var Local k;_;_]=>bool_decide(f=strlit "memcpy") && (bool_decide(k=strlit "log_address") ||bool_decide(k=strlit "data"))
|panLang.Call(Some(None,None))f[Var Local k;_]=>bool_decide(f=strlit "u256_to_be32") &&bool_decide(k=strlit "t")
|panLang.Call(Some(None,None))f[Var Global k;Var Local l]=>bool_decide(f=strlit "log_append") &&bool_decide(k=strlit "ev") &&bool_decide(l=strlit "log")
|_=>false end.
Definition YfR6:=Ydr(List.map strlit["stack_pop";"extend_memory_cost1";"charge_gas";"alloc";"extend_memory";"require_not_static";"pc_add"]).
Example log_effects_checked:
Yj3 YfR5 YfR6 log_body=true.
Proof. vm_compute;reflexivity. Qed.
Example log_evidence_lexical:
forallb(YaG YfR5 YfR0)(functions guestAst)=true/\
forallb(YaG(fun _=>false)YfR0)(functions guestAst)=true/\excludes_site(fun _=>false)YfR0 log_body=true.
Proof. vm_compute;repeat split;reflexivity. Qed.


Import QQO Qbw QQ QgN QU Qag Qbq Qao.
Import panProps.
Import Parameters.
Theorem YfR7 {F}(en:state 64 F)nt floor(P:state 64 F->Prop):
mapped en ->Ya en(strlit "ntopics")nt ->YaJ floor(globals en) ->
(forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) ->
(forall site f args,YfR6 f=true ->YN site f args ->YcE log_body en P site f args) ->
(forall target f args x r y,YfR5(panLang.Call target f args)=true ->lreach log_body en(panLang.Call target f args)x ->
P x ->evaluate(panLang.Call target f args,x)=(r,y) ->YaW r ->P y) ->
YdW log_body en P log_body.
Proof.
intros M Nt A Same Frame Calls Special.
apply(YAa log_body en P Same YfR6 Calls M YfR5);[|exact log_effects_checked].
intros p Hit x r y At Px Run Flow.
destruct log_evidence_lexical as(Closed&Helpers&Root).
pose proof(YMG _ _ _ _ _ _ Closed Helpers Root(proj1 M)At Hit)as Lex.
destruct p;try discriminate Hit;try solve[eapply Special;eassumption].
change(YfBv(Store e e0) ||false=true)%bool in Hit;rewrite Bool.orb_false_r in Hit.
unfold YfBv in Hit;solve_mark_match Hit;apply andb_true_iff in Hit as(Key&Small).
apply bool_decide_spec in Key;subst;apply N.leb_le in Small.
destruct(YfR4 en x y nt floor _ _ r(proj1 M)A Nt Lex Small Run)as(G&W).
apply(Frame x y G);[exact(proj1(evaluate_invariants _ _ _ _ Run))|exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))|exact W|exact Px].
Qed.
End QbCy.

Module QbCz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem.
Import Ast.
Import Parameters.
Import QdZ QT QU QsE QaT QZ Qel Qaf Qao QJ QN Qa2.

Open Scope N_scope.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Local Opaque evaluate Yi.

Local Definition YfR8(p:prog 64):bool:=
match p with DecCall key One f _ _=>bool_decide(key=strlit "data") &&bool_decide(f=strlit "alloc")|_=>false end.

Definition YfR9:prog 64:=Eval vm_compute in
hd panLang.Skip(collect_sites YfR8 log_body).

Definition YfRA(p:prog 64):bool:=
match p with
|panLang.Call _ f[Var Local key;_;Var Local bytes] =>
bool_decide(f=strlit "memcpy") &&bool_decide(key=strlit "data") &&bool_decide(bytes=strlit "n")
|_=>false end.

Local Definition YfRB:list(exp 64):=
[Var Local(strlit "data");
Op asm.Add[panLang.Load One(Op asm.Add[Var Global(strlit "ev");Const(n2w 24)]);Var Local(strlit "s")];
Var Local(strlit "n")].

Local Example log_data_binding_shape:
exists tail,
YfR9=
DecCall(strlit "data")One(strlit "alloc")[increment(strlit "n")(n2w 8)]
(DecCall(strlit "s")One(strlit "sat_word")[Var Local(strlit "start")]
(Seq(panLang.Call(Some(None,None))(strlit "memcpy")YfRB)tail)) /\
allcalls(strlit "memcpy")tail=[].
Proof. unfold YfR9;eexists;split;[reflexivity|vm_compute;reflexivity]. Qed.

Corollary YfRC:
exists tail,YfR9=
DecCall(strlit "data")One(strlit "alloc")[increment(strlit "n")(n2w 8)]tail.
Proof.
destruct log_data_binding_shape as(tail&Binding&_).
eexists;exact Binding.
Qed.

Local Fixpoint log_data_phase(known:bool)(p:prog 64):bool:=
(negb(YfRA p) ||known) &&
match p with
|Seq a b|If _ a b=>log_data_phase known a&&log_data_phase known b
|While _ b|Dec _ _ _ b=>log_data_phase known b
|DecCall _ _ _ _ b=>log_data_phase(known||YfR8 p)b
|panLang.Call(Some(_,Some(_,(_,handler))))_ _=>log_data_phase known handler
|_=>true
end.

Local Example log_data_phase_checked:
log_data_phase false log_body=true/\
collect_sites YfR8 log_body=[YfR9].
Proof. vm_compute;split;reflexivity. Qed.

Local Lemma YfRD {F}(en site:state 64 F)p:
lreach log_body en p site ->YfR8 p=true ->p=YfR9.
Proof.
intros At Mark.
assert(Found:forall q,List.In q(collect_sites YfR8 p) ->
List.In q(collect_sites YfR8 log_body)).
{ clear Mark;induction At as[|a s b t Prefix IH Edge];[auto|].
intros q InSite;apply IH;destruct Edge;cbn[collect_sites];try solve[apply in_or_app;right;assumption].
all:try solve[apply in_or_app;right;apply in_or_app;auto].
all:destruct(negb _)in InSite;apply in_or_app;right;apply in_or_app;auto. }
assert(I:List.In p(collect_sites YfR8 p)).
{ destruct p;cbn[collect_sites];apply in_or_app;left;rewrite Mark;left;reflexivity. }
specialize(Found p I);rewrite(proj2 log_data_phase_checked)in Found;destruct Found as[<-|[]];reflexivity.
Qed.

Theorem YfRE {F}(en caller:state 64 F)q:
lreach log_body en q caller ->YfRA q=true ->
exists before,lreach log_body en YfR9 before/\lreach YfR9 before q caller.
Proof.
intros At Copy.
assert(Track:exists known,log_data_phase known q=true/\
(known=true ->exists before,lreach log_body en YfR9 before/\
lreach YfR9 before q caller)).
{ clear Copy;induction At as[|p s q t Prefix(known&Check&Prior)Edge].
- exists false;split;[exact(proj1 log_data_phase_checked)|discriminate].
- pose proof Edge as Forward.
assert(Advance:known=true ->exists before,lreach log_body en YfR9 before/\
lreach YfR9 before q t).
{ intro On;destruct(Prior On)as(before&Bind&Path).
exists before;split;[exact Bind|exact(lrs _ _ _ _ _ _ Path Forward)]. }
destruct Edge;cbn[log_data_phase]in Check;apply andb_true_iff in Check as[Watch LocalCheck].
+exists known;exact(conj LocalCheck Advance).
+exists known;exact(conj(proj1(proj1(andb_true_iff _ _)LocalCheck))Advance).
+exists known;exact(conj(proj2(proj1(andb_true_iff _ _)LocalCheck))Advance).
+exists known;apply andb_true_iff in LocalCheck as(L&R).
destruct(negb(bool_decide(w=n2w 0)))in*;[exact(conj L Advance)|exact(conj R Advance)].
+exists known;exact(conj LocalCheck Advance).
+exists known;split;[cbn[log_data_phase];now rewrite Watch,LocalCheck|exact Advance].
+exists known;exact(conj LocalCheck Advance).
+exists(known||YfR8(DecCall key sh f args q));split;[exact LocalCheck|].
intro Which;apply orb_true_iff in Which as[On|Binding].
*exact(Advance On).
*pose proof(YfRD en s _ Prefix Binding)as Exact.
rewrite Exact in Prefix,Forward.
exists s;split;[exact Prefix|exact(lrs _ _ _ _ _ _(lr0 _ _)Forward)]. }
destruct Track as(known&Check&Origin).
destruct q;cbn[log_data_phase]in Check;apply andb_true_iff in Check as[Need _];
rewrite Copy in Need;exact(Origin Need).
Qed.

Import QaeV.
Theorem YfRF {F}(en caller:state 64 F)q args(lower:N):
code en=Yi ->
(forall before,lreach log_body en YfR9 before ->
exists n,Ya before(strlit "n")n/\w2n n<=25000000) ->
(forall before,lreach log_body en YfR9 before ->
exists hp,FLOOKUP(globals before)(strlit "heap_ptr")=Some(ValWord hp) /\lower<=w2n hp<=scratchStart) ->
lreach log_body en q caller ->YfRA q=true ->YN q(strlit "memcpy")args ->
forall dst src size,extra.OPT_MMAP(eval caller)args=Some[ValWord dst;ValWord src;ValWord size] ->lower<=w2n dst/\w2n dst+w2n size<=scratchStart.
Proof.
intros Code Paid Heap At Copy Here.
destruct(YfRE en caller q At Copy)as(before&Bind&Path).
destruct(Paid before Bind)as(n&Bytes&Limit).
pose proof(Heap before Bind)as Ceiling.
pose proof(Yc2 _ _ _ _ Code Bind)as CodeBefore.
destruct log_data_binding_shape as(tail&Clause&Last).
rewrite Clause in Path.
destruct(YmY _ _ _ _ _ _ _ _ Path)
as[(-> &_)|(body&ls&rt&value&last&Enter&Run&_&Route)];[notsite Here|].
pose proof(Ybd before _ _(n2w 8)Bytes)as Read.
pose proof(Yq n 8 ltac:(change(dimword 64)with 18446744073709551616;lia))as Add.
assert(Operands:extra.OPT_MMAP(eval before)[increment(strlit "n")(n2w 8)]=Some[ValWord(n+n2w 8)%w])
by(cbn[extra.OPT_MMAP];now rewrite Read).
destruct(YdPB before last _ body ls rt(n+n2w 8)%w value lower CodeBefore Enter Operands Ceiling Run)
as(dst& -> &Lower&Room).
set(one:=set_var _ _ _)in Route.
assert(KeepN:Ya one(strlit "n")n)by(unfold one,Ya;rewrite YlY by discriminate;exact Bytes).
assert(Own:Ya one(strlit "data")dst)by(unfold one;exact(YsI _ _ _ _)).
destruct(YmY _ _ _ _ _ _ _ _ Route)
as[(-> &_)|(b&loc&sh&v&z&_&_&_&R)];[notsite Here|].
set(ready:=set_var _ _ _)in R.
destruct(lreach_seq _ _ _ _ _ R)as[(-> &_)|[Left|(mid&_&Right)]];[notsite Here| |].
2:{ pose proof(YfB _ _ _ _ _ _ Right Here)as Impossible;now rewrite Last in Impossible. }
apply YGK in Left;destruct Left as(-> & ->).
cbn[YN]in Here;destruct Here as[_ P];subst args.
assert(N:Ya ready(strlit "n")n)by(unfold ready,Ya;rewrite YlY by discriminate;exact KeepN).
assert(Destination:Ya ready(strlit "data")dst)by(unfold ready,Ya;rewrite YlY by discriminate;exact Own).
intros out src size EvalArgs;cbn[YfRB extra.OPT_MMAP]in EvalArgs.
change(eval ready(Var Local(strlit "data")))with(FLOOKUP(locals ready)(strlit "data"))in EvalArgs.
change(eval ready(Var Local(strlit "n")))with(FLOOKUP(locals ready)(strlit "n"))in EvalArgs.
rewrite N,Destination in EvalArgs.
lazymatch type of EvalArgs with context[eval ready ?e]=>destruct(eval ready e)in EvalArgs end;
try discriminate EvalArgs.
injection EvalArgs as<- _<-;rewrite Add in Room;lia.
Qed.
End QbCz.

Module QbD0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import backend_common.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QdU QaZ Qa1T Q15.

Open Scope N_scope.
Local Opaque evaluate.

Definition Y1C(a b:word 64):word 64*word 64:=
let alo:=(a&&n2w 4294967295)%w in let ahi:=word_lsr a 32 in
let blo:=(b&&n2w 4294967295)%w in let bhi:=word_lsr b 32 in
let middle:=word_add_carry(alo*bhi)%w(ahi*blo)%w(n2w 0)in
let low:=word_add_carry(alo*blo)%w(word_lsl(fst middle)32)(n2w 0)in
(fst low,(ahi*bhi+(word_lsr(fst middle)32+(word_lsl(snd middle)32+(snd low+n2w 0))))%w).

Theorem YfRG {F}(s t:state 64 F)a b value:
Ya s(strlit "a")a ->Ya s(strlit "b")b ->
evaluate(Yh guestFn_mul64x64,s)=(Some(panSem.Return value),t) ->
value=panSem.RStruct[ValWord(fst(Y1C a b));ValWord(snd(Y1C a b))].
Proof.
intros A B Run;unfold Yh in Run;cbn[guestFn_mul64x64 body]in Run;unfold Ya in A,B.
repeat lazymatch type of Run with
|evaluate(Dec _ _ _ _,_)=_=>
let Read:=fresh "Read" in let v:=fresh "v" in let u:=fresh "u" in
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Rest&_);
clear Run;rename Rest into Run;YaJO Read A B;injection Read as<-
|evaluate(Seq(Primitive _ _ _)_,_)=_=>
let Args:=fresh "Args" in let vs:=fresh "vs" in let v:=fresh "v" in
destruct(YaJL _ _ _ _ _ _ _ Run)as(vs&v&Args&Op&Rest);
clear Run;rename Rest into Run;YaJO Args A B;injection Args as<-;injection Op as<-
end.
apply YaJD in Run;YaJO Run A B;injection Run as<-;reflexivity.
Qed.

Local Lemma YfRH(a b:word 64):
w2n(fst(word_add_carry a b(n2w 0)))+dimword 64*w2n(snd(word_add_carry a b(n2w 0)))=w2n a+w2n b.
Proof.
pose proof(w2n_lt a)as A;pose proof(w2n_lt b)as B.
unfold word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
rewrite N.add_0_r;destruct(N.leb_spec(dimword 64)(w2n a+w2n b));cbn[fst snd].
- rewrite w2n_n2w,mod_range by lia.
change(w2n(n2w 1:word 64))with 1;lia.
- rewrite w2n_n2w,N.mod_small by lia.
change(w2n(n2w 0:word 64))with 0;lia.
Qed.

Local Lemma YfRI(a:word 64):word_add_carry a(n2w 0)(n2w 0)=(a,n2w 0).
Proof.
unfold word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
change(w2n(n2w 0:word 64))with 0;rewrite !N.add_0_r,n2w_w2n.
destruct(N.leb_spec(dimword 64)(w2n a));[pose proof(w2n_lt a);lia|reflexivity].
Qed.

Local Lemma YfRJ(x:word 64):
w2n(word_lsl x 32)=4294967296*(w2n x mod 4294967296).
Proof.
change(w2n(n2w(w2n x*4294967296):word 64)=4294967296*(w2n x mod 4294967296)).
rewrite w2n_n2w;change(dimword 64)with(4294967296*4294967296).
pose proof(N.div_mod(w2n x)4294967296 ltac:(discriminate))as Split.
pose proof(N.mod_lt(w2n x)4294967296 ltac:(discriminate))as Bound.
replace(w2n x*4294967296)with
(4294967296*(w2n x mod 4294967296)+(w2n x/4294967296)*(4294967296*4294967296))by lia.
rewrite N.Div0.mod_add,N.mod_small by lia;reflexivity.
Qed.

Theorem YfRK(w:word 64):
w2n(fst(Y1C(n2w 8)w))+dimword 64*w2n(snd(Y1C(n2w 8)w))=8*w2n w.
Proof.
set(upper:=word_lsr w 32);set(lower:=(w&&n2w 4294967295)%w).
set(high:=(n2w 8*upper)%w);set(low:=(n2w 8*lower)%w).
assert(U:w2n upper=w2n w/4294967296)by(unfold upper;rewrite w2n_lsr;reflexivity).
assert(L:w2n lower=w2n w mod 4294967296).
{ unfold lower,word_and;change(w2n(n2w 4294967295:word 64))with(N.ones 32);
rewrite N.land_ones,w2n_n2w;change(2^32)with 4294967296.
pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate));change(dimword 64)with 18446744073709551616;
apply N.mod_small;lia. }
assert(W:w2n w=4294967296*w2n upper+w2n lower)by(rewrite U,L;apply N.div_mod;discriminate).
pose proof(w2n_lt w)as Bound;change(dimword 64)with 18446744073709551616 in Bound.
pose proof(N.mod_lt(w2n w)4294967296 ltac:(discriminate))as Residue.
assert(H:w2n high=8*w2n upper).
{ unfold high,word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;
change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity. }
assert(P:w2n low=8*w2n lower).
{ unfold low,word_mul;rewrite w2n_n2w;change(w2n(n2w 8:word 64))with 8;
change(dimword 64)with 18446744073709551616;rewrite N.mod_small by lia;reflexivity. }
unfold Y1C.
change((n2w 8&&n2w 4294967295)%w:word 64)with(n2w 8:word 64).
change(word_lsr(n2w 8:word 64)32)with(n2w 0:word 64).
fold lower upper low high;rewrite !YaJM,YfRI.
cbn[fst snd].
set(last:=word_add_carry low(word_lsl high 32)(n2w 0)).
change(word_lsl(n2w 0:word 64)32)with(n2w 0:word 64).
rewrite(proj1 WORD_ADD_0),(proj2 WORD_ADD_0),(proj2 WORD_ADD_0).
pose proof(YfRH low(word_lsl high 32))as Carry;fold last in Carry.
rewrite YfRJ,P in Carry.
assert(Shift:w2n(word_lsr high 32)=w2n high/4294967296)by(rewrite w2n_lsr;reflexivity).
pose proof(N.div_mod(w2n high)4294967296 ltac:(discriminate))as Parts.
assert(Bit:w2n(snd last)<=1).
{ unfold last,word_add_carry;destruct(decide(n2w 0=n2w 0:>word 64));[|contradiction].
cbn[snd];destruct(_<=? _);[change(1<=1)|change(0<=1)];lia. }
unfold word_add;rewrite w2n_n2w,Shift;change(dimword 64)with 18446744073709551616 in*.
rewrite N.mod_small by lia;lia.
Qed.

Corollary YfRL(w:word 64):
snd(Y1C(n2w 8)w)=n2w 0 ->w2n(fst(Y1C(n2w 8)w))=8*w2n w.
Proof.
intro Zero;pose proof(YfRK w)as Product;rewrite Zero in Product.
change(w2n(n2w 0:word 64))with 0 in Product;now rewrite N.mul_0_r,N.add_0_r in Product.
Qed.
End QbD0.

Module QbD1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qig QU Qak QsK QbD0 Qr1 QrF QN.

Open Scope N_scope.
Local Opaque evaluate Yi.

Local Example add_sat_decl:
FLOOKUP Yi(strlit "add_sat")=
Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)).
Proof. vm_compute;reflexivity. Qed.

Theorem YfRM {F}(s t:state 64 F)bytes initial fee:
code s=Yi ->Ya s(strlit "cost")initial ->
FLOOKUP(locals s)(strlit "dc")=
Some(panSem.RStruct[ValWord(fst(Y1C(n2w 8)bytes));ValWord(snd(Y1C(n2w 8)bytes))]) ->
evaluate(YadZ,s)=(None,t) ->Ya t(strlit "cost")fee ->
w2n fee<=200000000 ->
w2n fee=w2n initial+8*w2n bytes/\w2n bytes<=25000000.
Proof.
intros Code Initial Dc Run Final Limit.
set(low:=fst(Y1C(n2w 8)bytes))in*;set(high:=snd(Y1C(n2w 8)bytes))in*.
rewrite evaluate_eqn in Run;cbn[YadZ evaluate_body]in Run.
lazymatch type of Run with context[eval s ?g] =>
assert(Test:eval s g=Some(ValWord(if bool_decide(high=n2w 0)then n2w 0 else n2w 1)))
end.
{ cbn[eval];rewrite Dc.
change(Some(ValWord(if negb(bool_decide(high=n2w 0))then n2w 1 else n2w 0):panSem.v 64)=
Some(ValWord(if bool_decide(high=n2w 0)then n2w 0 else n2w 1):panSem.v 64));
destruct(bool_decide(high=n2w 0));reflexivity. }
rewrite Test in Run;destruct(bool_decide(high=n2w 0))eqn:High.
2:{ change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-|discriminate Run].
unfold Ya in Final;cbn[set_kvar set_var set_locals locals]in Final.
rewrite FLOOKUP_UPDATE in Final;destruct(decide(strlit "cost"=strlit "cost"));[|contradiction].
injection Final as<-;change(18446744073709551615<=200000000)in Limit;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run.
cbn iota in Run.
destruct(YaMX _ _ _ _ _ Run)as(vs&body&ls&sh&value&mid&Args&Lookup&Add&Loc).
cbn[extra.OPT_MMAP]in Args.
assert(Arg:eval s(RField 0(Var Local(strlit "dc")))=Some(ValWord low))by(cbn[eval];rewrite Dc;reflexivity).
change(eval s(Var Local(strlit "cost")))with(FLOOKUP(locals s)(strlit "cost"))in Args.
rewrite Initial,Arg in Args;injection Args as<-.
unfold Ya in Final;rewrite Loc,FLOOKUP_UPDATE in Final.
destruct(decide(strlit "cost"=strlit "cost"));[|contradiction].
injection Final as ->.
unfold lookup_code in Lookup;rewrite Code,add_sat_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- _|discriminate Lookup].
assert(Start:Ya(set_locals(FEMPTY|+ (strlit "a",ValWord initial) |+ (strlit "b",ValWord low))
(dec_clock s))(strlit "a")initial).
{ unfold Ya;cbn[set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
assert(Finite:ValWord fee<>ValWord YjY).
{ intros Eq;injection Eq as ->;change(18446744073709551615<=200000000)in Limit;lia. }
destruct(Y9T _ mid initial low(ValWord fee)Start eq_refl Add Finite)
as(sum&Same&Exact).
injection Same as<-.
apply bool_decide_spec in High.
pose proof(YfRL bytes High)as Data.
unfold low in Exact;rewrite Data in Exact;lia.
Qed.
End QbD1.

Module QbD2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Q8V Qbg QdZ Qm6 QY QT QU Qhw Qap Qak QcH QsK QbD1 QbD0 QQ Qbn Qel QbD Qag Qaf Qao QJ Qbo QN Qa2 Qc0.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Definition YfRN:prog 64:=
panLang.Call(Some(None,None))(strlit "charge_gas")[Var Local(strlit "cost")].

Local Example log_charging_decl:
FLOOKUP Yi(strlit "charge_gas")=
Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)).
Proof. vm_compute;reflexivity. Qed.

Local Lemma YfRO {F}(s t:state 64 F)root q args:
allcalls(strlit "alloc")root=[] ->lreach root s q t ->YN q(strlit "alloc")args ->False.
Proof.
intros Absent At Here;pose proof(YfB _ _ _ _ _ _ At Here)as Present;now rewrite Absent in Present.
Qed.

Local Lemma YfRP {F}(s t:state 64 F):
code s=Yi ->evaluate(YadZ,s)=(None,t) ->
Yy t=Yy s.
Proof.
intros Code Run;rewrite evaluate_eqn in Run;cbn[YadZ evaluate_body]in Run.
destruct(eval s _)as[[[test]| |]|]in Run;try discriminate Run.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(is_valid_value _ _ _ _)in Run;[injection Run as<-;reflexivity|discriminate Run].
- destruct(Yc1 s t(Some(strlit "cost"))(strlit "add_sat")_ Run)
as(body&ls&rt&value&last&Enter&Add&Frame&_).
destruct(YBi s last(strlit "add_sat")_ body ls rt _ ltac:(vm_compute;reflexivity)Code Enter Add)
as(Memory&Globals).
pose proof(f_equal(@Yy F)Frame)as Same.
change(Yy t=Yy last)in Same.
unfold Yy in*;now rewrite Same,Memory,Globals.
Qed.

Theorem YfRQ {F}(en caller:state 64 F)q args ev gas n:
mapped en ->YH ev ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
Yj en ev 64=panSem.Word gas ->w2n gas<=200000000 ->
Ya en(strlit "n")n ->
FLOOKUP(locals en)(strlit "dc")=
Some(panSem.RStruct[ValWord(fst(Y1C(n2w 8)n));ValWord(snd(Y1C(n2w 8)n))]) ->
lreach(Yada Yadb)en q caller ->YN q(strlit "alloc")args ->
Ya caller(strlit "n")n/\w2n n<=25000000.
Proof.
intros Map Record Ev Gas Bound NBytes Dc At Here.
unfold Yada in At.
destruct(YmY _ _ _ _ _ _ _ _ At)
as[(-> &_)|(b1&ls1&rt1&val&z1&Enter1&Add&Shape&Tail)];[notsite Here|].
destruct(Ye9 val Shape)as(initial& ->).
pose proof(YBi en z1(strlit "add_sat")_ b1 ls1 rt1 _ ltac:(vm_compute;reflexivity)
(proj1 Map)Enter1 Add)as(Mem1&Globals1).
set(beg:=set_var(strlit "cost")(ValWord initial)(set_locals(locals en)z1))in Tail.
destruct(lreach_seq _ _ _ _ _ Tail)as[(-> &_)|[During|(priced&Dynamic&AfterFee)]].
{ contradiction. }
{ exact(False_rect _(YfRO _ _ YadZ q args eq_refl During Here)). }
assert(CodeBeg:code beg=Yi).
{ unfold beg;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Add);exact(proj1 Map). }
pose proof(YfRP beg priced CodeBeg Dynamic)as Keep.
assert(PriceCode:code priced=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Dynamic);exact CodeBeg).
assert(PriceMap:mapped priced).
{ assert(MapBeg:mapped beg)by exact(YQ _ _ _ _ Add Map).
exact(YQ _ _ _ _ Dynamic MapBeg). }
change(lreach(Seq YfRN Yadb)priced q caller)in AfterFee.
destruct(lreach_seq _ _ _ _ _ AfterFee)as[(-> &_)|[During|(paid&Pay&AfterPay)]].
{ contradiction. }
{ exact(False_rect _(YfRO _ _ YfRN q args eq_refl During Here)). }
destruct(call_none _ _ _ _ Pay)as(body&ls&rt&value&last&Enter&Charge& ->).
destruct(Ydh priced(strlit "charge_gas")[Var Local(strlit "cost")]
body ls rt _ _ _ 0%nat(strlit "amount")(Var Local(strlit "cost"))PriceCode Enter
log_charging_decl eq_refl eq_refl)as(fee& -> &LocalCost&Amount).
set(ready:=set_locals ls(dec_clock priced))in*.
assert(Active:FLOOKUP(globals ready)(strlit "ev")=Some(ValWord ev)).
{ change(FLOOKUP(globals priced)(strlit "ev")=Some(ValWord ev)).
rewrite(f_equal snd Keep:globals priced=globals beg);unfold beg;cbn[globals set_var set_locals];now rewrite Globals1. }
assert(Reading:eval ready(Yba(strlit "ev")64)=Some(ValWord gas)).
{ apply(YeI ready ev 64 gas Active).
- exact(Ycf ready ev 64 PriceMap Record ltac:(lia)eq_refl).
- unfold Yj,ready;cbn[memory set_locals dec_clock set_clock].
rewrite(f_equal fst Keep:memory priced=memory beg);unfold beg;cbn[memory set_var set_locals];now rewrite Mem1. }
destruct(Y2w ready last ev gas fee value Active Amount Reading Charge)as(gas_after&_&Debit).
assert(BegCost:Ya beg(strlit "cost")initial)by(unfold beg;exact(YsI _ _ _ _)).
assert(BegProduct:FLOOKUP(locals beg)(strlit "dc")=
Some(panSem.RStruct[ValWord(fst(Y1C(n2w 8)n));ValWord(snd(Y1C(n2w 8)n))])).
{ unfold beg;rewrite YlY by discriminate;exact Dc. }
split.
- unfold Ya in*.
rewrite(YiH(strlit "n")Yadb _ q caller ltac:(vm_compute;reflexivity)AfterPay).
change(FLOOKUP(locals priced)(strlit "n")=Some(ValWord n)).
pose proof(YeG(strlit "n")(YadZ,beg)ltac:(vm_compute;reflexivity)None priced Dynamic
(or_introl eq_refl))as Preserved.
cbn[snd]in Preserved;rewrite Preserved;unfold beg;rewrite YlY by discriminate;exact NBytes.
- exact(proj2(YfRM beg priced n initial fee CodeBeg BegCost BegProduct Dynamic LocalCost ltac:(lia))).
Qed.
End QbD2.

Module QbD3.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbg QdZ QY QT QU Qap Qak QbD2 QsK QbD0 QQ Qel QbD Qaf Qao QJ QN Qa2 Qa1T.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).

Local Definition YfRR {F}(s:state 64 F)ev gas:Prop:=
mapped s/\FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) /\Yj s ev 64=panSem.Word gas.

Local Lemma YfRS {F}(s z:state 64 F)ev gas sp k value body ls rt:
YfRR s ev gas ->YH ev ->Yj s ev 16=panSem.Word sp ->
QJ.entry_call s(strlit "stack_pop")[]body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
let next:=set_var k value(set_locals(locals s)z)in
YfRR next ev gas/\Yj next ev 16=panSem.Word(sp-n2w 1)%w.
Proof.
intros(Map&Ev&Gas)Record Stack Enter Run next.
destruct(YdOM s z ev sp body ls rt value Map Record Ev Stack Enter Run)as(Globals&Cells&SP).
split;[|exact SP].
split;[exact(YQ _ _ _ _ Run Map)|split;[cbn[next set_var set_locals globals];now rewrite Globals|]].
unfold Yj,next;cbn[memory set_var set_locals];rewrite Cells.
- exact Gas.
- intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq.
Qed.

Local Lemma YfRT {F}(s z:state 64 F)ev gas k value f args body ls rt:
YfRR s ev gas ->arithmetic_reader 5 f=true ->QJ.entry_call s f args body ls rt ->
evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return value),z) ->
YfRR(set_var k value(set_locals(locals s)z))ev gas.
Proof.
intros(Map&Ev&Gas)Check Enter Run.
destruct(YBi s z f args body ls rt _ Check(proj1 Map)Enter Run)as(Mem&Globals).
split;[exact(YQ _ _ _ _ Run Map)|split].
- cbn[globals set_var set_locals];now rewrite Globals.
- unfold Yj;cbn[memory set_var set_locals];now rewrite Mem.
Qed.

Theorem YfRU {F}(en caller:state 64 F)q args ev gas sp:
mapped en ->YH ev ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->
Yj en ev 16=panSem.Word sp ->Yj en ev 64=panSem.Word gas ->w2n gas<=200000000 ->
lreach log_body en q caller ->YN q(strlit "alloc")args ->
exists n,Ya caller(strlit "n")n/\w2n n<=25000000.
Proof.
intros Map Record Ev SP Gas Bound At Here.
pose proof(conj Map(conj Ev Gas):YfRR en ev gas)as Frame.
cbn[Yh guestFn_op_log body]in At.
destruct(YmY _ _ _ _ _ _ _ _ At)
as[(-> &_)|(b1&ls1&rt1&v1&z1&Enter1&Run1&_&Route1)];[notsite Here|].
destruct(YfRS en z1 ev gas sp(strlit "start")v1 b1 ls1 rt1
Frame Record SP Enter1 Run1)as(F1&SP1).
set(s1:=set_var _ _ _)in Route1,F1,SP1.
destruct(YmY _ _ _ _ _ _ _ _ Route1)
as[(-> &_)|(b2&ls2&rt2&v2&z2&Enter2&Run2&_&Route2)];[notsite Here|].
destruct(YfRS s1 z2 ev gas _(strlit "size")v2 b2 ls2 rt2
F1 Record SP1 Enter2 Run2)as(F2&_).
set(s2:=set_var _ _ _)in Route2,F2.
destruct(lreach_seq _ _ _ _ _ Route2)as[(-> &_)|[Guard|(s3&Guard&Route3)]];[notsite Here| |].
{ pose proof(YfB _ _ _ _ _ _ Guard Here)as Impossible;vm_compute in Impossible;contradiction. }
pose proof(YdON _ _ _ s2 s3 Guard)as ->.
destruct(YmY _ _ _ _ _ _ _ _ Route3)
as[(-> &_)|(b3&ls3&rt3&v3&z3&Enter3&Run3&Sh3&Route4)];[notsite Here|].
destruct(Ye9 v3 Sh3)as(n& ->).
pose proof(YfRT s2 z3 ev gas(strlit "n")(ValWord n)(strlit "sat_word")_ b3 ls3 rt3
F2 ltac:(vm_compute;reflexivity)Enter3 Run3)as F3.
set(s4:=set_var _ _ _)in Route4,F3.
destruct(YmY _ _ _ _ _ _ _ _ Route4)
as[(-> &_)|(b4&ls4&rt4&v4&z4&Enter4&Run4&_&Route5)];[notsite Here|].
pose proof(YfRT s4 z4 ev gas(strlit "x")v4(strlit "extend_memory_cost1")_ b4 ls4 rt4
F3 ltac:(vm_compute;reflexivity)Enter4 Run4)as F4.
set(s5:=set_var _ _ _)in Route5,F4.
assert(N5:Ya s5(strlit "n")n).
{ unfold s5,Ya;rewrite YlY by discriminate;unfold s4;exact(YsI _ _ _ _). }
destruct(YmY _ _ _ _ _ _ _ _ Route5)
as[(-> &_)|(b5&ls5&rt5&v5&z5&Enter5&Run5&Shape5&FeeRoute)];[notsite Here|].
pose proof(YfRT s5 z5 ev gas(strlit "dc")v5(strlit "mul64x64")_ b5 ls5 rt5
F4 ltac:(vm_compute;reflexivity)Enter5 Run5)as F5.
destruct(YpX s5 _ _ b5 ls5 rt5 _ _ _[ValWord(n2w 8:word 64);ValWord n]
(proj1(proj1 F4))YaJP Enter5 ltac:(cbn[extra.OPT_MMAP eval];rewrite N5;reflexivity))
as(-> & ->).
lazymatch type of Run5 with evaluate(_,?state)=_=>set(entry:=state)in Run5 end.
assert(Eight:Ya entry(strlit "a")(n2w 8)).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(Bytes:Ya entry(strlit "b")n).
{ unfold entry,Ya;cbn[set_locals locals ZIP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
pose proof(YfRG entry z5(n2w 8)n v5 Eight Bytes Run5)as ->.
set(s6:=set_var _ _ _)in FeeRoute,F5.
assert(N6:Ya s6(strlit "n")n)by(unfold s6,Ya;rewrite YlY by discriminate;exact N5).
destruct F5 as(Map6&Ev6&Gas6).
exists n.
refine(YfRQ s6 caller q args ev gas n Map6 Record Ev6 Gas6 Bound N6
_ FeeRoute Here).
unfold s6;exact(YsI _ _ _ _).
Qed.
End QbD3.

Module QbD4.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QxK Qzs QT QcH Qan1 Qaf QJ QaS Qan2 Qaa QN Qa2.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Import Qax QcG Qcs Ql3 QbN Qft QfO Qao Qdn QbAJ QbCz QQ QbD3 QtA Qap QaF QY Qae QU Qan2 QqL.
Import Parameters.
Theorem YfRV {F}(en caller:state 64 F)q args ev gas height floor:
mapped en ->YH ev ->YF en ev ->Yj en ev 16=Word height ->Yj en ev 64=Word gas ->
w2n gas<=200000000 ->YaJ floor(globals en) ->
lreach log_body en q caller ->YfRA q=true ->YN q(strlit "memcpy")args ->
forall dst src n,extra.OPT_MMAP(eval caller)args=Some[ValWord dst;ValWord src;ValWord n] ->
floor<=w2n dst/\w2n dst+w2n n<=scratchStart.
Proof.
intros M Fr Ev H G Gas Floor At Site Here;apply(YfRF en caller q args floor(proj1 M));try assumption.
- intros before Bind;destruct YfRC as(tail&E).
refine(YfRU en before YfR9 _ ev gas height M Fr Ev H G Gas Bind _);rewrite E;split;reflexivity.
- intros before Bind;apply(YfBt en before floor _(proj1 M)Floor(Yac _ _ _ _ Bind)).
destruct YfRC as(tail& ->);reflexivity.
Qed.



Import QdZ.
Theorem YfRW {F}(en caller:state 64 F)args ev gas height floor addr:
mapped en ->YH ev ->YF en ev ->Yj en ev 16=Word height ->Yj en ev 64=Word gas ->
w2n gas<=200000000 ->YaJ floor(globals en) ->
lreach log_body en(panLang.Call(Some(None,None))(strlit "memcpy")args)caller ->
w2n addr+8<=floor \/scratchStart<=w2n addr ->YdOF caller args addr.
Proof.
intros M Fr Ev H G Gas Floor At Side dst src n Args.
pose proof(YfB _ _ _ _ _ _ At(conj eq_refl eq_refl))as Sites.

assert(Window:floor<=w2n dst/\w2n dst+w2n n<=scratchStart).
{ cbv[log_body Yh guestFn_op_log allcalls]in Sites;cbn in Sites.
destruct Sites as[<-|[<-|[]]].
- exact(YfC0 en caller floor _ dst src n(proj1 M)Floor At Args).
- exact(YfRV en caller _ _ ev gas height floor M Fr Ev H G Gas Floor At eq_refl(conj eq_refl eq_refl)dst src n Args). }
change scratchStart with 2952790016 in*;change(dimword 64)with 18446744073709551616;lia.
Qed.
End QbD4.

Module QbD5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QaA QcW Qbp QQ ProtectedGlobal QbX Qad Qaa.
Import QdB Qf4 Qkr QkD QdL QY QZ Qhz QeF Qe2 Qbw Qao Qbh Qa8 Qab Qaf Qeo QeZ QbF QaJ Qlu QaE Qat Qbq Qj7 Qd4.
Import Qui Qgl QjR QkW QkF QbU Qbu Qa3 QiV Qkf QpU Qda Que RunInvCont Qon Qum Qh2 Qtb.
Import SiteEm QrI Qsq Qiq Qkh QkS Qmr Qax Qdv Qs1 PlacedSites QmC QoO HandlerFam3 QqS QsG Qah Qrw CoreSites2 Qsi QsV Qnf QqJ Qox QhY Qsy Qss Qe8 QaU Qae Qav Qaw QbJ QcH Qbx QqL Qa2 Qs4 QoS QnL Qr1 Qak Qii QeV QhL Qbg QsQ QsM Qhw Qr5 Qam Qag Qrc Qig QeY QrF QsU Qc0 Qbn QlI Qa6 Qel QnA Qoo Qki Qti Ql4 QhP Qbc Qs8 QsE Qs0 QmZ CoreSites3.
Import alignment.
Import lemmas.
Import list.
Import alist.
Local Opaque Yi guestAst evaluate dispatcher.
Import QbAJ QtA QaS Qan2.
Theorem YfRX {F}(en caller z:state 64 F)q args body ls rt r nt floor:
code en=Yi ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YaJ floor(globals en) ->
lreach(Yh guestFn_op_log)en q caller ->YN q(strlit "u256_to_be32")args ->
entry_call caller(strlit "u256_to_be32")args body ls rt ->evaluate(body,set_locals ls(dec_clock caller))=(Some(panSem.Return r),z) ->
globals z=globals caller/\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory caller a.
Proof.
intros C Ln Nt Floor R Here En Run.
assert(HA:forall y sh args tl(s:state 64 F),lreach(Yh guestFn_op_log)en(DecCall y sh(strlit "alloc")args tl)s ->
exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\floor<=w2n hp<=scratchStart).
{ intros y sh es tl s At;exact(YfBt en s floor _ C Floor(Yac _ _ _ _ At)eq_refl). }
assert(Cu:code caller=Yi)by exact(Yc2 _ _ _ _ C R).
assert(Du:FLOOKUP Yi(strlit "u256_to_be32")=Some([(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],(Yh guestFn_u256_to_be32,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_);unfold lookup_code in L;rewrite Cu,Du in L.
destruct(_&&_)%bool eqn:Acc in L;[injection L as<- <- <-|discriminate L].
apply andb_true_iff in Acc as(_&Shapes);apply bool_decide_spec in Shapes.
inversion Shapes as[|p1 v1 ps1 vs1 Sh1 Tail];subst.
inversion Tail as[|p2 v2 ps2 vs2 Sh2 Tail2];subst;inversion Tail2;subst.
destruct v2 as[[o]|fs|nm fs];cbn in Sh2;try discriminate Sh2.
pose proof(YdPJ en caller q args nt floor C Ln Nt HA R Here v1 o Av)as Bo.
assert(Ce:code(set_locals(FEMPTY|++ZIP(MAP fst[(strlit "a",Comb[One;One;One;One]);(strlit "out",One)],[v1;ValWord o]))(dec_clock caller))=Yi)by exact Cu.
change scratchStart with 2952790016 in Bo.
destruct(YdP4 _ z o r Ce ltac:(unfold Ya;cbn[set_locals locals ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity)
ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(G&W).
split;[exact G|intros a Side;apply W;change scratchStart with 2952790016 in Side;lia].
Qed.
End QbD5.

Module QbD6.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QxK Qzs QT QcH Qan1 Qaf QJ QaS Qan2 Qaa QN Qa2.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).

Import QbCx QbAJ QyK Qax QbU.

Import QbCy QbD4 QbD5 Qbq Qhw Qay Qo2 Qaj7 Qbu QqL QdI QU QQ Qap QaF QY Qao Qam.
Import Parameters.
Definition YfRY f:=List.In f[strlit "memcpy";strlit "u256_to_be32";strlit "log_append"].
Lemma YfRZ {F}(x z:state 64 F)f args r:
code x=Yi ->YfRY f ->evaluate(panLang.Call(Some(None,None))f args,x)=(r,z) ->YaW r ->
exists body ls rt v y,QJ.entry_call x f args body ls rt/\evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return v),y) /\z=set_locals(locals x)y.
Proof.
intros C Names Run Flow.
assert(Safe:primitive_evm_safe_callee 6 f=true).
{ destruct Names as[<-|[<-|[<-|[]]]];vm_compute;reflexivity. }
assert(Normal:normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso.
exact(Yke _(YjP 6) (panLang.Call(Some(None,None))f args)Safe x z ex C Run). }
destruct(YbC _ _ _ _ _ Run Normal)as(_&_&_&_&_&_&_&_&_& -> &_).
exact(call_none _ _ _ _ Run).
Qed.

Theorem YfRa {F}(en x z:state 64 F)args ev gas height floor r:
mapped en ->YH ev ->YF en ev ->Yj en ev 16=Word height ->Yj en ev 64=Word gas ->
w2n gas<=200000000 ->YaJ floor(globals en) ->
lreach log_body en(panLang.Call(Some(None,None))(strlit "memcpy")args)x ->
evaluate(panLang.Call(Some(None,None))(strlit "memcpy")args,x)=(r,z) ->YaW r ->
globals z=globals x/\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros M Fr Ev H G Gas Floor At Run Flow;pose proof(Yc2 _ _ _ _(proj1 M)At)as C.
destruct(YfRZ x z _ _ r C(or_introl eq_refl)Run Flow)as(body&ls&rt&v&y&En&Copy& ->).
pose proof En as(vs&Args&Found&_).
pose proof(Yai _ _ _ _ _ _ _ _ _ C YdOE Found)as ->.
split;[exact(YNx(set_locals ls(dec_clock x))y _ C Copy)|intros a Side].
pose proof(YfRW en x args ev gas height floor a M Fr Ev H G Gas Floor At Side)as Avoid.
exact(Qbu.YgR _(set_locals ls(dec_clock x))a C(YdOG x args _ ls rt a C En Avoid)
(_,set_locals ls(dec_clock x))(reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _ C En)_ y Copy).
Qed.


Theorem YfRb {F}(en x z:state 64 F)args nt floor r:
code en=Yi ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YaJ floor(globals en) ->
lreach log_body en(panLang.Call(Some(None,None))(strlit "u256_to_be32")args)x ->
evaluate(panLang.Call(Some(None,None))(strlit "u256_to_be32")args,x)=(r,z) ->YaW r ->
globals z=globals x/\forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory z a=memory x a.
Proof.
intros C Nt Bound Floor At Run Flow.
destruct(YfRZ x z _ _ r(Yc2 _ _ _ _ C At) (or_intror(or_introl eq_refl))Run Flow)
as(body&ls&rt&v&y&En&Write& ->).
exact(YfRX en x y _ args body ls rt v nt floor C Nt Bound Floor At(conj eq_refl eq_refl)En Write).
Qed.
End QbD6.

Module QbD7.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QxK Qzs QT QcH Qan1 Qaf QJ QaS Qan2 Qaa QN Qa2.

Open Scope N_scope.
Local Opaque evaluate Yi.
Local Abbreviation log_body:=(Yh guestFn_op_log).

Import QbCx QbAJ QyK Qax QbU.

Import QbCy QbD6 QQ Qap QaF QY Qao Qbw Qag Qbq QU.
Import panProps.
Import Parameters.
Lemma YfRc target f args:YfR5(panLang.Call target f args)=true ->
target=Some(None,None) /\ YfRY f.
Proof.
destruct target as[[dest hand]|];try discriminate;destruct dest;try discriminate;destruct hand;try discriminate.
intro Hit;split;[reflexivity|];unfold YfR5 in Hit;cbn[YfBv]in Hit;rewrite Bool.orb_false_l in Hit.
unfold YfRY;cbn[List.In].
repeat match type of Hit with context[match ?v with _=>_ end]=>destruct v;try discriminate Hit end;
repeat rewrite andb_true_iff in Hit;repeat rewrite bool_decide_spec in Hit;intuition congruence.
Qed.
End QbD7.

Module Q50.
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

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qaa.
Import Qf4 Qak QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat Qbq QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9 Qqx QtM QEo Qoy QdB Qkf Qeo QxW QV9 QcZ Qav Qk4 QZ Qag QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QRN QN2 QfN QiP QoN QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad Qae Qa3 QDa QGK QdL Qb3 Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 QgA QwG QkM Q5f QeN Qkm.

Open Scope N_scope.

Import Qu1 QVx QeN QfN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

Import QR3 QEo QkM QwG QPM Qet Qbw QoN QEk QbCv Q0Z Qyx.
Local Opaque Yi guestAst evaluate.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx.
Import Qiw Qd8 Qav QbM QRN Qet QwG QPM QoN QfN QbD7 QbCy.
Local Opaque Yi guestAst evaluate.

 
Definition YfRd {F}(en:state 64 F)hp0 bs tx msg owns ev rec tail l(x:state 64 F):=
xinv ev rec tail l x/\Yad x ev/\Y8 x/\YfQk en x hp0 bs tx msg owns((ev,rec)::tail) /\
FLOOKUP(globals x)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\FLOOKUP(globals x)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\
memaddrs x=memaddrs en/\be x=be en/\exists h,Yo x h/\aligned 3 h/\w2n hp0<=w2n h<=w2n Yz.

Lemma YfRe {F}(en x y:state 64 F)root stack hp0 bs tx msg owns ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->
Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
YfRd en hp0 bs tx msg owns ev rec tail l x ->YfRd en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros N Eq D B(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh).
pose proof(f_equal fst Eq:memory y=memory x)as Mem;pose proof(f_equal snd Eq:globals y=globals x)as G.
split;[exact(Yhg x y root stack ev rec tail l N Eq D Lx)|].
split;[exact(Yen x y ev Eq Bf)|].
split;[unfold Y8,YaL in*;rewrite G;exact Ba|].
split;[exact(YfQm en x y hp0 bs tx msg owns _ Mem Fz)|].
rewrite G,D,B;unfold Yo;rewrite G;exact(conj Kb(conj Kt(conj Dx(conj Bx(ex_intro _ h(conj Hh(conj Ah Sh))))))).
Qed.

 
Lemma YfRf {F}(en x y:state 64 F)root stack hp0 bs tx msg fence first owns ev rec tail l:
nested_frames root stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yo en hp0 ->
Yt5 en ev rec tail ->
globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->(forall a,w2n a+8<=w2n hp0 \/scratchStart<=w2n a ->memory y a=memory x a) ->
YfRd en hp0 bs tx msg owns ev rec tail l x ->YfRd en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros N Ren H0 Pen G D B Keep(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
assert(Fr:forall p r,List.In(p,r)((ev,rec)::tail) ->YH p/\Yct en p r).
{ pose proof Pen as(ActE&TlE&_).
intros p r[E|I];[injection E as<- <-;exact(conj Fe ActE)|split;[exact(proj2(Ylv _ _ _ _ _ N p r I))|exact(TlE p r I)]]. }
split;[exact(YfQo en x y root stack ev rec tail l hp0 N H0 Pen(proj2 Fz)G D Keep Lx)|].
split;[|split;[|split;[exact(frozen_frame en x y hp0 bs tx msg fence first owns _ Ren H0 Fr Keep Fz)|]]].
- exact(proj1(YfQp x y ev Fe G(fun a A=>Keep a(or_intror A))Bf Ba)).
- exact(proj2(YfQp x y ev Fe G(fun a A=>Keep a(or_intror A))Bf Ba)).
- rewrite G,D,B;unfold Yo;rewrite G;exact(conj Kb(conj Kt(conj Dx(conj Bx(ex_intro _ h(conj Hh(conj Ah Sh))))))).
Qed.


Import Qa3 QbU QEo QCd Qo2 Qae QbJ Qaw Qjd Qel Qbg Qbw QQ.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.

Definition YfRg:=map strlit["heap_ptr";"bs";"ts"].
Lemma YfRh {F}(x t:state 64 F)f args p ls rt r:
(forall key,List.In key YfRg ->preserves_key key 8 f=true) ->panSem.code x=Yi ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,t) ->
forall key,List.In key YfRg ->FLOOKUP(globals t)key=FLOOKUP(globals x)key.
Proof.
intros K C(vs&_&L&_)E key In;rewrite C in L.
exact(Ybx key 8 f(K key In)vs p ls rt L(set_locals ls(dec_clock x))t r C E).
Qed.

 
Lemma YfRi {F} root(start en:state 64 F)rootf stack ev rec tail l hp0 bs tx msg owns:
mapped start ->nested_frames rootf stack((ev,rec)::tail) ->
forall site args,YN site(strlit "alloc")args ->
YcE root start(YfRd en hp0 bs tx msg owns ev rec tail l)site(strlit "alloc")args.
Proof.
intros M N site args Here x p ls rt r t At(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct(YfQi root start ev M site args Here x p ls rt r t At(conj Bf Ba)Enter Body Fl)as(Bft&Bat).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfQN _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Look)as(bytes& -> &Arg& ->).
destruct(YdT(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&Orig&Room&Limit&_&Mem&G).
change(FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord h1))in Orig.
unfold Yo in Hh;rewrite Hh in Orig;injection Orig as<-.
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[contradiction Nk;exact(eq_sym E)|reflexivity]. }
assert(Gq:FLOOKUP(globals t)(strlit "heap_ptr")=Some(ValWord(Yab h bytes))).
{ rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
pose proof(Room(proj2 Sh))as Up.
assert(Grow:forall low,YaJ low(globals x) ->YaJ low(globals t)).
{ intros low(h2&H2&L2&U2);rewrite Hh in H2;injection H2 as<-;exists(Yab h bytes);split;[exact Gq|lia]. }
split;[exact(YfQe x t rootf stack ev rec tail l N Mem Dom Gk Grow Lx)|].
split;[exact Bft|split;[exact Bat|split;[exact(YfQm en x t hp0 bs tx msg owns _ Mem Fz)|]]].
rewrite !Gk by(intro E;discriminate E).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists(Yab h bytes);split;[exact Gq|split;[exact(Ylo h bytes)|lia]].
Qed.

 
Lemma log_calls {F}(start en:state 64 F)rootf stack ev rec tail l hp0 bs tx msg fence first owns:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->
nested_frames rootf stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yo en hp0 ->
forall site f args,YfR6 f=true ->YN site f args ->
YcE(Yh guestFn_op_log)en(YfRd en hp0 bs tx msg owns ev rec tail l)site f args.
Proof.
intros Cs Root M N Ren H0 site f args B Here.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
apply Ymc in B;cbn in B.
assert(Stack:(f=strlit "stack_pop" \/f=strlit "charge_gas" \/f=strlit "pc_add") ->
YcE(Yh guestFn_op_log)en(YfRd en hp0 bs tx msg owns ev rec tail l)site f args).
{ intros Name x p ls rt r t At(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh)Enter Body Fl.
assert(Se:YcH f=true)by(destruct Name as[->|[->| ->]];reflexivity).
destruct(YfQl _ en en rootf stack ev rec tail l hp0 bs tx msg fence first owns M N Ren H0 site f args Se Here x p ls rt r t At(conj Lx Fz)Enter Body Fl)as(Lt&Fzt).
destruct(Yvs _ en ev rec M Fe site f args Name Here x p ls rt r t At(conj(proj1 Lx)(conj Bf Ba))Enter Body Fl)as(_&Bft&Bat).
destruct(YDi _ en x ev rec M Fe site f args Se Here x p ls rt r t At(conj(proj1(proj1 Lx))(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Body Fl)as(_&Keys&_).
assert(Kin:forall k,List.In k[strlit "heap_ptr";strlit "bs";strlit "ts"] ->List.In k YP5)
by(intros kk I;destruct I as[<-|[<-|[<-|[]]]];cbv[YP5 YdAI Yiy YlS];cbn;auto 12).
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
split;[exact Lt|split;[exact Bft|split;[exact Bat|split;[exact Fzt|]]]].
rewrite(Keys _(Kin _(or_intror(or_introl eq_refl)))),(Keys _(Kin _(or_intror(or_intror(or_introl eq_refl))))).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists h;split;[unfold Yo in*;rewrite(Keys _(Kin _(or_introl eq_refl)));exact Hh|exact(conj Ah Sh)]. }
assert(Same:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->
YfRd en hp0 bs tx msg owns ev rec tail l x ->YfRd en hp0 bs tx msg owns ev rec tail l y)
by(intros x y E D Be;exact(YfRe en x y rootf stack hp0 bs tx msg owns ev rec tail l N E D Be)).
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- exact(Stack(or_introl eq_refl)).
- exact(reader_invocation _ en _ _ YfQf Same M site args Here).
- exact(Stack(or_intror(or_introl eq_refl))).
- exact(YfRi _ en en rootf stack ev rec tail l hp0 bs tx msg owns M N site args Here).
- intros x p ls rt r t At(Lx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh)Enter Body Fl.
destruct(YfQn start en en _ rootf stack ev rec tail l hp0 bs tx msg fence first owns Cs Root M N Ren H0 site args Here
x p ls rt r t At(conj(conj Lx Fz)(conj Bf Ba))Enter Body Fl)as((Lt&Fzt) &Bft&Bat).
pose proof(path_mapped _ _ _ _ M At)as Mx.
assert(KK:forall key,List.In key YfRg ->preserves_key key 8(strlit "extend_memory")=true)
by(intros key I;destruct I as[<-|[<-|[<-|[]]]];vm_compute;reflexivity).
pose proof(YfRh x t _ args p ls rt r KK(proj1 Mx)Enter Body)as Keys.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Be&_).
split;[exact Lt|split;[exact Bft|split;[exact Bat|split;[exact Fzt|]]]].
rewrite(Keys _(or_intror(or_introl eq_refl))),(Keys _(or_intror(or_intror(or_introl eq_refl)))).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs t=memaddrs en);rewrite Dom;exact Dx|split;[change(be t=be en);rewrite Be;exact Bx|]]]].
exists h;split;[unfold Yo in*;rewrite(Keys _(or_introl eq_refl));exact Hh|exact(conj Ah Sh)].
- exact(reader_invocation _ en _ _ YfQg Same M site args Here).
- exact(Stack(or_intror(or_intror eq_refl))).
Qed.


Import QbD6 QbCx QbAJ QyK Qay Qhw Qm6 Qa2 Qbq Qag.
Local Opaque Yi guestAst evaluate.

Lemma YfRj target args:YfR5(panLang.Call target(strlit "log_append")args)=true ->
args=[Var Global(strlit "ev");Var Local(strlit "log")].
Proof.
destruct target as[[dest hand]|];try discriminate;destruct dest;try discriminate;destruct hand;try discriminate.
intro Hit;unfold YfR5 in Hit;cbn[YfBv]in Hit;rewrite Bool.orb_false_l in Hit.
repeat match type of Hit with context[match ?v with _=>_ end]=>destruct v;try discriminate Hit end;
repeat rewrite andb_true_iff in Hit;repeat rewrite bool_decide_spec in Hit;intuition congruence.
Qed.

 
Theorem YfRk {F}(en:state 64 F)nt floor ev gas height(P:state 64 F->Prop):
mapped en ->Ya en(strlit "ntopics")nt ->w2n nt<=4 ->YaJ floor(globals en) ->
YH ev ->YF en ev ->Yj en ev 16=Word height ->Yj en ev 64=Word gas ->w2n gas<=200000000 ->
(forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y) ->
(forall x y,globals y=globals x ->memaddrs y=memaddrs x ->be y=be x ->
(forall a,w2n a+8<=floor \/scratchStart<=w2n a ->memory y a=memory x a) ->P x ->P y) ->
(forall site f args,YfR6 f=true ->YN site f args ->YcE(Yh guestFn_op_log)en P site f args) ->
(forall x r y,lreach(Yh guestFn_op_log)en(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])x ->
P x ->evaluate(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")],x)=(r,y) ->YaW r ->P y) ->
YdW(Yh guestFn_op_log)en P(Yh guestFn_op_log).
Proof.
intros M Nt Bound Alloc Fr Ev H G Gas Same Frame Calls Append.
refine(YfR7 en nt floor P M Nt Alloc Same Frame Calls _).
intros target f args x r y Mark At Px Run Flow;destruct(YfRc _ _ _ Mark)as(-> &Names).
destruct Names as[<-|[<-|[<-|[]]]].
- destruct(YfRa en x y args ev gas height floor r M Fr Ev H G Gas Alloc At Run Flow)as(Keys&Words).
exact(Frame x y Keys(proj1(evaluate_invariants _ _ _ _ Run)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words Px).
- destruct(YfRb en x y args nt floor r(proj1 M)Nt Bound Alloc At Run Flow)as(Keys&Words).
exact(Frame x y Keys(proj1(evaluate_invariants _ _ _ _ Run)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))Words Px).
- pose proof(YfRj _ _ Mark)as ->.
exact(Append x r y At Px Run Flow).
Qed.

Lemma YfRl:FLOOKUP Yi(strlit "log_append")=Some([(strlit "e",One);(strlit "log",One)],(Yh guestFn_log_append,One)).
Proof. vm_compute;reflexivity. Qed.

 
Lemma YfRm {F}(en x y:state 64 F)root stack ev rec tail l hp0 bs tx msg fence first owns r:
mapped en ->nested_frames root stack((ev,rec)::tail) ->Y7 en bs tx msg fence first owns ->Yo en hp0 ->
Yt5 en ev rec tail ->
lreach(Yh guestFn_op_log)en(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])x ->
YfRd en hp0 bs tx msg owns ev rec tail l x ->YfQu en x ev hp0 bs tx msg owns tail ->
evaluate(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")],x)=(r,y) ->YaW r ->
YfRd en hp0 bs tx msg owns ev rec tail l y.
Proof.
intros M N Ren H0 Pen R Lx Ap E Fl.
pose proof Lx as(Xx&Bf&Ba&Fz&Kb&Kt&Dx&Bx&h&Hh&Ah&Sh).
assert(Cx:panSem.code x=Yi)by exact(Yc2 _ _ _ _(proj1 M)R).
assert(Mx:mapped x)by(split;[exact Cx|rewrite Dx;exact(proj2 M)]).
destruct r as[rr|].
- exfalso.
assert(Normal:normal_or_return(Some rr)).
{ destruct rr as[| | | |rv|tag ex|evt];try contradiction;try exact Logic.I.
change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 6)(panLang.Call(Some(None,None))(strlit "log_append")[Var Global(strlit "ev");Var Local(strlit "log")])
ltac:(vm_compute;reflexivity)x y _ Cx E). }
destruct(YbC _ _ _ _ _ E Normal)as(_&_&_&_&_&_&_&_&_&Er&_);discriminate Er.
- destruct(call_none _ _ x y E)as(b&ls&rt&v&z&Enter&Body& ->).
destruct(Ydh x(strlit "log_append")_ b ls rt _ _ _ 0%nat(strlit "e")(Var Global(strlit "ev"))Cx Enter YfRl eq_refl eq_refl)as(w& -> &Ew&He).
destruct(Ydh x(strlit "log_append")_ _ ls rt _ _ _ 1%nat(strlit "log")(Var Local(strlit "log"))Cx Enter YfRl eq_refl eq_refl)as(lg&_&_&Hl).
pose proof Xx as(((Ev&_) &_) &_).
change(FLOOKUP(globals x)(strlit "ev")=Some(ValWord w))in Ew;unfold YF in Ev;rewrite Ev in Ew;injection Ew as<-.
destruct(YfQy en(set_locals ls(dec_clock x))z root stack ev rec tail l hp0 bs tx msg fence first owns lg h v
N Ren H0 Pen Mx He Hl Hh(proj1 Sh)(proj2 Sh)Ah Xx Bf Ba Fz Ap Body)as(_&Xz&Bfz&Baz&Fzz&Kz&Dz&Bez&stop&Hst&Ast&Sst).
assert(Lz:YfRd en hp0 bs tx msg owns ev rec tail l z).
{ split;[exact Xz|split;[exact Bfz|split;[exact Baz|split;[exact Fzz|]]]].
rewrite(Kz(strlit "bs")ltac:(cbn;tauto)),(Kz(strlit "ts")ltac:(cbn;tauto)).
split;[exact Kb|split;[exact Kt|split;[change(memaddrs z=memaddrs en);rewrite Dz;exact Dx|split;[change(be z=be en);rewrite Bez;exact Bx|]]]].
exists stop;split;[exact Hst|split;[exact Ast|lia]]. }
exact(YfRe en z _ root stack hp0 bs tx msg owns ev rec tail l N eq_refl eq_refl eq_refl Lz).
Qed.


 
Lemma YfRn {F}(en:state 64 F)hp0 bs tx msg fence first owns ev rec tail l:
xinv ev rec tail l en ->Yad en ev ->Y8 en ->Y7 en bs tx msg fence first owns ->Yo en hp0 ->
YfRd en hp0 bs tx msg owns ev rec tail l en.
Proof.
intros Lx Bf Ba Ren H0.
pose proof Ren as(h&_&_&_&H&Ah&Hi&_).
unfold Yo in H0,H;rewrite H0 in H;injection H as<-.
split;[exact Lx|split;[exact Bf|split;[exact Ba|split;[split;[intros;reflexivity|intros p r I tab T;split;[reflexivity|intros;reflexivity]]|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|exists hp0;split;[exact H0|split;[exact Ah|lia]]]]]].
Qed.

 
End Q50.

Module QbD8.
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

Import QcZ Q4S Q5j Qjc Qbf Qad QaCn Qae QeX Qlw Q59 Qgv Qbc QaG QaK Qak QU Qay Qap QdI QiZ QaH Qaq QY QzA Qa6 QZ Qn8 QaZ QaD QN QT QB7 Qmy QQ Qb9U QgP Qej.
Import Parameters SourceSemantics.
Import Qnv Ql6 QaDr Qm4 QdM Qa0 QaMy.

Import QaDs QNA QaCO QaAk QRq Q5e Q5s QayL QuW Qw4 Qb9P QxG Qbf QLe QdM QQ Qec QaCG QaC3 QLY QIH Qwd QN0 Qac Qb9V QQM Qoe Quy Qb9T Q1A QVT QlA QaS Q58 QcN QzA Q59 QyE Qku QOI Qab QJA Qyy QKS.
Import SourceAllocation.
Import QAw Qb9s QWH Qb9v Q68 Q1A QbA6 Qkm QfN QoN QbP Qaq Qib QzA QN2 QbY Qba QsJ QEk QDa QGK QiP QHT QdL Qb3 Qcg Qd4 Qqm QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qaa.
Import Qf4 Qak QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 Qab QhL QeY Qaf QeZ QbF QaJ Qlu QaE Qat Qbq QkW QiV Qnr QlJ QdH QQC QSo QdX QUU QU7 QVb QA5 Qi8 Qjv Qqi Qba Qd9 Qqx QtM QEo Qoy QdB Qkf Qeo QxW QV9 QcZ Qav Qk4 QZ Qag QVu QIu QpC QPs QI8 QaG QaK Qbn Qc0 QwY QoQ Qj7 Qmw Qae6 QSp Qro QAC QSy QRN QN2 QfN QiP QoN QbP QsJ Qaq Qkr QBl Qad4 QGi QaS Qad Qae Qa3 QDa QGK QdL Qb3 Qcg Qd4 Qqm Qgl QkD QpU QaU QeV QjR QaF Qgy Qd3 QgA QwG QkM Q5f QeN Qkm.

Open Scope N_scope.

Import Qu1 QVx QeN QfN QaR Qbd QaW QaA Qbb QaI Qd5 Qbj.
Local Opaque Yi guestAst evaluate.
Local Opaque Yi guestAst evaluate.

Import QR3 QEo QkM QwG QPM Qet Qbw QoN QEk QbCv Q0Z Qyx.
Local Opaque Yi guestAst evaluate.

Import QbCw ProtectedGlobal Q5t QbCv Q0Z Qyx Q50.
Import Qiw Qd8 Qav QRN Qet QwG QPM QoN QfN QbD7 QbCy Qa3 QbU QEo QCd Qo2 Qae QbJ Qaw Qjd Qel Qbg Qbw QQ QbD6 QbCx QbAJ QyK Qay Qhw Qm6 Qa2 Qbq Qag QJs Qj8 QgA Qh7 Qqx Qfb Qx6 Qi7 QDe QlH Qh2 QZ QbM QeF Qab Qaa QD8 Qng QUX QtM Qb3.
Import SourceSemantics.
Local Opaque Yi guestAst evaluate.

 






 
Lemma YfRo {F}(start en:state 64 F)rootf stack ev rec tail:
panSem.code start=Yi ->reached QG.entry_call start(Yh guestFn_op_log)en ->mapped en ->
nested_frames rootf stack((ev,rec)::tail) ->
forall site f args,YfR6 f=true ->YN site f args ->
YcE(Yh guestFn_op_log)en(fun x=>Yay x ev rec/\Yad x ev/\Y8 x/\Yeb en x ev rec)site f args.
Proof.
intros Cs Root M N site f args B Here x p ls rt r t At(Sx&Bf&Ba&Ox)Enter Body Fl.
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply Ymc in B;cbn in B.
assert(ByMem:memory t=memory x ->globals t=globals x ->Yay t ev rec/\Yad t ev/\Y8 t/\Yeb en t ev rec).
{ intros Mt Gt;assert(D:Yy t=Yy x)by(unfold Yy;rewrite Mt,Gt;reflexivity).
split;[exact(Yer x t ev rec D Sx)|split;[exact(Yen x t ev D Bf)|split;[unfold Y8,YaL in*;rewrite Gt;exact Ba|]]].
intros a A;rewrite Mt;exact(Ox a A). }
destruct B as[E|[E|[E|[E|[E|[E|[E|[]]]]]]]];subst f.
- destruct(Yvs _ en ev rec M Fe site _ args(or_introl eq_refl)Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St&Bft&Bat).
destruct(Yj7 _ en en ev rec site(strlit "stack_pop")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_&Ot).
exact(conj St(conj Bft(conj Bat Ot))).
- destruct(YBi x t _ args p ls rt r YfQf(proj1 Mx)Enter Body)as(Mt&Gt);exact(ByMem Mt Gt).
- destruct(Yvs _ en ev rec M Fe site _ args(or_intror(or_introl eq_refl))Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St&Bft&Bat).
destruct(Yj7 _ en en ev rec site(strlit "charge_gas")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_&Ot).
exact(conj St(conj Bft(conj Bat Ot))).
- destruct(YfQi _ en ev M site args Here x p ls rt r t At(conj Bf Ba)Enter Body Fl)as(Bft&Bat).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Safe:primitive_evm_safe_callee 6(strlit "alloc")=true)by(vm_compute;reflexivity).
exact(YfQN _ _ _ _ _ x t ex Safe(proj1 Mx)Enter Body). }
pose proof Enter as(vs&_&Look&_);rewrite(proj1 Mx)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Yew Look)as(bytes& -> &Arg& ->).
destruct(YdT(set_locals ls(dec_clock x))t bytes rv(proj1 Mx)Arg Body)as(h1&_&_&_&_&Mem&G).
assert(Gk:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k Nk;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[Eq|_];[contradiction Nk;exact(eq_sym Eq)|reflexivity]. }
split;[|split;[exact Bft|split;[exact Bat|intros a A;rewrite Mem;exact(Ox a A)]]].
apply(YfQq x t ev rec Fe Gap);[intros k I;apply Gk;destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];intro Eq;discriminate Eq|intros i _;rewrite Mem;reflexivity|intros off _;rewrite Mem;reflexivity|exact Sx].
- set(u:=set_locals ls(dec_clock x))in*.
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yc9,One)))by(vm_compute;reflexivity).
pose proof Enter as(vs&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
assert(Hit:reached QG.entry_call start Yc9 u).
{ eapply reached_child;[exact(Yn _ _ _ _ _ _ Root At)|];destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
assert(Mu:mapped u)by exact Mx.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yke _(YjP 4)Yc9 ltac:(vm_compute;reflexivity)u t _(proj1 Mx)Body). }
destruct(YrP start u Cs Hit)as(amount&Arg&Small).
destruct(Ypm u t ev rec amount rv Mu Fe Gap Ba Bf Sx Arg Small Body)as(Sz&Bz&Az&_&Hz&_).
split;[exact Sz|split;[exact Bz|split;[exact Az|]]].
intros a A;rewrite(Hz a);[exact(Ox a A)|..].
+destruct A as([(off&L& ->)|Hi] &_);[rewrite Yq by(change(dimword 64)with 18446744073709551616;pose proof Fe as(_&Rf&_);change scratchEnd with 2965299200 in Rf;lia);lia|pose proof(YcD x ev rec Sx);lia].
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro E;destruct A as([(off&L& ->)|Hi] &_);apply(f_equal(@w2n 64))in E;pose proof Fe as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf;change(scratchStart<=w2n ev)in Pf;
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- destruct(YBi x t _ args p ls rt r YfQg(proj1 Mx)Enter Body)as(Mt&Gt);exact(ByMem Mt Gt).
- destruct(Yvs _ en ev rec M Fe site _ args(or_intror(or_intror eq_refl))Here x p ls rt r t At(conj Sx(conj Bf Ba))Enter Body Fl)as(St&Bft&Bat).
destruct(Yj7 _ en en ev rec site(strlit "pc_add")args M Fe Gap eq_refl Here x p ls rt r t At(conj Sx Ox)Enter Body Fl)as(_&Ot).
exact(conj St(conj Bft(conj Bat Ot))).
Qed.

 
End QbD8.

Module QbD9.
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
Import QsK.
Definition YfRp:prog 64:=Seq
(Call(Some(None,None)) (strlit "op_log") [Op Sub[Var Local(strlit "op");Const(n2w 160)]])
(panLang.Return(Const(n2w 0))).
Lemma YfRq(op:N) :160<=op<=164 ->
exists n,Ygc(n2w op)dispatcher=Some(n,Some YfRp).
Proof.
intros Range;assert(op=160 \/op=161 \/op=162 \/op=163 \/op=164)by lia.
destruct H as[->|[->|[->|[->| ->]]]];eexists;vm_compute;reflexivity.
Qed.
End QbD9.

Module QbDA.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU QbU Qa3 Qbu Qbm QdQ Qi3 QaO Qap QZ QY QaF Qjq Qep QaL QaJ QaX QJ Qac.
Open Scope N_scope.
Import Parameters.
Import QkF QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qf4 Qak QeV QjR Qkr QkD QdL QY QZ Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo Qkf QeZ QbF QaJ Qlu QaE Qat Qbq Qag Qj7 QkW Qd4 QiV.
Local Opaque Yi guestAst evaluate dispatcher.
Import QBo QdH Qad5 QdX Qcg Qgw Q8H Qsg QD8 QbD9 QDS QJ Qao.
Local Abbreviation log_body:=(Yh guestFn_op_log).
Theorem YfRr {F}(s t:state 64 F) (op:N)r(P:state 64 F->Prop):
(forall x y,Yl y=Yl x ->P x ->P y) ->
160<=op<=164 ->Ya s(strlit "op")(n2w op) ->mapped s ->
(forall en z out,reached dispatcher s log_body en ->Yl en=Yl s ->
Ya en(strlit "ntopics")(n2w(op-160)) ->evaluate(log_body,en)=(out,z) ->Yaf out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Frame Range Op M Body Run Flow;destruct(YfRq op Range)as(cost&Route).
pose proof(YFy _ _ _ _ _ _ _ Route Op(reached_root dispatcher s))as Leaf.
destruct(Yk4 _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
set(args:=([panLang.Op asm.Sub[Var Local(strlit "op");panLang.Const(n2w 160)]]:list(exp 64))).
set(topics:=(n2w op-n2w 160:word 64)%w).
assert(Tval:w2n topics=op-160).
{ unfold topics;rewrite word_sub_w2n;[rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);reflexivity|].
apply WORD_LS;change(160<=w2n(n2w op:word 64));rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(A:extra.OPT_MMAP(eval s)args=Some[ValWord topics])by(unfold args;cbn[eval extra.OPT_MMAP];rewrite Op;reflexivity).
set(ls:=(FEMPTY|+ (strlit "ntopics",ValWord topics)) :fmap mlstring(panSem.v 64)).
assert(Look:lookup_code Yi(strlit "op_log")[ValWord topics]=Some(log_body,(ls,One))).
{ assert(Fn:FLOOKUP Yi(strlit "op_log")=Some([(strlit "ntopics",One)],(log_body,One)))by(vm_compute;reflexivity).
unfold lookup_code;rewrite Fn;assert(B:bool_decide(list.LIST_REL(fun vs:mlstring*shape=>eq(snd vs) ∘ shape_of) [(strlit "ntopics",One)] [ValWord topics])=true)by(apply bool_decide_spec;constructor;[reflexivity|constructor]);rewrite B;reflexivity. }
change(evaluate(Seq(panLang.Call(Some(None,None))(strlit "op_log")args)(panLang.Return(panLang.Const(n2w 0))),s)=(r,t))in Run.
rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body]in Run.
rewrite A,(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
set(en:=set_locals ls(dec_clock s))in*.
assert(Inside:reached dispatcher s log_body en).
{ eapply reached_child;[eapply reached_child;[exact Leaf|apply seq_left_run]|eapply called_run;exists[ValWord topics];split;[exact A|split;[rewrite(proj1 M);exact Look|exact Tick]]]. }
assert(Nt:Ya en(strlit "ntopics")(n2w(op-160)))by(rewrite<-Tval,n2w_w2n;reflexivity).
destruct(evaluate(log_body,en))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body en u _ Inside eq_refl Nt Inner Logic.I)].
- injection Run as<- <-;eapply(Frame u);[reflexivity|exact(Body en u _ Inside eq_refl Nt Inner Flow)].
Qed.
End QbDA.

Module QbDB.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf Qbu.
Open Scope N_scope.
Import QN QJ Qaf Qbu.
Open Scope N_scope.
Import QcH Qdv QoO.
Open Scope N_scope.
 
Import Qe8.
 
Fixpoint evm_caught(allow:funname->bool)(p:prog 64):bool:=match p with
|Raise e _=>negb(bool_decide(e=evm_tag))
|Dec _ _ _ b|While _ b=>evm_caught allow b
|DecCall _ _ f _ b=>allow f&&evm_caught allow b
|Seq a b|If _ a b=>evm_caught allow a&&evm_caught allow b
|Call c f _=>match c with Some(_,Some(label,(_,b)))=>(allow f||bool_decide(label=evm_tag)) &&evm_caught allow b|_=>allow f end
|_=>true end.
End QbDB.

Module Q8R.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxw QRM QQz QGX QMu Q0K QPh QEz Qbw Qbq QaU QaF QbF QU QN QT QJ Qaf Qab QQ Qoy QdB Qah QaC QkU QY QaJ ProtectedGlobal QP1 QoA QcR Qao QaA Qar QbU Qhz Qnf QlW QbI Qbg Qad Qae QaH Qac Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QP6 Qb5C Q94 QOX QaO QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz Qak QcX QaN Qag QbDB Qe8 Qax Qah Qdv Qci QhB QcR Q0K QJ.
 
Lemma reached_first_step {F} root(start:state 64 F)q u:reached root start q u ->
(q=root/\u=start) \/exists p1 s1,child_run root start p1 s1/\reached p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply reached_root].
- exists p1,s1;split;[exact S1|exact(reached_child _ _ _ _ _ _ R1 Step)].
Qed.
Fixpoint exc_target(mark:prog 64->bool)(p:prog 64):option(prog 64):=
if mark p then Some p else match p with
|Dec _ _ _ b=>exc_target mark b
|Seq a b=>if evm_caught YeH a then exc_target mark b else None
|_=>None end.










Definition YfRs(p:prog 64):bool:=match p with Seq(Assign Global k _)_=>bool_decide(k=strlit "ev")|_=>false end.
Definition YfRt:=match exc_target YfRs(Yh guestFn_finish_child)with Some(Seq _(Seq _ t))=>t|_=>panLang.Skip end.
Definition parent_load:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 8)]).
Definition YfRu:=Seq(Assign Global(strlit "ev")(Var Local(strlit "parent")))(Seq(Assign Global(strlit "cur_cont")parent_load)YfRt).


Definition tail_names:=Eval vm_compute in call_closure 5000[] (Qci.callees YfRt).




Local Opaque evaluate Yi guestAst.
End Q8R.

Module Q5R.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import QU Q2U Qeg.
Open Scope N_scope.


Import QaP.
 
Definition dst_ok key(d:option(varkind*varname)):bool:=match d with Some(Local,name)=>negb(bool_decide(key=name))|_=>true end.
Fixpoint framed_h key(p:prog 64):bool:=
match p with
|Assign Local name _=>negb(bool_decide(key=name))
|Dec _ _ _ b|DecCall _ _ _ _ b|While _ b=>framed_h key b
|Seq a b|If _ a b=>framed_h key a&&framed_h key b
|Call(Some(d,None))_ _=>dst_ok key d
|Call(Some(d,Some(_,(var,h))))_ _=>dst_ok key d&&negb(bool_decide(key=var)) &&framed_h key h
|panLang.Return _|Raise _ _|panLang.Skip|Store _ _|Assign Global _ _=>true
|_=>false end.
Lemma YfRv {F} key d(s t:state 64 F)rv:dst_ok key d=true ->
FLOOKUP(locals(match d with Some(rk,rt)=>set_kvar rk rt rv(set_locals(locals s)t)|None=>set_locals(locals s)t end))key=FLOOKUP(locals s)key.
Proof.
intros D;destruct d as[[[]name]|];cbn[dst_ok]in D;cbn[set_kvar set_var set_locals set_global locals];try reflexivity.
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in D;discriminate D|reflexivity].
Qed.
Lemma YfRw {F} key:forall p,framed_h key p=true ->@Ya7Q F key p.
Proof.
fix IH 1;intros p C.
destruct p as[|x sh e p|vk x e|x pop es|ea eb|ea eb|ea eb|p1 p2|e p1 p2|e p| | |o f l|x sh f l p|ffi a1 a2 a3 a4|eid e|e|op vk x e|op ea eb| |a1 a2];
cbn[framed_h]in C;try discriminate C;try solve[apply Ya7R;exact(IH p C)].
all:intros st t r E ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- injection E as<- <-;reflexivity.
- destruct(eval st e)as[val|];[|injection E as<- <-;contradiction];destruct(bool_decide _);[|injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[res u]eqn:B;injection E as<- <-.
eapply(Ya7S key x st u);[exact(IH p C _ _ _ B ok)|].
intros D;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(eval st e);[|injection E as<- <-;contradiction];destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction].
injection E as<- <-;destruct vk;[|reflexivity];cbn[set_kvar set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[->|];[rewrite(proj2(bool_decide_spec _)eq_refl)in C;discriminate C|reflexivity].
- destruct(eval st ea)as[[[w]|xs|nm xs]|],(eval st eb);try solve[injection E as<- <-;contradiction].
destruct(mem_stores _ _ _ _);injection E as<- <-;reflexivity.
- apply Bool.andb_true_iff in C as[A B];destruct(evaluate(p1,st))as[[res|]u]eqn:U.
+injection E as<- <-;exact(IH p1 A _ _ _ U ok).
+rewrite(IH p2 B _ _ _ E ok);exact(IH p1 A _ _ _ U Logic.I).
- apply Bool.andb_true_iff in C as[A B];destruct(eval st e)as[[[w]|xs|nm xs]|];try solve[injection E as<- <-;contradiction].
destruct(negb _);[exact(IH p1 A _ _ _ E ok)|exact(IH p2 B _ _ _ E ok)].
- destruct o as[[d h]|];[|discriminate C].
destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
assert(Dk:dst_ok key d=true)by(destruct h as[[eid'[evar hp]]|];[apply Bool.andb_true_iff in C as[C _];apply Bool.andb_true_iff in C as[C _];exact C|exact C]).
destruct(evaluate(b,_))as[[res|]u];[destruct res|];try solve[injection E as<- <-;contradiction].
+destruct(negb _);[injection E as<- <-;contradiction|].
destruct d as[[rk rt]|].
*destruct(is_valid_value _ _ _ _);[|injection E as<- <-;contradiction];injection E as<- <-.
exact(YfRv key(Some(rk,rt))st u v Dk).
*injection E as<- <-;exact(YfRv key None st u v Dk).
+destruct h as[[eid'[evar hp]]|];[|injection E as<- <-;contradiction].
apply Bool.andb_true_iff in C as[C Ch];apply Bool.andb_true_iff in C as[_ Cv].
destruct(bool_decide(m=eid'));[|injection E as<- <-;contradiction].
destruct(FLOOKUP(eshapes st)m);[|injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction].
rewrite(IH hp Ch _ _ _ E ok);cbn[set_var set_locals locals].
rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst;rewrite(proj2(bool_decide_spec _)eq_refl)in Cv;discriminate Cv|reflexivity].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;contradiction];destruct(lookup_code _ _ _)as[[b[ls sh0]]|];[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]z];[destruct res|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o u]eqn:U;injection E as<- <-.
eapply(Ya7S key x st u);[exact(IH p C _ _ _ U ok)|].
intros D;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
- destruct(FLOOKUP _ _),(eval st e);try solve[injection E as<- <-;contradiction];destruct(_&&_)%bool;injection E as<- <-;contradiction.
- destruct(eval st e);[destruct(_<=?_)|];injection E as<- <-;contradiction.
Qed.
End Q5R.

Module Q6n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxw QRM QQz QGX QMu Q0K QPh QEz Qbw Qbq QaU QaF QbF QU QN QT QJ Qaf Qab QQ Qoy QdB Qah QaC QkU QY QaJ ProtectedGlobal QP1 QoA QcR Qao QaA Qar QbU Qhz Qnf QlW QbI Qbg Qad Qae QaH Qac Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QP6 Qb5C Q94 QOX QaO QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz Qak QcX QaN Qag QbDB Qe8 Qax Qah Qdv Qci QhB QcR Q0K QJ.
 
Import Qaa Q8R Qpt QjB QaP Q5R QzP.
Import lemmas.
 
Fixpoint decl_names(n:nat)(p:prog 64):list mlstring:=match n,p with S n',Dec k _ _ b=>k::decl_names n' b|_,_=>[]end.
Fixpoint unmarked_decls(mark:prog 64->bool)(n:nat)(p:prog 64):bool:=match n,p with
|O,_=>true|S n',Dec _ _ _ b=>negb(mark p) &&unmarked_decls mark n' b|S _,_=>false end.


Lemma YUg {F} mark target(w s:state 64 F)k sh e b:caller_path mark target w(Dec k sh e b)s ->mark(Dec k sh e b)=false ->
exists v,eval s e=Some v/\caller_path mark target w b(set_var k v s).
Proof. intros P Mk;inversion P as[Mt|k' sh' e' b' s' v Mf Ev Sh P'| |];subst;[congruence|eauto]. Qed.


Lemma hw_same {F}(s:state 64 F)k r:Ya(set_var k(ValWord r)s)k r.
Proof. unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Lemma YfRx {F}(s:state 64 F)k k2 v:bool_decide(k2=k)=false ->FLOOKUP(locals(set_var k2 v s))k=FLOOKUP(locals s)k.
Proof.
intros N;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate N.
Qed.
Definition YfRy:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 0)]).
Definition YfRz:exp 64:=panLang.Load One(Op asm.Add[Var Local(strlit "rec");Const(n2w 16)]).
Example body_head:Yh guestFn_finish_child=
Dec(strlit "rec")One(Var Global(strlit "cur_cont"))(Dec(strlit "child")One(Var Global(strlit "ev"))
(Dec(strlit "parent")One YfRy(Dec(strlit "kind")One YfRz(Qpt.drop_declarations 4(Yh guestFn_finish_child))))).
Proof. vm_compute;reflexivity. Qed.
Example body_rest:Qpt.drop_declarations 7(Qpt.drop_declarations 4(Yh guestFn_finish_child))=Seq Ycr YfRu/\
unmarked_decls YfRs 7(Qpt.drop_declarations 4(Yh guestFn_finish_child))=true/\
existsb(fun x=>bool_decide(x=strlit "parent"))(decl_names 7(Qpt.drop_declarations 4(Yh guestFn_finish_child)))=false/\
existsb(fun x=>bool_decide(x=strlit "rec"))(decl_names 7(Qpt.drop_declarations 4(Yh guestFn_finish_child)))=false/\
YfRs(Seq Ycr YfRu)=false/\YfRs YfRu=true/\
framed_h(strlit "parent")Ycr=true/\framed_h(strlit "rec")Ycr=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.

 


Lemma YfS0 {F} mark target(w s:state 64 F)k sh e b:caller_path mark target w(Dec k sh e b)s ->mark(Dec k sh e b)=false ->
exists v,eval s e=Some v/\sh=shape_of v/\caller_path mark target w b(set_var k v s).
Proof. intros P Mk;inversion P as[Mt|k' sh' e' b' s' v Mf Ev Sh P'| |];subst;[congruence|eauto]. Qed.
Lemma YfS1 {F}(s:state 64 F)k v:FLOOKUP(locals(set_var k v s))k=Some v.
Proof. cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Definition create_branch:=match Ycr with If _ a _=>a|q=>q end.
Example creation_shape:Ycr=If(Cmp asm.Equal(Var Local(strlit "kind"))(Const(n2w 2)))create_branch panLang.Skip/\
existsb(fun x=>bool_decide(x=strlit "kind"))(decl_names 7(Qpt.drop_declarations 4(Yh guestFn_finish_child)))=false/\
existsb(fun x=>bool_decide(x=strlit "child"))(decl_names 7(Qpt.drop_declarations 4(Yh guestFn_finish_child)))=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfS2 {F}(s mid:state 64 F)v:FLOOKUP(locals s)(strlit "kind")=Some v ->v<>ValWord(n2w 2) ->
evaluate(Ycr,s)=(None,mid) ->mid=s.
Proof.
intros Lk Ne E;destruct creation_shape as(Sh&_&_);rewrite Sh in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Lk in E.
destruct v as[[w]|xs|nm xs];cbn in E;try discriminate E.
destruct(bool_decide(w=n2w 2))eqn:Cw.
- exfalso;apply Ne;apply bool_decide_spec in Cw;now subst.
- assert(Z:bool_decide((n2w 0:word 64)=n2w 0)=true)by(apply bool_decide_spec;reflexivity).
rewrite Z in E;cbn[negb]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;now injection E as<-.
Qed.
End Q6n.

Module QAA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qxw QRM QQz QGX QMu Q0K QPh QEz Qbw Qbq QaU QaF QbF QU QN QT QJ Qaf Qab QQ Qoy QdB Qah QaC QkU QY QaJ ProtectedGlobal QP1 QoA QcR Qao QaA Qar QbU Qhz Qnf QlW QbI Qbg Qad Qae QaH Qac Qap.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QP6 Qb5C Q94 QOX QaO QgM QX4 Q5c Qbz Q9J Qb5D Qb5E QAs QOz Qak QcX QaN Qag QbDB Qe8 Qax Qah Qdv Qci QhB QcR Q0K QJ.
 
Import Qa2 Q6n Qaa Q8R Qpt QjB QaP Q5R QzP.
Import lemmas.
 
 
Lemma YfS3 {F} root(start:state 64 F)q u:lreach root start q u ->
(q=root/\u=start) \/exists p1 s1,lchild root start p1 s1/\lreach p1 s1 q u.
Proof.
intros R;induction R as[|p s q u R IH Step];[left;auto|].
destruct IH as[[-> ->]|(p1&s1&S1&R1)];right.
- exists q,u;split;[exact Step|apply lr0].
- exists p1,s1;split;[exact S1|exact(lrs _ _ _ _ _ _ R1 Step)].
Qed.
Lemma YfS4 {F} k sh e b(s u:state 64 F)q:lreach(Dec k sh e b)s q u ->
u=s \/exists v,eval s e=Some v/\lreach b(set_var k v s)q u.
Proof.
intros R;destruct(YfS3 _ _ _ _ R)as[[_ ->]|(p1&s1&S1&R1)];[now left|right].
inversion S1;subst;eauto.
Qed.
Lemma YfS5 {F} a b(s u:state 64 F)q:lreach(Seq a b)s q u ->
u=s \/lreach a s q u \/exists m,evaluate(a,s)=(None,m) /\lreach b m q u.
Proof.
intros R;destruct(YfS3 _ _ _ _ R)as[[_ ->]|(p1&s1&S1&R1)];[now left|right].
inversion S1;subst;[left;exact R1|right;eauto].
Qed.
Lemma YfS6 {F} vk k e(s u:state 64 F)q:lreach(Assign vk k e)s q u ->u=s.
Proof. intros R;destruct(YfS3 _ _ _ _ R)as[[_ ->]|(p1&s1&S1&R1)];[reflexivity|inversion S1]. Qed.
Section KeepsLexical.
Variable key:mlstring.
Variable allow:funname->bool.
Hypothesis closed:forallb(entry_ok key allow)(functions guestAst)=true.
Lemma YpC {F} p(s u:state 64 F)q:code s=Yi ->keeps_key key allow p=true ->lreach p s q u ->
keeps_key key allow q=true/\FLOOKUP(globals u)key=FLOOKUP(globals s)key.
Proof.
intros C K R;induction R as[|p' s' q u R IH L];[split;[exact K|reflexivity]|].
destruct IH as(Kp&Gs).
assert(Cs:code s'=Yi)by exact(Yc2 _ _ _ _ C R).
destruct L;cbn[keeps_key]in Kp.
- split;[exact Kp|exact Gs].
- apply Bool.andb_true_iff in Kp as[Ka _];split;[exact Ka|exact Gs].
- apply Bool.andb_true_iff in Kp as[Ka Kb];split;[exact Kb|].
match goal with E:evaluate(?a,?st)=(None,_) |- _=>rewrite(Yap key allow closed(a,st)Cs Ka _ _ E)end;exact Gs.
- apply Bool.andb_true_iff in Kp as[Ka Kb];split;[destruct(negb _);assumption|exact Gs].
- split;[exact Kp|exact Gs].
- split;[exact Kp|].
match goal with E:evaluate(?a,dec_clock ?st)=_|- _=>rewrite(Yap key allow closed(a,dec_clock st)Cs Kp _ _ E)end;exact Gs.
- apply Bool.andb_true_iff in Kp as[Kf Kd];apply Bool.andb_true_iff in Kd as[_ Kh].
split;[exact Kh|].
match goal with En:QJ.entry_call ?st _ _ ?bd ?l ?r,E:evaluate(?bd,_)=_|- _=>
pose proof(Yz8 key allow closed st _ _ bd l r Cs En Kf)as Kb;
rewrite<-Gs;exact(Yap key allow closed(bd,set_locals l(dec_clock st))Cs Kb _ _ E)end.
- apply Bool.andb_true_iff in Kp as[Kf Kq];split;[exact Kq|].
match goal with En:QJ.entry_call ?st _ _ ?bd ?l ?r,E:evaluate(?bd,_)=_|- _=>
pose proof(Yz8 key allow closed st _ _ bd l r Cs En Kf)as Kb;
rewrite<-Gs;exact(Yap key allow closed(bd,set_locals l(dec_clock st))Cs Kb _ _ E)end.
Qed.
End KeepsLexical.
Lemma YfS7 {F} n:forall p(s u:state 64 F)q,unmarked_decls(fun _=>false)n p=true ->lreach p s q u ->
globals u=globals s \/exists sn,lreach(Qpt.drop_declarations n p)sn q u/\Yl sn=Yl s/\
forall k,existsb(fun x=>bool_decide(x=k))(decl_names n p)=false ->FLOOKUP(locals sn)k=FLOOKUP(locals s)k.
Proof.
induction n as[|n IH];intros p s u q U R.
- right;exists s;split;[exact R|split;[reflexivity|reflexivity]].
- destruct p;cbn in U;try discriminate U.
destruct(YfS4 _ _ _ _ _ _ _ R)as[->|(v&Ev&R1)];[now left|].
destruct(IH p(set_var m v s)u q U R1)as[G|(sn&Rn&Fn&Ln)];[now left|right].
exists sn;split;[exact Rn|split;[exact Fn|]].
intros k N;cbn[decl_names existsb]in N;apply Bool.orb_false_iff in N as[N1 N2].
rewrite(Ln k N2);cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N1;discriminate N1.
Qed.
Definition YfS8:=Eval vm_compute in call_closure 5000[] (Qci.callees(Yh guestFn_finish_child)).
Definition YfS9 f:=existsb(fun g=>bool_decide(g=f))YfS8.
Example finish_ev_checks:keeps_key(strlit "ev")YfS9 Ycr=true/\keeps_key(strlit "ev")YfS9 YfRt=true/\
forallb(entry_ok(strlit "ev")YfS9)(functions guestAst)=true/\
unmarked_decls(fun _=>false)7(Qpt.drop_declarations 4(Yh guestFn_finish_child))=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma YfSA {F}(s:state 64 F)k k2 v:bool_decide(k2=k)=false ->FLOOKUP(globals(set_global k2 v s))k=FLOOKUP(globals s)k.
Proof.
intros N;cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[|reflexivity].
subst;rewrite(proj2(bool_decide_spec _)eq_refl)in N;discriminate N.
Qed.
Lemma YfSB {F}(s:state 64 F)k v:FLOOKUP(globals(set_global k v s))k=Some v.
Proof. cbn[set_global set_globals globals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|N];[reflexivity|contradiction]. Qed.
Local Opaque evaluate Yi guestAst.
Theorem YfSC {F}(fin u:state 64 F)q child old parent:
code fin=Yi ->FLOOKUP(globals fin)(strlit "ev")=Some(ValWord child) ->
FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord old) ->memory fin old=Word parent ->
lreach(Yh guestFn_finish_child)fin q u ->
FLOOKUP(globals u)(strlit "ev")=Some(ValWord child) \/FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent).
Proof.
intros Cf Ev Cur Par R.
destruct finish_ev_checks as(K1&KT&Cl&Un).
destruct body_rest as(Rest&_&Np&_&_&_&Fpar&_).
rewrite body_head in R.
destruct(YfS4 _ _ _ _ _ _ _ R)as[->|(v1&E1&R1)];[now left|].
assert(V1:v1=ValWord old).
{ cbn[eval]in E1;change(FLOOKUP(globals fin)(strlit "cur_cont")=Some v1)in E1;rewrite Cur in E1;now injection E1. }
subst v1.
destruct(YfS4 _ _ _ _ _ _ _ R1)as[->|(v2&E2&R2)];[now left|].
destruct(YfS4 _ _ _ _ _ _ _ R2)as[->|(v3&E3&R3)];[now left|].
set(s1:=set_var(strlit "rec")(ValWord old)fin)in*.
set(s2:=set_var(strlit "child")v2 s1)in*.
assert(H2:Ya s2(strlit "rec")old).
{ unfold Ya,s2;rewrite YfRx by(vm_compute;reflexivity);exact(hw_same fin _ old). }
pose proof(YeVK s2 _ _ _ _ H2 E3)as V3.
rewrite(proj1 WORD_ADD_0(n2w 0)),(proj1 WORD_ADD_0 old)in V3.
change(v3=Val(memory fin old))in V3;rewrite Par in V3;subst v3.
destruct(YfS4 _ _ _ _ _ _ _ R3)as[->|(v4&E4&R4)];[now left|].
set(s3:=set_var(strlit "parent")(ValWord parent)s2)in*.
set(s4:=set_var(strlit "kind")v4 s3)in*.
destruct(YfS7 7 _ s4 u q Un R4)as[G|(s11&R11&SF&L11)];[left;rewrite G;exact Ev|].
rewrite Rest in R11.
assert(Ev11:FLOOKUP(globals s11)(strlit "ev")=Some(ValWord child))by(change(FLOOKUP(globals(Yl s11))(strlit "ev")=Some(ValWord child));rewrite SF;exact Ev).
assert(C11:code s11=Yi)by(change(code(Yl s11)=Yi);rewrite SF;exact Cf).
assert(Lp11:FLOOKUP(locals s11)(strlit "parent")=Some(ValWord parent)).
{ rewrite(L11 _ Np);unfold s4;rewrite YfRx by(vm_compute;reflexivity);exact(hw_same s2 _ parent). }
destruct(YfS5 _ _ _ _ _ R11)as[->|[Ri|(mid&Emid&Rm)]];[now left| |].
{ left;rewrite(proj2(YpC _ _ Cl _ _ _ _ C11 K1 Ri));exact Ev11. }
assert(EvM:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))
by(rewrite(Yap _ _ Cl(Ycr,s11)C11 K1 _ _ Emid);exact Ev11).
assert(CM:code mid=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Emid)C11).
assert(LpM:FLOOKUP(locals mid)(strlit "parent")=Some(ValWord parent))
by(rewrite(YfRw _ _ Fpar s11 mid None Emid Logic.I);exact Lp11).
unfold YfRu in Rm.
destruct(YfS5 _ _ _ _ _ Rm)as[->|[Ra|(w1&A1&Rw)]];[now left|left;rewrite(YfS6 _ _ _ _ _ _ Ra);exact EvM|].
rewrite evaluate_eqn in A1;cbn[evaluate_body eval]in A1;rewrite LpM in A1.
destruct(is_valid_value _ _ _ _)in A1;[injection A1 as<-|discriminate A1].
set(w:=set_global(strlit "ev")(ValWord parent)mid)in*.
assert(EvW:FLOOKUP(globals w)(strlit "ev")=Some(ValWord parent))by exact(YfSB mid _ _).
destruct(YfS5 _ _ _ _ _ Rw)as[->|[Rc|(w2&A2&Rt)]];[now right|right;rewrite(YfS6 _ _ _ _ _ _ Rc);exact EvW|].
rewrite evaluate_eqn in A2;cbn[evaluate_body]in A2.
destruct(eval w parent_load)as[val|];[|discriminate A2].
destruct(is_valid_value _ _ _ _)in A2;[injection A2 as<-|discriminate A2].
assert(Ew2:FLOOKUP(globals(set_global(strlit "cur_cont")val w))(strlit "ev")=Some(ValWord parent))
by(rewrite YfSA by(vm_compute;reflexivity);exact EvW).
right;rewrite(proj2(YpC _ _ Cl _(set_global(strlit "cur_cont")val w)_ _ CM KT Rt));exact Ew2.
Qed.
Corollary YfSD {F}(fin u:state 64 F)q child old parent:
code fin=Yi ->YF fin child ->FLOOKUP(globals fin)(strlit "cur_cont")=Some(ValWord old) ->memory fin old=Word parent ->
YH child ->YH parent ->
lreach(Yh guestFn_finish_child)fin q u ->exists ev,YF u ev/\YH ev.
Proof.
intros Cf Ev Cur Par Fc Fp R.
destruct(YfSC fin u q child old parent Cf Ev Cur Par R)as[E|E];[exists child|exists parent];split;assumption.
Qed.
End QAA.

Module Q4n.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ Qa2 Qck Qax Qci QaT Qll Qm0 QjD Qb9x QLD QY QaG Qak Qay Qm6 QAA Qts Qag QaO Qaq QN QU Qaf QaF Qap QZ QQ.
Import Parameters.
Open Scope N_scope.

 
Local Abbreviation root:=Ydd.
Definition YfSE(q:prog 64):bool:=match q with Seq(While _(Seq(Call _ f _)_))_=>bool_decide(f=strlit "log_append")|_=>false end.
Definition Y84(q:prog 64):bool:=List.existsb YfSE(subs q).
Definition YfSF(f:funname):bool:=bool_decide(f=strlit "incorporate_child_on_success").
Definition YfSG:=Eval vm_compute in grow_preparation 20(source_callees root).
Definition YfSH(c:word 64):bool:=bool_decide(c=n2w 64) ||bool_decide(c=n2w 72) ||bool_decide(c=n2w 184) ||bool_decide(c=n2w 192).
Definition YfSI(a:prog 64):bool:=match a with
|Store(Op asm.Add[Var Global k;Const c])(Op _ _)=>bool_decide(k=strlit "ev") &&YfSH c
|Call(Some(None,None))f[Var Local x]=>bool_decide(f=strlit "incorporate_child_on_error") &&bool_decide(x=strlit "child")
|If _(Assign Local k _)Skip=>negb(bool_decide(k=strlit "child"))
|_=>false end.
Definition YfSJ(p:prog 64):bool:=match p with
|Seq a b=>if Y84 b then YfSI a else true
|Dec k _ _ _=>negb(bool_decide(k=strlit "child"))
|_=>false end.
Definition YfSK(q:prog 64):bool:=match q with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "incorporate_child_on_success")|_=>false end.
Example prefix_checks:
forallb(YqF Y84 YfSF)(functions guestAst)=true/\
forallb(YaG(YhU Y84 Y84)(fun _=>true))(functions guestAst)=true/\
excludes_site(YhU Y84 Y84)(fun _=>true)root=true/\Y84 root=false/\
forallb(fun q=>if Y84 q then YfSJ q else true)(subs(Yh guestFn_incorporate_child_on_success))=true/\
forallb(fun g=>forallb(fun q=>negb(YfSK q))(subs(bodyof g)))YfSG=true/\
forallb(fun g=>bool_decide(g=strlit "incorporate_child_on_success") ||forallb(fun q=>negb(Y84 q))(subs(bodyof g)))YfSG=true/\
forallb(fun f=>existsb(fun g=>bool_decide(g=f))YfSG)(callees root)=true/\
forallb(fun g=>forallb(fun f=>existsb(fun h=>bool_decide(h=f))YfSG)(callees(bodyof g)))YfSG=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate Yi.
Definition YfSL {F}(s0 x:state 64 F)parent child:=
(forall a,YAM parent a ->memory x a=memory s0 a) /\globals x=globals s0/\
FLOOKUP(locals x)(strlit "child")=Some(ValWord child) /\code x=Yi.

Lemma op_word {F}(s:state 64 F)op es v:eval s(Op op es)=Some v ->exists w,v=ValWord w.
Proof.
cbn[eval];repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;
intros E;try discriminate E;
match type of E with option_map _ ?o=Some _=>destruct o;cbn in E;[injection E as<-;eexists;reflexivity|discriminate E]end.
Qed.

Lemma store_keeps {F}(u x:state 64 F)e v:evaluate(Store e v,u)=(None,x) ->globals x=globals u/\locals x=locals u/\code x=code u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body].
repeat match goal with|-context[match ?c with _=>_ end]=>destruct c end;
intros E;try discriminate E;injection E as<-;cbn;auto.
Qed.

Lemma YfSM parent a c:YfSH c=true ->YAM parent a ->a<>(parent+c)%w.
Proof.
intros Ok Out;unfold YfSH in Ok.
repeat rewrite orb_true_iff in Ok;repeat rewrite bool_decide_spec in Ok.
destruct Ok as[[[->| ->]| ->]| ->];apply Out;cbn;tauto.
Qed.

Example on_error_decl:FLOOKUP Yi(strlit "incorporate_child_on_error")=
Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_error,One)).
Proof. vm_compute;reflexivity. Qed.

Lemma YfSN {F}(s0 u x:state 64 F)parent child a:
YfSI a=true ->YfSL s0 u parent child ->YaLI parent child ->
FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->evaluate(a,u)=(None,x) ->YfSL s0 x parent child.
Proof.
intros S(Mu&Gu&Cu&Ku)Sep Ev E.
assert(Evu:FLOOKUP(globals u)(strlit "ev")=Some(ValWord parent))by(rewrite Gu;exact Ev).
destruct a;cbn[YfSI]in S;try discriminate S;
repeat match type of S with context[match ?c with _=>_ end]=>destruct c;try discriminate S end.
-  
apply andb_true_iff in S as(Ek&Ok);apply bool_decide_spec in Ek;subst.
assert(A:eval u(Op asm.Add[Var Global(strlit "ev");Const w])=Some(ValWord(parent+w)%w)).
{ cbn[eval extra.OPT_MMAP lookup_kvar];rewrite Evu;cbn;rewrite(proj1 WORD_ADD_0);reflexivity. }
destruct(YtD _ _ _ _ E)as(v&V);destruct(op_word _ _ _ _ V)as(wv& ->).
destruct(YbH _ _ _ _ _ _ A V E)as(_&_&Fr).
destruct(store_keeps _ _ _ _ E)as(Gx&Lx&Cx).
split;[intros a Out;rewrite(Fr a(YfSM parent a w Ok Out));exact(Mu a Out)|].
split;[rewrite Gx;exact Gu|split;[rewrite Lx;exact Cu|rewrite Cx;exact Ku]].
-  
revert E;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(eval u _)as[[[w]|vs|nm fs]|];try(intros E;discriminate E).
match goal with|-context[if negb ?b then _ else _]=>destruct(negb b)end.
+rewrite evaluate_eqn;cbn[evaluate_body].
match goal with|-context[match eval u ?ex with _=>_ end]=>destruct(eval u ex)as[val|]end;[|intros E;discriminate E].
destruct(is_valid_value _ _ _ _);intros E;[injection E as<-|discriminate E].
split;[exact Mu|split;[exact Gu|split;[|exact Ku]]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
apply negb_true_iff in S;destruct(decide _)as[Eq|_];[subst;assert(T:bool_decide(strlit "child"=strlit "child")=true)by(apply bool_decide_spec;reflexivity);rewrite T in S;discriminate S|exact Cu].
+rewrite evaluate_eqn;cbn[evaluate_body];intros E;inversion E;subst;exact(conj Mu(conj Gu(conj Cu Ku))).
-  
apply andb_true_iff in S as(Ef&Ex);apply bool_decide_spec in Ef,Ex;subst.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&p&ls&rt&v&z&Args&Look&Run&_& ->).
assert(Tick:clock u<>0).
{ intro Z;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite Args,Look,Z in E;discriminate. }
assert(Enter:QJ.entry_call u(strlit "incorporate_child_on_error")[Var Local(strlit "child")]p ls rt)by(exists vs;auto).
destruct(Ydh u _ _ p ls rt _ _ _ 0%nat(strlit "child")(Var Local(strlit "child"))Ku Enter on_error_decl eq_refl eq_refl)
as(wc& -> &Ec&Hc).
cbn[eval lookup_kvar]in Ec;rewrite Cu in Ec;injection Ec as<-.
destruct(YaLJ(set_locals ls(dec_clock u))z parent child v Evu Hc Sep Run)as(Gz&_&Fz).
split;[|split;[exact(eq_trans Gz Gu)|split;[exact Cu|]]].
+intros a Out;change(memory z a=memory s0 a);rewrite Fz;[exact(Mu a Out)|].
intros i Ii;apply Out;cbn in Ii|-*;tauto.
+change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Run);exact Ku.
Qed.

Lemma YfSO(l:list funname)f:existsb(fun g=>bool_decide(g=f))l=true ->In f l.
Proof. intros E;apply existsb_exists in E as(g&I&B);apply bool_decide_spec in B;subst;exact I. Qed.
Example success_decl:FLOOKUP Yi(strlit "incorporate_child_on_success")=
Some([(strlit "child",One)],(Yh guestFn_incorporate_child_on_success,One)).
Proof. vm_compute;reflexivity. Qed.
Example success_bodyof:bodyof(strlit "incorporate_child_on_success")=Yh guestFn_incorporate_child_on_success.
Proof. vm_compute;reflexivity. Qed.

Theorem YfSP {F}(s0 x:state 64 F)parent child q:
code s0=Yi ->FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->
Ya s0(strlit "child")child ->YaLI parent child ->
reached root s0 q x ->Y84 q=true ->YfSL s0 x parent child.
Proof.
intros C Ev Ch Sep R.
destruct prefix_checks as(Decl&Parents&RootSafe&RootOff&Shapes&NoCall&OnlySucc&Croot&Cclosed).
assert(CrootP:forall f,In f(callees root) ->In f YfSG)
by(intros f I;exact(YfSO _ _((proj1(forallb_forall _ _)Croot)f I))).
assert(CclosedP:forall g f,In g YfSG ->In f(callees(bodyof g)) ->In f YfSG)
by(intros g f Ig If;exact(YfSO _ _((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)Cclosed)g Ig))f If))).
assert(Where:forall p u,reached root s0 p u ->(p=root/\u=s0) \/exists g,In g YfSG/\In p(subs(bodyof g))).
{ intros p u At;destruct(Ydjr root s0 YfSG C CrootP CclosedP p u At)as[L|G];[left|right;exact G].
destruct(YfS3 _ _ _ _ L)as[(-> & ->)|(p1&u1&S1&_)];[split;reflexivity|inversion S1]. }
assert(Loc:forall p u,reached root s0 p u ->Y84 p=true ->YfSJ p=true).
{ intros p u At Mp;destruct(Where p u At)as[(-> &_)|(g&Ig&Ip)];[rewrite RootOff in Mp;discriminate Mp|].
pose proof((proj1(forallb_forall _ _)OnlySucc)g Ig)as Og;apply orb_true_iff in Og as[Eg|Ng].
- apply bool_decide_spec in Eg;subst g;rewrite success_bodyof in Ip.
pose proof((proj1(forallb_forall _ _)Shapes)p Ip)as Sh;cbv beta in Sh;rewrite Mp in Sh;exact Sh.
- pose proof((proj1(forallb_forall _ _)Ng)p Ip)as Np;cbv beta in Np;rewrite Mp in Np;discriminate Np. }
induction R as[|p u q x At IH Edge].
- intro M;rewrite RootOff in M;discriminate M.
- intro Mq.
pose proof(YaT _ _ Parents root s0 p u C RootSafe At)as Safe.
assert(Parent:YiZ Y84 p=true ->Y84 p=true).
{ intro K;unfold YhU in Safe;rewrite K in Safe;destruct(Y84 p);[reflexivity|discriminate Safe]. }
pose proof(YP _ _ C _ _ At)as Cu.
destruct Edge.
+  
match type of At with reached _ _ ?P _=>assert(Mp:Y84 P=true)by(apply Parent;cbn[YiZ];exact Mq)end.
pose proof(Loc _ _ At Mp)as Sh;cbn[YfSJ]in Sh;apply negb_true_iff in Sh.
destruct(IH Mp)as(Mu&Gu&Cu' &Ku);split;[exact Mu|split;[exact Gu|split;[|exact Ku]]].
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|_];[subst;assert(T:bool_decide(strlit "child"=strlit "child")=true)by(apply bool_decide_spec;reflexivity);rewrite T in Sh;discriminate Sh|exact Cu'].
+  
apply IH;apply Parent;cbn[YiZ];rewrite Mq;reflexivity.
+  
match type of At with reached _ _ ?P _=>assert(Mp:Y84 P=true)by(apply Parent;cbn[YiZ];rewrite Mq;apply orb_true_r)end.
pose proof(Loc _ _ At Mp)as Sh;cbn[YfSJ]in Sh;rewrite Mq in Sh.
match goal with E:evaluate(?a,_)=(None,_)|-_=>exact(YfSN s0 _ _ parent child a Sh(IH Mp)Sep Ev E)end.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:Y84 P=true)end.
{ apply Parent;cbn[YiZ];destruct(negb _)in Mq;rewrite Mq;[reflexivity|apply orb_true_r]. }
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+  
match goal with E:QJ.entry_call _ ?f _ _ _ _|-_=>assert(Af:YfSF f=true)by(eapply(Yb2W Y84);[exact Decl|exact Cu|exact E|exact Mq]);rename E into H end.
apply bool_decide_spec in Af;subst.
destruct(Where _ _ At)as[(Er& ->)|(g&Ig&Ip)].
*injection Er;intros;subst.
destruct(Ydh s0 _ _ body ls rt _ _ _ 0%nat(strlit "child")(Var Local(strlit "child"))C H success_decl eq_refl eq_refl)
as(wc& -> &Ec&Hc).
cbn[eval lookup_kvar]in Ec;rewrite Ch in Ec;injection Ec as<-.
split;[intros a _;reflexivity|split;[reflexivity|split;[exact Hc|exact C]]].
*exfalso;pose proof((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)NoCall)g Ig))_ Ip)as Nc.
cbn[YfSK]in Nc;rewrite(proj2(bool_decide_spec _))in Nc by reflexivity;discriminate Nc.
+  
match goal with E:QJ.entry_call _ ?f _ _ _ _|-_=>assert(Af:YfSF f=true)by(eapply(Yb2W Y84);[exact Decl|exact Cu|exact E|exact Mq])end.
apply bool_decide_spec in Af;subst.
exfalso;destruct(Where _ _ At)as[(Er&_)|(g&Ig&Ip)];[discriminate Er|].
pose proof((proj1(forallb_forall _ _)((proj1(forallb_forall _ _)NoCall)g Ig))_ Ip)as Nc.
cbn[YfSK]in Nc;rewrite(proj2(bool_decide_spec _))in Nc by reflexivity;discriminate Nc.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:Y84 P=true)by(apply Parent;cbn[YiZ];rewrite Mq;reflexivity)end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+  
exfalso;pose proof(Loc _ _ At Mq)as Sh;discriminate Sh.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:Y84 P=true)by(apply Parent;cbn[YiZ];exact Mq)end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
+  
exfalso;match type of At with reached _ _ ?P _=>assert(Mp:Y84 P=true)by(apply Parent;cbn[YiZ];exact Mq)end.
pose proof(Loc _ _ At Mp)as Sh;discriminate Sh.
Qed.

 
Theorem YfSQ {F}(s0 entry:state 64 F)parent child:
code s0=Yi ->FLOOKUP(globals s0)(strlit "ev")=Some(ValWord parent) ->
Ya s0(strlit "child")child ->YaLI parent child ->
reached Ydd s0(Seq YrR YwM)entry ->
forall a,YAM parent a ->memory entry a=memory s0 a.
Proof.
intros C Ev Ch Sep R.
assert(M:Y84(Seq YrR YwM)=true)by(vm_compute;reflexivity).
exact(proj1(YfSP s0 entry parent child _ C Ev Ch Sep R M)).
Qed.

 
Lemma YfSR parent child:w2n child+280<=w2n parent ->YH parent ->YaLI parent child.
Proof.
intros Le(_&Hi&_)i j Ii Ij E;apply(f_equal w2n)in E.
assert(D:dimword 64=18446744073709551616)by reflexivity.
assert(Bi:i<=184)by(cbn in Ii;intuition subst;lia).
assert(Bj:j<=184)by(cbn in Ij;intuition subst;lia).
unfold scratchEnd in Hi;rewrite !Yq in E by lia;lia.
Qed.

Theorem YfSS {F}(u:state 64 F)parent child:
mapped u ->YF u parent ->Ya u(strlit "child")child ->w2n child+280<=w2n parent ->YH parent ->
forall entry,reached Ydd u(Seq YrR YwM)entry ->
forall a,YAM parent a ->memory entry a=memory u a.
Proof.
intros M Ev Ch Le Fr entry R.
exact(YfSQ u entry parent child(proj1 M)Ev Ch(YfSR parent child Le Fr)R).
Qed.
End Q4n.

Module QbDC.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Qat QaE QT QN QpC Qgl Qak Qa1.
Open Scope N_scope.
Import QU QQ QY QhR Qc0 Qap Qba QwW QBz Qmd QiG QaK QaG Qa6 Qa0 QaP Qog QqM Ql5 QaZ Qay QJ Qe5 Qx7 Qkl QnE Qq7 QaN Qbr Qch Qag QcD QBN Qk4 Qbn Qa7 Qbi Qaw QeJ QcI Qe6 QkQ Qam Qs3.
Import alignment.
Import Qup QCK QC4 Qaf Qab Qaa Qav Qbz QcA QgM Qaj QZ Qgp QiT QbF QnE QG QbI QJ.
Import SourceSemantics Parameters.
Import QCg Qqa QMT Qac QoU QO1 Qj3 QadS.

 
Theorem YfST {F}(s t:state 64 F)ev rec tail empty:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->Yjf ev rec tail ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached Ybn s launch_tail site/\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168/\Yj site m 160=Yj s ev 176/\
Yl t=Yl last/\(forall a,(w2n a<w2n fp \/ (w2n sp<=w2n a/\ forall off,List.In off[144;152;216] ->a<>(ev+n2w off)%w)) ->memory site a=memory s a) /\(Yl7 s ->Yiw site m).
Proof.
intros C Ev Empty Arena Geo Run.
destruct(YdEt s t ev empty C Ev Empty Run)as(v&last&Here&Bind&Outer&Slots&G&Frame).
assert(Av:child_arena v rec)by(unfold child_arena;rewrite G;exact Arena).
unfold Qs3.child_msg_site,Ybn in Bind,Here;rewrite Yaox in Bind,Here.
destruct(Ya8 _ _ _ _ _ _ _ _ Bind)as(vs&p&ls&rt&rv&endc&final&Args&Look&Body&Rest&BindingExit).
pose proof(Yo1 _ _ _ _ _ _ _ _ _ _ _ _ _ Bind Args Look Body)as Shape.
destruct(rv)as[[m]| |];try discriminate Shape.
pose proof(YSi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Here Bind Args Look Body)as Launch.
assert(Cv:code v=Yi)by(rewrite(Yll _ _ _ _ Here);exact C).

destruct(Av)as(fp&sp&Fp&Sp&Order&Below).
destruct Geo as((Floor&Fit&Al) &Gap&_);change(w2n ev+280<=2965299200)in Fit.
assert(O:w2n sp<=w2n ev)by lia.
pose proof Look as Fn;rewrite Cv in Fn.
destruct(YJa(dec_clock v)vs p ls rt Fn)as(-> &gas&bank&Typed).
assert(EvV:FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev))by(rewrite G;exact Ev).
destruct(Yd58(set_locals ls(dec_clock v))endc ev fp sp gas bank(ValWord m)
Cv EvV Sp Fp Order O ltac:(change(dimword 64)with 18446744073709551616;lia)Typed Body)as(m' & [= <-] &Valid&Low&High&A&B).
destruct(YP7(set_locals ls(dec_clock v))endc fp sp(ValWord m)Cv Sp Fp Order Body)as(m' & [= <-] &_&_&Globals).
assert(Old:forall off,off=168 \/off=176 ->Yj v ev off=Yj s ev off).
{ intros off I;unfold Yj;apply Frame;intros i In Eq;apply Qa6.Ydn in Eq;
[cbn in In;intuition lia|change(dimword 64)with 18446744073709551616;lia|cbn in In;change(dimword 64)with 18446744073709551616;intuition lia]. }
destruct(YVK(set_locals ls(dec_clock v))endc fp sp gas bank(ValWord m)
Cv Sp Fp Order Typed Body)as(region&Above&End&Outside).
eexists;exists final,m,fp,sp;split;[exact Launch|split;[exact Rest|]].
split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|].
split;[change(memaddrs v m)in Valid;rewrite(YbD _ _ _ _ Here)in Valid;exact Valid|].
split;[rewrite<-G;exact Sp|split;[rewrite<-G;exact Fp|]].
split;[exact Low|split;[exact High|split;[rewrite<-G;exact Globals|]]].
split;[exact(eq_trans A(Old 168(or_introl eq_refl)))|split;[exact(eq_trans B(Old 176(or_intror eq_refl)))|]].
split;[rewrite Outer,BindingExit;reflexivity|].
split.
2:{ intro Q;change(Yiw endc m);eapply YdF1;[exact Cv|exact(YdF0 s v Q Slots)|exact Args|exact Fn|exact Sp|exact Fp|exact Order|exact Typed|exact Body]. }
intros a[LowCell|[HighCell Away]].
- change(memory endc a=memory s a);rewrite Outside by(left;lia).
change(memory v a=memory s a);apply Frame;intros off Member Eq;subst a.
assert(Bound:off<=216)by(cbn in Member;intuition lia).
rewrite Yq in LowCell by(change(dimword 64)with 18446744073709551616;lia);lia.
- change(memory endc a=memory s a);rewrite Outside by(right;lia).
change(memory v a=memory s a);apply Frame;exact Away.
Qed.

Import QiP QfN QsJ QDa QEk Qyy QGK Qad Qae QZ Qap QeN QbBO QoN QoA Qav Qbi Qsk QU8 QbP.
 
Lemma YfSU {F}(s:state 64 F)ev rec hp a:
YBF s ev rec ->YH ev ->Yo s hp ->Yec s ev a ->
a=(ev+n2w 88)%w \/a=(ev+n2w 136)%w \/w2n a<w2n ev.
Proof.
intros(tab&keys&nodes&ord&c&size&stride&P136&R&Order&Own&Rb&Lh)Fr Hp A.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof;change(scratchStart<=w2n ev)in Pf.
pose proof Order as(O1&O2&O3&O4&O5).
pose proof(ready_heap s tab keys nodes ord c size stride R)as(h&Hh&Hl).
unfold Yo in Hh,Hp;rewrite Hp in Hh;injection Hh as<-;change(w2n Yz)with scratchStart in Hl.
destruct A as[(t' &T' &D)|(l' &L' &i&I& ->)].
- rewrite P136 in T';injection T' as<-.
destruct D as[->|[->|B]];[left;reflexivity|right;left;reflexivity|right;right].
destruct(Y4Y s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H|H];[lia|].
destruct(YfA7 s ev hp tab keys nodes ord c size stride Hp R Order a B)as[H2|H2];lia.
- destruct Own as(l&data&count&cp&L88&_&Sl&Lp&_).
rewrite L88 in L';injection L' as<-.
assert(Li:w2n(l+n2w i)%w=w2n l+i)by(apply Yq;destruct I as[<-|[<-|[<-|[]]]];change(dimword 64)with 18446744073709551616;lia).
right;right;rewrite Li;destruct I as[<-|[<-|[<-|[]]]];lia.
Qed.

 
Theorem YfSV {F}(s t:state 64 F)ev rec tail empty root stack bs tx msg fence first:
code s=Yi ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals s)(strlit "evm_empty")=Some(ValWord empty) ->
child_arena s rec ->Yjf ev rec tail ->Y8 s ->nested_frames root stack((ev,rec)::tail) ->
YDd s bs tx msg fence first((ev,rec)::tail) ->
evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->
exists site last m fp sp,reached Ybn s launch_tail site/\
evaluate(launch_tail,site)=(Some(panSem.Return(ValWord(n2w 1))),last) /\
Ya site(strlit "cm")m/\memaddrs s m/\FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) /\
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) /\
w2n fp<=w2n m/\w2n m+176<=w2n sp/\globals site=globals s|+ (strlit "scratch_ptr",ValWord m) /\
Yj site m 152=Yj s ev 168/\Yj site m 160=Yj s ev 176/\
Yl t=Yl last/\(Yl7 s ->Yiw site m) /\
YDd site bs tx msg fence first((ev,rec)::tail).
Proof.
intros C Ev Empty Arena Geo Ga N(Cs&Full)Run.
destruct(YfST s t ev rec tail empty C Ev Empty Arena Geo Run)
as(site&last&m&fp&sp&Reach&Rest&Cm&Valid&Sp&Fp&B1&B2&G&A1&A2&St&Keep&Q).
exists site,last,m,fp,sp;repeat(split;[assumption|]).
destruct Ga as(hp&fp' &sp' & (Hpg&Fpg&Spg) & (HpLo&HpHi&FpLo&FS&SpHi&_)).
rewrite Fp in Fpg;injection Fpg as<-;rewrite Sp in Spg;injection Spg as<-.
destruct Arena as(fp2&sp2&Fp2&Sp2&Ord2);rewrite Fp in Fp2;injection Fp2 as<-;rewrite Sp in Sp2;injection Sp2 as<-.
assert(Hp:Yo s hp)by exact Hpg.
pose proof(proj1(proj2 Geo))as GapG.
assert(Kc:forall p r,List.In(p,r)((ev,rec)::tail) ->forall a,Yec s p a ->memory site a=memory s a).
{ intros p r I a A;apply Keep.
destruct(YfA8 s p r hp(YeK s p r(Full p r I))Hp
ltac:(destruct I as[E|I];[injection E as<- <-;exact((proj1 Geo))|exact(proj2(Ylv _ _ _ _ _ N p r I))])a A)as[Lo|Hi];
[left;lia|right;split;[|]].
- destruct I as[E|I];[injection E as E1 E2;subst p r;lia|pose proof(proj1(Ylv _ _ _ _ _ N p r I));lia].
- intros off In E;subst a.
pose proof((proj1 Geo))as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(ev+n2w off)%w=w2n ev+off)by(apply Yq;change(dimword 64)with 18446744073709551616;cbn in In;intuition lia).
destruct I as[E|I].
+injection E as<- <-.
destruct(YfSU s ev rec hp _(YeK s ev rec(Full ev rec(or_introl eq_refl)))((proj1 Geo))Hp A)as[E|[E|E]];
try(apply(f_equal(@w2n 64))in E;rewrite Off,Yq in E by(change(dimword 64)with 18446744073709551616;lia));
cbn in In;rewrite ?Off in E;intuition lia.
+pose proof(proj1(Ylv _ _ _ _ _ N p r I));rewrite Off in Hi;cbn in In;intuition lia. }
split.
- apply(YfIc s site bs tx msg fence first _ Cs Full(YbD _ _ _ _ Reach)(reached_byte_order _ _ _ _ Reach));[| |exact Kc].
+intros k In;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[subst k;cbn in In;intuition discriminate|reflexivity].
+intros a A;apply Keep;left;lia.
- intros p r I;apply(Ynl s site p r(Full p r I));[exact(YbD _ _ _ _ Reach)| |exact(Kc p r I)].
intros low(h&H&L);exists h;rewrite G,FLOOKUP_UPDATE;destruct(decide _)as[E|_];[discriminate E|exact(conj H L)].
Qed.
End QbDC.
