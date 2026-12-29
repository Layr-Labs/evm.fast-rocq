From Candidate Require Import ProofBatch0006 ProofBatch0000 ProofBatch0057 ProofBatch0045 ProofBatch0039 ProofBatch0023 ProofBatch0026 ProofBatch0025 ProofBatch0022 ProofBatch0007 ProofBatch0012 ProofBatch0001 ProofBatch0034 ProofBatch0021 ProofBatch0054 ProofBatch0013 ProofBatch0002 ProofBatch0014 ProofBatch0066 ProofBatch0061 ProofBatch0035 ProofBatch0058 ProofBatch0041 ProofBatch0036 ProofBatch0047 ProofBatch0046 ProofBatch0004 ProofBatch0003 ProofBatch0024 ProofBatch0062 ProofBatch0028 ProofBatch0018 ProofBatch0055 ProofBatch0011 ProofBatch0056 ProofBatch0037 ProofBatch0008 ProofBatch0010 ProofBatch0063 ProofBatch0043 ProofBatch0060 ProofBatch0065 ProofBatch0040 ProofBatch0005 ProofBatch0009 ProofBatch0019 ProofBatch0044 ProofBatch0029 ProofBatch0038 ProofBatch0032 ProofBatch0020 ProofBatch0051 ProofBatch0042 ProofBatch0059 ProofBatch0052 ProofBatch0053 ProofBatch0049 ProofBatch0050.
From Galette Require Base Classical.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Guest Require Ast GasLimit.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.HOL.src.n_bit Require words alignment.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.

Module QAC.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG Qiy Ql9 Qai Qah Qce Qb7 Qcm QJ Qaf QT QN Qaj QbI Qau QQ Qap QdO QaL QaF Qaa Qac Qbe QaX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qro Qh9 Qcy Qa4 QbB QKL.
Theorem Ye0e input ctxt s0 k lower head ev rec:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start Yb5u head ->lower<=clock head+1 ->
YF head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->
YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev.
Proof.
intros D start U P At Time Ev Cur.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcMA _ _ C At)as(x&y&Cl&_&Xt&Call&End).
assert(Cx:=YP _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold YF in Ev;rewrite Eq in Ev,Cur.
rewrite(Yap _ _(proj1 active_writer_table)(Qb7.start_call,x)Cx eq_refl _ _ Call)in Ev.
rewrite(Yap _ _(proj2 active_writer_table)(Qb7.start_call,x)Cx eq_refl _ _ Call)in Cur.
destruct(YV6 input ctxt s0 k lower x ev D U P Xt ltac:(lia)Ev)as(r&Fr&Ptr&Low&Gap).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Cur in Ptr;injection Ptr as<-;auto.
Qed.

Lemma Ye0f {F}(s t:state 64 F):
memory t=memory s ->globals t=globals s ->Y0W s ->Y0W t.
Proof.
intros M G(ev&rec&E&R&Fr&Lo&Gap&Valid);exists ev,rec;unfold YF,Yj in*;now rewrite M,G.
Qed.

Theorem Ye0g input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->lower<=clock head+1 ->Yne head ->Y0W(Yc4 head).
Proof.
intros D start U P At Time(ev&rec&Ev&Cur&Tag).
destruct(Ye0e input ctxt s0 k lower head ev rec D U P At Time Ev Cur)as(Fr&Lo&Gap).
apply(Ye0f head _ eq_refl eq_refl).
exists ev,rec;exact(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(or_introl Tag)))))).
Qed.

Definition Ye0h {F}(start:state 64 F)lower:=forall head x y,
reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
lower<=clock y ->Y0W x ->Y0W y.

Theorem Ye0i input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YdZv start ->
(forall lower,YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Ye0h start(lower+1)) ->Ye0c start.
Proof.
intros D start Roots Next lower U P head pre At Prefix;induction Prefix as[|x y Past IH On Step];intros Active Time.
- assert(T:lower+1<=clock head+1)by(change(lower+1<=clock head)in Time;lia).
destruct(Roots(lower+1)U P head T At)as(n&Credit).
exact(Ye0g input ctxt s0 k lower head D U P At ltac:(lia)(YdZw head n Credit)).
- apply(Next lower U P head x y At Past On Step Active Time).
apply IH;[exact On|];pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T;lia.
Qed.
End QAC.

Module Qaqa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QG QN QJ Qac QaX QaJ Qbe Qa4 QaL QbB Qcm QpG QaY Qdn QbH.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition dispatch_edges:=[declaration_tail;seq_first;conditional_no;conditional_no;declaration_tail;conditional_no;declaration_tail].
Example dispatch_iteration_route:unique_route dispatch_edges(invokes_name(strlit "op_dispatch"))YV YA.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma first_frame_edge {F} p q(s u:state 64 F):
p<>q ->child_run(Seq p q)s p u ->Yl u=Yl s.
Proof. intros Ne Run;destruct(seq_child_cases _ _ _ _ _ Run)as[(_& ->)|[Bad _]];[reflexivity|contradiction]. Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):
child_run(Dec k sh e p)s p u ->Yl u=Yl s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):
child_run(If g p q)s t u ->Yl u=Yl s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):
follows_route dispatch_edges YV s YA t ->Yl t=Yl s.
Proof.
intros R.
repeat lazymatch type of R with
|_=>first[
lazymatch type of R with follows_route _ _ ?src _ _=>let q:=fresh "q" in let u:=fresh "u" in let Child:=fresh "Child" in let Edge:=fresh "Edge" in let E:=fresh "E" in
destruct R as(q&u&Child&Edge&R);injection Child as<-;
assert(E:Yl u=Yl src)by(first[eapply first_frame_edge;[|exact Edge];discriminate|eapply decl_frame_edge;exact Edge|eapply if_frame_edge;exact Edge])
end|fail 1]
end.
destruct R as(_& ->);congruence.
Qed.
End Qaqa.

Module QcO.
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
Import QIK QoR QdH QdX QIf Qrb Qwb Qtn Qcg QaI Qk3 QbB QDx Qpm QRR Qak QGt Q2u Q2I Qae QVk Qcz Qai QaV Qav.
Lemma Yck {F}(s x:state 64 F):driver_prefix s x ->reached driver s Yca x.
Proof.
intro P;induction P as[|u v Past Inside On Iter];[apply YaxJ|].
destruct(YeQ u On)as(w&Guard&NZ&Cl);eapply reached_child;[exact Inside|exact(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))].
Qed.
End QcO.

Module QUU.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR Qkr QkD QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo QxW QV9 QcZ QdL Qav Qk4 QZ Qag Qgl QVu QIu QGi QBl QpC QPs QI8 QaG QaK Qbn Qc0 Qd4 QwY QoQ Qqm Qj7 QpU Qad4 Qmw.
Lemma Ye0j(parent child rec addr:word 64):YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104.
Proof.
intros(_&Roof&_)Gap Above[(i& [<-|[<-|[]]] & ->)|(i& [<-|[<-|[<-|[]]]] & ->)];
change(w2n parent+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Ye0k {F}(s t:state 64 F)child rec parent r:
mapped s ->YH child ->YH parent ->YF s child ->Ygq s child ->
w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->Yuo s child rec ->
holds(suspended_output parent rec)(memory s) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
Yuo t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros M Fc Fp Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)
Rec Parent(base' &cap' &top' &B' &C' &Hi' &Below&Apart)Packet Width Run Flow.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hi in Hi';injection Hi' as<-.
assert(Loc:forall addr,cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104)by(intros addr;exact(Ye0j parent child rec addr Fp Rec Parent)).
assert(SeparatedRanges:forall addr,cells(suspended_output parent rec)addr ->YdD6 child addr).
{ intros addr In i I Eq;pose proof(Loc addr In)as Range;apply(f_equal w2n)in Eq;rewrite Yq in Eq.
- destruct I as[<-|[<-|[<-|[]]]];lia.
- pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[]]]];lia. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+destruct(Ydh5 s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl&Bt&Ct).
split;[exists base,cap,top;rewrite Gl;auto 8|apply(holds_local _(memory s)(memory t));[|exact Packet]].
intros addr In;apply(YYb s t child base cap sp rv M Fc Ev B S C Room(proj2 Limit)ltac:(pose proof(w2n_lt child);lia)Width Run).
*specialize(Loc addr In);unfold Ylw;lia.
*exact(SeparatedRanges addr In 16 ltac:(cbn;auto)).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(YdDB s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(Keep&New).
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
assert(Sz:w2n(n2w(Yy9 cap):word 64)=Yy9 cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yy9;change(dimword 64)with 18446744073709551616;lia]).
split;[exists ns,(n2w(Yy9 cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]]|].
apply(holds_local _(memory s)(memory t));[|exact Packet];intros addr In;apply Keep;[specialize(Loc addr In);lia|exact(SeparatedRanges addr In)].
*destruct(YbUZ s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YO3 s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
split;[apply(Ydh3 s t child rec Eq);exists base,cap,top;auto 8|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QUU.

Module QU7.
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
Import QaA QcW Qbp QQ Qah ProtectedGlobal QbX Qad Qae Qaa.
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR Qkr QkD QY Qhz QeF Qe2 Qam Qbw Qbh Qa8 QaU Qab QhL QeY Qaf Qeo QxW QV9 QcZ QdL Qav Qk4 QZ Qag Qgl QVu QIu QGi QBl QpC QPs QI8 QaG QaK Qbn Qc0 Qd4 QwY QoQ Qqm Qj7 QpU Qad4 Qmw QUU QkW QkF Qao Qa6.
Lemma Ye0l {F}(s t:state 64 F)child parent rec offsets:
YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
(forall i,List.In i offsets ->i<280/\i<>8/\i<>232) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->
(forall addr,(forall i,List.In i offsets ->addr<>(child+n2w i)%w) ->memory t addr=memory s addr) ->
Yuo s child rec ->holds(suspended_output parent rec)(memory s) ->
Yuo t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros Fc Fp Gap Above Fields Keys Keep(base&cap&top&Base&Cap&Top&Order)Packet.
assert(Header:forall j,List.In j[8;232] ->Yj t child j=Yj s child j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;destruct(Fields i I)as(B&I8&I232).
apply Ydn in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in*;lia. }
split;[exists base,cap,top;rewrite !Header by(cbn;auto);now rewrite Keys|].
apply(holds_local _(memory s)(memory t));[|exact Packet];intros addr Own;apply Keep;intros i I Eq.
pose proof(Ye0j parent child rec addr Fp Gap Above Own)as Loc;pose proof(proj1(Fields i I))as Small;pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ye0m {F}(s t:state 64 F)f args p ls rt child rec parent r:
Ydr Y7C f=true ->mapped s ->YF s child ->YH child ->YH parent ->
w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
Yuo s child rec ->holds(suspended_output parent rec)(memory s) ->
Yuo t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros Name M Ev Fc Fp Gap Above Enter Run;apply(Ye0l s t child parent rec Y5y Fc Fp Gap Above).
- intros i[<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys(strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(Ybx _ 5 f((proj1(forallb_forall _ _))K f(Ymc _ _ Name))vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)Run).
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof(Ywf _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in*.
pose proof(YBA p en child _ _ addr(proj1 M)Ev(YyU _ _ Globals)(Ywf _ _ Calls)Check Away)as Foot.
exact(YgR p en addr(proj1 M)Foot(_,_) (reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Lemma suspended_pop {F}(s t:state 64 F)child rec parent r:
mapped s ->YF s child ->YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->
Yuo s child rec ->holds(suspended_output parent rec)(memory s) ->
Yuo t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros M Ev Fc Fp Gap Above Run Flow Bank Packet;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(YCi s child 16 M Fc Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq s t child sp rv Ev Read Run)as(G&H&W).
apply(Ye0l s t child parent rec[16]Fc Fp Gap Above);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply W;apply Away;cbn;auto|exact Bank|exact Packet].
- pose proof(YOG s t tag ex(proj1 M)Run)as Eq.
split;[exact(Ydh3 s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QU7.

Module QHS.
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
Import Qnr QlJ QdH QQC QSo Qcg Qmw QdX QwY Qqm QUU QU7.
Lemma Ye0n {F}stmt(s t:state 64 F)ev rec parent fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya3 s ev rec ->Yuo s ev rec ->holds(suspended_output parent rec)(memory s) ->
evaluate(stmt,s)=(r,t) ->YaW r ->Ya3 t ev rec/\Yuo t ev rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros Static M Fr Fp Gap Above Live Bank Packet Run Flow;set(P:=fun x:state 64 F=>Ya3 x ev rec/\Yuo x ev rec/\holds(suspended_output parent rec)(memory x)).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S&Bankx&Px);split;[exact(YhZ x y ev rec E S)|split;[exact(Ydh3 x y ev rec E Bankx)|now rewrite(f_equal fst E:memory y=memory x)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Packet))).
refine(Yup stmt s P Transport _(YoW stmt s P Transport YcH _ M fuel)M stmt Static s r t(reached_root _ _)Init Run Flow).
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Bx&Px)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YA3 f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAc x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAb(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAa(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(Ye0m x z f args p ls rt ev rec parent o Slot Mx Ex Fr Fp Gap Above Enter Body Bx Px).
- apply bool_decide_spec in Pop;subst f;assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->;exact(suspended_pop(set_locals ls(dec_clock x))z ev rec parent o Mx Ex Fr Fp Gap Above Body Good Bx Px).
- apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Ye0k(set_locals ls(dec_clock x))z ev rec parent o Mx Fr Fp Ex St Gap Above Bx Px Width Body Good).
Qed.
End QHS.

Module QNm.
Import QN Qbz.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qro Qd9 QBW Qep QZ Qap QaF QY Qab QQ.
Open Scope N_scope.

Lemma Ye0o {F}(s t:state 64 F):
Y0W s ->(forall ev,YF s ev ->YH ev ->Yaxb s t ev) ->
Y0W t.
Proof.
intros(ev&rec&E&R&Fr&Lo&Gap&Valid)Eff.
destruct(Eff ev E Fr)as(Ev&Cur&Cells).
assert(K:forall off,off<104 ->Yj t rec off=Yj s rec off).
{ intros off Bound;apply Cells;left;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold YF in*;rewrite Ev,Cur.
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold Yaa in*;change(YYh(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true).
now rewrite !K by lia.
Qed.




Import Classical.
Import panProps.
Import Qgy QAC QeZ QbF Qd3 Qf4 QU Qa63 QFt QaX Qb4 QaJ Qac.
Local Opaque evaluate Yi guestAst.
Lemma Ye0p {F}(s t:state 64 F)err rv:
mapped s ->Ybh s ->Y0W s ->Ya s(strlit "err")err ->
evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->Y0W t.
Proof.
intros M Empty(ev&rec&E&R&Fr&Lo&Gap&Valid)Err Run.
destruct(YnI s t ev rec err rv[strlit "ev";strlit "cur_cont"]eq_refl
M Empty E R Fr Gap Err Run)as(Keys&Cells).
assert(K:forall off,off<104 ->off<>32 ->Yj t rec off=Yj s rec off).
{ intros off Bound Other;apply Cells;split.
- intros i I Eq;assert(Small:i<280)by(cbn[List.In]in I;intuition lia).
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold YF in*;rewrite !Keys by(cbn;auto).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold Yaa in*;change(YYh(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true).
now rewrite !K by lia.
Qed.





Import QG QbB QKL QJ Qaf Qaa Qa4 QbI Qbe Qcm QaL Qaj QaE Qat.
End QNm.

Module QRn.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qah QjB.
Open Scope N_scope.
Definition Ye0q(f:funname):=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "evm_init")).
Example empty_key_call_graph:List.forallb(entry_ok(strlit "evm_empty")Ye0q)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye0r {F}(s t:state 64 F)r:code s=Yi ->evaluate(Ycr,s)=(r,t) ->
FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty").
Proof. intros Code Run;exact(Yap _ _ empty_key_call_graph(Ycr,s)Code eq_refl r t Run). Qed.
End QRn.

Module QA5.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qah Qce Qbw QdP QagK Qax QaU Qbq Qag Qac QJ Qaf QG QQ QN QT Qaa Qao QcR Qam Qbm QU Qab QaJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import QaqN Qnc Qda QrR Qkh Qr4 Qdv Qmr QkS Qcs Qa3.
Import QNm QAC Qro QbU Qbu ProtectedGlobal Qd9 QBW Qap QaF.
Definition Ye0s:list N:=[0;8;16;24;32;40;48;56;64;72;80;88;96;104;112;120;128;136;144;152;160;168;176;184;192;200;208;216;224;232;240;248;256;264;272].
Definition Ye0t p:=frame_writes(fun _=>false)Ye0s p&&Qbu.Ypk p&&
globals_check(strlit "cur_cont")(fun _=>false)p.
Fixpoint YcCg fuel f:bool:=if bool_decide(f=strlit "stack_pop")then true else match FLOOKUP Yi f with Some(_,(p,_))=>
match fuel with O=>Ye0t p|S d=>YeR Ye0t(YcCg d)p end|None=>false end.


Import QD8 QeV QjR Qbn Qc0 QY.
Local Opaque dispatcher.
Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Let Code:=proj1 Map.
Local Lemma Ye0u(x y:state 64 F):Yy y=Yy x ->@Y0W F x ->Y0W y.
Proof. intro Eq;exact(Ye0f x y(f_equal fst Eq)(f_equal snd Eq)). Qed.
Local Lemma Ye0v p:Ye0t p=true ->YdW root start Y0W p.
Proof.
intros Check s r t At Rec Run Flow;unfold Ye0t in Check;rewrite !andb_true_iff in Check;destruct Check as((Wr&Valid) &Cur).
pose proof(YP _ _ Code _ _ At)as C.
assert(NoG:forall key,@global_env key F(fun _=>false))by(intros key f H;discriminate H).
apply(Ye0o s t Rec);intros ev Active Fr;split.
- exact(globals_check_sound _ _(NoG _)p(Yax3 _ _ _ Wr)s t r C Run).
- split;[exact(globals_check_sound _ _(NoG _)p Cur s t r C Run)|].
intros a Out;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
assert(Sep:forall i,List.In i Ye0s ->a<>(ev+n2w i)%w).
{ intros i I;apply YTL;[exact Out|change(dimword 64)with 18446744073709551616;lia|].
cbv[Ye0s List.In]in I;intuition lia. }
pose proof(YBA p s ev _ _ a C Active(NoG _)ltac:(intros f vs b ls rt H;discriminate H)Wr Sep)as Safe.
exact(YgR p s a C Safe(p,s)(reached_root _ _)Valid r t Run).
Qed.
Local Lemma Ye0w site args:YcE root start Y0W site(strlit "stack_pop")args.
Proof.
intros s b ls rt r z At Rec Enter Run Flow;pose proof(path_mapped _ _ _ _ Map At)as M.
destruct Enter as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M)YE2 L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Re:Y0W en)by(exact(Ye0f s en eq_refl eq_refl Rec)).
destruct r as[[| | | |v|tag exn|evt]|];try contradiction.
- apply(Ye0o en z Re);intros ev E Fr.
destruct(Yj en ev 16)as[sp]eqn:S.
pose proof(Ycf en ev 16 M Fr ltac:(vm_compute;reflexivity)eq_refl)as D.
destruct(YEq en z ev sp v E(YeI en ev 16 sp E D S)Run)as(G&_&Mem).
split;[now rewrite G|split;[now rewrite G|]];intros a Out;apply Mem;apply YTL;[exact Out| |lia].
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- exact(Ye0u en z(YOG en z tag exn(proj1 M)Run)Re).
Qed.
Local Lemma record_call fuel site f args:YcCg fuel f=true ->YN site f args ->
YcE root start Y0W site f args.
Proof.
revert site f args;induction fuel as[|fuel IH];intros site f args Good Here;cbn[YcCg]in Good;
destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop in Good.
1,3:apply bool_decide_spec in Pop;subst f;apply Ye0w.
all:destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good];
intros s b ls rt r z At Prior Enter Run Flow;pose proof(YP _ _ Code _ _ At)as C;
pose proof(YbK _ _ _ _ _ _ _ _ _ At Here Enter)as Inside;
destruct Enter as(vs&_&L&_);pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn L)as ->.
- exact(Ye0v body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow||contradiction)).
- exact(Yyl root start Y0W Ye0u _ _ Ye0v IH body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow||contradiction)).
Qed.
End Sound.





Import QRn Qep QaX Qb4 Qa63 QeZ QbF.
End QA5.

Module QSp.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR QaU Qkr QkD QdL QY QZ QBl QGi Qhz Qgl Qad4 QpU QdH Qd4 Qap Qa6 Qbn QQC Qad5 QGS Qd3 QbZ QnO Qae6 Qro QAC Qbz QaF Qd9 Qce.
Local Opaque evaluate Yi guestAst.
Theorem Ye0x {F}(s t:state 64 F)ev rec r:
mapped s ->YH ev ->YF s ev ->w2n rec+104<=w2n ev ->Ygq s ev ->
YdIl s ev rec ->
(forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall off,off<64 ->Yj t rec off=Yj s rec off.
Proof.
intros M Fr Ev Gap(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&High&Hptr&Bottom&Floor&Ordered&Top)
(b&c&B' &C' &Side)Cursor Width Run Flow off Small.
rewrite B in B';injection B' as<-;rewrite Cap in C';injection C' as<-.
assert(Ceiling:=Cursor top Hptr).
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply Yq;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo&Hi&Al);assert(Fr:YH ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:YdD6 ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYb s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run a).
*unfold Ylw;destruct Side;[right|left];lia.
*apply Free;cbn;auto.
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdDB s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbUZ s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Theorem Ye0y {F}(s t:state 64 F)r:
mapped s ->Y0W s ->
(forall ev rec,YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Ygq s ev/\YdIl s ev rec/\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->Y0W t.
Proof.
intros M(ev&rec&E&R&Fr&Lo&Gap&Valid)Sites Width Run Flow.
destruct(Sites ev rec E R)as(Stack&Beside&Cursor).
pose proof(Ye0x s t ev rec r M Fr E Gap Stack Beside Cursor Width Run Flow)as K.
destruct active_writer_table as(EvKeys&CurKeys).
exists ev,rec;unfold YF in*.
rewrite(Yap _ _ EvKeys(Yh guestFn_stack_push,s)(proj1 M)eq_refl _ _ Run),
(Yap _ _ CurKeys(Yh guestFn_stack_push,s)(proj1 M)eq_refl _ _ Run).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right].
unfold Yaa in*;change(YYh(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true).
now rewrite !K by lia.
Qed.
End QSp.

Module QSy.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qak QeV QjR Qkr QkD QY Qhz QeF Qe2 Qam Qbw Qao Qbh Qa8 QaU Qab QhL QeY Qaf Qeo QxW QV9 QcZ QdL Qav Qk4 QZ Qag Qgl QVu QIu QGi QBl QpC QPs QI8 QaG QaK Qbn Qc0 Qd4 QwY QoQ Qqm Qj7 QpU Qad4 Qmw Qae6 QSp Qro QAC.
Lemma Ye0z {F}(s t:state 64 F)child rec r:
mapped s ->YH child ->YF s child ->Ygq s child ->Yuo s child rec ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->Yuo t child rec.
Proof.
intros M Fc Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)
(base' &cap' &top' &B' &C' &Hi' &Below&Apart)Width Run Flow.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hi in Hi';injection Hi' as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+destruct(Ydh5 s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl&Bt&Ct).
exists base,cap,top;rewrite Gl;auto 8.
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(YdDB s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(_&New).
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
assert(Sz:w2n(n2w(Yy9 cap):word 64)=Yy9 cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yy9;change(dimword 64)with 18446744073709551616;lia]).
exists ns,(n2w(Yy9 cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]].
*destruct(YbUZ s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YO3 s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
apply(Ydh3 s t child rec Eq);exists base,cap,top;auto 8.
Qed.

Lemma Ye10 {F}(s:state 64 F)ev rec:Yuo s ev rec ->
YdIl s ev rec/\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec.
Proof.
intros(base&cap&top&B&C&T&Cursor&Side);split.
- exists base,cap;split;[exact B|split;[exact C|lia]].
- intros actual A;rewrite T in A;now injection A as<-.
Qed.
End QSy.

Module QVb.
Import Qa6 QbZ.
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
Import Qnr QlJ QdH QQC QSo Qcg Qmw QdX QwY Qqm QUU QU7 QSy QSp Qro QAC QA5.
Local Lemma Ye11 {F}(s t:state 64 F)ev rec offsets:
(forall i,List.In i offsets ->i<280/\i<>8/\i<>232) ->
FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") ->
(forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->
Yuo s ev rec ->Yuo t ev rec.
Proof.
intros Off Key Cells(base&cap&top&B&C&T&Rest).
assert(H:forall j,List.In j[8;232] ->Yj t ev j=Yj s ev j).
{ intros j J;unfold Yj;apply Cells;intros i I Eq;destruct(Off i I)as(L&I8&I232).
apply Ydn in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in*;lia. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Lemma Ye12 {F}(s t:state 64 F)f args p ls rt ev rec r:
Ydr Y7C f=true ->mapped s ->YF s ev ->QJ.entry_call s f args p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yuo s ev rec ->Yuo t ev rec.
Proof.
intros Name M Ev Enter Run;apply(Ye11 s t ev rec Y5y).
- intros i[<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys(strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(Ybx _ 5 f((proj1(forallb_forall _ _))K f(Ymc _ _ Name))vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)Run).
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof(Ywf _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in*.
pose proof(YBA p en ev _ _ addr(proj1 M)Ev(YyU _ _ Globals)(Ywf _ _ Calls)Check Away)as Foot.
exact(YgR p en addr(proj1 M)Foot(_,_) (reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Lemma Ye13 {F}(s t:state 64 F)ev rec r:
mapped s ->YF s ev ->YH ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->
Yaf r ->Yuo s ev rec ->Yuo t ev rec.
Proof.
intros M E Fr Run Flow B;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(YCi s ev 16 M Fr E ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq s t ev sp rv E Read Run)as(G&_&Cells).
apply(Ye11 s t ev rec[16]);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply Cells;apply Away;cbn;auto|exact B].
- exact(Ydh3 s t ev rec(YOG s t tag ex(proj1 M)Run)B).
Qed.
End QVb.

Module QtM.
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
Import Qnr QlJ QdH QQC QSo Qcg Qmw QdX QwY Qqm QUU QU7 QSy QVb QSp Qro QAC QA5.
Local Example scalar_helpers_checked:forallb(YcCg 4)Y7C=true.
Proof. vm_compute;reflexivity. Qed.
Definition Y0X {F}(s:state 64 F)ev rec:=Ya3 s ev rec/\Yuo s ev rec/\Y0W s.
Lemma Ye14 {F} stmt(s:state 64 F)ev rec:
mapped s ->YH ev ->forall site f args,YcH f=true ->YN site f args ->
YcE stmt s(fun x=>Y0X x ev rec)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Bx&Px)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YA3 f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YF;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAc x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAb(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAa(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- split;[exact(Ye12 x z f args p ls rt ev rec o Slot Mx Ex Enter Body Bx)|].
exact(QA5.record_call stmt s M 4 site f args
((proj1(forallb_forall _ _))scalar_helpers_checked f(Ymc _ _ Slot))Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Pop;subst f;split.
+assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Ye13(set_locals ls(dec_clock x))z ev rec o Mx Ex Fr Body Good Bx).
+exact(QA5.record_call stmt s M 0 site(strlit "stack_pop")args eq_refl Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*;split.
+exact(Ye0z en z ev rec o Mx Fr Ex St Bx Width Body Good).
+refine(Ye0y en z o Mx(QA5.Ye0u x en eq_refl Px)_ Width Body Good). intros child used E' R';change(YF x child)in E';unfold YF in Ex,E';rewrite Ex in E';injection E' as<-.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord used))in R';rewrite Cur in R';injection R' as<-.
exact(conj St(Ye10 en ev rec Bx)).
Qed.

Theorem YYV {F}stmt(s t:state 64 F)ev rec fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->
Ya3 s ev rec ->Yuo s ev rec ->Y0W s ->
evaluate(stmt,s)=(r,t) ->YaW r ->Ya3 t ev rec/\Yuo t ev rec/\Y0W t.
Proof.
intros Static M Fr Live Bank Record Run Flow;set(P:=fun x:state 64 F=>Ya3 x ev rec/\Yuo x ev rec/\Y0W x).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S&Bankx&Px);split;[exact(YhZ x y ev rec E S)|split;[exact(Ydh3 x y ev rec E Bankx)|exact(QA5.Ye0u x y E Px)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Record))).
exact(Yup stmt s P Transport _(YoW stmt s P Transport YcH
(Ye14 stmt s ev rec M Fr)M fuel)M stmt Static s r t(reached_root _ _)Init Run Flow).
Qed.
End QtM.

Module Qqx.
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
Import Qnr QlJ QdH QQC QSo Qcg Qmw QdX QwY Qqm QUU QU7 QSy QVb QSp Qro QAC QA5 QtM Qi8 Qjv QbP Qqi Qba Qd9 Qbn.
Definition Ye15(ev rec a:word 64):=(exists off,off<64/\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma Y9V ev rec a:w2n rec+104<=w2n ev ->Ye15 ev rec a ->YaxR ev a.
Proof.
intros Gap[(off&L& ->)|Hi];[left;rewrite Yq by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma Ye16 {F} stmt(s:state 64 F)ev rec a value:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ye15 ev rec a ->
forall site f args,YcH f=true ->YN site f args ->
YcE stmt s(fun x=>Y0X x ev rec/\memory x a=value)site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At(Words&Old)Enter Body Good.
split;[exact(Ye14 stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite<-Old;destruct Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply YTL;[exact(Y9V ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Ywf _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YBA p en ev _ _ a(proj1 Mx)Ex(YyU _ _ Globals)
(Ywf _ _ Calls)Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(YgR p en a(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbu.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)QD8.YE2 L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YCi en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YEq en z ev sp rv Ex Read Body)as(_&_&K);exact(K a(Away 16 ltac:(lia))).
+exact(f_equal(fun d=>fst d a)(YOG en z tag ex(proj1 Mx)Body)).
- apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*;destruct Watch as[(off&Small& ->)|High].
+destruct(Ye10 en ev rec Bank)as(Beside&Cursor).
exact(Ye0x en z ev rec o Mx Fr Ex Gap St Beside Cursor Width Body Good off Small).
+exact(YdFE en z ev o Mx Fr Ex St Width Body Good a High).
Qed.

Theorem Ye17 {F}stmt(s t:state 64 F)ev rec fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Y0X s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->
forall a,Ye15 ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>Y0X x ev rec/\memory x a=memory s a).
assert(Transfer:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Old);split;[split;[exact(YhZ x y ev rec Eq Stack)|split;[exact(Ydh3 x y ev rec Eq Bank)|exact(QA5.Ye0u x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(Yup stmt s P Transfer _(YoW stmt s P Transfer YcH
(Ye16 stmt s ev rec a(memory s a)M Fr Gap Watch)M fuel)M stmt Check s r t(reached_root _ _) (conj Live eq_refl)Run Flow)).
Qed.
End Qqx.

Module Qh7.
Import Qa6.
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
Import Qnr QlJ QdH QQC QSo Qcg Qmw QdX QwY Qqm QUU QU7 QSy QVb QSp Qro QAC QA5 QtM Qi8 Qjv QbP Qqi Qba Qd9 Qbn Qqx QBk Qkn Qbe.
Definition YNB ev rec a:=Ye15 ev rec a/\a<>(rec+n2w 32)%w.
Lemma Y4B ev rec p off:
w2n rec+104<=w2n ev ->YcMO ev rec p ->off<64 ->off<>32 ->YNB ev rec(p+n2w off)%w.
Proof.
intros Gap[->|(High&Roof)]Small Diff;split.
- left;exists off;auto.
- intros Eq;apply Ydn in Eq;change(dimword 64)with 18446744073709551616 in*;lia.
- right;rewrite Yq by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma YpO root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->
(forall f,List.In f((ev,rec)::tail) ->YaxX(snd f)YayD(YNB ev rec)) /\
YbM6 root stack(YNB ev rec).
Proof.
intro Nest;destruct(YaM _ _ _ Nest)as((Fr&Gap&Rest) &Root&Older).
split.
- intros f[<-|In]i I.
+apply Y4B;[exact Gap|left;reflexivity| |];cbv[YayD List.In]in I;intuition lia.
+assert(H:YVG tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>
destruct(YaM _ _ _ Old)as(G&_);
exact(YbTx parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(High:w2n ev+280<=w2n(snd f+n2w i)%w).
{ apply(proj2(H f In));cbv[YaxV List.In YayD]in*;tauto. }
split;[now right|];intro Eq;rewrite Eq in High;rewrite Yq in High by(pose proof(w2n_lt ev);lia);lia.
- split;[apply Y4B;try assumption;lia|].
intros p In off I;apply Y4B;[exact Gap|exact(Older p In)| |];cbn[List.In]in I;intuition lia.
Qed.

Theorem YUV {F}(start s t:state 64 F)root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->spill_chain s ev rec((ev,rec)::tail) ->launch_chain start s root rec stack ->
clock t<=clock s ->(forall a,YNB ev rec a ->memory t a=memory s a) ->
spill_chain t ev rec((ev,rec)::tail) /\launch_chain start t root rec stack.
Proof.
intros Nest Spill Launch Time Mem;destruct(YpO _ _ _ _ _ Nest)as(Links&Root&Others);split.
- exact(Ypy s t ev rec _ _ Spill Links Mem).
- apply(YbM7 start s t root rec stack Launch Time);split;[exact(Mem _ Root)|].
intros p In i I;exact(Mem _(Others p In i I)).
Qed.
End Qh7.

Module Qb3.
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
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 QtM Qro.
Definition Yay {F}(s:state 64 F)child rec:=
Ya3 s child rec/\Yuo s child rec/\Y0W s.
Lemma Yer {F}(s t:state 64 F)child rec:
Yy t=Yy s ->Yay s child rec ->Yay t child rec.
Proof.
intros Eq(Stack&Bank&P);split;[exact(YhZ s t child rec Eq Stack)|split;[exact(Ydh3 s t child rec Eq Bank)|exact(QA5.Ye0u s t Eq P)]].
Qed.
Lemma Y64 {F}(s t:state 64 F)child rec err rv:
mapped s ->YH child ->w2n rec+104<=w2n child ->
Yay s child rec ->Ya s(strlit "err")err ->
evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->Yay t child rec.
Proof.
intros M Fc Gap((Ev&Cur&Empty&Pl) & (base&cap&top&B&C&T&Geo) &P)Err Run.
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 M);apply(Ycf s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,YeC child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(Yd0d s t child rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
split;[exact(YVY s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(Ye0p s t err rv M Empty P Err Run)]].
assert(H:forall i,List.In i[8;232] ->Yj t child i=Yj s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply Ydn in Eq;destruct I as[<-|[<-|[]]],J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yq in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt"))_(Ymy,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem Ye18 {F}(s t:state 64 F)child rec op fuel:
Yws YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->
mapped s ->YH child ->w2n rec+104<=w2n child ->
Yay s child rec ->evaluate(YA,s)=(None,t) ->Yay t child rec.
Proof.
intros Check Fetch M Fc Gap(Stack&Bank&P)Call;set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Yay z child rec).
{ intros z r Run Flow;unfold Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(YYV leaf en z child rec fuel r Check M Fc Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(Yer u t child rec(f_equal(@Yy _)End)).
exact(Y64 entry u child rec err v Mz Fc Gap Live Arg Body).
Qed.
End Qb3.

Module QJp.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbP QaAg Qbn Qjv Qqi Qap Qbz QaJs Qy3 QuA QY Qba QQ QU QT QbF QxW Qav Qnu Qk4.
Open Scope N_scope.

Lemma Ye19 root stack ev rec tail:
nested_frames root stack((ev,rec)::tail) ->YVG tail(fun a=>w2n ev<=w2n a).
Proof.
intros Fm;inversion Fm;subst.
- intros f I;contradiction.
- match goal with H:nested_frames _ _((?parent,?prev)::?older) |- _=>
destruct(YaM _ _ _ H)as(Geo&_);
refine(Yayb _ _ _ _(YbTx parent prev older(w2n prev)Geo(N.le_refl _)))
end;intros a High;lia.
Qed.

Theorem Ye1A {F}(s:state 64 F)root stack ev rec tail base height cap scratch:
nested_frames root stack((ev,rec)::tail) ->Yj s ev 8=panSem.Word base ->
Yj s ev 16=panSem.Word height ->Yj s ev 232=panSem.Word cap ->
w2n base+32*w2n cap<=w2n ev ->
(w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base) ->
w2n height<=w2n cap ->0<w2n cap<=1024 ->w2n scratch<=w2n rec ->
YcNI s ev rec tail/\YcBh(memory s)scratch ev rec tail=true/\
(w2n height<w2n cap ->YcNJ(memory s)ev rec tail=true).
Proof.
intros Frames B H C High Side Sp Limit Order.
destruct(YaM _ _ _ Frames)as(Geo&_).
pose proof(YbV3 ev rec tail base(w2n cap)Geo(Ye19 _ _ _ _ _ Frames)High Side)as Region.
assert(Bank:YcNI s ev rec tail)by(exists base,height,cap;auto 8).
split;[exact Bank|split].
- assert(Read:forall i,Yj s ev i=panSem.Word(Yaa(memory s)ev i))by(intros;apply loaded_word).
rewrite Read in B,H,C;injection B as B;injection H as H;injection C as C.
unfold YcBh;rewrite B,H,C,!Bool.andb_true_iff,YcBg,!N.leb_le,N.ltb_lt;intuition.
- intro Room;apply YcNK;split;[exact Bank|unfold Yiq,Ybi;rewrite H,C;cbn;lia].
Qed.
End QJp.

Module Qaqb.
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
Import QNk Qll Qag Qgp QQ Qnu QbF Qgu QVi QdG Qdh Qac Qt7 QbY Qba QaAI QV8 QUJ Qa2j QaAO QaAN Q8V QaAP QD8 QeV QVz QaAM Qa9U QxS Qa57 Qtw QcD Qgw Qc0 QaAS QQa Qep QaX Qb4 QaJ QiN Qbe QCC Qsg Qjv QqN QJ QaAY QaFT QIs QbI QeZ Qa63 Qat Qc4 QKL QUl QFt Qbn QTw QjQ.
Import SourceSemantics.
Import QCm Q9s QCp QaFg QaFf QaFe QaFk QBR QbY Qjv.
Lemma Ye1B {F}(s t:state 64 F)n:
mapped s ->Ybh s ->Yaya s ->
(forall e,YsU(dec_clock s)t e ->YTw e=true ->Ybt4 s) ->
(forall e,YsU(dec_clock s)t e ->YS7 e=true ->Ybt4 s/\Qav.Y8 s) ->
(forall e,YsU(dec_clock s)t e ->YTl e ->YTw e=false ->YS7 e=false ->
Yft s n ->exists m,Yft t m/\m<n) ->
evaluate(YV,dec_clock s)=(None,t) ->Yft s n ->exists m,Yft t m/\m<n.
Proof.
intros M Em Geo Operands Immediate Other Run Pot.
destruct(QaE.YaN YI YV(dec_clock s))as(j&W).
assert(Cleanup:YbS(dec_clock s)t j ->exists m,Yft t m/\m<n).
{ intro Step;apply(Other(frame_cleanup j)Step);[split;exact Logic.I|reflexivity|reflexivity|exact Pot]. }
destruct(YHZ(dec_clock s)t j Run W)as[Clean|Live];[exact(Cleanup Clean)|].
destruct(YayK(dec_clock s)t j(proj1 M)Run W)as[Clean|[(b&z&Ret)|(b&z&h&Failed&Path)]];[exact(Cleanup Clean)| |].
- destruct(Ybsj b)eqn:Quoted.
+unfold Ybsj in Quoted;destruct(Ybsd b)as[w|]eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
destruct(Ybsf s t b w z n M Geo Q Pot Ret)as(m&P&B);exists m;split;[exact P|lia].
+destruct(YbtA b)eqn:Push.
{ pose proof(Operands _ Ret Push)as Layout;unfold YbtA in Push;destruct(Ybt5 b)as[w|]eqn:Q;[apply N.ltb_lt in Push|discriminate].
destruct(Ybt7 s t b w z n M Geo Layout Q Pot Ret)as(m&P&B);exists m;split;[exact P|lia]. }
destruct(YbtS b)eqn:Imm.
{ destruct(Immediate _ Ret Imm)as(Lay&Ar).
destruct(YbtR s t b z n M Geo Lay Ar(YbtT b Imm)Pot Ret)as(m&P&B);exists m;split;[exact P|unfold YbtO in B;destruct(_=?_)in B;lia]. }
destruct(classical_dec(b=n2w 0 \/b=n2w 91))as[Known|No].
*apply(YayH s t b z n(proj1 M)Known(YayY s Live(fun ev rec tail Ch=>Yayc _ _ _(Geo ev rec tail Ch)))Pot Ret).
*apply(Other(opcode_returned b z)Ret);[split;[exact Quoted|split;[exact(Yaxk(dec_clock s)t b z Ret)|tauto]]|exact Push|exact Imm|exact Pot].
- destruct(Ybsj b)eqn:Quoted.
+unfold Ybsj in Quoted;destruct(Ybsd b)as[w|]eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
exact(Ybsi s t b w n M Em Geo Live Q Quoted Pot Path).
+destruct(YbtA b)eqn:Push.
{ pose proof(Operands _ Failed Push)as Layout;unfold YbtA in Push;destruct(Ybt5 b)as[w|]eqn:Q;[apply N.ltb_lt in Push|discriminate].
exact(Ybt9 s t b w n M Em Geo Layout Live Q Push Pot Path). }
destruct(YbtS b)eqn:Imm.
{ destruct(Immediate _ Failed Imm)as(Lay&Ar).
exact(Ybtf s t b n M Em Geo Lay Live Ar(YbtT b Imm)Pot Path). }
destruct(Yaxi b)eqn:B.
*assert(G:Yaya(Yl s)).
{ intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(Yr7(Yl s)s _ _ _ eq_refl Ch)). }
exact(YayQ(dec_clock s)t b n(proj1 M) (YayZ(Yl s)Live(Yayd(Yl s)M Em G)) (YQQ s(dec_clock s)n eq_refl eq_refl Pot)B Path).
*exact(Other(opcode_failed b z h)Failed(conj Quoted B)Push Imm Pot).
Qed.
End Qaqb.

Module QLg.
Import QCm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai Qcz QBK QyA Q9s Qep QBR Qju Qba QjQ QiN Qbe QaX QbY Qbn Qav Qaqb QbI QCp QQ Qaj Qau QJ Qaf Qaa QN QT QU QKL Qac Qcm QbB Qa4 QbF Qd4 QaL Qab QaJs QTw QqN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qcn Qde QaFf Qb3 Qro QJp Qqm QbP QaF Qcg QY Qy3.
Definition Ye1C {F}(s:state 64 F):=exists ev rec tail root stack,
Yay s ev rec/\spill_chain s ev rec((ev,rec)::tail) /\nested_frames root stack((ev,rec)::tail).
Theorem Ye1D {F}(s:state 64 F)d ev rec tail:
Ye1C s ->YcBm s d ev rec tail ->
YcBd ev rec tail=true/\forall hp fp scratch,YaL s hp fp scratch ->
YcNI s ev rec tail/\YcBh(memory s)scratch ev rec tail=true.
Proof.
intros(child&cur&rest&root&stack& ((E&R&Empty&Placed) &Bank&Record) &Chain&Nest) (Active&Cur&Read).
unfold YF in E;unfold YcBU in Active,Cur;rewrite E in Active;injection Active as<-;rewrite R in Cur;injection Cur as<-.
pose proof(Yls s _ _ _ Chain _(YcBV d s _ _ _ Read))as Eq;injection Eq as<-.
split;[apply YcBe;exact(proj1(YaM _ _ _ Nest))|].
intros hp fp scratch(_&_&S).
destruct Bank as(base&cap&top&B&C&T&Order&Side).
destruct Placed as(b&h&c&f&sp&B' &H&C' &Size&Limit&Low&Gap&Rest).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite S in T;injection T as<-.
destruct(Ye1A s root stack child cur rest base h cap scratch Nest B H C Gap Side Size Limit Order)
as(P&Check&_);exact(conj P Check).
Qed.
End QLg.

Module QgA.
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
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6 QNm QA5 Qro Qh7 Qqx Qb3 QtM Qkn Qba QbP Qgy Qd9 QJp QLg.
Definition Yeb {F}(s t:state 64 F)ev rec:=forall a,YNB ev rec a ->memory t a=memory s a.
Lemma Ye1E {F}(s t:state 64 F)ev rec err rv:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->Ya s(strlit "err")err ->
evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->Yeb s t ev rec.
Proof.
intros M Fr Gap(Ev&R&Empty&_)Err Run a(Watch&Done).
destruct(YnI s t ev rec err rv[]eq_refl M Empty Ev R Fr Gap Err Run)as(_&Keep).
apply Keep;split;[|exact Done]. intros i I;apply YTL;[exact(Y9V ev rec a Gap Watch)| |].
- destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;intuition lia.
Qed.

Lemma Ye1F {F}(s t:state 64 F)ev rec op fuel:
Yws YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
evaluate(YA,s)=(None,t) ->Yeb s t ev rec.
Proof.
intros Check Fetch M Fr Gap Live Call;set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->
Yay z ev rec/\Yeb s z ev rec).
{ intros z r Run Good;unfold Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
assert(Flow:YaW r)by(destruct r;exact Good||contradiction).
destruct Live as(Stack&Bank&Record);split.
- exact(YYV leaf en z ev rec fuel r Check M Fr Stack Bank Record Run Flow).
- intros a(Observe&_);exact(Ye17 leaf en z ev rec fuel r Check M Fr Gap(conj Stack(conj Bank Record))Run Flow a Observe). }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Before);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(Ye1E entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Before a Watch)).
Qed.

Definition Ye1G {F}(start s:state 64 F):=exists ev rec tail root stack,
Yay s ev rec/\nested_frames root stack((ev,rec)::tail) /\
spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack.
End QgA.

Module QkA.
Import QY.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import words.
Import SourceSemantics Parameters.
Import QG Qiy Ql9 Qai Qah Qce Qb7 Qcm QJ Qaf QT QN Qaj QbI Qau QQ Qap QdO QaL QaF Qaa Qac Qbe QaX.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qro Qh9 Qcy Qa4 QbB QKL QAC Qb3 QgA Qd4 Qqm Qcg QbF QbP Qkn Qba.

Definition Y3Q {F}(s:state 64 F):=forall ev rec,
YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
Ygq s ev/\Yuo s ev rec.

Lemma Ye1H input ctxt s0 k lower head:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
reached QG.entry_call start driver head ->lower<=clock head+1 ->Yne head ->
Y3Q head ->Ye1G start(Yc4 head).
Proof.
intros D start U P At Time Root Place;pose proof(Ye0g input ctxt s0 k lower head D U P At Time Root)as Record.
destruct Root as(ev&rec&E&C&Tag).
destruct(Ye0e input ctxt s0 k lower head ev rec D U P At Time E C)as(Fr&Floor&Gap).
destruct(Place ev rec E C)as(Stack&Bank).
pose proof(YeE input ctxt s0 k QG.entry_call driver head(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
exists ev,rec,[],rec,[];split.
- split;[exact(conj E(conj C(conj Empty Stack)))|exact(conj Bank Record)].
- split;[now constructor|split;constructor;exact Tag].
Qed.




Definition Ye1I {F}(start:state 64 F):=forall lower,
YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
forall head x,reached QG.entry_call start driver head ->QbB.driver_prefix head x ->
Yao Yar x=true ->lower+1<=clock x ->Ye1G start x.




Lemma Ye1J {F}(start:state 64 F):Ye1I start ->
forall lower,YD QG.entry_call start(lower+1) ->YC QG.entry_call start(lower+1) ->
Ye0h start(lower+1).
Proof.
intros All lower U P head x y At Past On Step Active Time _.
destruct(All lower U P head y At(prefix_next head x y Past On Step)Active Time)
as(ev&rec&tail&root&stack& (_&_&Record) &_);exact Record.
Qed.
End QkA.

Module Qaqc.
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
Import QBo QGQ Qnr Qzm Qrb QwR QwY QbI QaG Qd3 Qce QnO Qcg QBk QbZ Qbn Qqm QHS Qc4 Qb4 Qa6.
Definition YKk {F}(s:state 64 F)child rec parent:=
Ya3 s child rec/\Yuo s child rec/\holds(suspended_output parent rec)(memory s).
Lemma Ye1K {F}(s t:state 64 F)child rec parent:
Yy t=Yy s ->YKk s child rec parent ->YKk t child rec parent.
Proof.
intros Eq(Stack&Bank&P);split;[exact(YhZ s t child rec Eq Stack)|split;[exact(Ydh3 s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)]].
Qed.
Lemma Ye1L {F}(s t:state 64 F)child rec parent err rv:
mapped s ->YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
YKk s child rec parent ->Ya s(strlit "err")err ->
evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->YKk t child rec parent.
Proof.
intros M Fc Fp Gap Above((Ev&Cur&Empty&Pl) & (base&cap&top&B&C&T&Geo) &P)Err Run.
assert(Cells:YdS child)by(apply YkJ;rewrite<-(proj2 M);apply(Ycf s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,YeC child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(Yd0d s t child rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
split;[exact(YVY s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(Ydh2 s t child parent rec Fp Fc Gap Above Keep P)]].
assert(H:forall i,List.In i[8;232] ->Yj t child i=Yj s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply Ydn in Eq;destruct I as[<-|[<-|[]]],J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yq in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt"))_(Ymy,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem Ye1M {F}(s t:state 64 F)child rec parent op fuel:
Yws YcH fuel op=true ->eval s Yaq=Some(ValWord op) ->
mapped s ->YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->
YKk s child rec parent ->evaluate(YA,s)=(None,t) ->YKk t child rec parent.
Proof.
intros Check Fetch M Fc Fp Gap Above(Stack&Bank&P)Call;set(en:=Ya0 s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->YKk z child rec parent).
{ intros z r Run Flow;unfold Yws in Check;destruct(Ygc op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yk4 _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Ye0n leaf en z child rec parent fuel r Check M Fc Fp Gap Above Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(Ye1K u t child rec parent(f_equal(@Yy _)End)).
exact(Ye1L entry u child rec parent err v Mz Fc Fp Gap Above Live Arg Body).
Qed.
End Qaqc.

Module Qaqd.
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
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm.
Lemma Ye1N {F}(s t:state 64 F)ev rec parent:
YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->
globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
YKk s ev rec parent ->YKk t ev rec parent.
Proof.
intros(Lo&Roof&_) (_&RoofP&_)Gap Above Gl Mem((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof;change(w2n parent+280<=2965299200)in RoofP.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- eapply holds_local;[|exact Packet].
intros addr[(i&I& ->)|(i&I& ->)];apply Mem;destruct I as[<-|[<-|I]];try destruct I as[<-|[]];try contradiction;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Ye1O {F}(s t:state 64 F)ev rec parent hp nbytes r:
mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
YKk s ev rec parent ->evaluate(YPn,s)=(r,t) ->Yaf r ->
YKk t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCN s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCP s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQu,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCO x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCQ x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:YKk u ev rec parent).
{ apply(Ye1N s u ev rec parent Fr Fp Gap Above Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yz)with scratchStart in Fit;lia]. }
destruct Lu as(Stack&Bank&Packet);apply(Ye1K z t ev rec parent(eq_trans End Last)).
apply(Ye0n YQu u z ev rec parent 2 r immediate_tail_checked Mu Fr Fp Gap Above Stack Bank Packet Tail).
destruct r;exact Good||exact Logic.I.
Qed.
End Qaqd.

Module Qfb.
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
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qaqc QHS QwY Qcg Qqm Qb3 QtM Qro Qbz.
Lemma Ye1P {F}(s t:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->
globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->
Yay s ev rec ->Yay t ev rec.
Proof.
intros(Lo&Roof&_)Gap Gl Mem((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YF in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YF;rewrite Gl;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yj t rec off=Yj s rec off).
{ intros off Small;apply Mem;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Yaa in*.
change(YYh(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !K by lia.
Qed.
Import QgA Qqx Qh7.
Theorem Ye1Q {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yay s ev rec ->evaluate(YPn,s)=(r,t) ->Yaf r ->
Yay t ev rec/\Yeb s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCN s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCP s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQu,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCO x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCQ x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:Yay u ev rec).
{ apply(Ye1P s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yz)with scratchStart in Fit;lia]. }
assert(Flow:YaW r)by(destruct r;exact Good||exact Logic.I).
pose proof(Ye17 YQu u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Cells.
destruct Lu as(Stack&Bank&Packet);split.
- apply(Yer z t ev rec(eq_trans End Last)).
exact(YYV YQu u z ev rec 2 r immediate_tail_checked Mu Fr Stack Bank Packet Tail Flow).
- intros addr(Watch&_);rewrite(f_equal fst(eq_trans End Last):memory t=memory z), (Cells addr Watch).
rewrite Outside;[now rewrite Mem|right];change(w2n Yz)with scratchStart in Fit.
destruct Watch as[(off&Small& ->)|HiAddr];[rewrite Yq by(pose proof(w2n_lt ev);lia)|];lia.
Qed.

Import Qa1 Qgw QXS Q0Q Q1a Qah Qcg Qaqc QHS Qaqd QGQ Qzm Qc4 Qb4.
Lemma Ye1R {F}(s t:state 64 F)ev rec hp nbytes r:
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Yay s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->Yay t ev rec/\Yeb s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVB s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;split.
+exact(YYV(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Good).
+intros addr(W&_);exact(Ye17 _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Good addr W).
- pose proof(YYV(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(Ye17 _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhE s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
destruct(Ye1Q u t ev rec hp nbytes r(YQ _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)as(Next&After);split;[exact Next|].
intros addr W;exact(eq_trans(After addr W)(Before addr(proj1 W))).
Qed.
Theorem Ye1S {F} b(s t:state 64 F)ev rec hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Yay s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yay t ev rec/\Yeb s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YbtH b Range)as L.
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
destruct(Ye1R en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next&Keep).
split;[exact(Yer u t ev rec End Next)|intros addr W;rewrite(f_equal fst End:memory t=memory u);exact(Keep addr W)].
Qed.
Theorem Ye1T {F}(s t:state 64 F)ev rec hp b:
YdCe b=true ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->Yay s ev rec ->
evaluate(YA,s)=(None,t) ->Yay t ev rec/\Yeb s t ev rec.
Proof.
intros Test Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(conj(Ye18 s t ev rec _ 3 Static Fetch M Fr Gap Live Call)(Ye1F s t ev rec _ 3 Static Fetch M Fr Gap Live Call)). }
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
set(en:=Ya0 s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Yay z ev rec/\Yeb s z ev rec).
{ intros z r Run Good;exact(Ye1S b en z ev rec hp r(conj A B)eq_refl M Fr Low Gap Hp Hi Live Run Good). }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- destruct(Transfer z _ Run eq_refl)as(Lz&Before);pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;split.
+apply(Yer u t ev rec(f_equal(@Yy _)End));exact(Y64 entry u ev rec err v Mz Fr Gap Lz Arg Body).
+intros addr Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(eq_trans(Ye1E entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body addr Watch)(Before addr Watch)).
Qed.
Lemma YcD {F}(s:state 64 F)ev rec:
Yay s ev rec ->scratchStart<=w2n rec.
Proof.
intros((_&_&_&base&height&cap&fp&top&_&_&_&_&_&_&_&T&_&Low&Gap&_) & (b&c&top' &_&_&T' &Below&_) &_).
rewrite T in T';injection T' as<-;lia.
Qed.
End Qfb.

Module Q2b.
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

Import Qlb QeT QcC.


Import QoK Qbo Qeb QaB Qn4 QXl Quz.
Local Abbreviation optional_tail:=(YmO(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import Qno Qam Qcw QaN.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import Qeu QdT.
Local Abbreviation Ye1U:= (Yh guestFn_get_pre_tx_storage).
Definition Yco:=match Ye1U with DecCall _ _ _ _(Seq _(Seq _ q)) =>q|_=>Skip end.
Lemma Ye1V {F}(s t:state 64 F)v:code s=Yi ->
evaluate(Yh guestFn_stor_lookup,s)=(Some(panSem.Return v),t) ->Yl t=Yl s.
Proof.
intros C Run;set(p:=Yh guestFn_stor_lookup)in*.
refine(YLm p s(fun st=>st=Yl s)C(fun _=>false)
(fun f=>bool_decide(f=strlit "htab_get"))_ ltac:(intros q H;discriminate H)p eq_refl s t _(reached_root _ _)Run I eq_refl).
intros f vs q ls rt H L entry finish r At E Initial;apply bool_decide_spec in H;subst f.
lookup_merge_table_body L(Yh guestFn_htab_get).
rewrite(Yyj entry finish r(YP _ _ C _ _ At)E);exact Initial.
Qed.
Theorem Ye1W {F} root(start s t:state 64 F)addr val:
reached root start Ye1U s ->code s=Yi ->Ya s(strlit "addr")addr ->
evaluate(Ye1U,s)=(Some(panSem.Return val),t) ->
Yl t=Yl s \/exists en fin before last rv,
reached root start(Yh guestFn_record_pre_state_read)en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\
evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\
Yl before=Yl fin/\Ya before(strlit "addr")addr/\
reached root start Yco before/\evaluate(Yco,before)=(Some(panSem.Return val),last) /\Yl t=Yl last.
Proof.
intros At C Key Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yyr _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ye1V st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip)(Seq record_call Yco),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;left;exact Frame.
- change(evaluate(Seq record_call Yco,after)=(Some(panSem.Return val),last))in Tail.
destruct(YaD record_call _ _ _ _ eq_refl Tail)as(before&Mark&End).
assert(SeqVisit:reached root start(Seq record_call Yco)after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start Yco before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Yc1 after before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call after(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K|auto]]]]].
Qed.
End Q2b.

Module Qaqe.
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
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QaD QY Q8x QbD Qam Qcx Qak Qax Qih QjD Q2b.
Definition Ye1X:=Eval vm_compute in grow_preparation 18[strlit "ws_get_storage"].
Definition Ye1Y f:=negb(bool_decide(f=strlit "htab_set")) &&existsb(fun k=>bool_decide(f=k))Ye1X.
Definition Ye1Z:=excludes_site YFF Ye1Y.
Definition YvM:=Yh guestFn_ws_storage_trie.
Definition Ye1a(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=strlit "ws_storage_trie")||YaG YFF Ye1Y d.
Example closed_cache_call_check:forallb Ye1a(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example cache_decl:FLOOKUP Yi(strlit "ws_storage_trie")=Some([(strlit "root",One)],(YvM,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ye1b fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb Ye1a fs=true ->
f<>strlit "ws_storage_trie" ->Ye1Y f=true ->Ye1Z b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold Ye1a,YaG in T;cbn[fst snd]in T;rewrite A in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma Ye1c {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->Ye1Y f=true ->Ye1Z b=true \/b=YvM.
Proof.
intros C(vs&_&L&_)A;destruct(decide(f=strlit "ws_storage_trie"))as[->|N];[right;exact(Yai _ _ _ _ _ _ _ _ _ C cache_decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Ye1b _ _ _ _ _ D closed_cache_call_check N A).
Qed.
Lemma Ye1d {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->Ye1Z p=true ->Ye1Z q=true \/q=YvM.
Proof.
intros C Step;destruct Step;unfold Ye1Z;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(Ye1c _ _ _ _ _ _ C H);destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(Ye1c _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem Ye1e {F}(start s:state 64 F):code start=Yi ->
reached Yco start(Yh guestFn_htab_set)s ->exists en,reached Yco start YvM en/\reached YvM en(Yh guestFn_htab_set)s.
Proof.
intros C R;assert(All:forall p u,reached Yco start p u ->Ye1Z p=true \/exists en,reached Yco start YvM en/\reached YvM en p u).
{ intros p u Site;induction Site;[left;reflexivity|].
destruct IHSite as[Safe|(en&At&Within)].
- destruct(Ye1d _ _ _ _(YP _ _ C _ _ Site)H Safe)as[S| ->];[left;exact S|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.
End Qaqe.

Module Qaqf.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qjn QjD Qc5 QN QT QJ Qaf Qax QFJ QU Qaa QY Qbl.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).


Definition merge_helpers:=Eval vm_compute in grow_preparation 18[strlit "htab_union_into";strlit "htab_new";strlit "htab_get";strlit "htab_item";strlit "htab_set"].
Definition Ye1f f:=existsb(fun k=>bool_decide(f=k))merge_helpers.
Definition Ye1g:=match declaration_named(strlit "bouter")body with Some(Dec _ _ _ q)=>q|_=>Skip end.
End Qaqf.

Module Q6F.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye1h:=Op Sub[loc "n";Const(n2w 1)].
Definition Ye1i i:=Op Add[loc "p";Panop Mul[i;loc "esz"]].
Definition Ye1j:=If(Cmp NotEqual(loc "i")Ye1h)
(copy_call(Ye1i(loc "i"))(Ye1i Ye1h)(loc "esz"))Skip.
Definition Ye1k:=Store(Op Add[loc "l";Const(n2w 8)])Ye1h.
Definition Ye1l:=Seq Ye1j(Seq Ye1k(panLang.Return(Const(n2w 0)))).
Lemma Ye1m {F}(s t:state 64 F)data i n width:
code s=Yi ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(Ye1j,s)=(None,t) ->
locals t=locals s/\YdH s t(w2n data)(n*width).
Proof.
intros C P I W Less Pos Small Fit E.
unfold Ye1j in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp NotEqual(loc "i")Ye1h))as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|rewrite(evaluate_eqn Skip)in E;injection E as<-;split;[reflexivity|intros a _;reflexivity]].
assert(D:eval s(Ye1i(loc "i"))=Some(ValWord(data+n2w(i*width))%w)).
{ unfold Ye1i;cbn[eval extra.OPT_MMAP loc];rewrite P,I,W.
change(Some(ValWord(data+((n2w i*n2w width)+n2w 0))%w)=Some(ValWord(data+n2w(i*width))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(End:(i+1)*width<=n*width)by(apply N.mul_le_mono_r;lia).
assert(Addr:w2n(data+n2w(i*width))%w=w2n data+i*width)by(apply Yq;nia).
destruct(copy_call_range s t(Ye1i(loc "i")) (Ye1i Ye1h) (loc "esz")_ width C D W Small ltac:(rewrite Addr;nia)E)as(L&Writes).
split;[exact L|intros a[Before|After];apply Writes;rewrite Addr;[left|right];nia].
Qed.
Theorem Ye1n {F}(s t:state 64 F)l data i n width ret:
code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->
Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->
i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(Ye1l,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L P I Nn W Less Pos Small Fit E a NotHeader Outside.
destruct(YaD Ye1j _ s t ret eq_refl E)as(u&Move&Tail).
destruct(Ye1m s u data i n width C P I W Less Pos Small Fit Move)as(Loc&Frame).
destruct(YaD Ye1k _ u t ret eq_refl Tail)as(z&Store&Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn[eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u Ye1h=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold Ye1h;cbn[eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(YbH u z _ _ _ _ A V Store)as(_&_&Other).
change(memory z a=memory s a);rewrite Other by exact NotHeader;exact(Frame a Outside).
Qed.
End Q6F.

Module Q5d.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0.
Definition Ye1o:=Cmp Equal(panLang.Load One(Ye1i(loc "i")))(loc "idx").
Definition YU2:=Seq(If Ye1o Ye1l Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition remove_guard:=Cmp Less(loc "i")(loc "n").
Lemma Ye1p {F}(s t:state 64 F)r:evaluate(Ye1l,s)=(r,t) ->
match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold Ye1l;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Ye1j,s))as[[z|]u]eqn:A.
- intros[= <- <-];pose proof(Yio Ye1j eq_refl _ _ _ A)as E;destruct z;simpl in*;auto.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Ye1k,u))as[[z|]v]eqn:B.
+intros[= <- <-];pose proof(Yio Ye1k eq_refl _ _ _ B)as E;destruct z;simpl in*;auto.
+rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma Ye1q {F}(s t:state 64 F)i r:Ya s(strlit "i")(n2w i) ->evaluate(YU2,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>evaluate(Ye1l,s)=(Some(panSem.Return rv),t)
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold YU2 in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Ye1o)as[[[w]| | ]|]in E;try solve[injection E as<- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(Ye1l,s))as[[res|]u]eqn:R in E;[|contradiction(Ye1p _ _ _ R)].
injection E as<- <-;pose proof(Ye1p _ _ _ R)as X;destruct res;cbn in*;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybd _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.

Theorem Ye1r {F}(l data:word 64)n width a:
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->
forall i(s t:state 64 F)r,i<=n ->code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->
Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->
evaluate(While remove_guard YU2,s)=(r,t) ->(r=None \/exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Pos Small Fit Head Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->t r Le C L P Id Nn W E G.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as<- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(YU2,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(Ye1q(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
injection E as<- <-;eapply(Ye1n(dec_clock s)u l data i n width);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.

Import QY Qak QcX QQ7 QdR.
Lemma YU6 {F}(s:state 64 F)l off value v:
Ya s(strlit "l")l ->Yj s l off=panSem.Word value ->
eval s(Ykn(strlit "l")off)=Some v ->v=ValWord value.
Proof.
intros L H E;destruct(Yg0 _ _ _ E)as(w& ->).
destruct(YKK s _ _ w E)as(p&P&Cell);unfold Ya in P;rewrite L in P;injection P as<-;congruence.
Qed.
Theorem Ye1s {F}(s t:state 64 F)l data n width ret:
code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word(n2w n) ->
0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->
evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->
forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L W D Nn Pos Small Fit E a Head Away.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count&u&Read&Tail& ->).
pose proof(YU6 s l 8(n2w n)count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YU6 _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq(While remove_guard YU2)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard YU2,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->memory u a=memory s a).
{ intros q r Run Flow;apply(Ye1r l data n width a Pos Small Fit Head Away 0 start q r ltac:(lia)C);try assumption;
unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard YU2,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;apply(H q _ R);auto.
Qed.
End Q5d.

Module QUK.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL Qa0.
Theorem Ye1t {F}(s t:state 64 F)l hp count width:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->width*count*2<dimword 64 ->
Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w count) ->
Ya s(strlit "n")(n2w count) ->Ya s(strlit "l")l ->
evaluate(YdW8,s)=(None,t) ->
Yj t l 0=panSem.Word hp/\Yj t l 16=panSem.Word(n2w(count*2)) /\
(forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+width*count*2<=w2n Yz/\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[YdW8 Yh guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_=>
assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);
destruct(YcUj s t _ e tail _ hp M Hp Limit A Run)as(b&fin&Mb&Lb&Mem&H&Room&Hi&Tail&Mt&_&_&End)
end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by exact Size.
destruct(Ya4 _ _ _ _ Tail)as(u&Copy&Stores);destruct(Ya4 _ _ _ _ Stores)as(v&Put&SetCap).
assert(B:Ya b(strlit "np")hp/\Ya b(strlit "esz")(n2w width) /\Ya b(strlit "n")(n2w count) /\Ya b(strlit "cap")(n2w count) /\Ya b(strlit "l")l)by(unfold Ya;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np&Esb&Nb&Cb&Lb').
lazymatch type of Copy with evaluate(Call _ _[?dst;?src;?len],_)=_=>
assert(Len:eval b len=Some(ValWord(n2w(width*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w width:word 64)*n2w count)%w))=Some(ValWord(n2w(width*count))));now rewrite word_mul_n2w);
destruct(copy_call_range b u dst src len hp(width*count) (proj1 Mb)Np Len ltac:(change(w2n(Yab hp(n2w(width*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yz);lia)Copy)as(Loc&Keep)
end.
assert(Lu:Ya u(strlit "l")l)by(unfold Ya;now rewrite Loc).
assert(Npu:Ya u(strlit "np")hp)by(unfold Ya;now rewrite Loc).
destruct(YbH u v _(Var Local(strlit "np"))_ hp(Ybd u _ l(n2w 0)Lu)Npu Put)as(_&Base&Other).
pose proof(proj1(Ybj _ _ _ _ Put))as Lv.
assert(Lv':Ya v(strlit "l")l)by(unfold Ya;now rewrite Lv,Loc).
assert(Cv:Ya v(strlit "cap")(n2w count))by(unfold Ya;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_=>
assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);
destruct(YbH _ _ _ _ _ _(Ybd v _ l(n2w 16)Lv')Val SetCap)as(_&NewCap&OtherCap)end.
split;[unfold Yj;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold Yj;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold YcQ;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(Ybj _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End QUK.

Module QU1.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK.
Theorem Ye1u {F}(s t:state 64 F)l hp count width rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->width*count*2<dimword 64 ->
Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w count) ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
rv=ValWord(hp+n2w count*n2w width)%w/\Yj t l 0=panSem.Word hp/\Yj t l 8=panSem.Word(n2w(count+1)) /\Yj t l 16=panSem.Word(n2w(count*2)) /\w2n hp+width*count*2<=w2n Yz/\
forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->
(forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in*;set(esz:=n2w width:word 64)in*.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YsZ s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YsZ one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")n/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaD p q _ _ _ eq_refl SeqRun)as(g&Guard&Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(Ye1t entry g l hp count width M H Lim Room Se Ce Ne Le Guard)as(Data&Cap' &Bindings&Span&Keep).
assert(Lg:Ya g(strlit "l")l/\Ya g(strlit "n")n/\Ya g(strlit "esz")esz)by(unfold Ya;rewrite !Bindings;auto).
destruct Lg as(Lg&Ng&Sg).
destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbH _ _ _ _ _ _(Ybd g _ l(n2w 8)Lg) (Ybd g _ n(n2w 1)Ng)Put)as(_&New&Other).
pose proof(proj1(Ybj _ _ _ _ Put))as Loc.
assert(Lu:Ya u(strlit "l")l/\Ya u(strlit "n")n/\Ya u(strlit "esz")esz)by(unfold Ya;rewrite Loc;auto).
destruct Lu as(Lu&Nu&Su).
assert(Du:Yj u l 0=panSem.Word hp).
{ unfold Yj;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u(Op Add[?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn[eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn[eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(YsZ u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as<- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u(l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.
End QU1.

Module QsC.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0.
Definition outside_bytes(a ptr:word 64)(bytes:N):=w2n a+8<=w2n ptr \/w2n ptr+bytes<=w2n a.
Definition YBv {F}(s:state 64 F)l data(hp:word 64)count cap width frame:=
Yfa s l data count cap/\count<=cap/\0<cap/\0<width/\w2n data+cap*width<=w2n Yz/\
forall a,cells frame a ->w2n a+8<=w2n hp/\outside_bytes a data(cap*width) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w.
Theorem Ye1v {F}(s t:state 64 F)l data hp count cap width frame rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->
YBv s l data hp count cap width frame ->
evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yz/\
forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Proof.
intros M H Limit L W((D&Nn&K) &Size&Cap&Width&Span&Apart)Run.
assert(Fit:cap<dimword 64/\width*cap*2<dimword 64).
{ change(w2n Yz)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(N.lt_ge_cases count cap)as[Spare|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Spare).
destruct(YcMk s t l data(n2w count)(n2w cap)(n2w width)rv L W D Nn K Lt Run)as(-> &New&Keep).
exists(data+n2w count*n2w width)%w;split;[reflexivity|].
assert(R:count*width+width<=cap*width)by nia.
rewrite word_mul_n2w;assert(Index:w2n(data+n2w(count*width))%w=w2n data+count*width)by(apply Yq;pose proof(w2n_lt Yz);lia).
split;[rewrite Index;lia|intros a Own;destruct(Apart a Own)as(Old&Away&Head);split;[unfold outside_bytes in*;rewrite Index;lia|apply Keep,Head;cbn;auto]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(Ye1u s t l hp count width rv M H Limit(proj2 Fit)L W Nn K Run)as(-> &_&_&_&Room&Keep).
exists(hp+n2w count*n2w width)%w;split;[reflexivity|];rewrite word_mul_n2w.
assert(End:count*width+width<=width*count*2)by nia.
assert(Index:w2n(hp+n2w(count*width))%w=w2n hp+count*width)by(apply Yq;pose proof(w2n_lt Yz);nia).
split;[rewrite Index;nia|intros a Own;destruct(Apart a Own)as(Old&Away&Head);split;[left;rewrite Index;lia|apply Keep;[left;exact Old|exact Head]]].
Qed.
End QsC.

Module Qaqg.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY.
Definition Ye1w:=panLang.Return(Ye1i(loc "i")).
Definition Ye1x:=Seq(If Ye1o Ye1w Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition YIX:=While remove_guard Ye1x.
Lemma Ye1y {F}(s t:state 64 F)data i width r:Ya s(strlit "i")(n2w i) ->
Ya s(strlit "p")data ->Ya s(strlit "esz")(n2w width) ->evaluate(Ye1x,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>rv=ValWord(data+n2w(i*width))%w
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id P W E;unfold Ye1x in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Ye1o)as[[[test]| | ]|]in E;try solve[injection E as<- <-;exact I].
destruct(negb _)in E.
- unfold Ye1w in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body Ye1i loc eval extra.OPT_MMAP]in E;rewrite P,Id,W in E.
injection E as<- <-;change(ValWord(data+((n2w i*n2w width)+n2w 0))%w=ValWord(data+n2w(i*width))%w);rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybd _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem Ye1z {F}data n width i(s t:state 64 F)rv:
i<=n ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->
evaluate(YIX,s)=(Some(panSem.Return rv),t) ->
exists j,j<n/\rv=ValWord(data+n2w(j*width))%w.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->Le P Id Nn W E.
unfold YIX in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try discriminate E.
destruct(negb _)eqn:On in E;[|discriminate E].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(Ye1x,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(Ye1y(dec_clock s)u data i width _ Id P W Row)as Case.
- destruct res;try discriminate E;try contradiction;injection E as<- <-;exists i;auto.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Qaqg.

Module Qaqh.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw.
Definition Ye20:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";loc "esz"]
(Seq(Store(loc "e")(loc "idx"))(panLang.Return(loc "e"))).
Lemma Ye21 {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->
YBv s l data hp count cap width frame ->
evaluate(Ye20,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yz/\forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Proof.
intros M H High L W Id Layout E.
destruct(Ya8 _ _ _ _ _ _ _ _ E)as(vs&body&ls&rt&slot&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:YBv entry l data hp count cap width frame)by exact Layout.
destruct(Ye1v entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(ptr& -> &End&Keep).
destruct(YcO _ _ _ _ _ _ Tail)as(u&Put&Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(S:Ya writer(strlit "e")ptr)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(YbH writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_&_&Cells).
pose proof(proj1(Ybj _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn[evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as<- <-.
exists ptr;split;[reflexivity|split;[exact End|]].
intros a Owned;destruct(Keep a Owned)as(Away&Before);split;[exact Away|change(memory u a=memory s a);rewrite Cells;[exact Before|]].
intros ->;destruct Layout as(_&_&_&Pos&_);unfold outside_bytes in Away;lia.
Qed.
End Qaqh.

Module Q4i.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Qaqh QqY.
Theorem Ye22 {F}(s t:state 64 F)l data hp count cap width frame idx rv:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->
YBv s l data hp count cap width frame ->
evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->
exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yz/\forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Proof.
intros M H High L W Id Layout Run;pose proof Layout as((D&Nn&K) &Count&Cap&Width&Span&Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
pose proof(YsZ s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YsZ _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq YIX Ye20,start)=(Some(panSem.Return rv),z))in Final.
assert(At:Ya start(strlit "p")data/\Ya start(strlit "i")(n2w 0) /\Ya start(strlit "n")(n2w count) /\Ya start(strlit "esz")(n2w width) /\Ya start(strlit "l")l/\Ya start(strlit "idx")idx).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P&J&N&Sz&Ll&Ix).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(YIX,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(Ye1z data count width 0 start z rv ltac:(lia)P J N Sz R)as(j&Lt& ->).
pose proof(YHX YIX eq_refl start z _(proj1 M)R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply Yq;pose proof(w2n_lt Yz);lia).
exists(data+n2w(j*width))%w;split;[reflexivity|split;[rewrite Addr;lia|]].
intros a A;destruct(Apart a A)as(_&Away&_);split;[unfold outside_bytes in*;rewrite Addr;lia|exact(f_equal(fun x=>memory x a)Fr)].
- pose proof(YHX YIX eq_refl start q _(proj1 M)R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(G:globals q=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybk(strlit "l")YIX eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:Ya q(strlit "esz")(n2w width))by(unfold Ya;rewrite(Ybk(strlit "esz")YIX eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:Ya q(strlit "idx")idx)by(unfold Ya;rewrite(Ybk(strlit "idx")YIX eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:Yo q hp)by(unfold Yo;rewrite G;exact H).
assert(Aq:YBv q l data hp count cap width frame)by(unfold YBv,Yfa,Yj;rewrite Mem;exact Layout).
destruct(Ye21 q z l data hp count cap width frame idx rv(YQ _ _ _ _ R M)Hq High Lq Wq Iq Aq Final)as(ptr&V&End&Keep).
exists ptr;split;[exact V|split;[exact End|]];intros a Own;destruct(Keep a Own)as(SlotAway&E);split;[exact SlotAway|change(memory z a=memory s a);now rewrite E,Mem].
Qed.
End Q4i.

Module Q65.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf QaHk.
Definition Ye23:=Yc3V(strlit "st_le64")(loc "kb")(Var Global(strlit "bal_index")).
Definition Ye24 src off len:=copy_call(increment(strlit "kb")(n2w off))(Var Local src)(Const(n2w len)).
Definition YBB p:=p=Ye23 \/p=Ye24(strlit "addr")8 20 \/p=Ye24(strlit "key")28 32.
Lemma YLk {F}(s t:state 64 F)buf p:
YBB p ->code s=Yi ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->
evaluate(p,s)=(None,t) ->locals t=locals s/\YdH s t(w2n buf)64.
Proof.
intros Piece C K Fit Run.
assert(Part:forall src off len,0<len ->off+len<=64 ->evaluate(Ye24 src off len,s)=(None,t) ->
locals t=locals s/\YdH s t(w2n buf)64).
{ intros src off len Pos Room E;assert(A:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yq;lia).
destruct(Qgv.copy_call_range s t _(Var Local src) (Const(n2w len))_ len C(Ybd s _ _(n2w off)K)eq_refl ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite A;lia)E)as(L&W).
split;[exact L|intros a Away;apply W;rewrite A;lia]. }
destruct Piece as[->|[->| ->]];[|apply(Part _ 8 20 ltac:(lia)ltac:(lia)Run)|apply(Part _ 28 32 ltac:(lia)ltac:(lia)Run)].
assert(Fn:FLOOKUP Yi(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le64,One)))by(vm_compute;reflexivity).
destruct(Yc3X _ _ _ _ _ Fn ltac:(discriminate)Yc3a F s t(loc "kb")_ buf C K ltac:(lia)Run)as(L&W).
split;[exact L|intros a Away;apply W;lia].
Qed.
End Q65.

Module Qaqi.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn.
Definition Ye25 off:exp 64:=match off with 0=>loc "rec"|_=>increment(strlit "rec")(n2w off)end.
Lemma Ye26 {F}(s:state 64 F)rec off:
Ya s(strlit "rec")rec ->eval s(Ye25 off)=Some(ValWord(rec+n2w off)%w).
Proof. intros R;destruct off;[rewrite(proj1 WORD_ADD_0);exact R|apply Ybd;exact R]. Qed.
Lemma Ye27 {F}(s t:state 64 F)rec width off value a:
mapped s ->Ya s(strlit "rec")rec ->off<width ->w2n rec+width<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(Store(Ye25 off)value,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M R Off Fit Old Put.
eapply(YrW s t _ _ _(w2n rec)M(Ye26 s rec off R));[rewrite Yq by lia;lia|exact Put|lia].
Qed.
Lemma Ye28 {F}(s t:state 64 F)rec src a:code s=Yi ->Ya s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->
evaluate(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32)),s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E;assert(A:w2n(rec+n2w 48)%w=w2n rec+48)by(apply Yq;lia).
destruct(Qgv.copy_call_range s t _ src(Const(n2w 32))_ 32 C(Ybd s _ _(n2w 48)R)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite A;lia)E)as(_&W).
apply W;left;rewrite A;lia.
Qed.
Definition Ye29:prog 64:=Call(Some(None,None))(strlit "memzero")[loc "rec";Const(n2w 80)].
Lemma Ye2A {F}(s t:state 64 F)rec a:code s=Yi ->Ya s(strlit "rec")rec ->
w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(Ye29,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E.
destruct(YbC _ _ _ _ _ E Logic.I)as(vs&b&ls&rt&val&u&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite R in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,YWj in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YdBs entry rec 80 a eq_refl eq_refl ltac:(vm_compute;reflexivity)Fit(or_introl Old))as Sep.
exact(YgR(Yh guestFn_memzero)entry a C Sep(_,entry) (reached_root _ _)eq_refl _ _ Run).
Qed.
End Qaqi.

Module Qaqj.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn Qaqi QNZ Qbo Qab.
Section Fill.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64)(width:N).
Hypothesis M:mapped start.
Hypothesis Key:w2n buf+64<=w2n a.
Hypothesis Old:w2n a+8<=w2n rec.
Hypothesis Fit:w2n rec+width<=dimword 64.
Hypothesis Setter:forall(vs:list(panSem.v 64))body ls rt en u val,
lookup_code Yi(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->
evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Definition Ye2B p:=forall(s t:state 64 F),reached root start p s ->Ya s(strlit "kb")buf ->
Ya s(strlit "rec")rec ->evaluate(p,s)=(None,t) ->memory t a=memory s a.


Lemma Ye2C off value:off<width ->Ye2B(Store(Ye25 off)value).
Proof. intros Off s t At K R E;exact(Ye27 s t rec width off value a(path_mapped _ _ _ _ M At)R Off Fit Old E). Qed.
Lemma Ye2D src:80<=width ->Ye2B(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32))).
Proof. intros Size s t At K R E;apply(Ye28 s t rec src a(YP _ _(proj1 M)_ _ At)R ltac:(lia)Old E). Qed.
Lemma Ye2E:80<=width ->Ye2B Ye29.
Proof. intros Size s t At K R E;exact(Ye2A s t rec a(YP _ _(proj1 M)_ _ At)R ltac:(lia)Old E). Qed.
Lemma Ye2F args:Ye2B(Call(Some(None,None))(strlit "htab_set")args).
Proof.
intros s t At K R E;destruct(Yc1 s t None _ _ E)as(b&ls&rt&val&u&Entry&Run&End&Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs&A&Look&Tick);rewrite(YP _ _(proj1 M)_ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Setter vs b ls rt _ u val Look Enter Run)).
Qed.
Lemma Ye2G p q:framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->Ye2B p ->Ye2B q ->Ye2B(Seq p q).
Proof.
intros Fk Fr P Q s t At K R E;destruct(Ya4 _ _ _ _ E)as(u&A&B).
pose proof(P _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K R A)as First.
rewrite<-First;apply(Q _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A)));[unfold Ya;rewrite(Ybk _ _ Fk _ _ _ A Logic.I)|unfold Ya;rewrite(Ybk _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma Ye2H g p:Ye2B p ->Ye2B(If g p Skip).
Proof.
intros P s t At K R E;destruct(YbMS _ _ _ _ _ _ _ At E)as[(Sub&A)|(_&SkipE)];[exact(P _ _ Sub K R A)|rewrite evaluate_eqn in SkipE;now injection SkipE as<-].
Qed.
Definition Ye2I p:=forall(s t:state 64 F)rv,reached root start p s ->Ya s(strlit "kb")buf ->
Ya s(strlit "rec")rec ->evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Lemma Ye2J p q:falls_through p=true ->framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->Ye2B p ->Ye2I q ->Ye2I(Seq p q).
Proof.
intros Fall Fk Fr P Q s t rv At K R E;destruct(YaD _ _ _ _ _ Fall E)as(u&A&B).
pose proof(P _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K R A)as First.
rewrite<-First;apply(Q _ _ rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A)));[unfold Ya;rewrite(Ybk _ _ Fk _ _ _ A Logic.I)|unfold Ya;rewrite(Ybk _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma Ye2K e:Ye2I(panLang.Return e).
Proof. intros s t rv At K R E;now rewrite(return_state _ _ _ _ E). Qed.
End Fill.
Definition Ye2L(p:prog 64):=match p with
|Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))))))=>q
|Dec _ _ _(Seq _(Seq _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q)))))))=>q
|_=>Skip end.
Definition Ye2M(storage:bool):=Ye2L(Yh(if storage then guestFn_idx_start_storage else guestFn_idx_start_account)).
Definition Ye2N(storage:bool):N:=if storage then 32 else 80.
End Qaqj.

Module QeG.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT Qaf QJ QG Qax Qa9 QbO QaT.
Import words.
Import QcU Qeq QcG Qbv QbV Qbk QaT Qgx Qcz Qai Qky QjW QaXF Qav Qae QQ Qdx QcY Qa7 Qax Qao QaV Qab Qbx QaM Qbl Qiq QfM QyP Qf0 Qaw QU Qad.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import QSL QmY QDh QcS QaG QY Qak QaP QaD Qah Qbf QIU QaXx QaS QaO Qaa QaB Qdd QZ QaK.
Local Opaque guestAst Yi Ybf.
Import Qah4 Qdn Qag Qay QaD Qll QqU Qah QdN Qdu QcG QQ.


Definition YbA:=strlit "bal_key_buf".
Definition Yhh:=fun f=>Ynq f&&negb(bool_decide(f=strlit "bal_init")).


Example builder_key_checks:
forallb(Qah.entry_ok YbA Yhh)(functions guestAst)=true/\
keeps_key YbA Yhh(Seq Skip YkH)=true/\
YCI(Seq Skip YkH)=true/\
keeps_key YbA Yhh Ybf=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import QaY1 Qbo Qaa QfW QaZ QdN Qdu.




Import Qdb Qam.
End QeG.

Module Qxb.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf Qdd Q65 QaP Qdt Qbu Qacn Qaqi QNZ Qbo Qab Qaqj QeG QdT Q57.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Definition YhF storage:=DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(Ye2N storage))](Ye2M storage).
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Low:w2n buf+64<=w2n a.
Hypothesis Writers:forall f(vs:list(panSem.v 64))body ls rt en u val,
(index_pre_reader f \/f=strlit "htab_set") ->lookup_code Yi f vs=Some(body,(ls,rt)) ->
reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(YhF storage)u ->
exists hp,Yo u hp/\w2n a+8<=w2n hp<=w2n Yz.
Definition Ye2O p:=forall(s t:state 64 F)rv,reached root start p s ->Ya s(strlit "kb")buf ->
evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.










End Index.
End Qxb.

Module QbR.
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
Import Qpe Qdy QLa Qcv QK5 QG QpJ Qxp QLT QmA Qao Qph Qky QLN QaD QY Q8x QbD Qam Qcx Qak Qax QjD Q2b Qaqe QFJ Qaqf Qck QbE Qih QU Qaa Qbl.
Import extra.
Import Qxb QdT Qch.
Definition Yag(storage:bool):=if storage then strlit "bal_idx_stor" else strlit "bal_idx_accts".
Definition Ye2P:=Eval vm_compute in grow_preparation 18[strlit "alloc";strlit "memzero";strlit "memcpy";strlit "st_le64";strlit "htab_set"].
Definition YNa f:=existsb(fun k=>bool_decide(f=k))Ye2P.
Definition Ye2Q storage(args:list(exp 64)):=match args with Var Global k::_=>bool_decide(k=Yag storage)|_=>false end.
Definition Ye2R storage(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>YIz f&&negb(Ye2Q storage args)|_=>false end.
Example builder_fill_targets storage:
forallb(YaG(Ye2R storage)YNa)(functions guestAst)=true/\
excludes_site(Ye2R storage)YNa(YhF storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.

Theorem Ye2S {F}storage(s en:state 64 F):
code s=Yi ->reached(YhF storage)s(Yh guestFn_htab_set)en ->
exists tab key value,FLOOKUP(globals en)(Yag storage)=Some(ValWord tab) /\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")value.
Proof.
intros C At;destruct setter_incoming_checked as(Decl&Parent).
destruct(Yf8 YFF(fun _=>false)YIz Decl Parent(YhF storage)s en(Yh guestFn_htab_set)
C ltac:(destruct storage;reflexivity)ltac:(destruct storage;reflexivity)At eq_refl)
as(site&caller&Site&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&Args&Look&Tick) & ->)]);[discriminate|].
unfold YIz in Name;apply bool_decide_spec in Name;subst fn.
destruct(builder_fill_targets storage)as(Safe&Root).
pose proof(YaT _ _ Safe _ _ _ _ C Root Site)as Ok.
assert(Arg:Ye2Q storage args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];
cbn[Ye2R YIz]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(YP _ _ C _ _ Site)in Look.
destruct(YZ7 _ _ _ Look)as(tab&key&value& -> &T&K&V).
exists tab,key,value;split;[|auto].
destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[Ye2Q]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as ->_|discriminate Args];exact E.
Qed.
End QbR.

Module Qoy.
Import QSH QBA QaA QdQ QaL QbO QAI Qca QaV Qgo Qai QfD QZ Qg5 QgX.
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
Import Qcl Qbs QfZ Qeb Qbt Qb1 Qgm QcF QiM QgB QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qv2 Qu0 Qxj Qcw QdS Q5V Q5O QgK Qx1 Q6t Qabq Qcr QeQ Qdq Qdw Qb5 Qfc Qe3 Qr6 Qmb.

Import QWn QL8 Qjs Qa8 QKg Q8W Qks QaL Qacd Qiy Qace QVa Qb7 QjP Q8d Qeh QYo QaH Qbn Qf4 Qap QnO Qd3 QbZ QbF Qdh Qbp Qah QaF.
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
Import QdB Qlu QeZ QbF Qf4 Qat QaE Qkf QbR.
Definition Yiy:=YlS++[strlit "bal_accounts";Yag false].
Definition YP5:=YdAI++Yiy.




Local Opaque dispatcher evaluate Yi.


Lemma Ytt {F}(s t:state 64 F)ev rec err rv:
mapped s ->Ybh s ->YF s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(Ymy,s)=(Some(panSem.Return rv),t) ->
(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros M Empty Ev Fr Cur Low Gap Err Run;split.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k helpers _(Ymy,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- intros a Bound;assert(Cells:YdS ev)by(apply YkJ;rewrite<-(proj2 M);apply(Ycf s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:YeC ev rec a).
{ destruct Fr as(Lo&Top&_);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Yq in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(Yd0d s t ev rec err rv a(memory s a)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run))).
Qed.
End Qoy.

Module QEo.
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
Lemma Ye2T {F}(s t:state 64 F)ev r:
mapped s ->YH ev ->YF s ev ->Ygq s ev ->
(forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->
evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yaf r ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(YYb s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[left;lia|apply Yp5;try exact Fr;lia].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(YdAO s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr Small).
*destruct(YbUZ s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YO3 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Ye2U {F}(s t:state 64 F)ev r:
mapped s ->YH ev ->YF s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yaf r ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YCi s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YEq s t ev sp rv Ev Sp Run)as(_&_&Words).
intros a Low;apply Words;exact(Yp5 ev 16 a Fr ltac:(lia)ltac:(lia)).
- pose proof(YOG s t tag exn(proj1 M)Run)as Eq;intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Ye2V {F}(s t:state 64 F)f args p ls rt ev r:
Ydr Y7C f=true ->mapped s ->YF s ev ->YH ev ->
QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Name M Ev Fr Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&L&_);rewrite(proj1 M)in L.
pose proof(Ywf _ _ Calls f vs p ls rt Name L)as Check.
intros a Low;assert(Away:forall i,List.In i Y5y ->a<>(ev+n2w i)%w).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply Yp5;try exact Fr;lia. }
pose proof(YBA p en ev _ _ a(proj1 M)Ev(YyU _ _ Globals) (Ywf _ _ Calls)Check Away)as Safe.
exact(YgR p en a(proj1 M)Safe(p,en)(reached_root _ _) (Qbu.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Definition Ye2W {F}(origin:state 64 F)ev rec(s:state 64 F):=
Ya3 s ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma YDi {F} root(start origin:state 64 F)ev rec:
mapped start ->YH ev ->forall site f args,YcH f=true ->YN site f args ->
YcE root start(Ye2W origin ev rec)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Kx&Wx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k YP5 ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))checked_stack_catalog_keys k In)as Ks.
exact(Ybx k 7 f((proj1(forallb_forall _ _))Ks f(YA3 f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Khandler:forall k,List.In k YdAI ->FLOOKUP(globals z)k=FLOOKUP(globals x)k)by(intros k I;exact(KeysZ k(in_or_app _ _ _(or_introl I)))).
split.
{ split;[unfold YF;rewrite Khandler by(cbn;auto);exact Ex|split;[rewrite Khandler by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite Khandler by(cbn;auto);exact W.
- unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(YdAc x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(YdAb(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdAa(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }

split;[intros k I;exact(eq_trans(KeysZ k I)(Kx k I))|].
intros a Small;rewrite<-(Wx a Small).
unfold YcH in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(Ye2V x z f args p ls rt ev o Slot Mx Ex Fr Enter Body a Small).
- apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Ye2U(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good a Small).
- apply bool_decide_spec in Push;subst f;destruct(YCU x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(Ye2T(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good a Small).
Qed.

Theorem Ys5 {F} stmt(s t:state 64 F)ev rec fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->
Ya3 s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->
Ya3 t ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>Ya3 x ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory x a=memory s a).
assert(Transport:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B(St&K&W);split;[exact(YhZ x y ev rec Eq St)|split].
- intros key I;rewrite(f_equal snd Eq:globals y=globals x);exact(K key I).
- intros a L;rewrite(f_equal fst Eq:memory y=memory x);exact(W a L). }
refine(Yup stmt s P Transport _(YoW stmt s P Transport YcH _ M fuel)M stmt Static s r t(reached_root _ _) (conj Live(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Flow).
exact(YDi stmt s s ev rec M Fr).
Qed.
End QEo.

Module QHT.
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
Import Qacq Q9F QaZ Qbf Qc0 Qbn Qad6 QdX Qcg Qoy QEo.
 
Theorem Ye2X {F}(s t:state 64 F)ev i j sp base(cap:word 64)rv:
mapped s ->YH ev ->YF s ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->Yj s ev 8=panSem.Word base ->
w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n i<w2n sp ->w2n j<w2n sp ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
globals t=globals s/\forall a,Ylw(w2n base)(32*w2n cap)a ->memory t a=memory s a.
Proof.
intros M Fr Ev I J Height Ptr Gap Size Li Lj Run.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Yba(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(YeI s ev k v Ev);[apply(Ycf s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Yba(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Yba(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Yba(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdCR(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaS).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaS]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdCT s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdCS base sp i);set(pb:=YdCS base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdCR(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdCT s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcRf _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcRf _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcO _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(YcO _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Band:forall k:word 64,w2n k<w2n sp ->
w2n base<=w2n(YdCS base sp k) /\w2n(YdCS base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold YdCS;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
destruct(Band i Li)as(LoA&HiA);destruct(Band j Lj)as(LoB&HiB);fold pa in LoA,HiA;fold pb in LoB,HiB.
destruct(YLh _ _ s6 u None pa 32 A ltac:(pose proof(w2n_lt ev);lia)
ltac:(intros v H;rewrite VB in H;injection H as<-;lia)WriteA)as(Gu&Ku).
destruct(Ybj _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YLh _ _ u z None pb 32 B ltac:(pose proof(w2n_lt ev);lia)
ltac:(intros v H;rewrite VA in H;injection H as<-;lia)WriteB)as(Gz&Kz).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
split;[exact(eq_trans Gz Gu)|intros a Out;change(memory z a=memory s a)].
rewrite Kz,Ku;[reflexivity|unfold Ylw in*;lia..].
Qed.
End QHT.

Module QO6.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import QQ8 Qacr Qcg Qoy.
Section SwapInvariant.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,Yy t=Yy s ->P s ->P t.
Hypothesis stack:forall s,P s ->Ya3 s ev rec.
Hypothesis phrase:forall stmt s t fuel r,Yef(effect_function YcH fuel)stmt=true ->
mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaW r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma Ye2Y(s t:state 64 F)item sp r:
mapped s ->YH ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->
P s ->evaluate(swap_call,s)=(r,t) ->YaW r ->
P t.
Proof.
intros M Fr Item Height Fits Live E Flow;unfold swap_call in E;rewrite evaluate_eqn in E;cbn[evaluate_body swap_args extra.OPT_MMAP eval]in E;rewrite Item in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(data u(set_locals(locals s)u)eq_refl);exact(positions en u(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(data s en eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem Ye2Z(s t:state 64 F)item r:
mapped s ->YH ev ->Ya s(strlit "item")item ->
P s ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yaf r ->
P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YQ _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(YhE _ _ _ _ Charge);exact Item).
assert(H:eval x(Yba(strlit "ev")16)=Some(ValWord sp))by(apply(YeI x ev _ _ V);[apply(Ycf x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Yba(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(data x(empty_locals x)eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Ye2Y x u item sp _ Mx Fr It Height Test Lx Swap Flow).
*pose proof(Ye2Y x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl(YQ _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem Ye2a b(s t:state 64 F)r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->
P s ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdCY b Range)as L.
unfold QQ8.routed_leaf in L;destruct(Ygc _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yk4 _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdCa(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdCa;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yaf result/\Yy t=Yy u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdCc b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdCd b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Ye2Z en u _ result M Fr A(data s en eq_refl Live)Body G)as Lu.
exact(data u t End Lu).
Qed.
End SwapInvariant.
End QO6.

Module QN4.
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

Import QHT QO6.
Lemma Ye2b {F}(s t:state 64 F)ev rec i j sp rv:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yay s ev rec ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
Yay t ev rec/\Yeb s t ev rec.
Proof.
intros M Fr Gap I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Run.
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct Bank as(base&cap&top' &B' &C' &T&Le&Side).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Top in T;injection T as<-.
destruct(Ye2X s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
assert(Flds:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Bound;apply Keep;right;rewrite Yq by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Watch:forall a,Ye15 ev rec a ->memory t a=memory s a).
{ intros a[(off&Bound& ->)|Hi];apply Keep;unfold Ylw.
- rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- lia. }
split;[|intros a(W&_);exact(Watch a W)].
split.
- unfold Ya3,YF,Ybh in*;rewrite G;split;[exact Ev|split;[exact R|split;[exact Empty|]]].
exists b,sp,c,fp,top;rewrite !Flds by lia;rewrite G;auto 12.
- split;[exists b,c,top;rewrite !Flds by lia;rewrite G;auto|].
destruct Record as(child&r&A&Cur&_&Low&_&Valid);unfold YF in*;rewrite Ev in A;injection A as<-;rewrite R in Cur;injection Cur as<-.
exists ev,rec;unfold YF;rewrite G;split;[exact Ev|split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Cell:forall off,off<64 ->Yj t rec off=Yj s rec off)by(intros;apply Watch;left;eauto).
destruct Valid as[Tag|Safe];[left;now rewrite Cell by lia|right].
change(YYh(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !Cell by lia.
Qed.

Theorem Ye2c {F} b(s t:state 64 F)ev rec r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yay s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Yay t ev rec/\Yeb s t ev rec.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>Yay x ev rec/\Yeb s x ev rec).
refine(Ye2a ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D(S&K);split;[exact(Yer x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
- intros x(S&_);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx(S&Words)E Good.
destruct S as(St&Bk&R);split;[exact(YYV stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
intros a A;rewrite(Ye17 stmt x y ev rec fuel rr Checked Mx Fx Gap(conj St(conj Bk R))E Good a(proj1 A));exact(Words a A).
- intros x y i j sp rv Mx Fx I J H Li Lj(S&W)E.
destruct(Ye2b x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy&K).
exact(conj Sy(fun a A=>eq_trans(K a A)(W a A))).
- exact(conj Live(fun _ _=>eq_refl)).
Qed.

Import Qtn.
Theorem Ye2d {F}(s t:state 64 F)ev rec hp b:
YdDO b=true ->eval s Yaq=Some(ValWord(n2w b)) ->
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Yay s ev rec ->evaluate(YA,s)=(None,t) ->
Yay t ev rec/\Yeb s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Check as[Swap|Other].
2:{ exact(Ye1T s t ev rec hp b Other Fetch M Fr Low Gap Hp Hi Live Call). }
apply Bool.andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up.
set(en:=Ya0 s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->
Yay z ev rec/\Yeb s z ev rec).
{ intros z r Run Good;exact(Ye2c b en z ev rec r(conj Lo Up)eq_refl M Fr Gap Live Run Good). }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w b)k(proj1 M)Fetch Call W)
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
End QN4.

Module Qaqk.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import Qn5 QakL.
Lemma Ye2e {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaW r ->
Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(YjU u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(YdgL en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height FitsI FitsJ(YjU s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
End Qaqk.

Module Qaql.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import Qaqk Qn5.
Definition Ye2f(key:mlstring):exp 64:=Op Add[Var Local key;panLang.Const(n2w 1)].
Definition Ye2g key:=Cmp Lower(Yba(strlit "ev")16)(Ye2f key).
Definition Ye2h(a b:exp 64):prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")[a;b].
Definition Ye2i:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 2)])(panLang.Return(panLang.Const(n2w 0))).
Definition Ye2j key a b:prog 64:=Seq(If(Ye2g key)(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq(Ye2h a b)Ye2i).
Theorem Ye2k {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first:
mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
Yed x ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye2j key a b,x)=(r,t) ->Yaf r ->
Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(H:eval x(Yba(strlit "ev")16)=Some(ValWord sp))by(apply(YeI x ev _ _ V);[apply(Ycf x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye2f key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye2f eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye2g key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye2g;change(match eval x(Yba(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye2f key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye2j in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(YjU x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye2h a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Ye2e x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(Ye2e x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(YqG Ye2i u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl(YQ _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
End Qaql.

Module Qaqm.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Definition Ye2l:exp 64:=Op And[Op Add[Var Local(strlit "x");panLang.Const(n2w 145)];panLang.Const(n2w 255)].
Lemma Ye2m {F}(s:state 64 F)w:Ya s(strlit "x")w ->
exists n,eval s Ye2l=Some(ValWord n) /\ w2n n<256.
Proof.
intro X;cbn[Ye2l eval extra.OPT_MMAP];rewrite X.
exists(word_and(w+(n2w 145+n2w 0))%w(n2w 255));split;[reflexivity|].
unfold word_and;rewrite w2n_n2w;change(w2n(n2w 255:word 64))with(N.ones 8);rewrite N.land_ones.
assert(B:w2n(w+(n2w 145+n2w 0))%w mod 2^8<256)by(apply N.mod_lt;discriminate).
rewrite N.mod_small;[exact B|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma Ye2n {F}(s t:state 64 F)w v:Ya s(strlit "x")w ->
evaluate(Yh guestFn_decode_single,s)=(Some(panSem.Return v),t) ->
exists n,v=ValWord n/\w2n n<256.
Proof.
intros X Run;destruct(Ye2m s w X)as(n&Decoded&Bound).
cbn[Yh guestFn_decode_single body]in Run;fold Ye2l in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[p]| | ]|]in Run end;try discriminate.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Decoded in Run;injection Run as<- <-;exists n;auto.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Raise _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)in Run;[destruct(_&&_)%bool in Run|];discriminate.
Qed.
End Qaqm.

Module Qaqn.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import Qaqk Qn5 Qaql Qaqm Qbg Qj7.
Definition Ye2o:=Ye2j(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")).
Definition Ye2p:=DecCall(strlit "n")One(strlit "decode_single")[Var Local(strlit "imm")]Ye2o.
Theorem Ye2q {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Ya s(strlit "imm")imm ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ye2p,s)=(r,t) ->Yaf r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye2p in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yed u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YdgB s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye2n en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye2o,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye2o,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- Yed ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YjU last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye2k x last ev rec(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(YjU u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Yed ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YjU u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End Qaqn.

Module Qaqo.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import Qaqk Qn5 Qaql Qaqm Qbg Qj7 Qaqn QbD.
Definition Ye2r:=DecCall(strlit "imm")One(strlit "code_imm")[]Ye2p.
Theorem Ye2s {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ye2r,s)=(r,t) ->Yaf r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye2r in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yed u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YdgB s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye9 v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye2p,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye2p,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- Yed ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YjU last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye2q x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval(YjU u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Yed ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YjU u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.

Theorem Ye2t {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yaf r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye2r,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(YqG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye2s x t ev rec r bs pl rows n bo arr tx log builder msg fence first(YQ _ _ _ _ Charge M)Fr(YqG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End Qaqo.

Module Qaqp.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import QT Qhu QaEs QZ.
Open Scope N_scope.

Definition Ye2u(e:exp 64) :=
match e with panLang.LoadByte _=>true|panLang.Const w=>w2n w<? 256|_=>false end.
Lemma Ye2v {F}(s t:state 64 F)v:
evaluate(Yh guestFn_code_imm,s)=(Some(panSem.Return v),t) ->
exists w,v=ValWord w/\ w2n w<256.
Proof.
apply(@YL3 F Ye2u(fun v=>exists w,v=ValWord w/\w2n w<256));[|reflexivity].
intros e Test st val Read;destruct e;cbn[Ye2u]in Test;try discriminate Test.
- cbn[eval]in Read;injection Read as<-;eexists;split;[reflexivity|now apply N.ltb_lt].
- eapply YboI;exact Read.
Qed.

Definition Ye2w(imm:word 64):word 64*word 64:=
let k:=word_xor imm(n2w 143)in
let q:=word_lsr k 4 in let r:=word_and k(n2w 15)in
if w2n q<? w2n r then((q+n2w 1)%w,(r+n2w 1)%w)
else((r+n2w 1)%w,(n2w 29-q)%w).
Definition Ye2x i:=
let '(a,b):=Ye2w(n2w(N.of_nat i))in
(w2n a<=?16) && (w2n b<=?29).
Example exchange_positions_checked:forallb Ye2x(seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye2y(imm:word 64):
w2n imm<256 ->let '(a,b):=Ye2w imm in w2n a<=16/\w2n b<=29.
Proof.
intro Byte;pose proof exchange_positions_checked as All.
apply forallb_forall with(x:=N.to_nat(w2n imm))in All.
- unfold Ye2x in All;rewrite N2Nat.id,n2w_w2n in All.
destruct(Ye2w imm);apply andb_true_iff in All as(A&B);split;now apply N.leb_le.
- apply in_seq;lia.
Qed.
End Qaqp.

Module Qaqq.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import Qaqk Qn5 Qaql Qaqm Qbg Qj7 Q5L.
Definition Ye2z:=Ye2j(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")).
Definition Ye30:=DecCall(strlit "mx")One(strlit "max")[Var Local(strlit "n");Var Local(strlit "m")]Ye2z.
Theorem Ye31 {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ye30,s)=(r,t) ->Yaf r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye30 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yed u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YdgB s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(Yad6 false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye2z,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye2z,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YQ4 false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(YadA false i j)as Bound;cbn iota in Bound.
match goal with|- Yed ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YjU last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye2k x last ev rec(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YQ4 false i j)res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(YjU u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Yed ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YjU u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End Qaqq.

Module Qaqr.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import Qaqk Qn5 Qaql Qaqm Qbg Qj7 Q5L Qaqp Qaqq.
Definition exlocal(k:mlstring):exp 64:=Var Local k.
Definition exinc(k:mlstring):exp 64:=Op Add[exlocal k;panLang.Const(n2w 1)].
Definition exsub:exp 64:=Op Sub[panLang.Const(n2w 29);exlocal(strlit "q")].
Definition Ye32(a b:exp 64):prog 64:=Seq(Assign Local(strlit "n")a)(Assign Local(strlit "m")b).
Definition Ye33:prog 64:=
If(Cmp Lower(exlocal(strlit "q"))(exlocal(strlit "r")))
(Ye32(exinc(strlit "q"))(exinc(strlit "r")))
(Ye32(exinc(strlit "r"))exsub).
Lemma Ye34 {F}(s t:state 64 F)a b i j:
eval s a=Some(ValWord i) ->(forall u:state 64 F,locals u=locals s|+ (strlit "n",ValWord i) ->eval u b=Some(ValWord j)) ->
evaluate(Ye32 a b,s)=(None,t) ->
Yl t=Yl s/\Ya t(strlit "n")i/\Ya t(strlit "m")j.
Proof.
intros A B Run;unfold Ye32 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite B in Run by reflexivity.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];injection Run as<-;repeat split;reflexivity.
Qed.
Lemma Ye35 {F}(s:state 64 F)k v:Ya s k v ->eval s(exinc k)=Some(ValWord(v+n2w 1)%w).
Proof. intro V;cbn[exinc exlocal eval extra.OPT_MMAP];rewrite V;change(Some(ValWord(v+(n2w 1+n2w 0))%w)=Some(ValWord(v+n2w 1)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Ye36 {F}(s t:state 64 F)q r:
Ya s(strlit "q")q ->Ya s(strlit "r")r ->evaluate(Ye33,s)=(None,t) ->
let '(i,j):=if w2n q<?w2n r then((q+n2w 1)%w,(r+n2w 1)%w)else((r+n2w 1)%w,(n2w 29-q)%w)in
Yl t=Yl s/\Ya t(strlit "n")i/\Ya t(strlit "m")j.
Proof.
intros Q R E;unfold Ye33 in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval exlocal]in E;rewrite Q,R in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n q<?w2n r).
- change(evaluate(Ye32(exinc(strlit "q"))(exinc(strlit "r")),s)=(None,t))in E.
refine(Ye34 s t _ _ _ _(Ye35 s _ _ Q)_ E).
intros u Loc;apply Ye35;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact R.
- change(evaluate(Ye32(exinc(strlit "r"))exsub,s)=(None,t))in E.
refine(Ye34 s t _ _ _ _(Ye35 s _ _ R)_ E).
intros u Loc;cbn[exsub exlocal eval extra.OPT_MMAP];rewrite Loc,FLOOKUP_UPDATE;change(FLOOKUP(locals s)(strlit "q")=Some(ValWord q))in Q;rewrite Q;reflexivity.
Qed.
End Qaqr.

Module Qaqs.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import Qaqk Qn5 Qaql Qaqm Qbg Qj7 Q5L Qaqp Qaqq Qaqr.
Definition Ye37:=Seq Ye33 Ye30.
Theorem Ye38 {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->
Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ye37,s)=(r,t) ->Yaf r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye37 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye33,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(YqG Ye33 s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live Branch Flow).
- pose proof(Ye36 s x _ _ Q R Branch)as Facts.
pose proof(Ye2y imm Small)as Fit;unfold Ye2w in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);
exact(Ye31 x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first(YQ _ _ _ _ Branch M)Fr I J Bi Bj(YjU s x ev rec bs pl rows n bo arr tx log builder msg fence first E Live)Run Flow).
Qed.
End Qaqs.

Module Qaqt.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import Qaqk Qn5 Qaql Qaqm Qbg Qj7 Q5L Qaqp Qaqq Qaqr Qaqs.
Definition exk:exp 64:=Op Xor[exlocal(strlit "imm");panLang.Const(n2w 143)].
Definition exq:exp 64:=panLang.Shift ast.Lsr(exlocal(strlit "k"))(panLang.Const(n2w 4)).
Definition exr:exp 64:=Op And[exlocal(strlit "k");panLang.Const(n2w 15)].
Definition Ye39:prog 64:=Dec(strlit "k")One exk(Dec(strlit "q")One exq(Dec(strlit "r")One exr(Dec(strlit "n")One(panLang.Const(n2w 0))(Dec(strlit "m")One(panLang.Const(n2w 0))Ye37)))).
Lemma Ye3A {F}(s t:state 64 F)key e p w r:
eval s e=Some(ValWord w) ->evaluate(Dec key One e p,s)=(r,t) ->
exists u,evaluate(p,set_var key(ValWord w)s)=(r,u) /\Yl t=Yl u.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite W in E.
assert(Shape:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E;cbn iota in E.
destruct(evaluate(p,set_var key(ValWord w)s))as[o u]eqn:H.
change(evaluate(p,set_locals(locals s|+ (key,ValWord w))s)=(o,u))in H;rewrite H in E;injection E as<- <-;exists u;auto.
Qed.
Theorem Ye3B {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ye39,s)=(r,t) ->Yaf r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye39 in Run;destruct(Ye3A _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye3A _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye3A _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye3A _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye3A _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(YjU t5 t ev rec bs pl rows n bo arr tx log builder msg fence first ltac:(congruence)).
exact(Ye38 s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Small eq_refl eq_refl(YjU s s5 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)E5 Flow).
Qed.
End Qaqt.

Module Qaqu.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import Qaqk Qn5 Qaql Qaqm Qbg Qj7 Qaqn QbD Qaqp Qaqt.
Definition Ye3C:prog 64:=match Yh guestFn_op_exchange with Seq _(DecCall _ _ _ _(Seq g _))=>g|_=>panLang.Skip end.
Definition Ye3D:=Seq Ye3C Ye39.
Lemma Ye3E {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ye3D,s)=(r,t) ->Yaf r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye3D in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye3C,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(YqG Ye3C s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye3C Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(Ye3B s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Imm Small Live E Good).
Qed.
Definition Ye3F:=DecCall(strlit "imm")One(strlit "code_imm")[]Ye3D.
Theorem Ye3G {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Ye3F,s)=(r,t) ->Yaf r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye3F in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yed u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(YdgB s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye2v en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye3D,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye3D,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- Yed ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YjU last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye3E x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval Small(YjU u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Yed ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YjU u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.

Theorem Ye3H {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:
mapped s ->YH ev ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yaf r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye3F,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(YqG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye3G x t ev rec r bs pl rows n bo arr tx log builder msg fence first(YQ _ _ _ _ Charge M)Fr(YqG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End Qaqu.

Module Qaqv.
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
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ QEo Qoy Qcg.
Theorem Ye3I {F}(s t:state 64 F)ev rec nbytes hp r:
mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Ya3 s ev rec ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(YPn,s)=(r,t) ->Yaf r ->
Ya3 t ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size(V&C&B&Stack)Hp Hi Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\
Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\
w2n hp+32<=w2n Yz/\evaluate(Y2Z,x)=(r,last) /\Yy t=Yy last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCN s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCP s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdH x u(w2n hp)(w2n nbytes) /\evaluate(YQu,u)=(r,z) /\Yy last=Yy z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdCO x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdCQ x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yz);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yz)with scratchStart in Fit;lia. }
assert(Lu:Ya3 u ev rec).
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(Ys5 YQu u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as(St&Keys&Low).
pose proof(eq_trans End Last)as Exit;split;[exact(YhZ z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n Yz)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End Qaqv.

Module Qaqw.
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
Import Qnr QJa QJe QII QK3 QqB Qdy Qbc QKy Qa6 QlJ Qaqv QEo Qoy Qcg Qa1 Qgw QXS Q0Q Q1a.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YbVA n)].
Lemma push_charge_checked n:Yef(effect_function YcH 1)(push_charge n)=true.
Proof. reflexivity. Qed.
Lemma Ye3J {F}(s t:state 64 F)ev rec nbytes hp r:
mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->
Ya3 s ev rec ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yaf r ->
Ya3 t ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size Live Hp Hi Run Good;rewrite(YbVB s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YPn,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;destruct(Ys5 _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Good)as(S&K&W).
split;[exact S|split;[exact K|intros a Small;apply W;change(w2n Yz)with scratchStart in Hi;lia]].
- destruct(Ys5 _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Logic.I)as(S&K&W).
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(YhE s u _ _ E);exact Arg).
assert(H:Yo u hp)by(unfold Yo;rewrite K by(apply in_or_app;right;now left);exact Hp).
destruct(Ye3I u t ev rec nbytes hp r(YQ _ _ _ _ E M)Fr A Size S H Hi Run Good)as(T&J&Y).
split;[exact T|split;[intros k I;exact(eq_trans(J k I)(K k I))|intros a Fit;rewrite(Y a Fit);apply W;change(w2n Yz)with scratchStart in Hi;lia]].
Qed.
Theorem Ye3K {F} b(s t:state 64 F)ev rec hp r:
95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->
Ya3 s ev rec ->Yo s hp ->w2n hp<=w2n Yz ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
Ya3 t ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range O M Fr Live Hp Hi Run Good;pose proof(YbtH b Range)as L.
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
destruct(Ye3J en u ev rec _ hp result M Fr A Size Live Hp Hi Body G)as(S&K&W).
split;[exact(YhZ u t ev rec End S)|split].
- intros k I;rewrite(f_equal(fun x=>FLOOKUP(snd x)k)End:FLOOKUP(globals t)k=FLOOKUP(globals u)k);exact(K k I).
- intros a Fit;rewrite(f_equal(fun x=>fst x a)End:memory t a=memory u a);exact(W a Fit).
Qed.
End Qaqw.

Module Qym.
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
Section ExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya3 s ev rec.
Hypothesis Data:forall s t,Yy t=Yy s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt[Ye2i;Ye33;Ye3C] ->
mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaW r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye2h a b,x)=(r,u) ->YaW r ->P u.
Local Lemma Same(s t:state 64 F):Yl t=Yl s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yy F)E)). Qed.
Theorem Ye3L(x t:state 64 F)key a b i j mx r:
mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->
P x ->evaluate(Ye2j key a b,x)=(r,t) ->Yaf r ->
P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(H:eval x(Yba(strlit "ev")16)=Some(ValWord sp))by(apply(YeI x ev _ _ V);[apply(Ycf x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye2f key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye2f eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye2g key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye2g;change(match eval x(Yba(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye2f key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye2j in Run;
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(Same x(empty_locals x)eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye2h a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Checked Ye2i u t r(or_introl eq_refl) (YQ _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.

Theorem Ye3M(s t:state 64 F)imm r:
mapped s ->YH ev ->Ya s(strlit "imm")imm ->P s ->
evaluate(Ye2p,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye2p in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye2n en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye2o,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye2o,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye3L x last(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.

Theorem Ye3N(s t:state 64 F)r:
mapped s ->YH ev ->P s ->
evaluate(Ye2r,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye2r in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye9 v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye2p,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye2p,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye3M x last imm res Mu Fr Nval(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.



Theorem Ye3O(s t:state 64 F)i j r:
mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->
evaluate(Ye30,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye30 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(Yad6 false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye2z,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye2z,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YQ4 false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(YadA false i j)as Bound;cbn iota in Bound.
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye3L x last(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YQ4 false i j)res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.

Theorem Ye3P(s t:state 64 F)imm r:
mapped s ->YH ev ->w2n imm<256 ->
let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->
P s ->
evaluate(Ye37,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye37 in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye33,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(Checked Ye33 s x _(or_intror(or_introl eq_refl))M Fr Live Branch Flow).
- pose proof(Ye36 s x _ _ Q R Branch)as Facts.
pose proof(Ye2y imm Small)as Fit;unfold Ye2w in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;
destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);
exact(Ye3O x t _ _ r(YQ _ _ _ _ Branch M)Fr I J Bi Bj(Same s x E Live)Run Flow).
Qed.

Theorem Ye3Q(s t:state 64 F)imm r:
mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(Ye39,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye39 in Run;destruct(Ye3A _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye3A _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye3A _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye3A _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye3A _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same t5 t ltac:(congruence)).
exact(Ye3P s5 t5 imm r M Fr Small eq_refl eq_refl(Same s s5 eq_refl Live)E5 Flow).
Qed.

Lemma Ye3R(s t:state 64 F)imm r:
mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->
evaluate(Ye3D,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye3D in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye3C,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(Checked Ye3C s x _(or_intror(or_intror(or_introl eq_refl)))M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye3C Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(Ye3Q s t imm r M Fr Imm Small Live E Good).
Qed.

Theorem Ye3S(s t:state 64 F)r:
mapped s ->YH ev ->P s ->
evaluate(Ye3F,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye3F in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YQ _ _ _ _ Body M)).
assert(Eq:Yy u=Yy en).
{ apply(Ydk(arithmetic_reader 1)(YbQ 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye2v en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye3D,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye3D,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye3R x last imm res Mu Fr Nval Small(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.


End ExtendedSwaps.

Section ChargedExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya3 s ev rec.
Hypothesis Data:forall s t,Yy t=Yy s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,Yef(effect_function YcH fuel)stmt=true ->
mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaW r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->
eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->
w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye2h a b,x)=(r,u) ->YaW r ->P u.
Local Lemma Ye3T stmt s t r:In stmt[Ye2i;Ye33;Ye3C] ->
mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaW r ->P t.
Proof. intros[<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem Ye3U(s t:state 64 F)r:
mapped s ->YH ev ->P s ->
evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye2r,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye3N ev rec P Stack Data Ye3T Positions x t r(YQ _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem Ye3V(s t:state 64 F)r:
mapped s ->YH ev ->P s ->
evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yaf r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye3F,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye3S ev rec P Stack Data Ye3T Positions x t r(YQ _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End ChargedExtendedSwaps.
End Qym.

Module QVC.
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
Import Qacq Q9F QaZ Qbf Qc0 Qbn Qad6 QdX Qcg Qoy QEo.
Definition YPQ {F}(origin s:state 64 F)ev rec:=
Ya3 s ev rec/\
(forall k,List.In k YP5 ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma Ye3W {F}(origin s t:state 64 F)ev rec:
Yy t=Yy s ->YPQ origin s ev rec ->YPQ origin t ev rec.
Proof.
intros E(S&K&W);split;[exact(YhZ s t ev rec E S)|split].
- intros k In;rewrite(f_equal snd E:globals t=globals s);exact(K k In).
- intros a B;rewrite(f_equal fst E:memory t=memory s);exact(W a B).
Qed.


Import QHT.
Lemma Ye3X {F}(origin s t:state 64 F)ev rec i j sp rv:
mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->
Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YPQ origin s ev rec ->
evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->
YPQ origin t ev rec.
Proof.
intros M Fr I J Height Li Lj((Ev&R&Empty&St) &Keys&Words)Run.
destruct St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
destruct(Ye2X s t ev i j sp base cap rv M Fr Ev I J Height Ptr Gap Size Li Lj Run)as(G&Keep).
assert(Fields:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Bound;apply Keep;right;rewrite Yq by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[unfold YF in*;now rewrite G|split;[now rewrite G|split;[unfold Ybh in*;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Fields by lia;rewrite G;auto 9.
- split;[intros k In;rewrite G;exact(Keys k In)|].
intros a A;rewrite Keep;[exact(Words a A)|left;lia].
Qed.
End QVC.

Module Qaqx.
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
Import Qacq Q9F QaZ Qbf Qkw QqE Qeo QGQ Qa1 Qc0 Qbn.
Import asm.
Import lemmas.
Import QQ8 Qacr Qcg QEo QVC Qoy.
Lemma Ye3Y {F}(origin:state 64 F)stmt(s t:state 64 F)ev rec fuel r:
Yef(effect_function YcH fuel)stmt=true ->mapped s ->YH ev ->
YPQ origin s ev rec ->evaluate(stmt,s)=(r,t) ->YaW r ->
YPQ origin t ev rec.
Proof.
intros Static M Fr(St&K&W)Run Flow.
destruct(Ys5 stmt s t ev rec fuel r Static M Fr St Run Flow)as(St' &K' &W').
exact(conj St'(conj(fun k H=>eq_trans(K' k H)(K k H))(fun a H=>eq_trans(W' a H)(W a H)))).
Qed.
Import QO6.




Theorem Ye3Z {F} b(origin s t:state 64 F)ev rec r:
144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->
YPQ origin s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yaf r ->
YPQ origin t ev rec.
Proof. exact(Ye2a ev rec(fun x=>YPQ origin x ev rec)
(fun x y=>Ye3W origin x y ev rec)(fun _ H=>proj1 H)
(fun stmt x y=>Ye3Y origin stmt x y ev rec)
(fun x y=>Ye3X origin x y ev rec)b s t r). Qed.
End Qaqx.

Module QMU.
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
Import QBo Qcg Qoy QVC Qaqx QQ8.
Definition Ye3a {F}(origin s:state 64 F)ev rec lo:=
Ya3 s ev rec/\(forall k,List.In k YP5 ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma Ye3b {F}(origin s t:state 64 F)ev rec lo:
Yy t=Yy s ->Ye3a origin s ev rec lo ->Ye3a origin t ev rec lo.
Proof.
intros D(St&K&W);split;[exact(YhZ s t ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals t=globals s);exact(K k In).
- intros a Above Below;rewrite(f_equal fst D:memory t=memory s);exact(W a Above Below).
Qed.
Theorem Ye3c {F}(s t:state 64 F)ev rec op lo:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->
Ye3a s z ev rec lo) ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Transfer Call;set(en:=Ya0 s op)in*.
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K&Words);split;[exact(YhZ z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YQ _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yhs caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YVY entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Ytt entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YhZ u t ev rec(f_equal(@Yy F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Above Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Above Small)).
Qed.
Theorem Ye3d {F}(s t:state 64 F)ev rec op:
eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
(forall z r,evaluate(dispatcher,Ya0 s op)=(r,z) ->Yaf r ->
YPQ s z ev rec) ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Pass Run.
destruct(Ye3c s t ev rec op 0 Fetch M Fr Low Gap St
(fun z r E G=>let h:=Pass z r E G in conj(proj1 h)(conj(proj1(proj2 h))(fun a _=>proj2(proj2 h)a)))Run)
as(Seen&Keys&W).
exact(conj Seen(conj Keys(fun a=>W a(N.le_0_l _)))).
Qed.

Theorem Ye3e {F}(s t:state 64 F)ev rec b:
144<=b<=159 ->eval s Yaq=Some(ValWord(n2w b)) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St.
apply(Ye3d s t ev rec(n2w b)Fetch M Fr Low Gap St).
intros z r Run Good;exact(Ye3Z b s(Ya0 s(n2w b))z ev rec r Range
eq_refl M Fr(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Good).
Qed.
End QMU.

Module Qaqy.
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
Import QdX QdH Qacq QadB QadC QadD QdP QUx Qbx Qax QaAD QbU Q6j QVC Qaqx QEo Qcg Qoy.
Lemma Ye3f {F}(origin s t:state 64 F)ev rec a e r:
YH ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->
YPQ origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->
YPQ origin t ev rec.
Proof.
intros Fr A Width((V&C&B&Stack) &Keys&Words)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YLh a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold Ybh in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
split;[intros k In;rewrite Gl;exact(Keys k In)|].
intros a0 Below;rewrite Keep;[exact(Words a0 Below)|left;rewrite Off by lia;lia].
Qed.
Import QXx Qbg.
Section Regions.
Context {F:Type}(root:prog 64)(start origin:state 64 F)(ev rec:word 64).
Local Abbreviation P:=(fun x=>YPQ origin x ev rec).
Lemma Ye3g(leaf:prog 64->bool)fuel:
mapped start ->YH ev ->
(forall p,leaf p=true ->YdW root start P p) ->
forall p,YeR(fun q=>leaf q||Yef(effect_function YcH fuel)q)
(YEy(effect_function YcH fuel))p=true ->YdW root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yy y=Yy x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(Ye3W origin x y ev rec E)).
refine(YdDT root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(Ye3Y origin q x t ev rec fuel r Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(YbQ 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+exact(YoW root start P T YcH(YDi root start origin ev rec M Fr)M fuel site f args Write Here).
Qed.
End Regions.
Theorem Ye3h {F} conditional(origin s t:state 64 F)ev rec r:
mapped s ->YH ev ->YPQ origin s ev rec ->
evaluate(jump_body conditional,s)=(r,t) ->YaW r ->YPQ origin t ev rec.
Proof.
intros M Fr L Run Flow.
refine(Ye3g _ s origin ev rec jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(Ye3f origin x y ev rec _ _ res Fr(Ydx x _ ev 0 Ev)_ Live E).
exact(YdDR jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End Qaqy.

Module QtZ.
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
Import extra.
Import QQ QG QaU Qag Qaqy Q6j QVC QMU Qcg Qoy Qgw.
Lemma YyN {F}(s t:state 64 F)op f p(P:state 64 F->Prop)r:
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->
lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
Ya s(strlit "op")op ->mapped s ->
(forall x y,Yy y=Yy x ->P x ->P y) ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yaf out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros(cost&Route)Look Op M Move Body Run Flow.
destruct(Yk4 _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Yld in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Move u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as<- <-;eapply(Move u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.

Local Transparent dispatcher Yi.
Definition YFl(conditional:bool):N:=if conditional then 87 else 86.
Definition Ye3i(conditional:bool):=if conditional then strlit "op_jumpi" else strlit "op_jump".
Lemma Ye3j conditional:
(exists cost,Ygc(n2w(YFl conditional))dispatcher=Some(cost,Some(Yld(Ye3i conditional)))) /\
lookup_code Yi(Ye3i conditional) (@nil(panSem.v 64))=Some(jump_body conditional,(FEMPTY,One)).
Proof.
destruct conditional;split;try solve[vm_compute;eexists;reflexivity];
unfold lookup_code;match goal with|-context[FLOOKUP Yi ?f]=>match goal with|-_=Some(?p,_) =>
assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Ye3k {F} conditional(s t:state 64 F)ev rec:
eval s Yaq=Some(ValWord(n2w(YFl conditional))) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(Ye3d s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=Ya0 s(n2w(YFl conditional)))in*.
destruct(Ye3j conditional)as(Route&Look).
apply(YyN en z _ _ _(fun x=>YPQ s x ev rec)r Route Look eq_refl M
(fun x y=>Ye3W s x y ev rec));[|exact Run|exact Good].
intros t' out Body Flow;apply(Ye3h conditional s(set_locals FEMPTY(dec_clock en))t' ev rec out
M Fr(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QtZ.

Module Qaqz.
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
Import QBo QdH Qad5 QdX Qcg Qgw Q8H Qsg QD8 Qn5.
Lemma Ye3l {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first:
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
Ya s(strlit "op")op ->mapped s ->Yed s ev rec bs pl rows n bo arr tx log builder msg fence first ->
(forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yaf out ->
Yed z ev rec bs pl rows n bo arr tx log builder msg fence first) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->Yed t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(cost&Route)Look Op M Live Body Run Flow.
destruct(Yk4 _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Yld in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(YjU u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as<- <-;eapply(YjU u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End Qaqz.

Module QJg.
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
Import QBo QdH Qad5 QdX Qcg Qgw Q8H Qsg QD8.
Lemma Ye3m {F}(s t:state 64 F)op f p r(P:state 64 F->Prop):
(forall x y,Yl y=Yl x ->P x ->P y) ->
(exists cost,Ygc op dispatcher=Some(cost,Some(Yld f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->
Ya s(strlit "op")op ->mapped s ->
(forall z out,clock s<>0 ->evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yaf out ->P z) ->
evaluate(dispatcher,s)=(r,t) ->Yaf r ->P t.
Proof.
intros Frame(cost&Route)Look Op M Body Run Flow.
destruct(Yk4 _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Yld in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Logic.I)].
- injection Run as<- <-;eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Flow)].
Qed.
End QJg.

Module QCs.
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
Import Parameters.
Import Qym Qaql QMU Qaqx QVC QtZ Qoy Qah Qbm QaJ Qac Qbq Qcg Qaf QQ QY QT QN Qap QZ Qkw QqE QaU QG Qsg QaX QU QaF QaD Qak Qeo Qaqz QJg Qgw.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Lemma Ye3n {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
YPQ origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaW r ->
YPQ origin t ev rec.
Proof.
intros M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(Ye3W origin u(set_locals(locals s)u)ev rec eq_refl);exact(Ye3X origin en u ev rec i j sp _ M Fr eq_refl eq_refl Height FitsI FitsJ(Ye3W origin s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.

Local Transparent dispatcher Yi.
Definition YKz(exchange:bool):N:=if exchange then 232 else 231.
Definition Ye3o(exchange:bool):=if exchange then strlit "op_exchange" else strlit "op_swapn".
Definition Ye3p(exchange:bool):=if exchange then Yh guestFn_op_exchange else Yh guestFn_op_swapn.
Lemma Ye3q exchange:
(exists cost,Ygc(n2w(YKz exchange))dispatcher=Some(cost,Some(Yld(Ye3o exchange)))) /\
lookup_code Yi(Ye3o exchange) (@nil(panSem.v 64))=Some(Ye3p exchange,(FEMPTY,One)).
Proof.
destruct exchange;split;try solve[vm_compute;eexists;reflexivity];
unfold lookup_code;match goal with|-context[FLOOKUP Yi ?f]=>match goal with|-_=Some(?p,_) =>
assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;
match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Ye3r {F} exchange(s t:state 64 F)ev rec:
eval s Yaq=Some(ValWord(n2w(YKz exchange))) ->mapped s ->YH ev ->
scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya3 s ev rec ->
evaluate(YA,s)=(None,t) ->
Ya3 t ev rec/\(forall k,List.In k Yiy ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\
forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(Ye3d s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=Ya0 s(n2w(YKz exchange)))in*.
destruct(Ye3q exchange)as(Route&Look).
apply(YyN en z _ _ _(fun x=>YPQ s x ev rec)r Route Look eq_refl M
(fun x y=>Ye3W s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow.
set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(Live:YPQ s entry ev rec)by(exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
destruct exchange;
[refine(Ye3V ev rec(fun x=>YPQ s x ev rec)_ _ _ _ entry u out M Fr Live Body Flow)|
refine(Ye3U ev rec(fun x=>YPQ s x ev rec)_ _ _ _ entry u out M Fr Live Body Flow)];
first[exact(fun x(h:YPQ s x ev rec)=>proj1 h)
|exact(fun x y=>Ye3W s x y ev rec)
|exact(fun stmt x y=>Ye3Y s stmt x y ev rec)
|exact(fun x y=>Ye3n s x y ev rec)].
Qed.
End QCs.

Module Qj8.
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

Import QHT QO6 QN4 QCs Qym QtZ Qkw QqE QJg Qtn.
Definition Ydw {F}(origin x:state 64 F)ev rec:=Yay x ev rec/\Yeb origin x ev rec.
Lemma Yrf {F}(origin x y:state 64 F)ev rec:
Yy y=Yy x ->Ydw origin x ev rec ->Ydw origin y ev rec.
Proof.
intros D(S&K);split;[exact(Yer x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
Qed.
Lemma Ye3s {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:
w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->
Ydw origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaW r ->
Ydw origin t ev rec.
Proof.
intros Gap M Fr Left Right Height FitsI FitsJ Live E Flow;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;rewrite Left,Right in E;cbn[option.OPTION_BIND]in E.
assert(Fn:FLOOKUP Yi(strlit "stack_swap_positions")=Some([(strlit "i",One);(strlit "j",One)],(Yh guestFn_stack_swap_positions,One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_stack_swap_positions,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_stack_swap_positions,en))as[[res|]u]eqn:Body;try rewrite Body in E.
2:{ injection E as<- <-;contradiction. }
destruct res as[| | | |v|tag ex|evt];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;injection E as<- <-;[contradiction|].
apply(Yrf origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L&W).
destruct(Ye2b en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N&K).
exact(conj N(fun a A=>eq_trans(K a A)(W a A))).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YAd(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.


Theorem Ye3t {F} exchange(s t:state 64 F)ev rec:
eval s Yaq=Some(ValWord(n2w(YKz exchange))) ->mapped s ->YH ev ->
w2n rec+104<=w2n ev ->Yay s ev rec ->evaluate(YA,s)=(None,t) ->
Yay t ev rec/\Yeb s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=Ya0 s(n2w(YKz exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yaf r ->Ydw s z ev rec).
{ intros z r Run Good;destruct(Ye3q exchange)as(Route&Look).
apply(YyN en z _ _ _(fun x=>Ydw s x ev rec)r Route Look eq_refl M
(fun x y=>Yrf s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:Ydw s entry ev rec)by(exact(conj Live(fun _ _=>eq_refl))).
destruct exchange;
[refine(Ye3V ev rec(fun x=>Ydw s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|
refine(Ye3U ev rec(fun x=>Ydw s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];
first[exact(fun x(w:Ydw s x ev rec)=>proj1(proj1 w))
|exact(fun x y=>Yrf s x y ev rec)
|exact(fun x y a b i j sp r=>Ye3s s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx((St&Bk&R) &W)E Fw;split;
[exact(YYV stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:intros a A;rewrite(Ye17 stmt x y ev rec fuel rr Checked Mx Fx Gap(conj St(conj Bk R))E Fw a(proj1 A));exact(W a A). }
destruct(YaN YI YA s)as(k&W).
destruct(Yhj s t(n2w(YKz exchange))k(proj1 M)Fetch Call W)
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

Definition YpZ b:=(b=?231)||(b=?232)||YdDO b.
Theorem Ye3u {F}(s t:state 64 F)ev rec hp b:
YpZ b=true ->eval s Yaq=Some(ValWord(n2w b)) ->
mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->
FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yz ->
Yay s ev rec ->evaluate(YA,s)=(None,t) ->
Yay t ev rec/\Yeb s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Run;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(Ye3t false s t ev rec Fetch M Fr Gap Live Run).
+exact(Ye3t true s t ev rec Fetch M Fr Gap Live Run).
- exact(Ye2d s t ev rec hp b Old Fetch M Fr Low Gap Hp Hi Live Run).
Qed.
End Qj8.

Module Qar0.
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
Theorem Ye3v {F}(origin s t:state 64 F)ev rec:
YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->
(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->
Ydw origin s ev rec ->Ydw origin t ev rec.
Proof.
intros Fr Gap G Keep(((V&Cur&Empty&Stack) &Bank&Rc) &Old).
destruct Rc as(ev' &rec' &E0&C0&_&Low&_&Tag);unfold YF in*;rewrite V in E0;injection E0 as<-;rewrite Cur in C0;injection C0 as<-.
assert(Fields:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;apply Keep;rewrite Yq;[lia|].
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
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

Lemma Ye3w {F}(origin s t:state 64 F)ev rec(dst:word 64)addr rhs:
YH ev ->w2n rec+104<=w2n ev ->Ydw origin s ev rec ->Yad s ev ->
eval s addr=Some(ValWord dst) ->
w2n dst<w2n rec ->
evaluate(StoreByte addr rhs,s)=(None,t) ->
Ydw origin t ev rec/\Yad t ev/\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Below Run.
destruct(YEE addr rhs s t dst(w2n dst)1 At ltac:(lia)Run)as(_&G&W).
assert(High:forall a,w2n rec<=w2n a ->memory t a=memory s a)by(intros;apply W;right;lia).
assert(Field:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros;apply High;rewrite Yq;[lia|];destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
split;[exact(Ye3v origin s t ev rec Fr Gap G High Live)|split].
- apply(YiL s t ev);[now rewrite G|intros i I;apply Field;unfold YmJ in I;lia|exact Buf].
- unfold spendable,Qba.Ybi;rewrite !Field by lia;reflexivity.
Qed.
Lemma Ye3x {F}(origin s:state 64 F)ev rec off:
Ydw origin s ev rec ->Yad s ev ->
dimword 64<=w2n(Yaa(memory s)ev 24)+w2n off ->
w2n(Yaa(memory s)ev 24+off)%w<w2n rec.
Proof.
intros Live(fp&Fp&Floor&Length&Fit)High.
destruct Live as(((_&_&_&base&height&capacity&other&top&_&_&_&_&_&_&_&Sp&Fp' &_&Ord&_) & (unused&cap&top' &_&_&Sp' &Side&_) &_) &_).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
set(mem:=Yaa(memory s)ev 24)in*;pose proof(w2n_lt mem);pose proof(w2n_lt off).
unfold word_add;rewrite w2n_n2w.
replace(w2n mem+w2n off)with((w2n mem+w2n off-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.




Lemma Ye3y {F}(origin s t:state 64 F)ev rec offset addr rhs:
YH ev ->w2n rec+104<=w2n ev ->Ydw origin s ev rec ->Yad s ev ->
eval s addr=Some(ValWord(Yaa(memory s)ev 24+offset)%w) ->
w2n offset<w2n(Yaa(memory s)ev 32) ->
evaluate(StoreByte addr rhs,s)=(None,t) ->
Ydw origin t ev rec/\Yad t ev/\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Off Run.
pose proof Buf as(fp&Fp&Floor&Length&Fit).
pose proof Live as(((_&_&_&base&height&capacity&other&top&_&_&_&_&_&_&_&Sp&Fp' &_&Ord&_) & (unused&cap&top' &_&_&Sp' &Side&_) &_) &_).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
set(mem:=Yaa(memory s)ev 24)in*;set(len:=Yaa(memory s)ev 32)in*.
assert(Sum:w2n(mem+offset)%w=w2n mem+w2n offset)by(rewrite<-(n2w_w2n offset)at 1;apply Yq;pose proof(w2n_lt top);lia).
eapply(Ye3w origin s t ev rec(mem+offset)%w addr rhs Fr Gap Live Buf At);[rewrite Sum;lia|exact Run].
Qed.
End Qar0.

Module Qar1.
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
Import QFS QBc QGB Qgu QG2 Qeh Qmw QGS Qk3 Qxk Qac Qag QGT QjE Qf5 QBp QoU QaN Qbr QkG Qpa Qao Qbw QbX QadX QaMh QEa QadW Qbu QbU Qak QEN QadY Qbg Qk5 Q9G Qadl QcN QAh QXn QEs QFc Qbo Qhz Q2H Qadj Qbf Qa6 QaF Qm2 QbK QV7 QbJ Qbp Q7E QdX QdH Qd4.
Theorem Ye3z {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:
YH ev ->Y8 t ->
(forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->
memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->
YgT s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->
YgT t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr(h&fp&top& (Hp&Fp&Top) &_&_&Start&Order&Roof&_)Keys D Byte(Heap&High) ((Ev&Cur&Empty&Stack) &G).
assert(Field:forall off,List.In off[8;16;168;176;232] ->Yj t ev off=Yj s ev off).
{ intros off I;unfold Yj;apply High;[destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qa6.Ydn in E;change(dimword 64)with 18446744073709551616 in*;cbn in I;intuition lia. }
split.
- split;[unfold YF;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v&Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base&height&cap&old&sp&B&S&C&Le&Cap&Place&Bound&OldTop&_&_&_&Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as<-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
- apply(YyL s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G);try assumption.
+intros k In;apply Keys;cbn in In|-*;tauto.
+intros off I;apply Field;cbn;intuition congruence.
Qed.
End Qar1.

Module Qar2.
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
Open Scope N_scope.

Import Ast.
Import asm.
Import Qadr QU QT QaZ Qbf QY Qbn Qc0 QhR QcA Qk7 QaBO Qh2 Qcg QN.
Local Opaque evaluate.
Import Q39 Q7E Qar1 QaF QZ.
Lemma Ye40 {F}(s t:state 64 F)dst len base size newlen rv ev:
mapped s ->YH ev ->YF s ev ->
eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->
scratchStart<=w2n base ->w2n base+size<=w2n ev ->Ya s(strlit "nlen")newlen ->
evaluate(YdH0 dst len,s)=(Some(panSem.Return rv),t) ->expansion_memory s t ev.
Proof.
intros M Fr Ev D N Low High New Run.
destruct(YaD(YFg dst len)_ _ _ _ eq_refl Run)as(u&Clear&Rest).
destruct(YaD(panLang.Store(Yfn(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YPd s u dst len base size(proj1 M)D N ltac:(change(size+32<18446744073709551616);lia)ltac:(pose proof(w2n_lt ev);lia)Clear)as(Loc&G&W).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(Ya u(strlit "nlen")newlen);unfold Ya in*;now rewrite Loc).
assert(Eu:YF u ev)by(unfold YF;now rewrite G).
destruct(YbH u v _ _ _ _(Ydx u _ ev 32 Eu)V Store)as(_&_&Keep).
assert(Final:memory t=memory v)by(rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity).
split.
- intros x X;rewrite Final,Keep;[apply W;left;lia|intro Eq;subst x;rewrite Yq in X by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia].
- intros x X N32 N40;rewrite Final,Keep by exact N32;apply W;right;lia.
Qed.
Theorem Ye41 {F}(s t:state 64 F)ev
(base len cap size:N)rv:
mapped s ->YH ev ->YF s ev ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(Yc9,s)=(Some(panSem.Return rv),t) ->
expansion_memory s t ev.
Proof.
intros M Fr Ev Base Len Cap Size NZ Floor Enough Limit Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYk in Run by(rewrite YUB by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(YeI s ev 32 _ Ev(Ycf s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Ygk 40)=Some v2)in R2.
rewrite(YeI s ev 40 _ Ev(Ycf s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y4t "len" "expand_by")=Some v3)in R3.
rewrite(Y2h _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YbYk in B3 by(rewrite YUB by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeI entry ev 24 _ Ev(Ycf s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Ygk 24)as expr in Slot|-;unfold clear_address;fold expr||idtac;rewrite<-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Ye40 entry u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev M Fr Ev A Sz
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New B3)as Pu.
exact Pu.
Qed.
End Qar2.

Module Qar3.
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
Open Scope N_scope.

Import Ast.
Import asm.
Import Qadr QU QT QaZ Qbf QY Qbn Qc0 QhR QcA Qk7 QaBO Qh2 Qcg QN.
Local Opaque evaluate.
Import Qajd Q39 Qa0 Qm2 Qhz Qacn QM7 Qajf Qaji Qar2 QaF QZ.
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
Import Qadr QU QT QaZ Qbf QY Qbn Qc0 QhR QcA Qk7 QaBO Qh2 Qcg QN Qajd Q39 Qa0 Qm2 Qhz QZ Qacn QM7 Qajf QaD.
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
Import Qadr QU QT QaZ Qbf QY Qbn Qc0 QhR QcA Qk7 QaBO Qh2 Qcg QN Q39 Qaji QaF.
Lemma Ye42 {F}(s t:state 64 F)ev
(fp sp base cap nc:word 64):
mapped s ->YH ev ->YF s ev ->Y8 s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
expansion_memory s t ev/\YF t ev/\locals t=locals s/\Yj t ev 24=Word base/\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
destruct(Ya4 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya4 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Ydf2 s u _ fp sp(nc-cap)%w(proj1 M)Arena Fp Sp Ord
(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Active).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YQ _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Ygk 24)=Some(ValWord base)).
{ apply(YeI u ev);[exact Ev|apply(Ycf u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(Ygk 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YPd u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count
ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv&Gv&W).
pose proof(proj1(Ybj _ _ _ _ Store))as Lt;pose proof(proj2(Ybj _ _ _ _ Store))as Gt.
assert(Addr:eval v(Yfn(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply Ydx;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
pose proof(proj2(proj2(YbH _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:Y8 t).
{ destruct Au as(h&f&top&Ptr&Good);exists h,f,top;split;[unfold YaL;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[split|split;[unfold YF;now rewrite Gt,Gv|split;[congruence|split;[|lia]]]].
- intros a H;rewrite Wt by(apply Yp5;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu.
- intros a H _ Dif;exact(High a H Dif).
- unfold Yj;rewrite High;[exact Base|rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa6.Ydn ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
Theorem Ye43 {F}(s t:state 64 F)ev
(fp sp base cap newlen:word 64):
mapped s ->YH ev ->YF s ev ->Y8 s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
expansion_memory s t ev/\YF t ev/\Yj t ev 24=Word base/\w2n base+w2n newlen<=w2n ev/\
(forall k w,k<>cap_name ->Ya s k w ->Ya t k w).
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdU _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya4 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yy after=Yy s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
assert(Aa:Y8 after)by(unfold after,choice_state;destruct(_<? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(Ye42 after u ev fp sp base cap nc
Ma Fr ltac:(unfold YF;rewrite Gl;exact Active)Aa ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest)as(Pu&ActiveU&Lu&Bu&Room).
split;[|split;[exact ActiveU|]].
{ change(expansion_memory s u ev);unfold expansion_memory in*;rewrite<-(f_equal fst Same:memory after=memory s);exact Pu. }
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply YcJ;[congruence|unfold Ya;rewrite Lu;apply Keep;assumption].
Qed.
Theorem Ye44 {F}(s t:state 64 F)ev
(base len cap size:N)(fp sp:word 64)rv:
mapped s ->YH ev ->YF s ev ->Y8 s ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(Yc9,s)=(Some(panSem.Return rv),t) ->
expansion_memory s t ev.
Proof.
intros M Fr Ev Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYk in Run by(rewrite YUB by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(YeI s ev 32 _ Ev(Ycf s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Ygk 40)=Some v2)in R2.
rewrite(YeI s ev 40 _ Ev(Ycf s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y4t "len" "expand_by")=Some v3)in R3.
rewrite(Y2h _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaD(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Branch&Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.

destruct(Ye43 entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as(Pm&ActiveM&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeI mid ev 24 _ ActiveM(Ycf mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Ygk 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Ye40 mid u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev Mm Fr ActiveM A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Tail)as Pu.
change(expansion_memory entry u3 ev);destruct Pm as(Lo&Hi),Pu as(Lo' &Hi');split.
- intros x X;rewrite Lo' by exact X;exact(Lo x X).
- intros x X N32 N40;rewrite Hi' by assumption;exact(Hi x X N32 N40).
Qed.
End Qar3.

Module Qar4.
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
Lemma Ye45 {F}(s t:state 64 F)ev
(fp sp base cap nc:word 64):
mapped s ->YH ev ->YF s ev ->Y8 s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->
evaluate(reserve_and_clear,s)=(None,t) ->
Ydf5 t ev base nc.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
pose proof(Ye42 s t ev fp sp base cap nc M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run)as(_&_&_&Bt&_).
destruct(Ya4 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya4 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Ydf2 s u _ fp sp(nc-cap)%w(proj1 M)Arena Fp Sp Ord
(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Ev0).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YQ _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(Ygk 24)=Some(ValWord base)).
{ apply(YeI u ev);[exact Ev|apply(Ycf u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(Ygk 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YPd u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count
ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv&Gv&W).
pose proof(proj1(Ybj _ _ _ _ Store))as Lt;pose proof(proj2(Ybj _ _ _ _ Store))as Gt.
assert(Addr:eval v(Yfn(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply Ydx;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
assert(SP:w2n sp<=scratchEnd)by(change scratchEnd with 2965299200;lia).
destruct(Ydf3 s u _ fp sp(nc-cap)%w(proj1 M)SP Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Gp&FitQ).
exists nc,(Yab fp(nc-cap)%w);split;[exact Bt|split;[exact(proj1(proj2(YbH _ _ _ _ _ _ Addr Nv Store)))|]].
split;[rewrite Gt,Gv,Gp,FLOOKUP_UPDATE;reflexivity|];rewrite word_sub_w2n in FitQ by(apply WORD_LS;exact Grow);repeat split;lia.
Qed.

Theorem Ye46 {F}(s t:state 64 F)ev
(fp sp base cap newlen:word 64):
mapped s ->YH ev ->YF s ev ->Y8 s ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->
w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->
Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->
evaluate(growth_arm,s)=(None,t) ->
Ydf5 t ev base newlen.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdU _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya4 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaS _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaS).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yy after=Yy s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
assert(Aa:Y8 after)by(unfold after,choice_state;destruct(_<? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(Ye45 after u ev fp sp base cap nc
Ma Fr ltac:(unfold YF;rewrite Gl;exact Ev0)Aa ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest)as(c&f&Bc&Cc&PtrFinal&Low&Le&Fits).
exists c,f;repeat split;try assumption;lia.
Qed.

Theorem Ye47 {F}(s t:state 64 F)ev
(base len cap size:N)rv:
mapped s ->YH ev ->YF s ev ->Y8 s ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->
evaluate(Yc9,s)=(Some(panSem.Return rv),t) ->
Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Floor Enough Limit Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYk in Run by(rewrite YUB by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(YeI s ev 32 _ Ev(Ycf s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Ygk 40)=Some v2)in R2.
rewrite(YeI s ev 40 _ Ev(Ycf s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y4t "len" "expand_by")=Some v3)in R3.
rewrite(Y2h _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YbYk in B3 by(rewrite YUB by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeI entry ev 24 _ Ev(Ycf s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(Ygk 24)as expr in Slot|-;unfold clear_address;fold expr||idtac;rewrite<-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }

assert(R:Ydf5 entry ev(n2w base) (n2w(len+size))).
{ destruct Buf as(f&Fp&_&_&EndCap);exists(n2w cap),f;split;[exact Base|split;[exact Cap|split;[exact Fp|]]].
unfold Yaa in EndCap;unfold Yj in Base,Cap;rewrite Base,Cap in EndCap;cbn[theWord]in EndCap;rewrite !w2n_n2w,!N.mod_small in EndCap|- *by lia;repeat split;try assumption;repeat rewrite w2n_n2w,N.mod_small by lia;lia. }
change(Yad u3 ev);exact(Ydf7 entry u3 clear_address expand_quantity(n2w(base+len))size(n2w base)(n2w(len+size))rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New R B3).
Qed.

Theorem Ye48 {F}(s t:state 64 F)ev
(base len cap size:N)(fp sp:word 64)rv:
mapped s ->YH ev ->YF s ev ->Y8 s ->
Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->
Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->
FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->
cap<len+size ->len+size+1024<dimword 64 ->
evaluate(Yc9,s)=(Some(panSem.Return rv),t) ->
Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYk in Run by(rewrite YUB by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(YeI s ev 32 _ Ev(Ycf s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Ygk 40)=Some v2)in R2.
rewrite(YeI s ev 40 _ Ev(Ycf s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y4t "len" "expand_by")=Some v3)in R3.
rewrite(Y2h _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaS]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaD(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Branch&Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.

destruct(Ye43 entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev0 Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as(_&ActiveM&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YQ _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(YeI mid ev 24 _ ActiveM(Ycf mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(Ygk 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Ye46 entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev0 Arena Fp Sp Ord Below
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)
ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as Reservation.
change(Yad u3 ev).
exact(Ydf7 mid u3 clear_address expand_quantity(n2w(base+len))size(n2w base) (n2w(len+size))rv ev Mm Fr ActiveM A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)
ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Reservation Tail).
Qed.
End Qar4.

Module Qar5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QQ QZ Qap QaF Qav QbM QN QT QaZ QU Qd8 Qar4 Qh2 QY QcA Qbz Qag Qac Qii.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ye49 {F}(s t:state 64 F)r:
Ya s(strlit "expand_by")(n2w 0) ->evaluate(Yh guestFn_extend_memory,s)=(r,t) ->
Yl t=Yl s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[Yh guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold Ya in Zero;rewrite Zero in Run;change(word_cmp Equal(n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;reflexivity.
Qed.
Theorem Ye4A {F}(v out:state 64 F)ev amount rv fp sp:
mapped v ->YH ev ->YF v ev ->Y8 v ->
FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->
w2n fp<=w2n sp ->w2n sp<=w2n ev ->Yad v ev ->
Ya v(strlit "expand_by")amount ->w2n amount<274877906944 ->
evaluate(Yc9,v)=(Some(panSem.Return rv),out) ->Yad out ev.
Proof.
intros Mv Ev Active Arena Fp Sp Ord Below Buf Sz Small Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(Yen v out ev);[|exact Buf].
pose proof(Ye49 v out _ Sz Expand)as E;change(Yy(Yl out)=Yy(Yl v));now rewrite E.
- pose proof Buf as(f&Fp' &Floor&Length&Cap);rewrite Fp in Fp';injection Fp' as<-.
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
End Qar5.

Module Qar6.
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
Import Qar5 Qab QJ Qaa Qac Qa3 Qah QaP.
Lemma expansion_result_length {F}(s t:state 64 F)ev(len size:N)rv:
mapped s ->YH ev ->YF s ev ->Yj s ev 32=Word(n2w len) ->
Ya s(strlit "expand_by")(n2w size) ->evaluate(Yc9,s)=(Some(panSem.Return rv),t) ->
Yj t ev 32=Word(n2w(len+size)).
Proof.
intros M Fr Ev Len Size Run.
destruct(classic(n2w size=(n2w 0:word 64)))as[Zero|NZ].
{ rewrite Zero in Size;pose proof(Ye49 s t _ Size Run)as Eq.
change(Yj(Yl t)ev 32=Word(n2w(len+size)));rewrite Eq,<-word_add_n2w,Zero,(proj1 WORD_ADD_0);exact Len. }
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYk in Run by(rewrite YUB by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(YeI s ev 32 _ Ev(Ycf s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(Ygk 40)=Some v2)in R2.

destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaS]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y4t "len" "expand_by")=Some v3)in R3.
rewrite(Y2h _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaS]]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaS.
unfold capacity_body in B3.
destruct(YaD(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Grow&Tail).
destruct(YaD(YFg clear_address expand_quantity)_ _ _ _ eq_refl Tail)as(u&Clear&Rest).
destruct(YaD(panLang.Store(Yfn(strlit "ev")32)(Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
assert(Em:YF mid ev).
{ assert(K:FLOOKUP(globals mid)(strlit "ev")=FLOOKUP(globals entry)(strlit "ev")).
{ refine(YbG(strlit "ev")_(Ybx _ 5) (If expansion_cond growth_arm panLang.Skip)_ entry mid None(proj1 M)Grow);vm_compute;reflexivity. }
unfold YF;rewrite K;exact Ev. }
assert(Mm:mapped mid)by exact(YQ _ entry _ _ Grow M).
assert(Eu:YF u ev).
{ assert(K:FLOOKUP(globals u)(strlit "ev")=FLOOKUP(globals mid)(strlit "ev")).
{ refine(YbG(strlit "ev")_(Ybx _ 5) (YFg clear_address expand_quantity)_ mid u None(proj1 Mm)Clear);vm_compute;reflexivity. }
unfold YF;rewrite K;exact Em. }
assert(Lm:Ya mid(strlit "nlen")(n2w(len+size))).
{ unfold Ya;rewrite(Ybk(strlit "nlen") (If expansion_cond growth_arm panLang.Skip)eq_refl entry mid None Grow Logic.I);exact New. }
assert(Lu:Ya u(strlit "nlen")(n2w(len+size))).
{ unfold Ya;rewrite(Ybk(strlit "nlen") (YFg clear_address expand_quantity)eq_refl mid u None Clear Logic.I);exact Lm. }
destruct(QaG.YbH u v _(Var Local(strlit "nlen"))_ _(Ydx u _ ev 32 Eu)Lu Store)as(_&Val&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-.
all:exact Val.
Qed.
End Qar6.

Module Qar7.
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
Import Qadw Qr1.
 
Lemma Ye4B {F}(s t:state 64 F)x z:
code s=Yi ->Ya s(strlit "v")x ->evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
z<>YjY ->w2n x<=w2n z/\w2n z mod 32=0/\(w2n x mod 32=0 ->z=x).
Proof.
intros C X Run Fin;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem&u&Read&Tail&_).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as<-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:Ya st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as<-.
apply bool_decide_spec in Z;apply(f_equal w2n)in Z;rewrite w2n_n2w,N.mod_small in Z by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[exact Z|reflexivity]].
- destruct(Ya8 _ _ _ _ _ _ _ _ Path)as(vs&pc&ls&sh&val&mid&last&Args&L&Body&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply YtR in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(Y9T en mid x((n2w 32)-(n2w r))%w(ValWord z)eq_refl eq_refl Body ltac:(intro Eq;injection Eq as Eq;contradiction))as(w&Eq&Exact)end.
injection Eq as<-;assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite word_sub_w2n in Exact by(apply WORD_LS;rewrite Rw;change(r<=32);lia).
rewrite Rw in Exact;change(w2n(n2w 32:word 64))with 32 in Exact.
pose proof(N.div_mod(w2n x)32 ltac:(discriminate))as Parts;fold r in Parts.
assert(Rnz:r<>0).
{ intro R0;assert(T:bool_decide((n2w r:word 64)=n2w 0)=true)by(apply bool_decide_spec;rewrite R0;reflexivity);congruence. }
split;[lia|split;[replace(w2n z)with((w2n x/32+1)*32)by lia;apply N.mod_mul;discriminate|intro Al;unfold r in Rnz;contradiction]].
Qed.
End Qar7.

Module Qar8.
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
Import Qadw Qr1 Qar7.
Lemma Ye4C {F}(s t:state 64 F)x z:
code s=Yi ->Ya s(strlit "v")x ->evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->
w2n x<=68719476736 ->w2n z<=w2n x+32.
Proof.
intros C X Run Small;destruct(returned_decl _ _ _ _ _ _ _ Run)as(rem&u&Read&Tail&_).
cbn[eval extra.OPT_MMAP]in Read;rewrite X in Read.
change(Some(ValWord(n2w(N.land(w2n x)(N.ones 5))))=Some rem)in Read;rewrite N.land_ones in Read;change(2^5)with 32 in Read;injection Read as<-.
lazymatch type of Tail with evaluate(_,?en)=_=>set(st:=en)in Tail end.
set(r:=w2n x mod 32);assert(R:r<32)by(apply N.mod_lt;discriminate).
assert(V:Ya st(strlit "v")x)by(unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Rem:Ya st(strlit "r")(n2w r))by reflexivity.
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval st g=Some(ValWord(if bool_decide(n2w r=n2w 0:>word 64)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Rem;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Path;destruct(bool_decide _)eqn:Z.
- change(FLOOKUP(locals st)(strlit "v")=Some(ValWord z))in Path;rewrite V in Path;injection Path as<-.
lia.
- destruct(Ya8 _ _ _ _ _ _ _ _ Path)as(vs&pc&ls&sh&val&mid&last&Args&L&Body&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply YtR in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Sub:w2n((n2w 32)-(n2w r):word 64)%w=32-r).
{ rewrite word_sub_w2n by(apply WORD_LS;rewrite Rw;change(r<=32);lia);now rewrite Rw. }
assert(Fit:w2n x+w2n((n2w 32)-(n2w r):word 64)%w<dimword 64)by(rewrite Sub;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(Yay0 en mid x((n2w 32)-(n2w r))%w(ValWord z)eq_refl eq_refl Fit Body)as Eq end.
injection Eq as ->;unfold word_add;rewrite w2n_n2w,N.mod_small by exact Fit;rewrite Sub;lia.
Qed.
End Qar8.

Module Qar9.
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
Import Qadw Qae9 QaeA QaeB.
Lemma Ye4D {F}(s t:state 64 F)x v:
code s=Yi ->Ya s(strlit "size")x ->w2n x mod 32=0 ->w2n x/32<4294967296 ->
evaluate(Yh guestFn_memory_gas_cost,s)=(Some(panSem.Return v),t) ->v<>ValWord YjY.
Proof.
intros C X Al Small Run ->.
destruct(YdJ0 s t x YjY C X Run(or_intror(conj Al Small)))
as(n&_&Price&N);rewrite(N Al)in Price.
assert(B:w2n x/32<=4294967295)by lia;pose proof(YdJ5 _ _ B)as Cap.
change(YTj 4294967295)with 36028809887088637 in Cap.
change(w2n YjY)with 18446744073709551615 in Price;lia.
Qed.
Lemma Ye4E {F}(s t:state 64 F)before after fee delta:
code s=Yi ->Ya s(strlit "before")before ->Ya s(strlit "after")after ->
w2n after mod 32=0 ->w2n after/32<4294967296 ->
evaluate(YdHw,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n after<=w2n before+w2n delta.
Proof.
intros C B A Al Small Run;destruct(N.lt_ge_cases(w2n before)(w2n after))as[Grow|Bound];[|lia].
unfold YdHw,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before<? w2n after)=true)by(now apply N.ltb_lt);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
destruct(YdJ3 _ _ _ _ _ _ _ C A Tail)as(post&sz&cv&u&zz&Cpost&Apost&After&Cu&Lu&More).
assert(Bu:Ya u(strlit "before")before)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact B).
destruct(YdJ3 _ _ _ _ _ _ _ Cu Bu More)as(pre&pz&bv&v&endp&Cpre&Bpre&Before&Cv&Lv&Guard).
pose proof(Ye4D post sz after cv Cpost Apost Al Small After)as Fin.
destruct(Y5f _ _ _(panLang.Return _)_ _ eq_refl Guard)as(w&Test&Branch).
cbn[eval]in Test;rewrite Lv,FLOOKUP_UPDATE in Test;cbn in Test;rewrite Lu,FLOOKUP_UPDATE in Test.
destruct cv as[[ca]| |];try discriminate Test.
assert(NotMax:bool_decide(ca=YjY)=false)by(destruct(bool_decide(ca=YjY))eqn:H;[apply bool_decide_spec in H;exfalso;apply Fin;rewrite H;reflexivity|reflexivity]).
change(Some(ValWord(if bool_decide(ca=YjY)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite NotMax in Test;injection Test as<-.
cbn iota in Branch.
apply YtR in Branch;cbn[eval extra.OPT_MMAP]in Branch;rewrite Lv,!FLOOKUP_UPDATE in Branch;cbn in Branch;rewrite Lu,!FLOOKUP_UPDATE in Branch.
unfold Ya in A,B;rewrite A,B in Branch.
destruct bv as[[cb]| |];try discriminate Branch;injection Branch as _<-.
rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End Qar9.

Module QarA.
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
Import Qadw Qae7 Qar8 Qar9 Qar7.
Lemma Ye4F {F}(s t:state 64 F)key x name q rv:
w2n x<=68719476736 ->code s=Yi ->Ya s name x ->evaluate(DecCall key One(strlit "ceil32")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->
exists z(u last:state 64 F),code u=Yi/\locals u=locals s|+ (key,ValWord z) /\w2n x<=w2n z/\
(w2n z mod 32=0/\ w2n z<=w2n x+32) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros Small C X Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "ceil32")=Some([(strlit "v",One)],(Yh guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YaL5 en mid x out C eq_refl Body)as(z& -> &Le);
pose proof(Ye4C en mid x z C eq_refl Body Small)as Upper;
assert(Fin:z<>YjY)by(intro H;rewrite H in Upper;change(w2n YjY)with 18446744073709551615 in Upper;lia);
destruct(Ye4B en mid x z C eq_refl Body Fin)as(_&Al&_)end.
lazymatch type of Tail with evaluate(_,?st)=_=>exists z,st,last end;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)|auto 8].
Qed.
Theorem Ye4G {F}(s t:state 64 F)cur endpoint fee delta:
code s=Yi ->Ya s(strlit "cur")cur ->Ya s(strlit "endp")endpoint ->w2n cur mod 32=0 ->
evaluate(YdIo,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n endpoint<=68719476736 ->w2n endpoint<=w2n cur+w2n delta.
Proof.
intros C Cur Ep Al Run Small.
destruct(YdIn _ _ _ _ _ _ _ C Cur Run)as(before&u&last&Cu&Lu&_&Same&Tail);specialize(Same Al);subst before.
assert(E:Ya u(strlit "endp")endpoint)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact Ep).
destruct(Ye4F _ _ _ _ _ _ _ Small Cu E Tail)as(after&v&z&Cv&Lv&Le& (Aligned&Upper) &Decision).
assert(B:Ya v(strlit "before")cur)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
assert(A:Ya v(strlit "after")after)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;reflexivity).
assert(W:w2n after/32<4294967296)by lia.
pose proof(Ye4E v z cur after fee delta Cv B A Aligned W Decision);lia.
Qed.
End QarA.

Module QarB.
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
Import Qr1 Qae7 Qadw Qag QY QaF Qap Qc0 Qbn QaG QhR Qae8 QarA.
Theorem Ye4H {F}(s t:state 64 F)ev cur off size fee delta:
mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->
w2n cur mod 32=0 ->Ya s(strlit "s")off ->Ya s(strlit "n")size ->
evaluate(YRE,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n off+w2n size<=68719476736 ->w2n off+w2n size<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Off Size Run Small.
unfold YRE,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(Fit:w2n off+w2n size<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
pose proof(Yay0 entry mid off size out eq_refl eq_refl Fit Body)as ->.
set(endpoint:=(off+size)%w)in*.
assert(Exact:w2n endpoint=w2n off+w2n size)by(unfold endpoint,word_add;rewrite w2n_n2w,N.mod_small by exact Fit;reflexivity).
pose proof(@Yf5 F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:Ya u(strlit "endp")endpoint)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const YjY))=Some(ValWord(if bool_decide(endpoint=YjY)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=YjY))eqn:Z.
{ apply bool_decide_spec in Z;rewrite Z in Exact;change(w2n YjY)with 18446744073709551615 in Exact;lia. }
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value&z&Read&More&_).
assert(Mu:mapped u)by(exact(YQ _ entry mid _ Body M)).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:Yj u ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(Ygk 32)=Some value)in Read;rewrite(YeI u ev 32 cur Eu(Ycf u ev 32 Mu Fr ltac:(lia)eq_refl)Cu)in Read;injection Read as<-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:Ya v(strlit "cur")cur)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':Ya v(strlit "endp")endpoint)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
pose proof(Ye4G v z cur endpoint fee delta(proj1 Mu)Cv Ev' Al More ltac:(lia));lia.
Qed.

Import Qs4 QoS QnL QeY QGw.
Local Opaque YRE.
Theorem Ye4I {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:
mapped s ->YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->
w2n(Yhy a b c d)+w2n(Yhy h i j k)<=68719476736 ->Yhy h i j k=n2w 0 \/
w2n(Yhy a b c d)+w2n(Yhy h i j k)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(decide(Yi6 h i j k=YI1))as[Z|NZ].
{ injection Z as -> -> -> ->;left;reflexivity. }
right;unfold Yh in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(YdIs s t(strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(Yh guestFn_u256_is_zero)q(Yi6 h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity)eq_refl ltac:(intros en mid out A;exact(YaSi en mid h i j k out A NZ))E)as(u&z&Mu&Du&Lu&Guard)end.
assert(Z:Ya u(strlit "z")(n2w 0))by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(Yi6 a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(YdIt _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v&last&Mv&Dv&Lv&Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(Yi6 h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(YdIt _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w&final&Mw&Dw&Lw&Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(Ye4H w final ev cur _ _ fee delta Mw Fr);try assumption.
+unfold YF;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+unfold Yj;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+unfold Ya;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+unfold Ya;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End QarB.

Module QarC.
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
Import Qs4 Qady Qbg Qti QarB QaeD.
Lemma Ye4J {F}(s t:state 64 F)q rv a b c d h i j k:
mapped s ->FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->
exists f dl(mid last:state 64 F),mapped mid/\Yy mid=Yy s/\
locals mid=locals s|+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last/\globals t=globals last/\
w2n dl<137438953472/\w2n dl mod 32=0/\
forall ev cur,YH ev ->YF s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->
(f<>YjY \/w2n(Yhy a b c d)+w2n(Yhy h i j k)<=68719476736) ->Yhy h i j k=n2w 0 \/
w2n(Yhy a b c d)+w2n(Yhy h i j k)<=w2n cur+w2n dl.
Proof.
intros M Sa Sz Run;destruct(Ya8 _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yg9);(strlit "size",Yg9)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Well in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YdHA entry z val(proj1 M)Body)as(f&dl& -> &Bound).
destruct(YdI0 entry z _(proj1 M)Body)as(f' &d' &Eq&Al);injection Eq as<- <-.
pose proof(Ydk _(YbQ 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,dl,mid,u end.
split;[exact(YQ _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;[exact Bound|split;[exact Al|]]]]]]]].
intros ev cur Fr Ev Cell A[Fin|Small].
- eapply(YdIu entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
- eapply(Ye4I entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Small].
Qed.
End QarC.

Module QarD.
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
Import Qs4 Qady Qbg Qti Qar6 QsQ QsM Qhw Qr5 Qii Qak Qr1 Qdt QlI Qc0 Qbn QhR Qh2 QZ.
Local Opaque Yi evaluate.
Import QarC.
Theorem Ye4K {F}(s t:state 64 F)rv ev(cur gas base:word 64)a b c d h i j k:
mapped s ->YH ev ->YF s ev ->
FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->
FLOOKUP(locals s)(strlit "start")=Some(Yi6 a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yi6 h i j k) ->
Yj s ev 32=panSem.Word cur ->Yj s ev 64=panSem.Word gas ->
(w2n gas<18446744073709551615 \/
w2n(Yhy a b c d)+w2n(Yhy h i j k)<=w2n cur \/w2n(Yhy a b c d)+w2n(Yhy h i j k)<=68719476736) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->
evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->
Yhy h i j k=n2w 0 \/
exists len,Yj t ev 32=panSem.Word len/\w2n(Yhy a b c d)+w2n(Yhy h i j k)<=w2n len/\w2n len mod 32=0.
Proof.
intros M Fr Ev Bs Sa Sz M32 M64 Gb Al Limit Run.
destruct(Ytu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(Ye4J s t _ rv a b c d h i j k M Sa Sz Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Bd&Ald&Cov).
specialize(Cov ev cur Fr Ev M32 Al).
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
assert(Ld:eval gen(Yba(strlit "ev")64)=Some(ValWord gas)).
{ assert(Mz':mapped z)by exact(YQ _ aen z _ Add Mm).
assert(Mgn:mapped gen)by exact Mz'.
apply(YeI gen ev 64 gas EvG);[exact(Ycf gen ev 64 Mgn Fr ltac:(lia)eq_refl)|unfold Yj;transitivity(memory s(ev+n2w 64)%w);[rewrite<-Mgen;reflexivity|exact M64]]. }
destruct(Y2w gen z2 ev gas tot v2 EvG Amt Ld Cr2)as(after&_&Debit).
assert(Span:Yhy h i j k=n2w 0 \/
w2n(Yhy a b c d)+w2n(Yhy h i j k)<=w2n cur+w2n dl).
{ destruct Gb as[Gb|[Within|Small]];[apply Cov;left|right;lia|apply Cov;now right].
intro Ff;subst f;destruct(decide(ValWord tot=ValWord YjY))as[Eq|NE].
- injection Eq as ->;change(w2n YjY)with 18446744073709551615 in Debit;lia.
- destruct(Y9T aen z base YjY(ValWord tot)Ha Hb Add NE)as(sum&Es&Ex);injection Es as<-.
change(w2n YjY)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Span as[Zero|Cover];[left;exact Zero|right].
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
assert(Active:YF een ev)by(unfold YF;now rewrite Ge).
assert(L:Yj een ev 32=Word(n2w(w2n cur)))by(unfold Yj;rewrite Ne by auto;now rewrite n2w_w2n).
assert(SzE:Ya een(strlit "expand_by")(n2w(w2n dl)))by(rewrite n2w_w2n;unfold een,Ya;cbn;reflexivity).
pose proof(expansion_result_length een z3 ev(w2n cur) (w2n dl)v3 Me Fr Active L SzE Cr3)as L32.
rewrite<-word_add_n2w,!n2w_w2n in L32.
change(w2n cur<=2965299200)in Limit.
destruct(YdJE _ _ _ _ Tail4)as(Mt&_).
exists(cur+dl)%w;split;[unfold Yj;rewrite Mtl,Elast;transitivity(memory u(ev+n2w 32)%w);[reflexivity|rewrite Mt;exact L32]|].
rewrite wadd by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|rewrite N.Div0.add_mod,Al,Ald;reflexivity].
Qed.












 
Definition Ye4L {F}(s:state 64 F)(cur:word 64)(width:N):Prop:=
forall z a b c d,
evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock s))=
(Some(panSem.Return(Yi6 a b c d)),z) ->
w2n(Yhy a b c d)+width<=w2n cur.
End QarD.

Module Q6l.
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
Import QqJ Qnf QqS QoO QlI QJ QbX QZ Qox Qsi QAm QDM Qbu Qadv QB3 QD3 QkY Qti Q5Q QoS QeV Qbl QnL Qbg Qax Qah Qdv Qhw Qc0 Qbn QaF Qbf QhL QeY Q4w QarD Qafw.
Local Opaque evaluate Yi guestAst.
Theorem Ye4M {F}(P:word 64->Prop)(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YH ev ->YF e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(Yi6 a b c d)),z) ->w2n(Yhy a b c d)+1<=w2n cur \/w2n(Yhy a b c d)+1<=68719476736 \/P(Yhy a b c d))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached YdJJ e tg u ->YdJL tg=true ->
tg=YdJK/\exists len offset,Yj u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(Yj e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(Ytu ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
destruct ms_shape as(B0&B1&B2&Bc&B3&B4&Bs&B5).
destruct mr_callees as(Mp&Mc&Msw&Mpc&_).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Yg9)))by(vm_compute;reflexivity).
 
rewrite B0 in R.
destruct(YdJP e _ _ _ _ _ _ u C Mp Mq R)as(v1&z1&b1&ls1&rt1&E1&Run1&Sh1&R1).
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
destruct(YdJP e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2&z2&b2&ls2&rt2&E2&Run2&Sh2&R2).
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
destruct(YdJQ e2 _ _ _ _ u C2 Mc Mq R2)as(e3&Call3&R3).
destruct(call_none _ _ _ _ Call3)as(b&ls&rt&vr&z&Entry&Run& ->).
assert(FCW:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",Yg9);(strlit "size",Yg9)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(YIP v1 Sh1)as(a1&b1' &c1&d1& ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(Yi6 a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(Yi6(n2w 1)(n2w 0)(n2w 0)(n2w 0))).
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
(w2n(Yhy a1 b1' c1 d1)+1<=w2n cur \/w2n(Yhy a1 b1' c1 d1)+1<=68719476736 \/P(Yhy a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs& [= <-] &Look&_).
pose proof(proj1(proj2(YdU4 e(strlit "stack_pop") [] [] (Yh guestFn_stack_pop)Yg9 b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=Yhy a1 b1' c1 d1)in*.
assert(Class:exists len,Yj z ev 32=panSem.Word len/\(w2n off<w2n len \/P off)).
{ destruct(classic(P off))as[Hp|Hn].
- destruct(Yj z ev 32)as[len];exists len;auto.
- assert(Bound:w2n gas<18446744073709551615 \/w2n off+1<=w2n cur \/w2n off+1<=68719476736)by tauto.
destruct(Ye4K en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 1)(n2w 0)(n2w 0)(n2w 0)
Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32)ltac:(rewrite Kn by lia;exact M64)Bound Al Limit Run)as[Zero|(len&Z32&Cov&_)].
{ vm_compute in Zero;discriminate Zero. }
change(w2n(Yhy(n2w 1)(n2w 0)(n2w 0)(n2w 0)))with 1 in Cov.
exists len;split;[exact Z32|left;unfold off;lia]. }
destruct Class as(len&Z32&Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(YQ _ _ _ _ Run Men).
assert(C3:code e3=Yi)by exact(proj1 Me3).
 
rewrite B3 in R3.
destruct(YdJP e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4&z4&b4&ls4&rt4&E4&Run4&Sh4&R4).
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
assert(Ue:tg=YdJK/\u=e4).
{ destruct(Ya2 _ _ _ _ R4)as[(Eq&_)|(p&st&Step&More)];[rewrite<-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- destruct(Ya2 _ _ _ _ More)as[(<- & <-)|(p' &st' &Step' &_)];[split;reflexivity|rewrite Bs in Step';inversion Step'].
- exfalso;rewrite B5 in More.
assert(Cst:code st=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(YdJQ st _ _ _ _ u Cst Mpc Mq More)as(t' &_&Rr).
destruct(Ya2 _ _ _ _ Rr)as[(Eq&_)|(p' &st' &Step' &_)];[rewrite<-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(Yhy a1 b1' c1 d1);split].
- unfold Yj;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply YaS|exact Cov].
Qed.
Theorem Ye4N {F}(P:word 64->Prop)(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YH ev ->YF e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(Yi6 a b c d)),z) ->w2n(Yhy a b c d)+1<=w2n cur \/P(Yhy a b c d))) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached YdJJ e tg u ->YdJL tg=true ->
tg=YdJK/\exists len offset,Yj u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev L G[Low|Fits]Al Roof At Mark.
- exact(Ye4M P e u tg ev cur gas M Fr Ev L G(or_introl Low)Al Roof At Mark).
- apply(Ye4M P e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d R;destruct(Fits z a b c d R);tauto.
Qed.
Lemma Ye4O {F}(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YH ev ->YF e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached YdJJ e tg u ->YdJL tg=true ->
tg=YdJK/\exists len offset,Yj u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\(w2n offset<w2n len \/heapEnd<=w2n offset).
Proof.
intros M Fr Ev L G Al Roof At Mark;apply(Ye4M(fun off=>heapEnd<=w2n off)e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d Run;change heapEnd with 33806089704;lia.
Qed.


Theorem Ye4P {F}(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YH ev ->YF e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/Ye4L e cur 1) ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached YdJJ e tg u ->YdJL tg=true ->
tg=YdJK/\exists len offset,Yj u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\w2n offset<w2n len.
Proof.
intros M Fr Ev Len Gas Funds Al Limit At Mark.
assert(Class:w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(Yi6 a b c d)),z) ->w2n(Yhy a b c d)+1<=w2n cur \/False)).
{ destruct Funds as[Low|Fits];[auto|right;intros;left;eapply Fits;eassumption]. }
destruct(Ye4N(fun _=>False)e u tg ev cur gas M Fr Ev Len Gas Class Al Limit At Mark)
as(-> &len&off&L&O& [Fit|Bad]);[split;[reflexivity|exists len,off;auto]|contradiction].
Qed.

Theorem Ye4Q {F}(e u:state 64 F)tg(ev cur gas:word 64):
mapped e ->YH ev ->YF e ev ->
Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->
w2n cur<=scratchEnd ->reached YdJJ e tg u ->YdJL tg=true ->
tg=YdJK/\exists len offset,Yj u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\w2n offset<w2n len.
Proof. intros;eapply(Ye4P e u tg ev cur gas);eauto. Qed.
End Q6l.

Module QarE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaqa QqN Q6r QTw Qba QiN Qbe QbB Qcm QaX QN QJ Qac Qaa QG QQ Qab QaL QaF QbY QjQ Qa4 QY QaJ Qbz QZ QdO Qb4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Ye4R {F}(s:state 64 F)ev n:
YF s ev ->Yft s n ->Ybi s ev 64<n.
Proof.
intros Active(child&rec&chain&E&C&Spill& ->);unfold YF in Active;rewrite Active in E;injection E as<-.
assert(Shape:exists tail,chain=(ev,rec)::tail)by(inversion Spill;subst;eauto).
destruct Shape as(tail& ->);change(Ybi s ev 64<Ybi s ev 64+Ybi s ev 192+1+Yhd s ev rec+Ygz s tail);lia.
Qed.
End QarE.

Module Qlx.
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
Import Qar0 Q4w Q6l Q5Q QJ Qaf Qab QcA QaK Qbn QhR Qc0 QMS Qju QarE Qba Qcg Qff.
Import Parameters.
Definition YKj(mem:YDc) (ev:word 64):bool:=
(w2n(Yaa mem ev 32)mod 32=? 0) && (w2n(Yaa mem ev 64) <? 18446744073709551615).
Lemma Ye4S {F}(s:state 64 F)ev:
Ydy s ev ->w2n(Yaa(memory s)ev 64)<=200000000 ->YKj(memory s)ev=true.
Proof.
intros(cur&L&A)Gas;unfold YKj;apply andb_true_iff;split;[apply N.eqb_eq|apply N.ltb_lt;lia].
unfold Yj in L;unfold Yaa;rewrite L;exact A.
Qed.
Lemma Ye4T {F}(s:state 64 F)ev d n:
YF s ev ->Ydy s ev ->Yze d s=Some n ->n<=200000001 ->
YKj(memory s)ev=true.
Proof.
intros Ev Len Check Limit;apply(Ye4S s ev Len).
assert(P:Yft s n)by(apply Y1N;exists d;exact Check).
pose proof(Ye4R s ev n Ev P)as Below;rewrite YcBZ;lia.
Qed.
Lemma Ye4U {F}(s:state 64 F)ev rec:
YH ev ->Ya3 s ev rec ->Yad s ev ->YKj(memory s)ev=true ->
exists cur gas,Yj s ev 32=Word cur/\Yj s ev 64=Word gas/\w2n gas<18446744073709551615/\
w2n cur mod 32=0/\w2n cur<=scratchEnd.
Proof.
intros Fr(_&_&_&b&h&c&f&top&_&_&_&_&_&_&_&_&Fp&_&Ord&Below)
(fp&Fp' &Floor&Count&Fit)Test;rewrite Fp in Fp';injection Fp' as<-.
apply andb_true_iff in Test as(Al&Cap);apply N.eqb_eq in Al;apply N.ltb_lt in Cap.
exists(Yaa(memory s)ev 32),(Yaa(memory s)ev 64).
split;[apply Ybp|split;[apply Ybp|split;[exact Cap|split;[exact Al|]]]].
pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=scratchEnd)in Bound;lia.
Qed.
End Qlx.

Module QOR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qaqa QqN Q6r QTw Qba QiN Qbe QbB Qcm QaX QN QJ Qac Qaa QG QQ Qab QaL QaF QbY QjQ Qa4 QY QaJ Qbz QZ QdO Qb4.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcO Qju Qxv Qr7 Qlx Qff Qaf Qde Qcn Qcz Qai.
Definition Ye4V {F} root(start:state 64 F)credit:=
forall s t n,reached root start Yca s ->mapped s ->YlM s ->clock s<>0 ->
Yft s n ->n<=credit ->evaluate(YV,dec_clock s)=(None,t) ->YlM t ->
exists m,Yft t m/\m<n.
Lemma Ye4W {F} root(start head pre:state 64 F)credit:
mapped start ->reached root start driver head ->(exists n,Yft head n/\n<=credit) ->
Ye4V root start credit ->QbB.driver_prefix head pre ->YlM pre ->
exists n,Yft pre n/\n<=credit.
Proof.
intros M H(n&Seed&Initial)Next Prefix;induction Prefix as[|x y Past IH On Step].
- intros _;exists n;split;[exact(YQQ head(Yc4 head)n eq_refl eq_refl Seed)|exact Initial].
- intro Active;destruct(YeQ x On)as(w&G&Pos&Tick).
destruct(IH(ex_intro _ w(conj G Pos)))as(m&P&Bound).
pose proof(Yn _ _ _ _ _ _ H(Yck head x Past))as At.
destruct(Next x y m At(path_mapped _ _ _ _ M At)(ex_intro _ w(conj G Pos))Tick P Bound Step Active)
as(last&End&Less);exists last;split;[exact End|lia].
Qed.
Theorem Ye4X {F}(start:state 64 F)credit:
mapped start ->Ye0N start credit ->
YD QG.entry_call start 0 ->YC QG.entry_call start 0 ->
Ye4V QG.entry_call start credit ->
(forall s,reached QG.entry_call start Yca s ->YlM s ->
exists n,Yft s n/\n<=credit) /\Y0b QG.entry_call start.
Proof.
intros M Roots U P Next.
assert(Heads:forall s,reached QG.entry_call start Yca s ->YlM s ->exists n,Yft s n/\n<=credit).
{ intros s At Active;destruct(YWw start s(proj1 M)At)as(head&Driver&Path).
destruct(Roots 0 U P head(N.le_0_l _)Driver)as(n&Read&Limit).
refine(Ye4W _ start head s credit M Driver _ Next Path Active).
exists n;split;[apply Y1N;exists 1%nat;exact Read|exact Limit]. }
split;[exact Heads|].
intros s t n At Ms Active Tick Pot Run End;destruct(Heads s At Active)as(m&Init&Bound).
rewrite(YJr s m n Init Pot)in Bound;exact(Next s t n At Ms Active Tick Pot Bound Run End).
Qed.
End QOR.

Module QarF.
Import Base Classical.
Import string.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations Parameters.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.
Open Scope N_scope.
Import QbI QJ QaMt QT QN QaMv QQ Q2m Qod Qn0 Qaj Qau Qde Qcn Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa Q19 QZL QAR QXw QsB.

Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qaei Qaeq Qaer Qaef QG QJ Qao Qa2 QT QN QU Qac QQ Qau Qaj Qde Qcn Qai.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import Qaem Qaeu Qaev QBy Qaex Q9P QafG Qaez.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q2m QT QjC Qau Qaj QqN Qcn QQ QjJ QJ Qis Qof Qod QN QAR QYa QG Qnh Q19 Qn0.

Open Scope N_scope.

Import Qaey Qaeq QafH QafL Q8X QahL QahM Qagv Qagk.

Import QahR QafG Qq3 QGh.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG QjJ QjC Qis QiW QnV QBK QYa QaJS Qnh Q3w.
Open Scope N_scope.

Import QaMt QaMv Qau Qde Qcz Qav Qbe QaM0 QqC Qrh QaKk QFK QF3 QaKa.

Import QWo Qakf Qh9 Qju QyA Qai Qaa QaL QbI QhA QbY Qep Qba QQ QG QT QN QJ Qaj QjC QjJ Qis Qcn QqN QYa Q8X Q9P QAR Qof Q3w Q2m Qnh Qod Q19 Qn0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QaqM QjS QsH QeA Qb5.

Local Opaque Yc9g baselineSubmission YVt.
Import Qxv Qro QAC QOR QjQ Qagv QahM QahL Qagk.
 
Definition Ye4Y {F}(start:state 64 F):=
YgD start ->YdXZ start.


Theorem Ye4Z input ctxt s0 k:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YgD start ->YcHo start ->
Ye4Y start ->YdY2 start ->
YdRi start ->Yd7T start ->
let root:=QG.entry_call in
Yb2 root start(Yh guestFn_mpt_set)YcCZ/\
Yb2 root start(Yh guestFn_mpt_root)Y8A/\
Yb2 root start(Yh guestFn_htab_truncate)(8+Yaa7(2^64)) /\
(forall u,reached root start(Yh guestFn_decode_witness_to_mpt)u ->mapped u ->Y8 u).
Proof.
intros Initial start Sites Witness Arrays Withdrawals Pools Repair root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Initial)(YR guestAst _ s0 Initial)).
pose proof(Yae _ _ _ Initial)as B;change(base_addr start=n2w sourceBase)in B.
destruct(YgW start M B(YgY _(proj1 M)Sites))as(P&S).
assert(Entries:YdSU start).
{ apply(YdY3 input ctxt s0 k Initial Sites(Arrays Sites)).
exact Withdrawals. }
pose proof(YdZu input ctxt s0 k Initial Sites Entries Witness)as Trees.
pose proof(YcHK start M B Sites Trees)as Rows.
pose proof(YcDD start M(YcGE start M B Sites(YcGo start M B Rows)))as U.
pose proof(YdRh start M B Sites(YdSX input ctxt s0 k Initial Sites(YdSf input ctxt s0 k Initial)Entries Pools))as R.
pose proof(YcPC start(proj1 M)(Yd7U start M Repair))as Truncate.
refine(conj U(conj R(conj Truncate _))).
intros u At _;exact(Ymq start u(Yh guestFn_decode_witness_to_mpt)0 M B P S eq_refl At(N.le_0_l _)).
Qed.
End QarF.

Module QarG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import alist.
Import extra.
Import QT QN QJ.
Lemma Ye4a {F}(s:state 64 F)args b ls rt:code s=Yi ->entry_call s(strlit "set_retdata")args b ls rt ->
exists p n,extra.OPT_MMAP(eval s)args=Some[ValWord p;ValWord n] /\b=Yh guestFn_set_retdata/\
FLOOKUP ls(strlit "n")=Some(ValWord n).
Proof.
intros C En.
assert(Ds:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
pose proof En as(vs&Av&L&_).
unfold lookup_code in L;rewrite C,Ds in L;destruct(_&&_)%bool eqn:Good in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Good as(_&Shapes);apply bool_decide_spec in Shapes.
repeat match goal with Hs:list.LIST_REL _(_::_)_|- _=>inversion Hs;clear Hs;subst end.
match goal with Hs:list.LIST_REL _[]_|- _=>inversion Hs;clear Hs;subst end.
repeat match goal with Hs:snd _=shape_of ?v|- _=>cbn[snd]in Hs;destruct v as[[?w]|?fs|?nm ?fs];try discriminate Hs;clear Hs end.
do 2 eexists;split;[exact Av|split;[reflexivity|cbn[ZIP MAP fst];rewrite FLOOKUP_FUPDATE_LIST;reflexivity]].
Qed.
End QarG.

Module QH3.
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
Import QT QU Qbf QaO QaC QAE Qth QaN QJ Qac QN QaZ.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye4b:list(N*exp 64):=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,Const(n2w 1));(24,RField 1(Var Local(strlit "old")))].
Definition YKV:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)]))
(Seq(Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")])(panLang.Return(Const(n2w 0)))).
Definition Ye4c:=Dec(strlit "r")One Yd4G(Yd4B Ye4b YKV).
Theorem Ye4d {F} root(start s t:state 64 F)log n table copy x y ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbE ->w2n log+YJ<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->
reached root start Ye4c s ->evaluate(Ye4c,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start YKV z/\evaluate(YKV,z)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\clock t=clock fin/\globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\
locals z=locals s|+(strlit "r",ValWord(YgQ log n)) /\
YvJ(fun a=>w2n log<=w2n a<w2n log+YJ)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(Yd4I s log n J N)as Addr.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(slot&last&Read&Shape&In&Ev);rewrite Addr in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&fin&E&Body& ->);rewrite Addr in E;injection E as<-;rewrite Ev in Body;injection Body as<-.
set(en:=set_var(strlit "r")(ValWord(YgQ log n))s)in*.
destruct(YxY log n Room Fit)as(Pos&End).
assert(Sizes:forall off e,List.In(off,e)Ye4b ->off+8<=32)by(intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;lia).
assert(Types:forall(u:state 64 F)off e,locals u=locals en ->List.In(off,e)Ye4b ->exists v,eval u e=Some(Val v)).
{ intros u off e L[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;cbn[eval];try rewrite L;unfold en;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;first[exists table;exact T|exists copy;exact K|exists(Word(n2w 1));reflexivity|rewrite O;exists y;reflexivity]. }
destruct(Yd4F root start en last Ye4b YKV(YgQ log n)ret Sizes ltac:(lia)
ltac:(apply YaS)Types In Ev)as(z&Next&Final&L&G&D&B&W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold Yd4D;intro Inside;apply Away;lia.
Qed.
End QH3.

Module QarH.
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
Import QJ QG Qaa Qxd Qds Qbw Qac QaP Qay QaV QaZW Qbo QcK QKg QaN Qdb Qam QaB QaZ QaY QrM QaC QaO QZ Qae QaK QAE QH3 Qth.
Definition Ye4e {F}(s:state 64 F)slot table copy flag old:=
Yj s slot 0=table/\Yj s slot 8=copy/\Yj s slot 16=flag/\Yj s slot 24=old.
Definition Ye4f(deleting:bool):=if deleting then Ye4b else Yd4C.
Definition Ye4g(deleting:bool)(oldFlag:word_lab 64):=if deleting then Word(n2w 1)else oldFlag.
Lemma Ye4h {F} root(start s t:state 64 F)(deleting:bool)tail slot table copy flag old ret:
w2n slot+32<=dimword 64 ->Ya s(strlit "r")slot ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(Yd4B(Ye4f deleting)tail)s ->evaluate(Yd4B(Ye4f deleting)tail,s)=(Some(panSem.Return ret),t) ->
exists z,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),t) /\globals z=globals s/\Ye4e z slot table copy(Ye4g deleting flag)old/\
YvJ(Yd4D slot)(memory s)(memory z).
Proof.
intros Room R T K O At Run.
set(fe:=if deleting then Const(n2w 1):exp 64 else RField 0(Var Local(strlit "old"))).
assert(Fields:Ye4f deleting=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,fe);(24,RField 1(Var Local(strlit "old")))])by(destruct deleting;reflexivity).
assert(Fe:forall st:state 64 F,locals st=locals s ->eval st fe=Some(Val(Ye4g deleting flag))).
{ intros st L;unfold fe;destruct deleting;cbn[Ye4g eval];[reflexivity|rewrite L,O;reflexivity]. }
rewrite Fields in At,Run;cbn[Yd4B fold_right]in Run,At.
let step:=ltac:(fun st off exp val Run At=>
let u:=fresh "next" in let Write:=fresh "Write" in let Tail:=fresh "Tail" in
destruct(YaD(Store(Yd4A off)exp)_ st t ret eq_refl Run)as(u&Write&Tail);
let Next:=fresh "Visit" in pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))as Next;
let A:=fresh "Address" in assert(A:eval st(Yd4A off)=Some(ValWord(slot+n2w off)%w))by
(apply Yd4E;unfold Ya in*;repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;exact R);
let V:=fresh "Value" in assert(V:eval st exp=Some(Val val))by(cbn[eval];repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;first[exact T|exact K|rewrite O;reflexivity|apply Fe;repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;reflexivity]);
let Hit:=fresh "Hit" in let Miss:=fresh "Miss" in destruct(Yblo _ _ _ _ _ _ A V Write)as(_&Hit&Miss);
let Global:=fresh "G" in pose proof(proj2(Ybj _ _ _ _ Write))as Global;let Eq:=fresh "Loc" in pose proof(proj1(Ybj _ _ _ _ Write))as Eq;clear Run At Write A V)
in repeat lazymatch goal with Run:evaluate(Seq(Store(Yd4A ?off)?e)?q,?st)=_,At:reached ?root ?start(Seq(Store(Yd4A ?off)?e)?q)?st|- _=>
lazymatch off with 0=>step st off e table Run At|8=>step st off e copy Run At|16=>step st off e(Ye4g deleting flag)Run At|24=>step st off e old Run At end end.
lazymatch goal with At:reached root start tail ?z,Ev:evaluate(tail,?z)=_|- _=>exists z;refine(conj At(conj Ev(conj _(conj _ _))))end.
all:try solve[congruence].
all:try solve[unfold Ye4e,Yj;repeat split;repeat first[assumption|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a|- memory ?v ?addr=_=>
rewrite H by(intro E;apply(f_equal(@w2n 64))in E;rewrite !Yq in E by lia;lia)end]].
all:intros a Outside;unfold Yd4D in Outside;
repeat first[reflexivity|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a|- memory ?v ?addr=_=>
rewrite H by(intros ->;apply Outside;rewrite Yq by lia;lia)end].
Qed.


Definition Ye4i deleting tail:=Dec(strlit "r")One Yd4G(Yd4B(Ye4f deleting)tail).
Theorem Ye4j {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbE ->w2n log+YJ<=dimword 64 ->
FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->
FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
reached root start(Ye4i deleting tail)s ->evaluate(Ye4i deleting tail,s)=(Some(panSem.Return ret),t) ->
exists z fin,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\
globals z=globals s/\Ye4e z(YgQ log n)table copy(Ye4g deleting flag)old/\
forall i off,w2n i<w2n n ->off+8<=32 ->Yj z(YgQ log i)off=Yj s(YgQ log i)off.
Proof.
intros J N Room Fit T K O At Run;pose proof(Yd4I s log n J N)as Addr.
unfold Ye4i in At,Run.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(slot&last&Read&Sh&In&Ev);rewrite Addr in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&fin&E&Body& ->);rewrite Addr in E;injection E as<-;rewrite Ev in Body;injection Body as<-.
set(en:=set_var(strlit "r")(ValWord(YgQ log n))s)in*.
destruct(YxY log n Room Fit)as(Pos&End).
destruct(Ye4h root start en last deleting tail(YgQ log n)table copy flag old ret ltac:(lia)
ltac:(apply YaS)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)
ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)
as(z&Next&Final&Names&Payload&Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
intros i off Earlier Size;destruct(YxY log i ltac:(lia)Fit)as(I&Ei).
unfold Yj;apply Away;unfold Yd4D;rewrite Yq by lia;lia.
Qed.
End QarH.

Module QSQ.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP.
Theorem Ye4k {F}(s t:state 64 F)l width cap frame rv:
code s=Yi ->Yo s l ->w2n l<=w2n Yz ->
Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w cap) ->
0<width ->0<cap ->width*cap<dimword 64 ->
(forall a,cells frame a ->w2n a+8<=w2n l) ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data hp,rv=ValWord l/\w2n l+24<=w2n data/\Yo t hp/\w2n data+cap*width<=w2n hp<=w2n Yz/\
YBv t l data hp 0 cap width frame.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Older Run.
destruct(YdKx s t l rv C Hp Limit Run)as(w&k&A&B&Stop&Room& -> &Header&Words).
unfold Ya in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as<-;injection B as<-.
set(data:=Yab l(n2w 24))in*;set(hp:=Yab data((n2w width*n2w cap)%w))in*.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,hp;split;[reflexivity|split;[exact(proj1 Header)|split;[exact Stop|split;[rewrite N.mul_comm;exact Room|]]]].
split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[nia|]]]]].
intros a A;specialize(Older a A);split;[lia|split;[left;lia|]].
intros off In Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq;destruct In as[<-|[<-|[<-|[]]]];pose proof(w2n_lt data);lia.
Qed.
End QSQ.

Module QFT.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV.
Definition Y57 {F}(s:state 64 F)out l data used slots width:=
Yfa s l data used slots/\used<=slots/\0<slots/\0<width/\w2n l+24<=w2n data/\
YdWG out l 24/\YdWG out data(slots*width).





Theorem Ye4l {F}(s t:state 64 F)l width cap rv:
code s=Yi ->Yo s l ->w2n l<=w2n Yz ->
Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w cap) ->
0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->
exists data stop,rv=ValWord l/\Yo t stop/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yz/\
forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->Y57 t out l data 0 cap width.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Run.
destruct(YdKx s t l rv C Hp Limit Run)as(w&k&A&B&Stop&Room& -> &Header&Words).
unfold Ya in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as<-;injection B as<-.
set(data:=Yab l(n2w 24))in*;set(stop:=Yab data((n2w width*n2w cap)%w))in*.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,stop;split;[reflexivity|split;[exact Stop|split;[exact(proj1 Header)|split;[rewrite N.mul_comm;exact Room|]]]].
intros out Order;split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[exact(proj1 Header)|]]]]].
unfold YdWG;rewrite N.mul_comm;intuition lia.
Qed.
End QFT.

Module QRL.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY.
Definition Ye4m(l data:word 64)(count cap:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists off,List.In off[0;8;16] /\a=(l+n2w off)%w;
holds:=fun m=>m(l+n2w 0)%w=panSem.Word data/\m(l+n2w 8)%w=panSem.Word(n2w count) /\m(l+n2w 16)%w=panSem.Word(n2w cap)|}.
intros m m' Same(D&Nn&K);split;[rewrite Same;[exact D|exists 0;cbn;auto]|split;rewrite Same;[exact Nn|exists 8;cbn;auto|exact K|exists 16;cbn;auto]].
Defined.
Definition Ye4n(ad:word 64)off l data count cap:=
YbBn(YiB(ad+n2w off)%w(panSem.Word l))(Ye4m l data count cap).
Theorem Ye4o {F}(s t:state 64 F)out ad off l data count cap width:
Ya s(strlit "ad")ad ->Ya s(strlit "l")l ->off+8<=40 ->w2n ad+40<=w2n l ->
Y57 s out l data count cap width ->
evaluate(Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")),s)=(None,t) ->
holds(Ye4n ad off l data count cap)(memory t) /\Y57 t out l data count cap width.
Proof.
intros A L Small Before Layout Put;pose proof Layout as(Words&Rest).
destruct(YbH s t _(Var Local(strlit "l"))_ l(Ybd s _ _(n2w off)A)L Put)as(_&Field&Other).
assert(Away:forall i,List.In i[0;8;16] ->(l+n2w i)%w<>(ad+n2w off)%w).
{ intros i Member Eq;apply(f_equal w2n)in Eq;destruct Layout as(_&_&_&_&Below&_);
destruct Member as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:Yfa t l data count cap).
{ destruct Words as(D&Nn&K);unfold Yfa,Yj;rewrite !Other;auto;apply Away;cbn;auto. }
split;[|exact(conj Post Rest)].
split;[|exact(conj Field Post)].
intros x -> (i&Member&Eq);exact(Away i Member(eq_sym Eq)).
Qed.
Theorem Ye4p {F}(s t:state 64 F)out ad off l data count cap width:
holds(Ye4n ad off l data count cap)(memory s) ->Y57 s out l data count cap width ->
(forall a,cells(Ye4n ad off l data count cap)a ->memory t a=memory s a) ->
Yj t ad off=panSem.Word l/\Y57 t out l data count cap width.
Proof.
intros Owned(_&Rest)Frame;destruct(holds_local _ _ _ Frame Owned)as(_&Field&Words);exact(conj Field(conj Words Rest)).
Qed.
End QRL.

Module QUq.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ.
Definition Ye4q off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "t")).
Lemma Ye4r {F}(s t:state 64 F)ad tab stop off:
Ya s(strlit "ad")ad ->Ya s(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->YxE s tab stop 32 32 ->
evaluate(Ye4q off,s)=(None,t) ->
YAq t ad tab stop(Build_record_table off 32 32 4) /\globals t=globals s/\locals t=locals s/\
forall a,a<>(ad+n2w off)%w ->memory t a=memory s a.
Proof.
intros A T Small Below(Hp&Al&Bounds&Layout)Run.
destruct(YbH s t _(Var Local(strlit "t"))_ tab(Ybd s _ _(n2w off)A)T Run)as(D&Field&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(Ybj _ _ _ _ Run)as Bind.
split;[split;[split;[rewrite Dom;exact D|exact Field]|split;[exact(proj1 Bounds)|]]|tauto].
apply(YNo s t stop stop tab 32 32 YzV Layout(N.le_refl _)Dom).
intros i I;unfold Yj;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Definition Ye4s:list(exp 64):=YGv 32 4.
Lemma Ye4t {F}(s t:state 64 F)tab b ls sh rv:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->aligned 3 tab ->
QJ.entry_call s(strlit "htab_new")Ye4s b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
rv=ValWord tab/\exists stop,YxE t tab stop 32 32/\forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H Low High Al(vs&A&Look&Tick)Run.
cbn[Ye4s YGv extra.OPT_MMAP eval]in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Y1S entry t tab 32 32 4 rv M H Low High Al ltac:(vm_compute;reflexivity)eq_refl eq_refl Run)as(-> &stop&New).
split;[reflexivity|exists stop;split;[exact New|intros a Bound;exact(YbjH entry t tab _ a M H High Bound Run)]].
Qed.
End QUq.

Module QT2.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu Qfd.
Definition Ye4u {F}(s t:state 64 F)off ad tab stop:=
mapped t/\Yo t stop/\aligned 3 stop/\Ya t(strlit "ad")ad/\w2n tab+88<=w2n stop<=w2n Yz/\
YAq t ad tab stop(Build_record_table off 32 32 4) /\forall a,w2n a+8<=w2n tab ->a<>(ad+n2w off)%w ->memory t a=memory s a.
Lemma Ye4v {F}(s writer t:state 64 F)off ad tab stop:
mapped writer ->Ya writer(strlit "ad")ad ->Ya writer(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->
YxE writer tab stop 32 32 ->(forall a,w2n a+8<=w2n tab ->memory writer a=memory s a) ->
evaluate(Ye4q off,writer)=(None,t) ->Ye4u s t off ad tab stop.
Proof.
intros M A T Small Old New Prior Put;pose proof New as(H&Al&Size&_).
destruct(Ye4r writer t ad tab stop off A T Small Old New Put)as(Owned&G&L&Keep).
split;[exact(YQ _ writer _ _ Put M)|split;[unfold Yo;rewrite G;exact H|split;[exact Al|split;[unfold Ya;rewrite L;exact A|split;[exact Size|split;[exact Owned|]]]]]].
intros a Low Away;rewrite Keep by exact Away;exact(Prior a Low).
Qed.
Definition Ye4w off p:prog 64:=DecCall(strlit "t")One(strlit "htab_new")Ye4s(Seq(Ye4q off)p).
Definition Ye4x off p:prog 64:=Seq(YbnK 32 4)(Seq(Ye4q off)p).
Lemma Ye4y {F}(s t:state 64 F)off p ad tab ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->aligned 3 tab ->Ya s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(Ye4w off p,s)=(Some(panSem.Return ret),t) ->
exists u fin stop,reached(Ye4w off p)s p u/\Ye4u s u off ad tab stop/\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros M H Low High Al A Small Old Run;pose proof(YZU _ _ _ _ _ s t ret Run)as Tick.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root(Ye4w off p)s)Run)as(vs&b&ls&rt&val&z&fin&Args&Look&Enter&Get&At&Body&EndMem&_).
assert(Entry:QJ.entry_call s(strlit "htab_new")Ye4s b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(Ye4t s z tab b ls rt val M H Low High Al Entry Get)as(-> &stop&New&Prior).
destruct(YaD(Ye4q off)p _ _ _ eq_refl Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(T:Ya writer(strlit "t")tab)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists u,fin,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[exact(Ye4v s writer u off ad tab stop(YQ _ _ _ _ Get M)Aw T Small Old New Prior Put)|split;[exact Tail|exact EndMem]]].
Qed.


Lemma Ye4z {F}(s t:state 64 F)off p ad tab ret:
mapped s ->Yo s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yz ->aligned 3 tab ->Ya s(strlit "ad")ad ->
off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(Ye4x off p,s)=(Some(panSem.Return ret),t) ->
exists u stop,reached(Ye4x off p)s p u/\Ye4u s u off ad tab stop/\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H Low High Al A Small Old Run.
destruct(YaD(YbnK 32 4)_ _ _ _ eq_refl Run)as(mid&Call&Rest).
destruct(YaD(Ye4q off)p _ _ _ eq_refl Rest)as(u&Put&Tail).
destruct(YbnL s mid tab 32 32 4 M H Low High Al ltac:(vm_compute;reflexivity)Call)as(T& (stop&New) &Prior).
destruct(Yc1 s mid(Some(strlit "t"))_ _ Call)as(b&ls&sh&v&fin&Entry&E&Frame&Loc).
assert(Am:Ya mid(strlit "ad")ad)by(unfold Ya;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;exact A).
exists u,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[exact(Ye4v s mid u off ad tab stop(YQ _ _ _ _ Call M)Am T Small Old New Prior Put)|exact Tail]].
Qed.
End QT2.

Module QarI.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Definition Ye50 width cap:list(exp 64):=[Const(n2w width);Const(n2w cap)].
Lemma Ye51 {F}(s t:state 64 F)width cap b ls sh l rv:
mapped s ->Yo s l ->w2n l<=w2n Yz ->0<width ->0<cap ->width*cap<dimword 64 ->
QJ.entry_call s(strlit "lst_new")(Ye50 width cap)b ls sh ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->
exists data stop,rv=ValWord l/\Yo t stop/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yz/\
(forall a,w2n a+8<=w2n l ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->Y57 t out l data 0 cap width.
Proof.
intros M Hp Limit W K Fit(vs&A&Look&Tick)Run;pose proof(proj1 M)as C.
cbn[Ye50 extra.OPT_MMAP eval]in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ye4l entry t l width cap rv C Hp Limit eq_refl eq_refl W K Fit Run)as(data&stop& -> &End&Below&Span&New).
exists data,stop;split;[reflexivity|split;[exact End|split;[exact Below|split;[exact Span|split;[|exact New]]]]].
intros a Low;exact(YdKw entry t l _ a M Hp Limit Low Run).
Qed.
Definition Ye52 off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")).
Theorem Ye53 {F}(s u t:state 64 F)width cap off l ad:
mapped s ->Yo s l ->w2n l<=w2n Yz ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ye50 width cap),s)=(None,u) ->
evaluate(Ye52 off,u)=(None,t) ->
exists data stop,Yo t stop/\Ya t(strlit "ad")ad/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yz/\
(forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
holds(Ye4n ad off l data 0 cap)(memory t) /\Y57 t out l data 0 cap width.
Proof.
intros C Hp Limit Ad Before Small W K Fit Make Put.
destruct(Yc1 s u(Some(strlit "l"))_ _ Make)as(b&ls&sh&rv&z&Entry&Run&Same&Loc).
destruct(Ye51 s z width cap b ls sh l rv C Hp Limit W K Fit Entry Run)as(data&stop& -> &End&Below&Span&Old&New).
assert(L:Ya u(strlit "l")l)by(unfold Ya;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya u(strlit "ad")ad)by(unfold Ya;rewrite Loc;cbn[YDN];rewrite FLOOKUP_UPDATE;exact Ad).
destruct(Ybj _ _ _ _ Put)as(LocT&GT).
assert(Ht:Yo t stop).
{ unfold Yo;rewrite GT;change(Yo(Yl u)stop);rewrite Same;exact End. }
assert(At:Ya t(strlit "ad")ad)by(unfold Ya;rewrite LocT;exact A).
exists data,stop;split;[exact Ht|split;[exact At|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(YbH u t _(Var Local(strlit "l"))_ l(Ybd u _ _(n2w off)A)L Put)as(_&_&Cells).
rewrite Cells by exact Away;rewrite(f_equal(fun x=>memory x a)Same:memory u a=memory z a);exact(Old a Low).
- intros out Order.
refine(Ye4o u t out ad off l data 0 cap width A L Small Before _ Put).
change(Y57(Yl u)out l data 0 cap width);rewrite Same;exact(New out Order).
Qed.
End QarI.

Module QarJ.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac QarI Qdu Qfd.
Definition Ye54 {F}(s t:state 64 F)width cap off l ad data stop:=
mapped t/\Yo t stop/\Ya t(strlit "ad")ad/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yz/\
(forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
holds(Ye4n ad off l data 0 cap)(memory t) /\Y57 t out l data 0 cap width.
Definition Ye55 width cap off p:prog 64:=Seq(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ye50 width cap))(Seq(Ye52 off)p).
Definition Ye56 width cap off p:prog 64:=DecCall(strlit "l")One(strlit "lst_new")(Ye50 width cap)(Seq(Ye52 off)p).
Lemma Ye57 {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->Yo s l ->w2n l<=w2n Yz ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(Ye55 width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u data stop,reached(Ye55 width cap off p)s p u/\Ye54 s u width cap off l ad data stop/\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H High A Old Small W K Fit Run.
destruct(YaD(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ye50 width cap))_ _ _ _ eq_refl Run)as(mid&Call&Rest).
destruct(YaD(Ye52 off)p _ _ _ eq_refl Rest)as(u&Put&Tail).
destruct(Ye53 s mid u width cap off l ad M H High A Old Small W K Fit Call Put)as(data&stop&Post).
exists u,data,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[split;[exact(YQ _ mid _ _ Put(YQ _ s _ _ Call M))|exact Post]|exact Tail]].
Qed.
Lemma Ye58 {F}(s t:state 64 F)width cap off p l ad ret:
mapped s ->Yo s l ->w2n l<=w2n Yz ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->
off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->
evaluate(Ye56 width cap off p,s)=(Some(panSem.Return ret),t) ->
exists u fin data stop,reached(Ye56 width cap off p)s p u/\Ye54 s u width cap off l ad data stop/\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros M H High A Old Small W K Fit Run.
pose proof(YZU _ _ _ _ _ s t ret Run)as Tick.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root(Ye56 width cap off p)s)Run)as(vs&b&ls&rt&val&z&fin&Args&Look&Enter&Get&At&Body&EndMem&_).
assert(Entry:QJ.entry_call s(strlit "lst_new")(Ye50 width cap)b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(Ye51 s z width cap b ls rt l val M H High W K Fit Entry Get)as(data&stop& -> &End&Below&Span&Older&New).
destruct(YaD(Ye52 off)p _ _ _ eq_refl Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(L:Ya writer(strlit "l")l)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybj _ _ _ _ Put)as(Loc&G).
assert(Hp:Yo u stop)by(unfold Yo;rewrite G;exact End).
assert(Au:Ya u(strlit "ad")ad)by(unfold Ya;rewrite Loc;exact Aw).
exists u,fin,data,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[|split;[exact Tail|exact EndMem]]].
split;[exact(YQ _ writer _ _ Put(YQ _ _ _ _ Get M))|].
split;[exact Hp|split;[exact Au|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(YbH writer u _(Var Local(strlit "l"))_ l(Ybd writer _ _(n2w off)Aw)L Put)as(_&_&Cells).
rewrite Cells by exact Away;exact(Older a Low).
- intros out Order;exact(Ye4o writer u out ad off l data 0 cap width Aw L Small Old(New out Order)Put).
Qed.
End QarJ.

Module QR6.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac QarI QaV Qaa Qaf QarJ QcS.
Definition YXg:prog 64:=Seq(Call(Some(None,None))(strlit "htab_set")[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")])(panLang.Return(Var Local(strlit "ad"))).
Definition Ye59:=Ye56 40 4 16(Ye55 16 4 24(Ye55 24 2 32 YXg)).


Definition Ye5A {F}(s:state 64 F)out ad off l data cap width:=
holds(Ye4n ad off l data 0 cap)(memory s) /\Y57 s out l data 0 cap width.
Lemma Ye5B {F}(s t:state 64 F)w k off l ad data stop oldoff oldlist olddata cap width out:
Ye54 s t w k off l ad data stop ->off+8<=40 ->oldoff+8<=40 ->oldoff<>off ->
w2n ad+40<=w2n oldlist ->w2n oldlist+24<=w2n l ->
Ye5A s out ad oldoff oldlist olddata cap width ->Ye5A t out ad oldoff oldlist olddata cap width.
Proof.
intros(_&_&_&Below&Span&Older&_)NewOff OldOff Diff Order Low(Owned&Layout).
assert(Frame:forall a,cells(Ye4n ad oldoff oldlist olddata 0 cap)a ->memory t a=memory s a).
{ intros a[->|(j&In& ->)];apply Older.
- rewrite Yq by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt l);lia);lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];rewrite !Yq in Eq by(pose proof(w2n_lt l);lia);lia. }
split;[exact(holds_local _ _ _ Frame Owned)|exact(proj2(Ye4p s t out ad oldoff oldlist olddata 0 cap width Owned Layout Frame))].
Qed.
Theorem Ye5C {F}(s t:state 64 F)ad l ret:
mapped s ->Yo s l ->w2n l<=w2n Yz ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->
evaluate(Ye59,s)=(Some(panSem.Return ret),t) ->
exists(caller fin:state 64 F)nonce code balance_data nonce_data code_data stop,
reached Ye59 s YXg caller/\evaluate(YXg,caller)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yo caller stop/\
w2n l+24<=w2n balance_data/\w2n balance_data+160<=w2n nonce/\
w2n nonce+24<=w2n nonce_data/\w2n nonce_data+64<=w2n code/\
w2n code+24<=w2n code_data/\w2n code_data+48<=w2n stop<=w2n Yz/\
(forall a,w2n a+8<=w2n l ->(forall off,List.In off[16;24;32] ->a<>(ad+n2w off)%w) ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->
Ye5A caller out ad 16 l balance_data 4 40/\
Ye5A caller out ad 24 nonce nonce_data 4 16/\Ye5A caller out ad 32 code code_data 2 24.
Proof.
intros M H High A Old Run.
destruct(Ye58 s t 40 4 16 _ l ad ret M H High A Old ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(u&fin&bd&nonce&P1&First&Rest&Mem).
pose proof First as(Mu&Hu&Au&Hd1&Span1&_);change(w2n bd+160<=w2n nonce<=w2n Yz)in Span1.
destruct(Ye57 u fin 16 4 24 _ nonce ad ret Mu Hu(proj2 Span1)Au ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Rest)as(v&nd&code&P2&Second&More).
pose proof Second as(Mv&Hv&Av&Hd2&Span2&_);change(w2n nd+64<=w2n code<=w2n Yz)in Span2.
destruct(Ye57 v fin 24 2 32 YXg code ad ret Mv Hv(proj2 Span2)Av ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)More)as(caller&cd&stop&P3&Third&Last).
pose proof Third as(Mc&Hc&Ac&Hd3&Span3&_);change(w2n cd+48<=w2n stop<=w2n Yz)in Span3.
exists caller,fin,nonce,code,bd,nd,cd,stop;split;[exact(Yn _ _ _ _ _ _ P1(Yn _ _ _ _ _ _ P2 P3))|].
split;[exact Last|split;[exact Mem|split;[exact Mc|split;[exact Ac|split;[exact Hc|]]]]].
split;[exact Hd1|split;[exact(proj1 Span1)|split;[exact Hd2|split;[exact(proj1 Span2)|split;[exact Hd3|split;[exact Span3|]]]]]].
split.
{ intros a Low Away;destruct First as(_&_&_&_&_&F1&_);destruct Second as(_&_&_&_&_&F2&_);destruct Third as(_&_&_&_&_&F3&_).
rewrite F3,F2,F1;try reflexivity;first[lia|apply Away;cbn;auto]. }
intros out Order;pose proof First as(_&_&_&_&_&_&B);pose proof Second as(_&_&_&_&_&_&Nn);pose proof Third as(_&_&_&_&_&_&C).
pose proof(B out ltac:(intuition lia))as LB;pose proof(Nn out ltac:(intuition lia))as LN;pose proof(C out ltac:(intuition lia))as LC.
assert(Bv:Ye5A v out ad 16 l bd 4 40)by(eapply Ye5B;[exact Second|lia|lia|discriminate|exact Old|lia|exact LB]).
split;[eapply Ye5B;[exact Third|lia|lia|discriminate|exact Old|lia|exact Bv]|split;[|exact LC]].
eapply Ye5B;[exact Third|lia|lia|discriminate|lia|lia|exact LN].
Qed.
End QR6.

Module QVq.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbf Qad QaG Qaw Q4i Qfd Qam QJ Qaf Qbo Qaa QcI Qa2b.
Definition Ye5D f:=f=strlit "htab_new" \/f=strlit "lst_new".
Definition Ye5E f:=Ye5D f \/f=strlit "htab_set".


Definition Ye5F(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YOf:=match Ye5F(Yh guestFn_bal_ensure_account)with Seq _ p=>p|_=>Skip end.
Definition Y43:=Ye5F YOf.
Section Fields.
Context {F:Type} (root:prog 64)(start:state 64 F)(ad a:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Low:w2n a+8<=w2n ad.
Hypothesis Cap:w2n ad+40<=dimword 64.
Hypothesis Writers:forall f(vs:list(panSem.v 64))b ls rt en u val,Ye5E f ->lookup_code Yi f vs=Some(b,(ls,rt)) ->
reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.














End Fields.
End QVq.

Module QarK.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import Qdz QcC Qgb Qlb Qio Qaq QfK QQ.
Definition Ye5G {F}(s:state 64 F)tab bound size stride:=Yzt s bound tab size stride YzV \/
YGN s bound tab size stride(fun _ _ _ _=>True).
End QarK.

Module QXo.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu Qaa QT2 QR6 QVq.
Lemma Ye5H {F}(s t:state 64 F)ad tab stop next off(writes:list N):
mapped s ->mapped t ->YAq s ad tab stop(Build_record_table off 32 32 4) ->
off+8<=40 ->w2n ad+40<=w2n tab ->w2n stop<=w2n next ->~List.In off writes ->
(forall j,List.In j writes ->j+8<=40) ->
(forall a,w2n a+8<=w2n stop ->(forall j,List.In j writes ->a<>(ad+n2w j)%w) ->memory t a=memory s a) ->
YAq t ad tab next(Build_record_table off 32 32 4).
Proof.
intros Ms Mt((Domain&Field) &Bounds&Table)Small Above Grow Diff Which Stable.
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mt)).
split;[split;[rewrite Dom;exact Domain|]|split;[lia|]].
- unfold Yj;cbn[record_offset];rewrite Stable;[exact Field|rewrite Yq by(pose proof(w2n_lt tab);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt tab);lia).
assert(j=off)by lia;subst;contradiction.
- apply(YNo s t stop next tab 32 32 YzV Table Grow Dom).
intros i I;unfold Yj;rewrite Stable;[reflexivity|rewrite Yq by(pose proof(w2n_lt stop);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Example ensure_fields_schedule:Y43=Ye4w 0(Ye4x 8 Ye59).
Proof. reflexivity. Qed.
Definition Ye5I {F}(s:state 64 F)out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop:=
YAq s ad tab1 stop(Build_record_table 0 32 32 4) /\YAq s ad tab2 stop(Build_record_table 8 32 32 4) /\
Ye5A s out ad 16 l1 d1 4 40/\Ye5A s out ad 24 l2 d2 4 16/\Ye5A s out ad 32 l3 d3 2 24.
Theorem Ye5J {F}(s t:state 64 F)ad tab1 ret:
mapped s ->Yo s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yz ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->
w2n ad+40<=w2n tab1 ->evaluate(Y43,s)=(Some(panSem.Return ret),t) ->
exists(caller fin:state 64 F)tab2 l1 l2 l3 d1 d2 d3 stop,reached Y43 s YXg caller/\evaluate(YXg,caller)=(Some(panSem.Return ret),fin) /\
Yl t=Yl fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yo caller stop/\w2n tab1+88<=w2n tab2/\w2n tab2+88<=w2n l1/\
w2n l1+24<=w2n d1/\w2n d1+160<=w2n l2/\w2n l2+24<=w2n d2/\w2n d2+64<=w2n l3/\w2n l3+24<=w2n d3/\w2n d3+48<=w2n stop<=w2n Yz/\
(forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->Ye5I caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(Ye4y s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u&fin1&tab2&P1& (Mu&Hu&Au&AdU&Space1&T1&Keep1) &Tail1&Mem).
destruct(Ye4z u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)
as(v&l1&P2& (Mv&Hv&Av&AdV&Space2&T2&Keep2) &Tail2).
destruct(Ye5C v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)
as(caller&fin&l2&l3&d1&d2&d3&stop&P3&Publish&Exit&Mc&AdC&Hc&L1&S1&L2&S2&L3&S3&Keep3&Lists).
assert(T1v:YAq v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(Ye5H u v ad tab1 tab2 l1 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->YAq v ad tab l1(Build_record_table off 32 32 4) ->
YAq caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(Ye5H v caller ad tab l1 stop off[16;24;32]Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split;[rewrite ensure_fields_schedule;exact(Yn _ _ _ _ _ _ P1(Yn _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite Yq in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i[<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End QXo.

Module Qsk.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import Qdz QcC Qgb Qlb Qio Qaq QfK QQ.
Definition Ye5K {F}(s:state 64 F)tab bound:=Yzt s bound tab 20 24 YzV \/
YGN s bound tab 20 24(fun _ _ _ _=>True).


Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R as[|q u b v Visit IH Edge];[reflexivity|rewrite<-IH].
destruct Edge;try reflexivity;
match goal with Run:evaluate(_,_)=_|- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))end.
Qed.
End Qsk.

Module Q1d.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QXo.


Lemma Ye5L {F}(s t:state 64 F)out ad off l data cap width(stop:word 64):
Ye5A s out ad off l data cap width ->off+8<=40 ->w2n ad+40<=w2n l ->w2n l+24<=w2n stop ->
(forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory t a=memory s a) ->Ye5A t out ad off l data cap width.
Proof.
intros(Owned&Layout)Small Before End Frame.
assert(Keep:forall a,cells(Ye4n ad off l data 0 cap)a ->memory t a=memory s a).
{ intros a[->|(j&In& ->)];[apply Frame;rewrite Yq by(pose proof(w2n_lt l);lia);lia|].
destruct In as[<-|[<-|[<-|[]]]];apply Frame;rewrite Yq by(pose proof(w2n_lt stop);lia);lia. }
split;[exact(holds_local _ _ _ Keep Owned)|exact(proj2(Ye4p s t out ad off l data 0 cap width Owned Layout Keep))].
Qed.
End Q1d.

Module QAy.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QaH Qgv QZ QUq Qdu QT2.

Import Qdz QcC Qgb Qlb Qio Qaq QfK QQ Qab Qaa Qaf QXo QR6 Qsk Q1d QVq QeG Qah.
Import list.
Lemma Ye5M {F}(s t:state 64 F)rv:
code s=Yi ->evaluate(YXg,s)=(Some(panSem.Return rv),t) ->
exists tab key,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\Ya s(strlit "addr")key.
Proof.
intros C Run;destruct(YaD(Call(Some(None,None))_ _)_ _ _ _ eq_refl Run)as(mid&Call&Back).
destruct(Yc1 s mid None _ _ Call)as(b&ls&sh&v&z& (vs&Args&Look&Tick) &E&Frame&Loc).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(globals s)(strlit "bal_accounts"))as[tab|]eqn:T in Args;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Args;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "ad"))as[ad|]in Args;[injection Args as<-|discriminate Args].
assert(Decl:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;
inversion Sh as[|? ? ? ? Ty Rest];subst;inversion Rest as[|? ? ? ? Ky Rest2];subst.
destruct tab as[[w]| |];try discriminate Ty;destruct key as[[q]| |];try discriminate Ky;exists w,q;auto.
Qed.
Example accounts_key_preserved:forallb(Qah.entry_ok(strlit "bal_accounts")Yhh)(functions guestAst)=true/\keeps_key(strlit "bal_accounts")Yhh Y43=true.
Proof. vm_compute;split;reflexivity. Qed.
End QAy.

Module Qzz.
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
Import Ql0 Qfj Qaq Qgb Qb2 QyD Q7C QaEd QcC QaH Quz QpT QWl Qmn Qnq Qn9 QRL.
Definition Y6I {F}(s t:state 64 F)(segments:word 64->N->Prop):=
forall b len a,segments b len ->YB b len a ->memory t a=memory s a.
Definition Ye5N {F}(s:state 64 F)segments(owns:state 64 F->word 64->Prop)value:=
forall t,Y6I s t segments ->owns t value.
Definition Yno {F}(s:state 64 F)heap tab size stride segments owns:=
Yzt s heap tab size stride segments \/
(YGN s heap tab size stride(YvH segments tab stride) /\
Yhc s tab(n2w size*n2w 8)%w(Ye5N s segments owns)).
Theorem Ye5O {F}(s t:state 64 F)tab heap key value ret size stride lanes segments owns:
Yno s heap tab size stride segments owns ->Ye5N s segments owns value ->
(forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) ->
(forall a,Ycy key size a ->exists b len,segments b len/\YB b len a) ->
w2n key+size<=dimword 64 ->Yo s heap ->aligned 3 heap ->w2n heap<=w2n Yz ->
sourceBase<=w2n tab ->Yky size ->stride=8*lanes ->
mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop,Yo t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yz/\
Yno t stop tab size stride segments owns/\Ysv t tab(owns t).
Proof.
intros In New Bounds Query Fit Hp A Limit Base Width Str M T K V Run.
assert(Write:exists stop,Yo t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yz/\
YGN t stop tab size stride(YvH segments tab stride) /\
forall b len a,segments b len ->YB b len a ->memory t a=memory s a).
{ destruct In as[Empty|(Live&_)].
- destruct(Ybln s t tab heap size stride segments key value ret Empty Bounds Hp Limit M T K V Run)as(H&Live&Frame).
exists heap;split;[exact H|split;[exact A|split;[lia|auto]]].
- destruct(Ybli s t tab heap key value ret size stride lanes segments Live Bounds Query Fit Hp A Limit Base Width Str M T K V Run)
as((stop&Ptr&Al&End&Post) &Frame);exists stop;auto 7. }
destruct Write as(stop&Ptr&Al&End&Post&Frame).
assert(Move:forall v,Ye5N s segments owns v ->Ye5N t segments owns v).
{ intros v Old u Next;apply Old;intros b len a Segment Within;rewrite(Next b len a Segment Within);exact(Frame b len a Segment Within). }
assert(Rows:Yhc t tab(n2w size*n2w 8)%w(Ye5N t segments owns)).
{ apply(Ybmb s t tab heap size stride segments key value ret _);try assumption;[|apply Move;exact New].
destruct In as[Empty|(Table&Old)];[now left|right;split;[exact Table|exact(Ybmc s tab _ _ _ Move Old)]]. }
exists stop;split;[exact Ptr|split;[exact Al|split;[exact End|split;[right;auto|]]]].
apply(Ybma t tab stop size stride _ _ Post).
exact(Ybmc t tab _ _ _(fun v Known=>Known t(fun _ _ _ _ _=>eq_refl))Rows).
Qed.
End Qzz.

Module QA2.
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
Import Ql0 Qfj Qaq Qgb QdA Qec QaH Qb2 Qm9 Qej QkV QgP Qjx Ql1 QmX Qlp QjO Qlj Qjc QY Qio QcC Qn9 QpT Qnq Qmn.
Lemma table_segments_fit {F}(s:state 64 F)tab ks ns ord pos size stride cap(heap:word 64):
YdE s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
forall b len,YtE tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros((Nfloor&Nodes&_) &KeyFloor&Keys&_)End b len Cases;
destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.

Import Qlb Qzz QaQ.
Definition Ypf(segments:word 64->N->Prop) (base stop b:word 64)len:=segments b len \/(b=base/\len=w2n stop-w2n base).
Theorem Ye5P {F}(s t:state 64 F)heap stop tab size stride lanes segments owns floor:
Yno s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->Yky size ->
floor<=w2n tab ->(forall b len,segments b len ->floor<=w2n b/\w2n b+len<=w2n heap) ->
(forall a,floor<=w2n a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->
Yno t stop tab size stride(Ypf segments heap stop)owns.
Proof.
intros In Grows Dom Endian Step Width TabFloor Bounds Same.
set(more:=Ypf segments heap stop).
assert(Widen:forall ks ns ord pos cap,YdE s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->
YvH segments tab stride ks ns ord cap ->YvH more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep b len[Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN&NR&OR) &LowK&KR&_);unfold YnB;repeat split;right;lia. }
assert(Move:forall v,Ye5N s segments owns v ->Ye5N t more owns v).
{ intros v Owned future Next;apply Owned;intros b len a Old InCell.
rewrite(Next b len a(or_introl Old)InCell);apply Same;destruct InCell;specialize(Bounds b len Old);lia. }
destruct In as[Empty|(Pop&Rows)].
- left;apply(YNo s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;unfold Yj;apply Same;destruct Empty as(ks&ns&ord&half& ((Nf&Nr&_) &Kf&Kr&_) &_&_&_&_&_&_&End&_);rewrite Yq by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as((Layout&H) &_).
pose proof Layout as((Floor&NR&OR) &_&_&_&_&_&_&_&Nodes&_).
assert(Ready2:YvD t tab ks ns ord size stride(2*half)pos next).
{ apply(Yblm s t tab ks ns ord size stride lanes(2*half)pos next Ready ltac:(lia)Ak Step Width Dom Endian).
intros b len a Seg[In1 In2];pose proof(table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg)as Bound.
pose proof Layout as((Tn&No&_) &Tk&Kn&_);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;lia. }
split.
+exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+pose proof Ready2 as(((_&_&_&_&_&_&_&_&N2&_) &H2) &_).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(YbmZ s tab ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<32 ->memory t(YbO ns i(n2w k))=memory s(YbO ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply Same;rewrite(Yq7 ns i(n2w k) (2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold Yfq in Tag,Val|- *;[rewrite<-(C 24 ltac:(lia));exact Tag|rewrite<-(C 8 ltac:(lia));exact Val].
Qed.

Theorem Ye5Q {F}(s t:state 64 F)heap stop tab size stride lanes segments owns:
Yno s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->Yky size ->
(forall b len,segments b len ->w2n b+len<=w2n heap) ->
(forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->
Yno t stop tab size stride(Ypf segments heap stop)owns.
Proof.
intros In Grow Dom Byte Step Width Bounds Same.
apply(Ye5P s t heap stop tab size stride lanes segments owns 0 In Grow Dom Byte Step Width(N.le_0_l _)).
- intros b len Seg;exact(conj(N.le_0_l _)(Bounds b len Seg)).
- intros a _;apply Same.
Qed.
End QA2.

Module Q5H.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ Qbu QbX QaO Qax QjD Qqu Qaf QdT Qjw QfF QwF.
Open Scope N_scope.
Local Opaque evaluate Yi.

Import Q5d QU QY Qjx QaZU QX4 Qoe Qac.
Definition Ye5R:=Yv7(map strlit["htab_get";"bal_list_remove_idx";"htab_del"]).
Definition Ye5S p:=p=Yh guestFn_bal_remove_change \/p=Yh guestFn_remove_storage_write.
Lemma Ye5T p:Ye5S p ->cell_body(fun _ _=>false)Ye5R p=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Definition Ye5U {F}(s:state 64 F)(frame:heap_assertion):=exists l data n width,
Ya s(strlit "l")l/\Ya s(strlit "esz")(n2w width) /\Yj s l 0=panSem.Word data/\Yj s l 8=panSem.Word(n2w n) /\
0<width/\width+32<dimword 64/\w2n data+n*width<=dimword 64/\
forall a,cells frame a ->a<>(l+n2w 8)%w/\(w2n a+8<=w2n data \/w2n data+n*width<=w2n a).
Definition Ye5V {F}(en:state 64 F)(frame:heap_assertion):=exists tab nodes order root bytes current cap live tag,
Ya en(strlit "t")tab/\YCz en tab nodes order root bytes current cap live tag/\0<w2n current/\
Yij(cells frame)(Yd0B tab nodes order cap).
Theorem Ye5W {F} root(s t:state 64 F)frame ret:
Ye5S root ->code s=Yi ->
(forall u,reached root s(Yh guestFn_bal_list_remove_idx)u ->Ye5U u frame) ->
(forall u v,reached root s(Yh guestFn_htab_del)u ->
evaluate(Yh guestFn_htab_del,u)=(Some(panSem.Return(ValWord(n2w 1))),v) ->Ye5V u frame) ->
evaluate(root,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Helper C Rows Deletes Run a Owned.
refine(YbkD root s a C(fun _=>false)(fun _ _=>false)Ye5R _
ltac:(intros;discriminate)ltac:(intros;discriminate)_(Ye5T root Helper)_ _ _(reached_root _ _)Run I).
intros f vs body ls rt Allowed Lookup u v rv At E.
apply existsb_exists in Allowed as(g&Member&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In g[strlit "htab_get";strlit "bal_list_remove_idx";strlit "htab_del"])in Member.
pose proof(YP _ _ C _ _ At)as Cu.
destruct Member as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_get).
exact(YbfK(Yh guestFn_htab_get)u v _ a Cu ltac:(vm_compute;reflexivity) (f_equal snd table_reader_effects)E).
- lookup_merge_table_body Lookup(Yh guestFn_bal_list_remove_idx).
destruct(Rows u At)as(l&data&n&width&L&W&D&Nn&Pos&Small&Fit&Apart).
destruct(Apart a Owned)as(H&A);exact(Ye1s u v l data n width rv Cu L W D Nn Pos Small Fit E a H A).
- lookup_merge_table_body Lookup(Yh guestFn_htab_del).
destruct(classical_dec(rv=ValWord(n2w 1)))as[->|Miss].
+destruct(Deletes u v At E)as(tab&ns&ord&root' &bytes&current&cap&live&tag&T&Index&Pos&Sep).
change(holds(YiB a(memory u a))(memory v)).
apply(Yd0L u v tab ns ord root' bytes current cap live tag _ Index Pos Cu T E);[|reflexivity].
intros x ->Hit;exact(Sep a Owned Hit).
+pose proof(YaXt u v rv Cu E Miss)as Same;rewrite(f_equal(@memory 64 F)Same:memory v=memory u);reflexivity.
Qed.
End Q5H.

Module QarL.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Qbf Q4i Qfd Qam QJ Qaf.
Definition Ye5X:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "code"))
(Seq(Store(increment(strlit "e")(n2w 16))(loc "code_len"))(panLang.Return(Const(n2w 0)))).
Lemma Ye5Y {F}(s t:state 64 F)ptr codeval len ret:
Ya s(strlit "e")ptr ->Ya s(strlit "code")codeval ->Ya s(strlit "code_len")len ->
w2n ptr+24<=w2n Yz ->evaluate(Ye5X,s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a ptr 24 ->memory t a=memory s a.
Proof.
intros P C L Fit E a Away.
destruct(YaD(Store(increment(strlit "e")(n2w 8))(loc "code"))_ _ _ _ eq_refl E)as(u&Put&Tail).
destruct(YcO _ _ _ _ _ _ Tail)as(v&SetLen&End).
pose proof(return_state _ _ _ _ End)as ->.
destruct(YbH s u _(loc "code")_ _(Ybd s _ _(n2w 8)P)C Put)as(_&_&W).
pose proof(proj1(Ybj _ _ _ _ Put))as Loc.
assert(Pu:Ya u(strlit "e")ptr)by(unfold Ya;rewrite Loc;exact P).
assert(Lu:Ya u(strlit "code_len")len)by(unfold Ya;rewrite Loc;exact L).
destruct(YbH u v _(loc "code_len")_ _(Ybd u _ _(n2w 16)Pu)Lu SetLen)as(_&_&V).
change(memory v a=memory s a);rewrite V,W;try reflexivity;
intros Eq;subst a;unfold outside_bytes in Away;rewrite Yq in Away by(pose proof(w2n_lt Yz);lia);lia.
Qed.
Definition Ye5Z {F}(s t:state 64 F)width(frame:heap_assertion)rv:=
exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yz/\forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Definition Ye5a width listarg tail:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"]
(DecCall(strlit "e")One(strlit "lst_upsert_idx")[listarg;Const(n2w width);loc "idx"]tail).
Theorem Ye5b {F} root(start s t:state 64 F)frame width listarg tail ret:
code start=Yi ->reached root start(Ye5a width listarg tail)s ->
(forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w width) ->
evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->Ye5Z u v width frame rv) ->
(forall(writer fin:state 64 F)ptr,Ya writer(strlit "e")ptr ->
(forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->
w2n ptr+width<=w2n Yz ->evaluate(tail,writer)=(Some(panSem.Return ret),fin) ->
forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->
evaluate(Ye5a width listarg tail,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Ensure Upsert WriteRow Run a Own.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&ad&mid&last&A&Look&Enter&Get&Post&Tail&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ C _ _ At)Fn Look)as ->.
pose proof(Ensure _ _ ad Enter Get a Own)as Before.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Post Tail)as(vs2&body2&ls2&rt2&slot&z&fin&Args&Look2&Enter2&Push&Post2&Write&End&_).
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)[?e;?w;?k]=_=>set(caller:=st)in*;change(extra.OPT_MMAP(eval caller)[listarg;Const(n2w width);loc "idx"]=Some vs2)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller listarg)as[listval|]in Args;[|discriminate Args];destruct(eval caller(loc "idx"))as[idx|]in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look2;rewrite(YP _ _ C _ _ Post),Decl in Look2;destruct(_&&_)%bool eqn:Shape in Look2;[injection Look2 as<- <- <-|discriminate Look2].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Tl R1];subst;inversion R1 as[|? ? ? ? Tw R2];subst;inversion R2 as[|? ? ? ? Ti R3];subst.
destruct listval as[[l]| |];try discriminate Tl;destruct idx as[[iw]| |];try discriminate Ti.
destruct(Upsert _ _ _ l iw Enter2 eq_refl eq_refl eq_refl Push)as(ptr& -> &Fit&Keeps).
lazymatch type of Write with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Same:forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ekey Akey;unfold writer,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
destruct(Keeps a Own)as(Away&Prior).
pose proof(WriteRow writer fin ptr(YaS _ _ _)Same Fit Write a Away)as Last.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(f_equal(fun x=>memory x a)End)(eq_trans Last(eq_trans Prior Before)))).
Qed.
Theorem Ye5c {F} root(start s t:state 64 F)frame codeval len ret:
code start=Yi ->reached root start(Yh guestFn_add_code_change)s ->
Ya s(strlit "code")codeval ->Ya s(strlit "code_len")len ->
(forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w 24) ->
evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->Ye5Z u v 24 frame rv) ->
evaluate(Yh guestFn_add_code_change,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Len Ensure Upsert Run.
refine(Ye5b root start s t frame 24 _ Ye5X ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(Ye5Y writer fin ptr codeval len ret Slot);try assumption;
unfold Ya;rewrite Bind by discriminate;assumption.
Qed.
End QarL.

Module QarM.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Q4i Qfd Qam QJ Qaf.
Import list.
Import QarL QdL Qaag.
Definition Ye5d:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "post_balance"))(panLang.Return(Const(n2w 0))).
Lemma Ye5e {F}(s t:state 64 F)ptr key payload ret:
Ya s(strlit "e")ptr ->FLOOKUP(locals s)key=Some payload ->shape_of payload=Comb[One;One;One;One] ->
w2n ptr+40<=w2n Yz ->evaluate(Seq(Store(increment(strlit "e")(n2w 8))(Var Local key))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a ptr 40 ->memory t a=memory s a.
Proof.
intros P Value Shape Fit Run a Away.
destruct(YcO _ _ _ _ _ _ Run)as(u&Put&Exit);pose proof(return_state _ _ _ _ Exit)as ->.
assert(Width:forall v,eval s(Var Local key)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v E;change(FLOOKUP(locals s)key=Some v)in E;rewrite Value in E;injection E as<-.
pose proof(length_flatten_eq_size_of_shape payload ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity. }
assert(Off:w2n(ptr+n2w 8)%w=w2n ptr+8)by(apply Yq;pose proof(w2n_lt Yz);lia).
destruct(YLh _(Var Local key)s u None _ 32(Ybd s _ _(n2w 8)P)ltac:(rewrite Off;pose proof(w2n_lt Yz);lia)Width Put)as(_&Writes).
apply Writes;unfold Ylw,outside_bytes in*;rewrite Off;lia.
Qed.
Theorem Ye5f {F} root(start s t:state 64 F)frame payload ret:
code start=Yi ->reached root start(Yh guestFn_add_balance_change)s ->
FLOOKUP(locals s)(strlit "post_balance")=Some payload ->shape_of payload=Comb[One;One;One;One] ->
(forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->
forall a,cells frame a ->memory v a=memory u a) ->
(forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w 40) ->
evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->Ye5Z u v 40 frame rv) ->
evaluate(Yh guestFn_add_balance_change,s)=(Some(panSem.Return ret),t) ->
forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Shape Ensure Upsert Run.
refine(Ye5b root start s t frame 40 _ Ye5d ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(Ye5e writer fin ptr(strlit "post_balance")payload ret Slot);try assumption.
rewrite Bind by discriminate;exact Value.
Qed.
End QarM.

Module QarN.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QsC.
Definition Ye5g:=Panop Mul[loc "i";Const(n2w 16)].
Definition Ye5h:=Op Add[loc "p";Ye5g;Const(n2w 8)].
Definition Ye5i:=Cmp Lower(panLang.Load One Ye5h)(loc "new_nonce").
Definition Ye5j:=If Ye5i(Store Ye5h(loc "new_nonce"))Skip.
Definition Ye5k:=Seq Ye5j(panLang.Return(Const(n2w 0))).
Definition Ye5l:=Cmp Equal(panLang.Load One(Op Add[loc "p";Ye5g]))(loc "idx").
Definition nonce_step:=Seq(If Ye5l Ye5k Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma Ye5m {F}(s t:state 64 F)r:evaluate(Ye5k,s)=(r,t) ->
match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold Ye5k;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Ye5j,s))as[[z|]u]eqn:A.
- intros[= <- <-];pose proof(Yio Ye5j eq_refl _ _ _ A)as E;destruct z;simpl in*;auto.
- rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma Ye5n {F}(s t:state 64 F)data i n val ret:
Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "new_nonce")val ->
i<n ->w2n data+n*16<=dimword 64 ->evaluate(Ye5k,s)=(Some(panSem.Return ret),t) ->
forall a,outside_bytes a data(n*16) ->memory t a=memory s a.
Proof.
intros P Id V Lt Fit Run a Away.
destruct(YaD Ye5j _ s t ret eq_refl Run)as(u&Put&Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
unfold Ye5j in Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put.
destruct(eval s Ye5i)as[[[test]| | ]|]in Put;try discriminate Put.
destruct(negb _)in Put;[|rewrite(evaluate_eqn Skip)in Put;now injection Put as<-].
assert(Addr:eval s Ye5h=Some(ValWord(data+n2w(i*16+8))%w)).
{ unfold Ye5h,Ye5g;cbn[eval extra.OPT_MMAP loc];rewrite P,Id.
change(Some(ValWord(data+((n2w i*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord(data+n2w(i*16+8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YbH s u _(loc "new_nonce")_ _ Addr V Put)as(_&_&Cells).
apply Cells;intro Eq;subst a;unfold outside_bytes in Away;rewrite Yq in Away by nia;lia.
Qed.
Lemma Ye5o {F}(s t:state 64 F)i r:Ya s(strlit "i")(n2w i) ->evaluate(nonce_step,s)=(r,t) ->
match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s
|Some(panSem.Return rv)=>evaluate(Ye5k,s)=(Some(panSem.Return rv),t)
|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold nonce_step in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Ye5l)as[[[w]| | ]|]in E;try solve[injection E as<- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(Ye5k,s))as[[res|]u]eqn:R in E;[|contradiction(Ye5m _ _ _ R)].
injection E as<- <-;pose proof(Ye5m _ _ _ R)as X;destruct res;cbn in*;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybd _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.

Theorem Ye5p {F}(data:word 64)n val a:
w2n data+n*16<=dimword 64 ->outside_bytes a data(n*16) ->
forall i(s t:state 64 F)r,i<=n ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->
Ya s(strlit "n")(n2w n) ->Ya s(strlit "new_nonce")val ->
evaluate(While remove_guard nonce_step,s)=(r,t) ->(r=None \/exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
Proof.
intros Fit Away i s;remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->t r Le P Id Nn V E G.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
destruct(negb _)eqn:On in E;[|injection E as<- <-;reflexivity].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[injection E as<- <-;destruct G as[H|[rv H]];discriminate H|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(Ye5o(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
injection E as<- <-;eapply(Ye5n(dec_clock s)u data i n val);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;try exact G;
unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Import Qac.
Lemma Ye5q {F} i(s t:state 64 F):
Ya s(strlit "i")(n2w i) ->evaluate(While remove_guard nonce_step,s)=(None,t) ->Yl t=Yl s.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->Id E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|now injection E as<-].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;
pose proof(Ye5o(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl);rewrite Case in IH,E;apply IH;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact E].
Qed.
End QarN.

Module QarO.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Q4i Qfd Qam QJ Qaf.
Import list.
Import QarL QdL Qaag QarM Qbf.
Definition Ye5r:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";Const(n2w 16)]
(Seq(Store(loc "e")(loc "idx"))(Seq(Store(increment(strlit "e")(n2w 8))(loc "new_nonce"))(panLang.Return(Const(n2w 0))))).
Lemma Ye5s {F}(s t:state 64 F)l data hp count cap frame idx val ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "l")l ->
YBv s l data hp count cap 16 frame ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
evaluate(Ye5r,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Layout Id Value Run a O.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root Ye5r s)Run)as(vs&b&ls&rt&slot&z&last&Args&Look&Enter&Get&Post&Tail&End&_).
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ye1v entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(ptr& -> &Fit&Keeps).
destruct(YaD(Store(loc "e")(loc "idx"))_ _ _ _ eq_refl Tail)as(u&Put&Next).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(S:Ya writer(strlit "e")ptr)by(apply YaS).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
assert(Nv:Ya writer(strlit "new_nonce")val)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Value).
destruct(YbH writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_&_&Cells).
pose proof(proj1(Ybj _ _ _ _ Put))as LU.
assert(Su:Ya u(strlit "e")ptr)by(unfold Ya;rewrite LU;exact S).
assert(Vu:Ya u(strlit "new_nonce")val)by(unfold Ya;rewrite LU;exact Nv).
destruct(YcO _ _ _ _ _ _ Next)as(v&PutN&Exit);pose proof(return_state _ _ _ _ Exit)as ->.
destruct(YbH u v _(loc "new_nonce")_ _(Ybd u _ _(n2w 8)Su)Vu PutN)as(_&_&CellsN).
destruct(Keeps a O)as(Away&Before).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory v a),CellsN,Cells;[exact Before| |];
intro Eq;subst a;unfold outside_bytes in Away;try rewrite Yq in Away by(pose proof(w2n_lt Yz);lia);lia.
Qed.
End QarO.

Module QarP.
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
Import QN QT QU Qc5 Qgv QZ QaK QaZ QaB Qay QaG QqY Qbc QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6F QcK QfU Qa0 Q5d QaP Qac Qoe QdY QsC Qaqg Qak QY Qll Qsx QaO Qf0 QQ Qae Qbo Qaa Qad QaG Qaw Q4i Qfd Qam QJ Qaf.
Import list.
Import QarL QdL Qaag QarM Qbf QarN QarO Qab Q57 Qak QY QQ7 QcX QdR QaP Qac.
Definition Ye5t:=Dec(strlit "n")One(Ykn(strlit "l")8)
(Dec(strlit "p")One(Ykn(strlit "l")0)
(Dec(strlit "i")One(Const(n2w 0))(Seq(While remove_guard nonce_step)Ye5r))).
Definition Ye5u {F}(s:state 64 F)l hp frame:=exists data n cap,YBv s l data hp n cap 16 frame.
Ltac Ye5v:=unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Theorem Ye5w {F} root(start s t:state 64 F)frame idx val ret:
mapped start ->reached root start(Yh guestFn_add_nonce_change)s ->
Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->
(forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) ->
(forall u l,reached root start Ye5t u ->Ya u(strlit "l")l ->exists hp,Yo u hp/\w2n hp<=w2n Yz/\Ye5u u l hp frame) ->
evaluate(Yh guestFn_add_nonce_change,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M At Id Value Ensure Layout Run a O;pose proof(proj1 M)as C.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&ad&mid&last&Args&Look&Enter&Get&Post&Tail&End&_).
assert(Fn:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ C _ _ At)Fn Look)as ->.
pose proof(Ensure _ _ _ Enter Get a O)as Account.
destruct(YbNX _ _ _ _ _ _ _ _ _ Post Tail)as(x&u&Read&Here&After&Mem).
destruct(Yg0 _ _ _ Read)as(l& ->).

destruct(Layout _ l Here(YaS _ _ _))as(hp&H&High&data&n&cap&Lay).
pose proof Lay as((D&Nn&K) &Size&Pos&Width&Span&Apart).
assert(Fit:w2n data+n*16<=dimword 64)by(pose proof(w2n_lt Yz);lia).
destruct(YbNX _ _ _ _ _ _ _ _ _ Here After)as(count&u2&ReadN&Here2&Tail2&Mem2).
pose proof(YU6 _ l 8(n2w n)count(YaS _ _ _)Nn ReadN)as ->.
destruct(YbNX _ _ _ _ _ _ _ _ _ Here2 Tail2)as(base&u3&ReadP&Here3&Tail3&Mem3).
lazymatch type of ReadP with eval ?st _=_=>set(count_st:=st)in*end.
pose proof(YU6 count_st l 0 data base ltac:(unfold count_st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)D ReadP)as ->.
destruct(YbNX _ _ _ _ _ _ _ _ _ Here3 Tail3)as(i&fin&ReadI&Here4&Final&Mem4);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in*end.
change(evaluate(Seq(While remove_guard nonce_step)Ye5r,scan)=(Some(panSem.Return ret),fin))in Final.
assert(Ps:Ya scan(strlit "p")data)by(unfold scan,count_st;Ye5v).
assert(Is:Ya scan(strlit "i")(n2w 0))by(apply YaS).
assert(Ns:Ya scan(strlit "n")(n2w n))by(unfold scan,count_st;Ye5v).
assert(Vs:Ya scan(strlit "new_nonce")val)by(unfold scan,count_st;Ye5v).
assert(Xs:Ya scan(strlit "idx")idx)by(unfold scan,count_st;Ye5v).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a),Mem,Mem2,Mem3,Mem4.
transitivity(memory scan a);[|exact Account].
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;exact(Ye5p data n val a Fit ltac:(destruct(Apart a O)as(_&Away&_);unfold outside_bytes in*;lia)0 scan fin _ ltac:(lia)Ps Is Ns Vs R(or_intror(ex_intro _ ret eq_refl))).
- pose proof(Ye5q 0 scan q Is R)as Same.
assert(Lq:Ya q(strlit "l")l).
{ unfold Ya;rewrite(Ybk(strlit "l") (While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);unfold scan,count_st;Ye5v. }
assert(Mq:mapped q)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Here4(seq_right_run _ _ _ _ R))).
assert(Hq:Yo q hp)by(change(Yo(Yl q)hp);rewrite Same;exact H).
assert(Layq:YBv q l data hp n cap 16 frame)by(change(YBv(Yl q)l data hp n cap 16 frame);rewrite Same;exact Lay).
rewrite<-(f_equal(fun st=>memory st a)Same:memory q a=memory scan a).
refine(Ye5s q fin l data hp n cap frame idx val ret Mq Hq High Lq Layq _ _ Final a O).
all:unfold Ya;lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ybk key(While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);assumption end.
Qed.
End QarP.

Module QnQ.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP.
Definition YwH(regions:word 64->N->Prop)(b:word 64)(len:N):=
exists base size,regions base size/\w2n base<=w2n b/\w2n b+len<=w2n base+size.
Definition YKe {F}(s:state 64 F)regions ad off width:=
exists l data n cap,Yj s ad off=Word l/\Yfa s l data n cap/\n<=cap/\0<cap/\0<width/\
w2n ad+40<=w2n l/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n Yz/\YwH regions l 24/\YwH regions data(cap*width).
Definition YFA {F}(s:state 64 F)regions ad:=
YKe s regions ad 16 40/\YKe s regions ad 24 16/\YKe s regions ad 32 24.
Lemma Ye5x {F}(s:state 64 F)regions ad off width l hp frame:
YKe s regions ad off width ->Yj s ad off=Word l ->owned_below frame hp ->
(forall x,cells frame x ->forall base size,regions base size ->QsC.outside_bytes x base size) ->
exists data n cap,w2n l+24<=w2n data/\YBv s l data hp n cap width frame.
Proof.
intros(l' &data&n&cap&Slot&Words&Used&Cap&Width&Order&Before&Span& (h&k&Head&Hl&Hh) & (b&len&Buf&Bl&Bh))Local Bound Away.
rewrite Local in Slot;injection Slot as<-.
exists data,n,cap;split;[exact Before|split;[exact Words|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]]].
intros x Own;split;[exact(Bound x Own)|split].
- destruct(Away x Own b len Buf);unfold QsC.outside_bytes;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite Yq in Eq by(pose proof(w2n_lt data);lia);
destruct(Away x Own h k Head);lia.
Qed.
Lemma Ye5y {F}(s:state 64 F)out regions ad off l data cap width:
w2n ad+40<=w2n l ->Ye5A s out ad off l data cap width ->YwH regions l 24 ->
YwH regions data(cap*width) ->YKe s regions ad off width.
Proof.
intros Order((_&Field&Header) &Words&Used&Cap&Width&Before&SepH&SepD)H D.
exists l,data,0,cap;exact(conj Field(conj Words(conj Used(conj Cap(conj Width(conj Order(conj Before(conj(proj2 SepD)(conj H D))))))))).
Qed.
Theorem Ye5z {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop segments residents:
Ye5I s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->
w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->
w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->
Ye5N s(Ypf segments ad stop)(fun u=>YFA u(Ypf residents ad stop))ad.
Proof.
intros(_&_&Bal&Nonce&Code)Before L1 D1 L2 D2 L3 D3 u Same.
assert(Frame:forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory u a=memory s a).
{ intros a Low High;apply(Same ad(w2n stop-w2n ad)a(or_intror(conj eq_refl eq_refl)));unfold YB;lia. }
assert(Cover:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->YwH(Ypf residents ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
split;[|split].
- apply(Ye5y u out _ ad 16 l1 d1 4 40);[lia|exact(Ye5L s u out ad 16 l1 d1 4 40 stop Bal ltac:(lia)Before ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
- apply(Ye5y u out _ ad 24 l2 d2 4 16);[lia|exact(Ye5L s u out ad 24 l2 d2 4 16 stop Nonce ltac:(lia)ltac:(lia)ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
- apply(Ye5y u out _ ad 32 l3 d3 2 24);[lia|exact(Ye5L s u out ad 32 l3 d3 2 24 stop Code ltac:(lia)ltac:(lia)ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
Qed.

Lemma Ye60 {F}(s:state 64 F)regions ad lo hi:
YFA s regions ad ->YFA s(Ypf regions lo hi)ad.
Proof.
intros(B&N&C);assert(Extend:forall off width,YKe s regions ad off width ->
YKe s(Ypf regions lo hi)ad off width).
{ intros off width(l&d&n&cap&Slot&W&Used&Cap&Width&Order&Before&Span& (b&k&Head&L&R) & (b' &k' &Buf&L' &R')).
exists l,d,n,cap;split;[exact Slot|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,k;split;[left;exact Head|auto].
- exists b',k';split;[left;exact Buf|auto]. }
split;[apply Extend;exact B|split;apply Extend;assumption].
Qed.
Lemma Ye61 {F}(s:state 64 F)hp tab segments regions lo hi:
Yno s hp tab 20 24 segments(fun u=>YFA u regions) ->
Yno s hp tab 20 24 segments(fun u=>YFA u(Ypf regions lo hi)).
Proof.
intros[Empty|(Layout&Values)];[left;exact Empty|right;split;[exact Layout|]].
refine(Ybmc s tab _ _ _ _ Values).
intros ptr Known u Same;apply Ye60;exact(Known u Same).
Qed.
End QnQ.

Module QyQ.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ.
Inductive account_list_kind:=BalanceList|NonceList|CodeList.
Definition YvY kind:N:=match kind with BalanceList=>16|NonceList=>24|CodeList=>32 end.
Definition Yw0 kind:N:=match kind with BalanceList=>40|NonceList=>16|CodeList=>24 end.
Definition Ye62(l data:word 64)bytes(b:word 64)len:=
(b=l/\len=24) \/(b=data/\len=bytes).
Definition Ye63(l1 l2 l3 d1 d2 d3:word 64)kind:=match kind with
|BalanceList=>Ye62 l1 d1 160|NonceList=>Ye62 l2 d2 64|CodeList=>Ye62 l3 d3 48 end.
Theorem Ye64 {F}(s:state 64 F)out ad off l data cap width:
w2n ad+40<=w2n l ->Ye5A s out ad off l data cap width ->
YKe s(Ye62 l data(cap*width))ad off width.
Proof.
intros O L;apply(Ye5y s out _ ad off l data cap width O L).
- exists l,24;split;[left;auto|lia].
- exists data,(cap*width);split;[right;auto|lia].
Qed.
Theorem Ye65 {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop:
Ye5I s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->
w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->
w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->
let regions:=Ye63 l1 l2 l3 d1 d2 d3 in
(forall k,YKe s(regions k)ad(YvY k)(Yw0 k)) /\
(forall k b len,regions k b len ->w2n ad+40<=w2n b/\w2n b+len<=w2n stop) /\
forall k j,k<>j ->forall b len q size,regions k b len ->regions j q size ->YU b len q size.
Proof.
intros(_&_&Bal&Nonce&Code)Before L1 D1 L2 D2 L3 End regions;split.
- intros[];[apply(Ye64 s out ad 16 l1 d1 4 40)|apply(Ye64 s out ad 24 l2 d2 4 16)|apply(Ye64 s out ad 32 l3 d3 2 24)];try lia;assumption.
- split.
+intros[]b len[(-> & ->)|(-> & ->)];lia.
+intros[] []Distinct b len q size[(-> & ->)|(-> & ->)] [(-> & ->)|(-> & ->)];try contradiction;unfold YU;lia.
Qed.
End QyQ.

Module QarQ.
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
Import QN QT QU Qak QY QaZ QaG QaK Qll Qa6 QjK.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qsx QLF Qaw QQ Qad Qae Qgv Qbc Qo0 QZ Qay QaD QPL QaB QUK QU1 QaO Qf0 QsC QyP QSQ Qtv QgV QFT QaG Qak QY QvF QRL QJ Qbo Qac.
Import alignment.
Import Parameters.
Import QgS QaQ QbQ QcC QaH Qgv QZ QUq Qdu QT2 QR6 QVq.

Import QarK Quz Qlb QAy QXo Qaa Qsk QeG Qah.
Local Opaque guestAst.
Import Qzz QR6 QRL Qaq QA2 Q1d Qn9 Q5H QarP QnQ QyQ.
Definition Ye66(ad:word 64)k(zones:word 64->N->Prop) (a:word 64):=
a=(ad+n2w(YvY k))%w \/exists b len,zones b len/\YB b len a.
Lemma Ye67 {F}(s t:state 64 F)zones ad k:
YKe s zones ad(YvY k)(Yw0 k) ->
(forall a,Ye66 ad k zones a ->memory t a=memory s a) ->
YKe t zones ad(YvY k)(Yw0 k).
Proof.
intros(l&data&n&cap&Field&Words&Used&Cap&Width&Order&Before&Span&Head&Buf)Same.
assert(Pub:holds(Ye4n ad(YvY k)l data n cap)(memory s)).
{ split;[|exact(conj Field Words)].
intros x Own(i&Off&Eq);change(x=(ad+n2w(YvY k))%w)in Own;subst x;apply(f_equal w2n)in Eq.
assert(Small:YvY k<=32)by(destruct k;cbn;lia).
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite(Yq ad(YvY k)),(Yq l i)in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:holds(Ye4n ad(YvY k)l data n cap)(memory t)).
{ apply(holds_local _(memory s)(memory t));[|exact Pub].
intros x[F0|(i&Off& ->)];apply Same;[left;exact F0|right].
destruct Head as(b&len&R&Low&High);exists b,len;split;[exact R|unfold YB].
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite Yq by(pose proof(w2n_lt data);lia);lia. }
destruct Post as(_&Fld&Hdr);exists l,data,n,cap;exact(conj Fld(conj Hdr(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))).
Qed.
End QarQ.

Module Qnl.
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
Import Qau QY QU Qaw Qak QZ Qdm Qc8 QcE Qfz QaT Qbk QeL QbE Qfq Qf6 QdR Qf9 Qbl Qab Qam QcS Qag Qg8 Qgi Qg2 Qgc Qhe QfX Qhg QgW Qhi Qhb QgY Qhj Qha Qgz QgJ QeU QfS QgQ Qan Qhp Qhr QaM Qhf Qhn Qcq QhC Qhx Qhy Qge QaB QhD Qht QcQ Qg4 QdJ Qay QhG Qho Qg3 QgR QgU Qbr Qch Qea QbC Qfg Qav Qah QhJ Qb0 QeD Qhk Qgt QbV QhW Qb5 QhO Qd6 Qhc QhS Qg9 QhU QhX QhM QeQ Qfr Qcr QhK Qdw Qdq Qev Qac Qaz Qfx Qfe Qbb Qas Qca QeR Qes Qf3 QaC QbA QaW Qdc Qdz Qar Qbs Qcl QjY QdS Qa5 QcF.
Import alignment.
Import QFL QIk Qb1 Qes QeR Qaq.
Definition YC2 bs pl rows n log bo arr(buf:word 64):=
Ybq bs pl rows n log bo arr buf(buf+n2w 64)%w.
Lemma Ye68 bs pl rows n log bo arr builder hp buf:
w2n(builder:word 64)<=w2n buf ->w2n buf+64<=w2n hp ->
forall b len,YC2 bs pl rows n log bo arr buf b len ->
(exists base size,Ybq bs pl rows n log bo arr builder hp base size/\
w2n base<=w2n b/\ w2n b+len<=w2n base+size/\ 24<=len) \/
Ybq bs pl rows n log bo arr builder hp b len.
Proof.
intros Low End b len[B|[P|[R|[J|[(-> & ->)|Cell]]]]];try solve[right;unfold Ybq;tauto].
left;exists builder,(w2n hp-w2n builder);split;[unfold Ybq;cbn[Ypi YpU];tauto|].
cbn[Ypi YpU];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Ye69 {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:
w2n builder<=w2n buf ->w2n buf+64<=w2n hp ->
YdP s hp(Ybq bs pl rows n log bo arr builder hp)members ->
YdP s hp(YC2 bs pl rows n log bo arr buf)members.
Proof.
intros Low End(Live&Peers);split;[|exact Peers].
intros r In;destruct(Live r In)as(Ready&Frame);split;[exact Ready|].
intros b len c k Own Seg;destruct(Ye68 bs pl rows n log bo arr builder hp buf Low End b len Own)
as[(base&size&Cover&L&R&_)|Same];[|exact(Frame b len c k Same Seg)].
pose proof(Frame base size c k Cover Seg)as Away;unfold YU in*;lia.
Qed.
End Qnl.

Module QarR.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qas Qa5 Q3p QdA QbA Qaq QZ.
Open Scope N_scope.

Lemma Ye6A {F}(s:state 64 F)hp r:
YaB s hp r ->Yblj(Yx r)(Yau r)(YZ r)s.
Proof.
intros R.
assert(Head:YZ r(Yx r)88)by(left;auto).
pose proof(proj2(Yda s hp r _ _ R Head))as Room.
destruct R as(Base&Width&Wide&Min&Al&An&Ao&End& [E|P]).
- destruct E as(Layout&Header&Empty).
destruct Layout as(_&_&_&_&_&_&_&_&_&Count&_).
apply(YcPS s(Yx r)(Yau r)(YZ r));[pose proof(w2n_lt hp);lia|exact Count|].
exists(Yx r),88;split;[exact Head|unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia].
- destruct P as(pos&next&Live&Range&Twice).
eapply(YcPT s(Yx r)_ _ _(Yau r) (table_stride r) (table_lanes r)_ pos next _ Live(proj2 Range)Al eq_refl).
intros b len a Seg In;exists b,len;exact(conj Seg In).
Qed.
End QarR.

Module QAz.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QarR Qas QfZ QdA Ql0 Qku Qa5 Qaq QQ QG QJ Qaf Qaa Qac Qab QU Qae Qad QT QN.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance)
(dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yx src).
Hypothesis Dst:Ya start(strlit "dst")(Yx dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:Yau src=Yau dst.
Hypothesis Unique:List.NoDup(map Yx(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.

Definition Ye6B(s:state 64 F):=exists h a,
Yo s h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yz/\
YdP s h owns(pre++YdA dst a::post) /\
forall b n x,YmT owns(pre++post)b n ->YB b n x ->memory s x=memory start x.
Lemma Ye6C s t rv:reached union_body start setter s ->
evaluate(setter,s)=(Some(panSem.Return rv),t) ->Ye6B(Yl s) ->Ye6B(Yl t).
Proof.
intros At Run(h&a&H&A& (Low&Hi) &Group&Same).
change(YdP s h owns(pre++YdA dst a::post))in Group.
assert(Inside:List.In src(pre++YdA dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(Ye6A s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Ybkm initial start s(Yx src)(Yx dst)_(proj1 M)Root Src Dst At Rows)
as(key&value&T&K&V&Fit&Query).
assert(ND:List.NoDup(map Yx(pre++YdA dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
destruct(YczL s t h owns pre(YdA dst a)post key value rv Group ND
ltac:(intros b n O;specialize(Bounds b n O);lia)
ltac:(change(Yau(YdA dst a))with(Yau dst);rewrite<-Width;
intros x Q;destruct(Query x Q)as(b&n&Seg&Cell);exists b,n;split;[right;exists src;auto|exact Cell])
ltac:(change(Yau(YdA dst a))with(Yau dst);rewrite<-Width;exact Fit)
H A Hi(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root At))T K V Run)as(stop&new&P&Al&Span&Kept&Keep).
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem Ye6D t rv:
Yo start hp ->aligned 3 hp ->w2n hp<=w2n Yz ->YdP start hp owns(pre++dst::post) ->
evaluate(union_body,start)=(Some(panSem.Return rv),t) ->Ye6B t.
Proof.
intros H A Hi G Run;apply(YbkN start Ye6B(YP _ _(proj1 M)_ _ Root)Ye6C t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|intros;reflexivity]]]].
Qed.
End Union.
End QAz.

Module QarS.
Import Qar.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QAz QfZ Qas QbA Qa5 Qaq QaH Qad QZ Qcl Qbs QaW Qbb QcF Qbt QaQ Qbd Qwm Qb1 QY QQ QG QJ Qaf Qaa Qac Qab QU Qae QT QN Qah Qdv QoK.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QgK Qdc.
Definition active_record_cells(bs tx:word 64)(members:list table_instance)(x:word 64):=
YB bs 80 x \/YB tx 72 x \/exists r b len,List.In r members/\YZ r b len/\YB b len x.
Lemma Ye6E {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:
YaZ en bs pl rows n bo arr tx log builder ->Yo en hp ->
Yo last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yz ->
FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->
FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->
memaddrs last=memaddrs en ->be last=be en ->
(forall old fresh,List.Forall2(YaR en bs) (block_rows++[YaF])old ->List.Forall2(YaR en tx)tx_rows fresh ->
YdP en hp(Ydi(Ybq bs pl rows n log bo arr builder tx)tx)(old++fresh) ->
forall x,active_record_cells bs tx(old++fresh)x ->memory last x=memory en x) ->
YaZ last bs pl rows n bo arr tx log builder.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old.
unfold Yo in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
specialize(Old old fresh Block Tx Gr).
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;left;exact In]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;right;left;exact In]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(Yw6 en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg Cell;apply Old;right;right;exists r,b,len;auto.
Qed.
End QarS.

Module QLL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qjn QjD Qc5 QN QT QJ Qaf Qax QFJ QU Qaa QY Qbl.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qaqf QWv QaH QDi Qak Qbx.
Definition Ypz {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\
Yan s ts 32 tab/\Yj s tab 24=Word(n2w 0).


Definition Ye6F name off:exp 64:=panLang.Load One(panLang.Op asm.Add[Var Global(strlit name);panLang.Const(n2w off)]).
Lemma Ye6G {F}(s:state 64 F)name base off tab:
FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->Yan s base off tab ->eval s(Ye6F name off)=Some(ValWord tab).
Proof. intros G(D&V);cbn[Ye6F eval extra.OPT_MMAP];rewrite G;change(mem_load One(base+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold Yj in V;now rewrite V|contradiction]. Qed.
Definition YR2:=Dec(strlit "outer")One(Ye6F "ts" 32)
(Dec(strlit "bouter")One(Ye6F "bs" 32)Ye1g).
Definition Ye6H(p:prog 64):=match p with
|DecCall _ _ f[Var Local k;_]_=>bool_decide(f=strlit "htab_get" /\k=strlit "bouter")
|panLang.Call _ f[Var Local k;_]=>bool_decide(f=strlit "htab_union_into" /\k=strlit "binner")
|_=>false end.


Section Selected.
Variable site:prog 64.
Hypothesis selected:Ye6H site=true.






End Selected.
End QLL.

Module QarT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qjn QjD Qc5 QN QT QJ Qaf Qax QFJ QU Qaa QY Qbl.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qaqf QWv QaH QDi Qak Qbx QLL Qbi Qah Qa9.
Definition Ye6I(p:prog 64):=match p with
|Dec k _(panLang.Load _(panLang.Op asm.Add[Var Global g;panLang.Const off]))_=>bool_decide(k=strlit "outer" /\g=strlit "ts" /\off=n2w 32)
|_=>false end.
Example storage_decl_checks:
forallb(YaG Ye6I Ye1f)(functions guestAst)=true/\
excludes_site Ye6I Ye1f(Dec(strlit "bouter")One(Ye6F "bs" 32)Ye1g)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ye6J {F}(s dest:state 64 F)p q:reached(Seq p q)s YR2 dest ->
code s=Yi ->excludes_site Ye6I Ye1f p=true ->exists t,
evaluate(p,s)=(None,t) /\reached(Seq p q)s q t/\reached q t YR2 dest.
Proof.
intros R C Closed;destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaT _ _(proj1 storage_decl_checks)_ _ _ _ C Closed Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]].
Qed.
End QarT.

Module QWw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qjn QjD Qc5 QN QT QJ Qaf Qax QFJ QU Qaa QY Qbl.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qaqf QWv QaH QDi Qak Qbx QarT QLL QfF QdT Qay Qbg Qdb.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).




Import QaZ QaB QZ Qac.
Lemma Ye6K {F}(s t:state 64 F)rv:Ypz s ->evaluate(YR2,s)=(Some(panSem.Return rv),t) ->Yl t=Yl s.
Proof.
intros(ts&tab&Ts&Slot&Count)Run;unfold YR2 in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&A& ->);rewrite(Ye6G _ "ts" ts 32 tab Ts Slot)in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ A)as(b&u1&_&B& ->).
destruct(returned_decl _ _ _ _ _ _ _ B)as(cap&u2&LoadedValue&D& ->).
lazymatch type of LoadedValue with eval ?st _=_=>assert(Outer:Ya st(strlit "outer")tab)by(unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)end.
cbn[eval extra.OPT_MMAP]in LoadedValue;rewrite Outer in LoadedValue.
lazymatch type of Outer with Ya ?st _ _=>change(mem_load One(tab+(n2w 24+n2w 0))%w(memaddrs st)(memory st)(structs st)=Some cap)in LoadedValue end.
rewrite(proj1 WORD_ADD_0)in LoadedValue;cbn[mem_load mem_load_f]in LoadedValue;destruct(classical_dec _)in LoadedValue;[|discriminate LoadedValue].
unfold Yj in Count;cbn[set_var set_locals memory]in LoadedValue;rewrite Count in LoadedValue;injection LoadedValue as<-.
destruct(returned_decl _ _ _ _ _ _ _ D)as(ix&last& [= <-] &Loop& ->).
rewrite evaluate_eqn in Loop;cbn[evaluate_body]in Loop;rewrite fix_clock_evaluate in Loop.
rewrite(evaluate_eqn(While _ _))in Loop;cbn[evaluate_body eval set_var set_locals locals]in Loop;rewrite !FLOOKUP_UPDATE in Loop.
cbn[negb]in Loop;rewrite evaluate_eqn in Loop;injection Loop as _<-;reflexivity.
Qed.
End QWw.

Module QarU.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaae Qgm QDi QbA QT QU QQ QG Qad Qae Qdc Qas Qaq QaO QaQ.
Open Scope N_scope.
Theorem Ye6L {F}(s t:state 64 F)bo arr idx w dest key val ret hp a d e(owns:word 64->N->Prop):
mapped s ->withdrawal_tables s bo arr idx w ->Yo s hp ->
YdP s hp owns(Yczo w a d e) ->
(forall b n,YWQ w bo arr b n ->owns b n) ->
(forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
exists stop a' d' e',Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YdP t stop owns(Yczo w a' d' e') /\
(forall b n cell,owns b n ->YB b n cell ->memory t cell=memory s cell).
Proof.
intros M State Hp Group RowIncluded Bounds Select Low Before T K V Run.
destruct State as(old&aa&dd&ee&P&Al&Fit&_&_&_&_&_&_&_&_&_&_&_&Bgap&Bt&Lr&Lw&Ls&_).
unfold Yo in P;rewrite Hp in P;injection P as<-.
pose proof(Yd4P w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=Ymn dest a \/target=Ymn dest d \/target=Ymn dest e ->
(forall q,List.In q others ->Yx target<>Yx q) ->
(forall q,List.In q(target::others) ->List.In q(Yczo w a d e)) ->
exists stop new,Yo t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yz/\
YdP t stop owns(YdA target new::others) /\(forall b n cell,owns b n ->YB b n cell ->memory t cell=memory s cell)).
{ intros target others Which Diff Included.
assert(Group':YdP s hp owns(target::others))by(exact(YczD _ _ _ _ _ Included Group)).
assert(Addr:Yx target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:Yau target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(YcTh s t hp owns target others key val ret Group' Diff Bounds
ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b&n&O&C);exists b,n;split;[left;exact(RowIncluded _ _ O)|exact C])
ltac:(rewrite Bytes;exact Span)Hp Al Fit M ltac:(rewrite Addr;exact T)K V Run)
as(stop&new&H&A&R&Gr&Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Owned C;apply(Frame b n cell);[left;exact Owned|exact C]. }
Ltac withdrawal_suffix_diff:=intros q[<-|[<-|[]]]Eq;apply(f_equal w2n)in Eq;cbn[Ymn Yx]in Eq;lia.
Ltac suffix_members:=intros q;cbn[Yczo List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work(Ymn(w_bt w)a)[Ymn(w_rd w)d;Ymn(w_wr w)e](or_introl eq_refl)ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop&new&H&A&Span' &G&W).
exists stop,new,d,e;auto 8.
- destruct(Work(Ymn(w_rd w)d)[Ymn(w_bt w)a;Ymn(w_wr w)e](or_intror(or_introl eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop&new&H&A&Span' &G&W).
exists stop,a,new,e;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply YczD;[|exact G];suffix_members.
- destruct(Work(Ymn(w_wr w)e)[Ymn(w_bt w)a;Ymn(w_rd w)d](or_intror(or_intror eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop&new&H&A&Span' &G&W).
exists stop,a,d,new;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply YczD;[|exact G];suffix_members.
Qed.
End QarU.

Module QarV.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import QaI Qas Qa5 Qfi Qdj QdM QaH QY QZ.
Open Scope N_scope.

Lemma Ye6M {F}(s:state 64 F)h1 h2 tab key1 key2 stride1 stride2 a1 a2:
YYd s h1 tab key1 stride1 a1 ->YYd s h2 tab key2 stride2 a2 ->a1=a2.
Proof.
destruct a1 as[k1 n1 o1 half1],a2 as[k2 n2 o2 half2].
intros(_&_&_&_&E1&pos1&next1&live1&slots1&L1&H1&_)
(_&_&_&_&E2&pos2&next2&live2&slots2&L2&H2&_).
cbn[YcZ array_keys array_nodes array_order array_half]in*.
destruct L1 as(_&_&_&_&_&_&_& (_&K1) & (_&N1) &_& (_&O1)).
destruct L2 as(_&_&_&_&_&_&_& (_&K2) & (_&N2) &_& (_&O2)).
pose proof(proj2(H1 80 _(or_intror(or_intror(or_introl eq_refl)))))as C1.
pose proof(proj2(H2 80 _(or_intror(or_intror(or_introl eq_refl)))))as C2.
rewrite C1 in C2;injection C2 as Eq.
change((2*half1)mod dimword 64=(2*half2)mod dimword 64)in Eq.
change(w2n o1+(2*half1+1)*8<=w2n h1)in E1;change(w2n o2+(2*half2+1)*8<=w2n h2)in E2.
rewrite !N.mod_small in Eq by(first[pose proof(w2n_lt h1);lia|pose proof(w2n_lt h2);lia]).
assert(half1=half2)by lia;congruence.
Qed.
End QarV.

Module QarW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaZN QkZ Qcr QaC Qf3 Q2G QaQ QaW QdS QbA Qd2 Q7D QaH QY Qa5 Qas Qfi QaI QarV Qae QaO Qan.
Open Scope N_scope.
Lemma Ye6N {F}(s:state 64 F)buf log bs bt bo arr ts hp:
Yx4 s ts bs bt(journal_output_regions buf log bo arr) ->
w2n buf+64<=w2n log ->w2n log+YJ<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->
w2n(Yab ts(n2w 72))=w2n ts+72 ->records_in_order s ts(Yab ts(n2w 72))hp tx_rows ->
exists rd wr storage a d e,Yan s ts 8 rd/\Yan s ts 16 wr/\Yan s ts 32 storage/\
w2n ts+72<=w2n rd/\w2n rd+88<=w2n wr/\w2n wr+88<=w2n storage/\w2n storage+88<=w2n hp/\
exists suffix,w2n wr+88<=w2n suffix/\w2n suffix<=w2n storage/\
(forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yan s ts(record_offset row)tab/\w2n suffix<=w2n tab/\w2n tab+88<=w2n hp/\Yj s tab 24=Word(n2w 0)) /\
YdP s hp(fun b n=>Yczi buf log bs bo arr ts storage b n \/ (b=suffix/\n=w2n hp-w2n suffix))[Ymn bt a;Ymn rd d;Ymn wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct(Yczj s buf log bs bt bo arr ts hp Block Key Log Out Buf Step Rows)as(rd&wr&storage&a&d&e&Read&Write&Slot&Lr&Lw&Ls&End& (Items&Pairs)).
pose proof Block as(_&_&Floor&OldGap&OldEnd&_).
change(w2n YG)with 2701132496 in Floor.
destruct Rows as(rd' &endr&Rlo& (Rslot&Rsize&Rt) &Rtop&wr' &endw&Wlo& (Wslot&Wsize&Wt) &Wtop&More).
destruct Read as(Rdom&Rword);destruct Write as(Wdom&Wword).
destruct Rslot as(_&RA);destruct Wslot as(_&WA).
change(Yj s ts 8=Word rd')in RA;change(Yj s ts 16=Word wr')in WA.
rewrite Rword in RA;injection RA as<-;rewrite Wword in WA;injection WA as<-.
assert(Span:forall tab h rr aa aa',YaB s h(Ymn tab aa') ->YaB s hp(Ymn tab aa) ->YZ(Ymn tab aa)rr=YZ(Ymn tab aa')rr).
{ intros tab h rr aa aa' (B1&W1&L1&C1)(B2&W2&L2&C2).
assert(Eq:aa=aa')by(eapply Ye6M;[apply YJg;exact C2|apply YJg;exact C1]).
now subst. }
destruct(Ycn3 _ _ _ _ _ Block)as(ab&BR&_).
destruct(Ycn2 _ _ _ _ Rt ltac:(unfold sourceBase;lia))as(ar&RR&_).
destruct(Ycn2 _ _ _ _ Wt ltac:(unfold sourceBase;lia))as(aw&WR&_).
assert(Later:forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yan s ts(record_offset row)tab/\w2n endw<=w2n tab/\w2n tab+88<=w2n hp/\Yj s tab 24=Word(n2w 0)).
{ intros row In;destruct(YcQw _ _ _ _ _ row In More)as(tab&end_&Lo& (Place&Size&ks&ns&ord&half&Layout&_) &Hi).
destruct Layout as(_&_&_&_&_&_&_&_&_& (_&Count) &_);exists tab;split;[exact Place|split;[exact Lo|split;[lia|exact Count]]]. }
assert(Suf:w2n endw<=w2n storage).
{ set(row:=Build_record_table 32 20 24 8).
destruct(Later row ltac:(unfold row;cbn[tx_rows List.tl List.In];tauto))as(x& (_&X) &Le&_).
change(Yj s ts 32=Word x)in X;rewrite(proj2 Slot)in X;injection X as<-;exact Le. }
exists rd,wr,storage,a,d,e;split;[exact(conj Rdom Rword)|split;[exact(conj Wdom Wword)|split;[exact Slot|split;[exact Lr|split;[exact Lw|split;[exact Ls|split;[exact End|]]]]]]].
exists endw;split;[lia|split;[exact Suf|split;[exact Later|]]].
split;[|exact Pairs];intros q In;destruct(Items q In)as(Ready&Apart).
split;[exact Ready|intros b n c k[Owned|(-> & ->)]Seg;[exact(Apart _ _ _ _ Owned Seg)|right]].
destruct In as[<-|[<-|[<-|[]]]];
first[rewrite(Span _ _ _ _ _ BR Ready)in Seg;pose proof(Yda _ _ _ _ _ BR Seg);lia
|rewrite(Span _ _ _ _ _ RR Ready)in Seg;pose proof(Yda _ _ _ _ _ RR Seg);lia
|rewrite(Span _ _ _ _ _ WR Ready)in Seg;pose proof(Yda _ _ _ _ _ WR Seg);lia].
Qed.
End QarW.

Module QarX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaZN QkZ Qcr QaC Qf3 Q2G QaQ QaW QdS QbA Qd2 Q7D QaH QY Qa5 Qas Qfi QaI QarV Qae QaO Qan.
Open Scope N_scope.
Import QarW QDi Qc1 QG QQ QN QJ Qai Q4U QaZM Qad QaM QjY Qby.
Lemma Ye6O {F}(start s t:state 64 F)lower bo arr idx:
mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Qc1.fresh_tx_call s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->YFj s bo arr idx ->
exists hp buf log bs bt ts,FLOOKUP(globals s)sk_key=Some(ValWord buf) /\FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs) /\Yan t bs 72 bt/\FLOOKUP(globals t)(strlit "ts")=Some(ValWord ts) /\Yo t hp/\
exists rd wr storage a d e,Yan t ts 8 rd/\Yan t ts 16 wr/\Yan t ts 32 storage/\
w2n ts+72<=w2n rd/\w2n rd+88<=w2n wr/\w2n wr+88<=w2n storage/\w2n storage+88<=w2n hp/\
exists suffix,w2n wr+88<=w2n suffix/\w2n suffix<=w2n storage/\
(forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yan t ts(record_offset row)tab/\w2n suffix<=w2n tab/\w2n tab+88<=w2n hp/\Yj t tab 24=Word(n2w 0)) /\
YdP t hp(fun b n=>Yczi buf log bs bo arr ts storage b n \/ (b=suffix/\n=w2n hp-w2n suffix))[Ymn bt a;Ymn rd d;Ymn wr e].
Proof.
intros M B At U P Cut Run S;destruct S as(hp&buf&log&bs&bt&H&Sk&J&Cap&Low&Key&Past&Gap&Fields&Rows).
destruct(YtI start s t lower M B At U P Cut Run)as(base&Ptr&Ts&Frame).
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(YNr start s t M B At Run)as(owner&stop&Lo&Step&Tx&Q&Al&Span&New).
rewrite Ts in Tx;injection Tx as<-.
pose proof(Ycw2 s t hp hp bs bt _ Frame(N.le_refl _)Rows)as Old.
destruct Fields as(_&_& (h&Ph&Fit&Hi) &_);rewrite H in Ph;injection Ph as<-.
exists stop,buf,log,bs,bt,hp;split;[exact Sk|split;[exact J|split;[exact(proj1 Old)|split;[exact(proj1(proj2 Old))|split;[exact Ts|split;[exact Q|]]]]]].
exact(Ye6N t buf log bs bt bo arr hp stop Old Key Past Gap Fit Step New).
Qed.
End QarX.

Module QarY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaae Qgm QDi QbA QT QU QQ QG Qad Qae Qdc Qas Qaq QaO QaQ.
Open Scope N_scope.
Import QarU QarX QaZN QaW QY QaH QZ.
Definition Ye6P {F}(s:state 64 F)tx(suffix stop:word 64):=forall row,List.In row(List.tl(List.tl tx_rows)) ->
exists tab,Yan s tx(record_offset row)tab/\w2n suffix<=w2n tab/\w2n tab+88<=w2n(stop:word 64) /\Yj s tab 24=Word(n2w 0).
Definition Ye6Q w bo arr(suffix stop:word 64)b n:=
YWQ w bo arr b n \/(b=suffix/\n=w2n stop-w2n suffix).
Definition Ye6R {F}(s:state 64 F)w bo arr(suffix stop:word 64):=
w2n(w_ts w)+72<=w2n suffix/\88<=w2n suffix/\w2n suffix+88<=w2n stop/\Ye6P s(w_ts w)suffix stop/\
exists hp a d e,Yo s hp/\w2n stop<=w2n hp/\
YdP s hp(Ye6Q w bo arr suffix stop)(Yczo w a d e).
Lemma Ye6S {F}(s t:state 64 F)w suffix stop:
Ye6P s(w_ts w)suffix stop ->w2n(w_ts w)+72<dimword 64 ->memaddrs t=memaddrs s ->
(forall b n cell,((b=w_ts w/\n=72) \/ (b=suffix/\n=w2n stop-w2n suffix)) ->YB b n cell ->memory t cell=memory s cell) ->
Ye6P t(w_ts w)suffix stop.
Proof.
intros Rows Fit Domain Frame row In;destruct(Rows row In)as(tab& (D&W) &Lo&Hi&Count).
assert(Off:record_offset row+8<=72)by(cbn[tx_rows List.tl List.In]in In;repeat destruct In as[<-|In];cbn[record_offset];lia).
assert(Ptr:Yj t(w_ts w)(record_offset row)=Yj s(w_ts w)(record_offset row)).
{ unfold Yj;apply(Frame(w_ts w)72);[left;auto|unfold YB;rewrite Yq by lia;lia]. }
assert(C:Yj t tab 24=Yj s tab 24).
{ unfold Yj;apply(Frame suffix(w2n stop-w2n suffix));[right;auto|unfold YB;rewrite Yq by(pose proof(w2n_lt stop);lia);lia]. }
exists tab;split;[split;[rewrite Domain;exact D|now rewrite Ptr]|exact(conj Lo(conj Hi(eq_trans C Count)))].
Qed.
Theorem Ye6T {F}(s t:state 64 F)bo arr idx w suffix stop dest key val ret:
mapped s ->withdrawal_tables s bo arr idx w ->Ye6R s w bo arr suffix stop ->
(dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->
Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ye6R t w bo arr suffix stop.
Proof.
intros M State(Order&Low&Room&Rows&hp&a&d&e&H&Top&Group)Select L Bound T K V Run.
pose proof(Yd4O s bo arr idx w hp State H)as Size.
set(owns:=Ye6Q w bo arr suffix stop)in*.
assert(Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp)by(intros b n[Old|(-> & ->)];[exact(Size _ _ Old)|lia]).
destruct(Ye6L s t bo arr idx w dest key val ret hp a d e owns M State H Group ltac:(intros;left;assumption)Bounds Select L Bound T K V Run)
as(next&a' &d' &e' &N&Al&Span&G&Fm).
assert(End:w2n(w_ts w)+72<dimword 64).
{ destruct(Size(w_ts w)72 ltac:(apply Yczn;unfold header_segment;auto));pose proof(w2n_lt hp);lia. }
split;[exact Order|split;[exact Low|split;[exact Room|split;[|]]]].
- apply(Ye6S s t w suffix stop Rows End(proj1(evaluate_invariants _ _ _ _ Run))).
intros b n x Sel C;apply(Fm b n x);[destruct Sel as[(-> & ->)|Suf];[left;apply Yczn;unfold header_segment;auto|right;exact Suf]|exact C].
-
exists next,a',d',e';split;[exact N|split;[lia|exact G]].
Qed.
End QarY.
