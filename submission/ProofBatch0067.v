From Candidate Require Import ProofBatch0044 ProofBatch0000 ProofBatch0039 ProofBatch0045 ProofBatch0043 ProofBatch0061 ProofBatch0007 ProofBatch0012 ProofBatch0013 ProofBatch0003 ProofBatch0001 ProofBatch0034 ProofBatch0014 ProofBatch0022 ProofBatch0058 ProofBatch0026 ProofBatch0035 ProofBatch0057 ProofBatch0036 ProofBatch0037 ProofBatch0002 ProofBatch0024 ProofBatch0021 ProofBatch0006 ProofBatch0054 ProofBatch0023 ProofBatch0066 ProofBatch0025 ProofBatch0041 ProofBatch0047 ProofBatch0046 ProofBatch0004 ProofBatch0062 ProofBatch0028 ProofBatch0018 ProofBatch0055 ProofBatch0011 ProofBatch0056 ProofBatch0008 ProofBatch0010 ProofBatch0063 ProofBatch0060 ProofBatch0065 ProofBatch0040 ProofBatch0005 ProofBatch0009 ProofBatch0019 ProofBatch0029 ProofBatch0038 ProofBatch0032 ProofBatch0020 ProofBatch0051 ProofBatch0042 ProofBatch0059 ProofBatch0052 ProofBatch0053 ProofBatch0049 ProofBatch0050.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.string Require string.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast GasLimit.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From InitE.Baseline Require Submission.
From Galette.HOL.src.coretypes Require option.
Module Qu3.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG Qai QJ Qa5 FrameIterationWork Qbr Qcw Qof Qj5 Qab QN QT QaX QaI QZ QaG QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import alignment.
Import QaKC QkP Qao Qbv Qgq.
  Definition Y0k(sp fp:word 64):=(w2n sp<=?scratchEnd)&&aligned 3 sp&&YcCn sp fp.
Definition Y3d {F}(s:state 64 F):=exists ev rec,YE s ev/\FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\ YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev/\ (Yj s rec 16=Word(n2w 0) \/Y0k(Y8(memory s)rec 48)(Y8(memory s)rec 56)=true).
Definition YdyC {F}(start:state 64 F):=forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->forall head pre,reached QG.entry_call start driver head ->Qbr.driver_prefix head pre ->Yan Yaq pre=true ->lower+1<=clock pre ->Y3d pre.
Lemma YdyD sp fp:Y0k sp fp=true ->w2n sp<=scratchEnd/\aligned 3 sp/\YYN sp fp.
Proof. unfold Y0k;rewrite !andb_true_iff,N.leb_le,YcCo;tauto. Qed.
End Qu3.
Module QC5.
Import QZ.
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
Import QG Qhz Qlp Qai Qag Qcl Qcf Qb8 QJ Qaf QT QN Qao QdJ QaI QaG Qab Qa5 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qu3 QfP Qb4 QaR Qbr.
Theorem YdyE input ctxt s0 k lower head ev rec:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start Yb5r head ->lower<=clock head+1 ->YE head ev ->FLOOKUP(globals head)(strlit "cur_cont")=Some(ValWord rec) ->YH ev/\scratchStart<=w2n rec/\w2n rec+104<=w2n ev.
Proof.
intros D start U P At Time Ev Cur.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(YcMG _ _ C At)as(x&y&Cl&_&Xt&Call&End).
assert(Cx:=YJ _ _ C _ _ Xt).
assert(Eq:globals head=globals y)by exact(f_equal snd End).
unfold YE in Ev;rewrite Eq in Ev,Cur.
rewrite(Yap _ _(proj1 active_writer_table)(Qcf.start_call,x)Cx eq_refl _ _ Call)in Ev.
rewrite(Yap _ _(proj2 active_writer_table)(Qcf.start_call,x)Cx eq_refl _ _ Call)in Cur.
destruct(YYg input ctxt s0 k lower x ev D U P Xt ltac:(lia)Ev)as(r&Fr&Ptr&Low&Gap).
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord rec))in Cur;rewrite Cur in Ptr;injection Ptr as<-;auto.
Qed.
Lemma YdyF {F}(s t:state 64 F):memory t=memory s ->globals t=globals s ->Y3d s ->Y3d t.
Proof.
intros M G(ev&rec&E&R&Fr&Lo&Gap&Valid);exists ev,rec;unfold YE,Yj in*;now rewrite M,G.
Qed.
Theorem YdyG input ctxt s0 k lower head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->lower<=clock head+1 ->Yn2 head ->Y3d(Yc8 head).
Proof.
intros D start U P At Time(ev&rec&Ev&Cur&Tag).
destruct(YdyE input ctxt s0 k lower head ev rec D U P At Time Ev Cur)as(Fr&Lo&Gap).
apply(YdyF head _ eq_refl eq_refl).
exists ev,rec;exact(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(or_introl Tag)))))).
Qed.
Definition YdyH {F}(start:state 64 F)lower:=forall head x y,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->evaluate(YR,dec_clock x)=(None,y) ->Yan Yaq y=true ->lower<=clock y ->Y3d x ->Y3d y.
Theorem YdyI input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YdXm start -> (forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YdyH start(lower+1)) ->YdyC start.
Proof.
intros D start Roots Next lower U P head pre At Prefix;induction Prefix as[|x y Past IH On Step];intros Active Time.
- assert(T:lower+1<=clock head+1)by(change(lower+1<=clock head)in Time;lia).
destruct(Roots(lower+1)U P head T At)as(n&Credit).
exact(YdyG input ctxt s0 k lower head D U P At ltac:(lia)(YdXn head n Credit)).
- apply(Next lower U P head x y At Past On Step Active Time).
apply IH;[exact On|];pose proof(evaluate_clock _ _ _ _ Step)as T;change(clock y<=clock x-1)in T;lia.
Qed.
End QC5.
Module Qar2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qab FrameIterationWork QaF Qa5 QaR QaI Qbr QaX QdR QbG.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition dispatch_edges:=[declaration_tail;seq_first;conditional_no;conditional_no;declaration_tail;conditional_no;declaration_tail].
Example dispatch_iteration_route:unique_route dispatch_edges(invokes_name(strlit "op_dispatch"))YR Yz.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma first_frame_edge {F} p q(s u:state 64 F):p<>q ->child_run(Seq p q)s p u ->Yl u=Yl s.
Proof. intros Ne Run;destruct(seq_child_cases _ _ _ _ _ Run)as[(_& ->)|[Bad _]];[reflexivity|contradiction]. Qed.
Lemma decl_frame_edge {F}k sh e p(s u:state 64 F):child_run(Dec k sh e p)s p u ->Yl u=Yl s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma if_frame_edge {F}g p q t(s u:state 64 F):child_run(If g p q)s t u ->Yl u=Yl s.
Proof. intro H;inversion H;reflexivity. Qed.
Lemma dispatch_route_frame {F}(s t:state 64 F):follows_route dispatch_edges YR s Yz t ->Yl t=Yl s.
Proof.
intros R.
repeat lazymatch type of R with|_=>first[lazymatch type of R with follows_route _ _ ?src _ _=>let q:=fresh "q" in let u:=fresh "u" in let Child:=fresh "Child" in let Edge:=fresh "Edge" in let E:=fresh "E" in destruct R as(q&u&Child&Edge&R);injection Child as<-;assert(E:Yl u=Yl src)by(first[eapply first_frame_edge;[|exact Edge];discriminate|eapply decl_frame_edge;exact Edge|eapply if_frame_edge;exact Edge])end|fail 1]end.
destruct R as(_& ->);congruence.
Qed.
End Qar2.
Module Qcs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qfx QaI QJ Qa5 FrameIterationWork Qb8 QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbr.
Lemma Yck {F}(s x:state 64 F):driver_prefix s x ->reached driver s Yb7 x.
Proof.
intro P;induction P as[|u v Past Inside On Iter];[apply YaxI|].
destruct(Ye8 u On)as(w&Guard&NZ&Cl);eapply reached_child;[exact Inside|exact(while_next_run _ _ _ w None v Guard NZ Cl Iter(or_introl eq_refl))].
Qed.
End Qcs.
Module QX1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao Qaa QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qmn QmB QaU QdO Qaa QgT QSN Qef QzM Qtn Qs8 QadJ.
Lemma YdyJ(parent child rec addr:word 64):YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104.
Proof.
intros(_&Roof&_)Gap Above[(i& [<-|[<-|[]]] & ->)|(i& [<-|[<-|[<-|[]]]] & ->)];change(w2n parent+280<=2965299200)in Roof;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem YdyK {F}(s t:state 64 F)child rec parent r:mapped s ->YH child ->YH parent ->YE s child ->Yg1 s child ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->Yu8 s child rec ->holds(suspended_output parent rec)(memory s) -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yu8 t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros M Fc Fp Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top)Rec Parent(base' &cap' &top' &B' &C' &Hi' &Below&Apart)Packet Width Run Flow.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hi in Hi';injection Hi' as<-.
assert(Loc:forall addr,cells(suspended_output parent rec)addr ->w2n parent<=w2n addr \/w2n rec<=w2n addr<w2n rec+104)by(intros addr;exact(YdyJ parent child rec addr Fp Rec Parent)).
assert(SeparatedRanges:forall addr,cells(suspended_output parent rec)addr ->YdBJ child addr).
{ intros addr In i I Eq;pose proof(Loc addr In)as Range;apply(f_equal w2n)in Eq;rewrite Yo in Eq.
- destruct I as[<-|[<-|[<-|[]]]];lia.
- pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;destruct I as[<-|[<-|[<-|[]]]];lia. }
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+destruct(Ydex s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl&Bt&Ct).
split;[exists base,cap,top;rewrite Gl;auto 8|apply(holds_local _(memory s)(memory t));[|exact Packet]].
intros addr In;apply(Y0f s t child base cap sp rv M Fc Ev B S C Room(proj2 Limit)ltac:(pose proof(w2n_lt child);lia)Width Run).
*specialize(Loc addr In);unfold Ymu;lia.
*exact(SeparatedRanges addr In 16 ltac:(cbn;auto)).
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(YdBO s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(Keep&New).
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
assert(Sz:w2n(n2w(Yz4 cap):word 64)=Yz4 cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yz4;change(dimword 64)with 18446744073709551616;lia]).
split;[exists ns,(n2w(Yz4 cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]]|].
apply(holds_local _(memory s)(memory t));[|exact Packet];intros addr In;apply Keep;[specialize(Loc addr In);lia|exact(SeparatedRanges addr In)].
*destruct(YbUb s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YQ9 s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
split;[apply(Ydev s t child rec Eq);exists base,cap,top;auto 8|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QX1.
Module QYg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qcd Qa2 Qbz QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qe0 QlD QZ QaU Qaa QzM Qtn QX1 QmR QmE Qa6.
Lemma YdyL {F}(s t:state 64 F)child parent rec offsets:YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent -> (forall i,List.In i offsets ->i<280/\i<>8/\i<>232) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") -> (forall addr,(forall i,List.In i offsets ->addr<>(child+n2w i)%w) ->memory t addr=memory s addr) ->Yu8 s child rec ->holds(suspended_output parent rec)(memory s) ->Yu8 t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros Fc Fp Gap Above Fields Keys Keep(base&cap&top&Base&Cap&Top&Order)Packet.
assert(Header:forall j,List.In j[8;232] ->Yj t child j=Yj s child j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;destruct(Fields i I)as(B&I8&I232).
apply Ydy in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in*;lia. }
split;[exists base,cap,top;rewrite !Header by(cbn;auto);now rewrite Keys|].
apply(holds_local _(memory s)(memory t));[|exact Packet];intros addr Own;apply Keep;intros i I Eq.
pose proof(YdyJ parent child rec addr Fp Gap Above Own)as Loc;pose proof(proj1(Fields i I))as Small;pose proof(proj1(proj2 Fc))as Roof;change(w2n child+280<=2965299200)in Roof.
apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YdyM {F}(s t:state 64 F)f args p ls rt child rec parent r:Ydx Yd38 f=true ->mapped s ->YE s child ->YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yu8 s child rec ->holds(suspended_output parent rec)(memory s) ->Yu8 t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros Name M Ev Fc Fp Gap Above Enter Run;apply(YdyL s t child parent rec Y7U Fc Fp Gap Above).
- intros i[<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys(strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(YbL _ 5 f((proj1(forallb_forall _ _))K f(YmZ _ _ Name))vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)Run).
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof(Yw9 _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in*.
pose proof(YCR p en child _ _ addr(proj1 M)Ev(YzP _ _ Globals)(Yw9 _ _ Calls)Check Away)as Foot.
exact(YhB p en addr(proj1 M)Foot(_,_) (reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Lemma suspended_pop {F}(s t:state 64 F)child rec parent r:mapped s ->YE s child ->YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->Yu8 s child rec ->holds(suspended_output parent rec)(memory s) ->Yu8 t child rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros M Ev Fc Fp Gap Above Run Flow Bank Packet;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(YDF s child 16 M Fc Ev ltac:(lia)eq_refl)as(sp&Read).
destruct(YFC s t child sp rv Ev Read Run)as(G&H&W).
apply(YdyL s t child parent rec[16]Fc Fp Gap Above);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply W;apply Away;cbn;auto|exact Bank|exact Packet].
- pose proof(YQF s t tag ex(proj1 M)Run)as Eq.
split;[exact(Ydev s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)].
Qed.
End QYg.
Module QLv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qfd QfK Qak Qac QeR Qbm Qaj Ql2 QmR QkO.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp QzM Qtn QX1 QYg.
Lemma YdyN {F}stmt(s t:state 64 F)ev rec parent fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->Ya6 s ev rec ->Yu8 s ev rec ->holds(suspended_output parent rec)(memory s) ->evaluate(stmt,s)=(r,t) ->YaZ r ->Ya6 t ev rec/\Yu8 t ev rec/\holds(suspended_output parent rec)(memory t).
Proof.
intros Static M Fr Fp Gap Above Live Bank Packet Run Flow;set(P:=fun x:state 64 F=>Ya6 x ev rec/\Yu8 x ev rec/\holds(suspended_output parent rec)(memory x)).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S&Bankx&Px);split;[exact(YiC x y ev rec E S)|split;[exact(Ydev x y ev rec E Bankx)|now rewrite(f_equal fst E:memory y=memory x)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Packet))).
refine(Yu9 stmt s P Transport _(YpQ stmt s P Transport YcP _ M fuel)M stmt Static s r t(reached_root _ _)Init Run Flow).
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Bx&Px)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbL k 7 f((proj1(forallb_forall _ _))Ks f(YCi f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YE;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd8o x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd8n(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd8m(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(YdyM x z f args p ls rt ev rec parent o Slot Mx Ex Fr Fp Gap Above Enter Body Bx Px).
- apply bool_decide_spec in Pop;subst f;assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->;exact(suspended_pop(set_locals ls(dec_clock x))z ev rec parent o Mx Ex Fr Fp Gap Above Body Good Bx Px).
- apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(YdyK(set_locals ls(dec_clock x))z ev rec parent o Mx Fr Fp Ex St Gap Above Bx Px Width Body Good).
Qed.
End QLv.
Module QQZ.
Import QN Qbv.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import SourceSemantics Parameters.
Import Qu3 QEV Qer Qaa Qao QaG QZ QQ.
Open Scope N_scope.
Lemma YdyO {F}(s t:state 64 F):Y3d s ->(forall ev,YE s ev ->YH ev ->Yaxa s t ev) ->Y3d t.
Proof.
intros(ev&rec&E&R&Fr&Lo&Gap&Valid)Eff.
destruct(Eff ev E Fr)as(Ev&Cur&Cells).
assert(K:forall off,off<104 ->Yj t rec off=Yj s rec off).
{ intros off Bound;apply Cells;left;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold YE in*;rewrite Ev,Cur.
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold Y8 in*;change(Y0k(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true).
now rewrite !K by lia.
Qed.
Import Classical.
Import panProps.
Import Qf0 QbL Qhj QU FrameIterationWork Qab.
Local Opaque evaluate Yi guestAst.
Lemma YdyP {F}(s t:state 64 F)err rv:mapped s ->empty_word s ->Y3d s ->Ya s(strlit "err")err ->evaluate(Ynl,s)=(Some(panSem.Return rv),t) ->Y3d t.
Proof.
intros M Empty(ev&rec&E&R&Fr&Lo&Gap&Valid)Err Run.
destruct(YoS s t ev rec err rv[strlit "ev";strlit "cur_cont"]eq_refl M Empty E R Fr Gap Err Run)as(Keys&Cells).
assert(K:forall off,off<104 ->off<>32 ->Yj t rec off=Yj s rec off).
{ intros off Bound Other;apply Cells;split.
- intros i I Eq;assert(Small:i<280)by(cbn[List.In]in I;intuition lia).
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt ev);lia);lia. }
exists ev,rec;unfold YE in*;rewrite !Keys by(cbn;auto).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe].
- left;now rewrite K by lia.
- right;unfold Y8 in*;change(Y0k(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true).
now rewrite !K by lia.
Qed.
Import Qbr QJ QaR Qa5 QaI.
End QQZ.
Module QSw.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qag Qjk.
Open Scope N_scope.
Definition YdyQ(f:funname):=negb(bool_decide(f=strlit "main") ||bool_decide(f=strlit "evm_init")).
Example empty_key_call_graph:List.forallb(entry_ok(strlit "evm_empty")YdyQ)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YdyR {F}(s t:state 64 F)r:code s=Yi ->evaluate(YcA,s)=(r,t) ->FLOOKUP(globals t)(strlit "evm_empty")=FLOOKUP(globals s)(strlit "evm_empty").
Proof. intros Code Run;exact(Yap _ _ empty_key_call_graph(YcA,s)Code eq_refl r t Run). Qed.
End QSw.
Module QDw.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbD Qdu Qaj Qab QJ Qaf QQ QN QT Qaq QcK Qak Qbd Qac.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qaqp.
Import QQZ QC5 Qu3 Qcd Qbz ProtectedGlobal Qea Qao.
Definition YdyS:list N:=[0;8;16;24;32;40;48;56;64;72;80;88;96;104;112;120;128;136;144;152;160;168;176;184;192;200;208;216;224;232;240;248;256;264;272].
Definition YdyT p:=frame_writes(fun _=>false)YdyS p&&Qbz.Yqk p&&globals_check(strlit "cur_cont")(fun _=>false)p.
Fixpoint YcCm fuel f:bool:=if bool_decide(f=strlit "stack_pop")then true else match FLOOKUP Yi f with Some(_,(p,_))=>match fuel with O=>YdyT p|S d=>Ye9 YdyT(YcCm d)p end|None=>false end.
Import QHV Qe0 QlD Qbn Qc2 QZ.
Local Opaque dispatcher.
Section Sound.
Context {F:Type}(root:prog 64)(start:state 64 F).
Hypothesis Map:mapped start.
Let Code:=proj1 Map.
Local Lemma YdyU(x y:state 64 F):Yx y=Yx x ->@Y3d F x ->Y3d y.
Proof. intro Eq;exact(YdyF x y(f_equal fst Eq)(f_equal snd Eq)). Qed.
Local Lemma YdyV p:YdyT p=true ->Yea root start Y3d p.
Proof.
intros Check s r t At Rec Run Flow;unfold YdyT in Check;rewrite !andb_true_iff in Check;destruct Check as((Wr&Valid) &Cur).
pose proof(YJ _ _ Code _ _ At)as C.
assert(NoG:forall key,@global_env key F(fun _=>false))by(intros key f H;discriminate H).
apply(YdyO s t Rec);intros ev Active Fr;split.
- exact(globals_check_sound _ _(NoG _)p(Yax2 _ _ _ Wr)s t r C Run).
- split;[exact(globals_check_sound _ _(NoG _)p Cur s t r C Run)|].
intros a Out;destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi.
assert(Sep:forall i,List.In i YdyS ->a<>(ev+n2w i)%w).
{ intros i I;apply YUD;[exact Out|change(dimword 64)with 18446744073709551616;lia|].
cbv[YdyS List.In]in I;intuition lia. }
pose proof(YCR p s ev _ _ a C Active(NoG _)ltac:(intros f vs b ls rt H;discriminate H)Wr Sep)as Safe.
exact(YhB p s a C Safe(p,s)(reached_root _ _)Valid r t Run).
Qed.
Local Lemma YdyW site args:YcQ root start Y3d site(strlit "stack_pop")args.
Proof.
intros s b ls rt r z At Rec Enter Run Flow;pose proof(path_mapped _ _ _ _ Map At)as M.
destruct Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)YGf L)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Re:Y3d en)by(exact(YdyF s en eq_refl eq_refl Rec)).
destruct r as[[| | | |v|tag exn|evt]|];try contradiction.
- apply(YdyO en z Re);intros ev E Fr.
destruct(Yj en ev 16)as[sp]eqn:S.
pose proof(Ycm en ev 16 M Fr ltac:(vm_compute;reflexivity)eq_refl)as D.
destruct(YFC en z ev sp v E(Ye1 en ev 16 sp E D S)Run)as(G&_&Mem).
split;[now rewrite G|split;[now rewrite G|]];intros a Out;apply Mem;apply YUD;[exact Out| |lia].
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- exact(YdyU en z(YQF en z tag exn(proj1 M)Run)Re).
Qed.
Local Lemma record_call fuel site f args:YcCm fuel f=true ->YN site f args ->YcQ root start Y3d site f args.
Proof.
revert site f args;induction fuel as[|fuel IH];intros site f args Good Here;cbn[YcCm]in Good;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop in Good.
1,3:apply bool_decide_spec in Pop;subst f;apply YdyW.
all:destruct(FLOOKUP Yi f)as[[ps[body sh]]|]eqn:Fn in Good;[|discriminate Good];intros s b ls rt r z At Prior Enter Run Flow;pose proof(YJ _ _ Code _ _ At)as C;pose proof(YbI _ _ _ _ _ _ _ _ _ At Here Enter)as Inside;destruct Enter as(vs&_&L&_);pose proof(Yak _ _ _ _ _ _ _ _ _ C Fn L)as ->.
- exact(YdyV body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow||contradiction)).
- exact(Yzj root start Y3d YdyU _ _ YdyV IH body Good _ r z Inside Prior Run ltac:(destruct r;exact Flow||contradiction)).
Qed.
End Sound.
Import Qer FrameIterationWork.
End QDw.
Module QU9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal.
Import QaU Qmn QmB QdO QZ Qaa QgT QadJ Qs8 Qef Qao Qa6 QaeP Qu3 Qbv QaG Qcl.
Local Opaque evaluate Yi guestAst.
Theorem YdyX {F}(s t:state 64 F)ev rec r:mapped s ->YH ev ->YE s ev ->w2n rec+104<=w2n ev ->Yg1 s ev ->YdGy s ev rec -> (forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall off,off<64 ->Yj t rec off=Yj s rec off.
Proof.
intros M Fr Ev Gap(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&High&Hptr&Bottom&Floor&Ordered&Top) (b&c&B' &C' &Side)Cursor Width Run Flow off Small.
rewrite B in B';injection B' as<-;rewrite Cap in C';injection C' as<-.
assert(Ceiling:=Cursor top Hptr).
set(a:=(rec+n2w off)%w).
assert(A:w2n a=w2n rec+off)by(apply Yo;pose proof(w2n_lt ev);lia).
destruct Fr as(Lo&Hi&Al);assert(Fr:YH ev)by(exact(conj Lo(conj Hi Al))).
change(w2n ev+280<=2965299200)in Hi.
assert(Free:YdBJ ev a).
{ intros i I Eq;assert(Sm:i<280)by(cbn[List.In]in I;intuition lia).
apply(f_equal w2n)in Eq;rewrite Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
change(memory t a=memory s a).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run a).
*unfold Ymu;destruct Side;[right|left];lia.
*apply Free;cbn;auto.
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdBO s t ev sp cap fp top rv M Fr Ev Sp Cap Hptr Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)a ltac:(lia)Free).
*destruct(YbUb s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag.
destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Theorem YdyY {F}(s t:state 64 F)r:mapped s ->Y3d s -> (forall ev rec,YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yg1 s ev/\YdGy s ev rec/\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec) -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Y3d t.
Proof.
intros M(ev&rec&E&R&Fr&Lo&Gap&Valid)Sites Width Run Flow.
destruct(Sites ev rec E R)as(Stack&Beside&Cursor).
pose proof(YdyX s t ev rec r M Fr E Gap Stack Beside Cursor Width Run Flow)as K.
destruct active_writer_table as(EvKeys&CurKeys).
exists ev,rec;unfold YE in*.
rewrite(Yap _ _ EvKeys(Yh guestFn_stack_push,s)(proj1 M)eq_refl _ _ Run), (Yap _ _ CurKeys(Yh guestFn_stack_push,s)(proj1 M)eq_refl _ _ Run).
split;[exact E|split;[exact R|split;[exact Fr|split;[exact Lo|split;[exact Gap|]]]]].
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right].
unfold Y8 in*;change(Y0k(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true).
now rewrite !K by lia.
Qed.
End QU9.
Module QVd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QaP Qao QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QmB QaU QgT QSN Qef Qtn Qs8 QaeP.
Lemma YdyZ {F}(s t:state 64 F)child rec r:mapped s ->YH child ->YE s child ->Yg1 s child ->Yu8 s child rec -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yu8 t child rec.
Proof.
intros M Fc Ev(base&sp&cap&fp&top&B&S&C&Size&Limit&Low&Gap&Hi&Lo&Floor&Ordered&Top) (base' &cap' &top' &B' &C' &Hi' &Below&Apart)Width Run Flow.
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Hi in Hi';injection Hi' as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+destruct(Ydex s t child base sp cap fp top rv M Fc Ev B S C Room(proj2 Limit)Low Gap Hi Lo Floor Ordered Top Width Run)as(Gl&Bt&Ct).
exists base,cap,top;rewrite Gl;auto 8.
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*destruct(YdBO s t child sp cap fp top rv M Fc Ev S C Hi Lo Floor Ordered ltac:(lia)ltac:(lia)Width Run)as(_&New).
destruct(New Top)as(ns&Bn&Height&Cn&NewLow&Span&Fpn&Topn&NewOrder).
assert(Sz:w2n(n2w(Yz4 cap):word 64)=Yz4 cap)by(rewrite w2n_n2w,N.mod_small;[reflexivity|unfold Yz4;change(dimword 64)with 18446744073709551616;lia]).
exists ns,(n2w(Yz4 cap)),ns;split;[exact Bn|split;[exact Cn|split;[exact Topn|rewrite Sz;split;[lia|left;lia]]]].
*destruct(YbUb s t child sp cap _ M Fc Ev S C Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;destruct(YQ9 s t child sp cap ex M Fc Ev S C Size(proj2 Limit)Run)as(_&_&Eq).
apply(Ydev s t child rec Eq);exists base,cap,top;auto 8.
Qed.
Lemma Ydya {F}(s:state 64 F)ev rec:Yu8 s ev rec ->YdGy s ev rec/\forall top,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord top) ->w2n top<=w2n rec.
Proof.
intros(base&cap&top&B&C&T&Cursor&Side);split.
- exists base,cap;split;[exact B|split;[exact C|lia]].
- intros actual A;rewrite T in A;now injection A as<-.
Qed.
End QVd.
Module QYo.
Import Qa6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcd Qa2 Qbz Qbd QaP Qao QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QmE Qbs QQ ProtectedGlobal.
Import Qe0 QlD QZ QaU QmR.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qtn QDw.
Local Lemma Ydyb {F}(s t:state 64 F)ev rec offsets: (forall i,List.In i offsets ->i<280/\i<>8/\i<>232) ->FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr") -> (forall a,(forall i,List.In i offsets ->a<>(ev+n2w i)%w) ->memory t a=memory s a) ->Yu8 s ev rec ->Yu8 t ev rec.
Proof.
intros Off Key Cells(base&cap&top&B&C&T&Rest).
assert(H:forall j,List.In j[8;232] ->Yj t ev j=Yj s ev j).
{ intros j J;unfold Yj;apply Cells;intros i I Eq;destruct(Off i I)as(L&I8&I232).
apply Ydy in Eq;destruct J as[<-|[<-|[]]];change(dimword 64)with 18446744073709551616 in*;lia. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Lemma Ydyc {F}(s t:state 64 F)f args p ls rt ev rec r:Ydx Yd38 f=true ->mapped s ->YE s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yu8 s ev rec ->Yu8 t ev rec.
Proof.
intros Name M Ev Enter Run;apply(Ydyb s t ev rec Y7U).
- intros i[<-|[<-|[<-|[<-|[]]]]];lia.
- destruct Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof((proj1(forallb_forall _ _))placed_slot_keys(strlit "scratch_ptr") (or_introl eq_refl))as K.
exact(YbL _ 5 f((proj1(forallb_forall _ _))K f(YmZ _ _ Name))vs p ls rt L(set_locals ls(dec_clock s))t r(proj1 M)Run).
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
pose proof(Yw9 _ _ Calls f vs p ls rt Name L)as Check.
intros addr Away;set(en:=set_locals ls(dec_clock s))in*.
pose proof(YCR p en ev _ _ addr(proj1 M)Ev(YzP _ _ Globals)(Yw9 _ _ Calls)Check Away)as Foot.
exact(YhB p en addr(proj1 M)Foot(_,_) (reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Lemma Ydyd {F}(s t:state 64 F)ev rec r:mapped s ->YE s ev ->YH ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->Yu8 s ev rec ->Yu8 t ev rec.
Proof.
intros M E Fr Run Flow B;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(YDF s ev 16 M Fr E ltac:(lia)eq_refl)as(sp&Read).
destruct(YFC s t ev sp rv E Read Run)as(G&_&Cells).
apply(Ydyb s t ev rec[16]);[intros i[<-|[]];lia|now rewrite G|intros a Away;apply Cells;apply Away;cbn;auto|exact B].
- exact(Ydev s t ev rec(YQF s t tag ex(proj1 M)Run)B).
Qed.
End QYo.
Module Qwf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcd Qa2 Qbd QaP Qao QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QmE Qbs QQ ProtectedGlobal.
Import Qfd QfK Qak QbD Qaq Qac QeR Qbm Qaj Ql2 QmR QkO.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp Qtn QVd QYo QU9 Qu3 QDw.
Local Example scalar_helpers_checked:forallb(YcCm 4)Yd38=true.
Proof. vm_compute;reflexivity. Qed.
Definition Y3e {F}(s:state 64 F)ev rec:=Ya6 s ev rec/\Yu8 s ev rec/\Y3d s.
Lemma Ydye {F} stmt(s:state 64 F)ev rec:mapped s ->YH ev ->forall site f args,YcP f=true ->YN site f args ->YcQ stmt s(fun x=>Y3e x ev rec)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Bx&Px)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k(map strlit["ev";"cur_cont";"evm_empty"]) ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))effect_handler_keys k In)as Ks.
exact(YbL k 7 f((proj1(forallb_forall _ _))Ks f(YCi f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
split.
{ split;[unfold YE;rewrite KeysZ by(cbn;auto);exact Ex|split;[rewrite KeysZ by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite KeysZ by(cbn;auto);exact W.
- unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd8o x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd8n(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd8m(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- split;[exact(Ydyc x z f args p ls rt ev rec o Slot Mx Ex Enter Body Bx)|].
exact(QDw.record_call stmt s M 4 site f args((proj1(forallb_forall _ _))scalar_helpers_checked f(YmZ _ _ Slot))Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Pop;subst f;split.
+assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Ydyd(set_locals ls(dec_clock x))z ev rec o Mx Ex Fr Body Good Bx).
+exact(QDw.record_call stmt s M 0 site(strlit "stack_pop")args eq_refl Here x p ls rt o z Visit Px Enter Body Good).
- apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*;split.
+exact(YdyZ en z ev rec o Mx Fr Ex St Bx Width Body Good).
+refine(YdyY en z o Mx(QDw.YdyU x en eq_refl Px)_ Width Body Good). intros child used E' R';change(YE x child)in E';unfold YE in Ex,E';rewrite Ex in E';injection E' as<-.
change(FLOOKUP(globals x)(strlit "cur_cont")=Some(ValWord used))in R';rewrite Cur in R';injection R' as<-.
exact(conj St(Ydya en ev rec Bx)).
Qed.
Theorem Y09 {F}stmt(s t:state 64 F)ev rec fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->Ya6 s ev rec ->Yu8 s ev rec ->Y3d s ->evaluate(stmt,s)=(r,t) ->YaZ r ->Ya6 t ev rec/\Yu8 t ev rec/\Y3d t.
Proof.
intros Static M Fr Live Bank Record Run Flow;set(P:=fun x:state 64 F=>Ya6 x ev rec/\Yu8 x ev rec/\Y3d x).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y E D B(S&Bankx&Px);split;[exact(YiC x y ev rec E S)|split;[exact(Ydev x y ev rec E Bankx)|exact(QDw.YdyU x y E Px)]]. }
assert(Init:P s)by(exact(conj Live(conj Bank Record))).
exact(Yu9 stmt s P Transport _(YpQ stmt s P Transport YcP(Ydye stmt s ev rec M Fr)M fuel)M stmt Static s r t(reached_root _ _)Init Run Flow).
Qed.
End Qwf.
Module QtQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcd Qbz Qbd QaP Qao Qaa QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QmE Qbs QQ ProtectedGlobal.
Import Qe0 QlD Qaa Qfd QfK Qak QbD Qaq Qac QeR Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp QnD Qtn QVd QU9 QDw Qwf QbF Qa3 Qea.
Definition Ydyf(ev rec a:word 64):=(exists off,off<64/\ a=(rec+n2w off)%w) \/w2n ev+280<=w2n a.
Lemma Ydyg ev rec a:w2n rec+104<=w2n ev ->Ydyf ev rec a ->YaxQ ev a.
Proof.
intros Gap[(off&L& ->)|Hi];[left;rewrite Yo by(pose proof(w2n_lt ev);lia);lia|now right].
Qed.
Lemma Ydyh {F} stmt(s:state 64 F)ev rec a value:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ydyf ev rec a ->forall site f args,YcP f=true ->YN site f args ->YcQ stmt s(fun x=>Y3e x ev rec/\memory x a=value)site f args.
Proof.
intros M Fr Gap Watch site f args Check Here x p ls rt o z At(Words&Old)Enter Body Good.
split;[exact(Ydye stmt s ev rec M Fr site f args Check Here x p ls rt o z At Words Enter Body Good)|].
rewrite<-Old;destruct Words as((Ex&Cur&Empty&St) &Bank&Rx).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj2 Fr))as Hi;change(w2n ev+280<=2965299200)in Hi.
assert(Away:forall i,i<280 ->a<>(ev+n2w i)%w).
{ intros i Small;apply YUD;[exact(Ydyg ev rec a Gap Watch)|change(dimword 64)with 18446744073709551616;lia|exact Small]. }
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
pose proof(Yw9 _ _ Calls f vs p ls rt Slot L)as Foot.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(YCR p en ev _ _ a(proj1 Mx)Ex(YzP _ _ Globals) (Yw9 _ _ Calls)Foot ltac:(intros i I;apply Away;destruct I as[<-|[<-|[<-|[<-|[]]]]];lia))as Safe.
exact(YhB p en a(proj1 Mx)Safe(p,en)(reached_root _ _)(Qbz.checked_callee _ _ _ _ _ _(proj1 Mx)Enter)o z Body).
- apply bool_decide_spec in Pop;subst f;pose proof Enter as(vs&_&L&_).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)QHV.YGf L)as ->.
set(en:=set_locals ls(dec_clock x))in*;destruct o as[[| | | |rv|tag ex|evt]|];try contradiction Good.
+destruct(YDF en ev 16 Mx Fr Ex ltac:(lia)eq_refl)as(sp&Read).
destruct(YFC en z ev sp rv Ex Read Body)as(_&_&K);exact(K a(Away 16 ltac:(lia))).
+exact(f_equal(fun d=>fst d a)(YQF en z tag ex(proj1 Mx)Body)).
- apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width).
set(en:=set_locals ls(dec_clock x))in*;destruct Watch as[(off&Small& ->)|High].
+destruct(Ydya en ev rec Bank)as(Beside&Cursor).
exact(YdyX en z ev rec o Mx Fr Ex Gap St Beside Cursor Width Body Good off Small).
+exact(YdDR en z ev o Mx Fr Ex St Width Body Good a High).
Qed.
Theorem Ydyi {F}stmt(s t:state 64 F)ev rec fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Y3e s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->forall a,Ydyf ev rec a ->memory t a=memory s a.
Proof.
intros Check M Fr Gap Live Run Flow a Watch.
set(P:=fun x:state 64 F=>Y3e x ev rec/\memory x a=memory s a).
assert(Transfer:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B((Stack&Bank&Record) &Old);split;[split;[exact(YiC x y ev rec Eq Stack)|split;[exact(Ydev x y ev rec Eq Bank)|exact(QDw.YdyU x y Eq Record)]]|now rewrite(f_equal fst Eq:memory y=memory x)]. }
exact(proj2(Yu9 stmt s P Transfer _(YpQ stmt s P Transfer YcP(Ydyh stmt s ev rec a(memory s a)M Fr Gap Watch)M fuel)M stmt Check s r t(reached_root _ _) (conj Live eq_refl)Run Flow)).
Qed.
End QtQ.
Module Qhv.
Import Qa6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Import Qaa.
Local Opaque Yi guestAst evaluate dispatcher.
Import QDw Qwf QiA Qjb QbF Qot Qa3 QtQ QDK Qj5 Qa5.
Definition YOo ev rec a:=Ydyf ev rec a/\a<>(rec+n2w 32)%w.
Lemma Y6W ev rec p off:w2n rec+104<=w2n ev ->YcMU ev rec p ->off<64 ->off<>32 ->YOo ev rec(p+n2w off)%w.
Proof.
intros Gap[->|(High&Roof)]Small Diff;split.
- left;exists off;auto.
- intros Eq;apply Ydy in Eq;change(dimword 64)with 18446744073709551616 in*;lia.
- right;rewrite Yo by lia;lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt ev);lia);lia.
Qed.
Lemma YqF root stack ev rec tail:nested_frames root stack((ev,rec)::tail) -> (forall f,List.In f((ev,rec)::tail) ->YaxW(snd f)YayC(YOo ev rec)) /\ YbM7 root stack(YOo ev rec).
Proof.
intro Nest;destruct(YaM _ _ _ Nest)as((Fr&Gap&Rest) &Root&Older).
split.
- intros f[<-|In]i I.
+apply Y6W;[exact Gap|left;reflexivity| |];cbv[YayC List.In]in I;intuition lia.
+assert(H:YWv tail(fun a=>w2n ev+280<=w2n a)).
{ inversion Nest;subst;[contradiction|].
match goal with Old:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaM _ _ _ Old)as(G&_);exact(YbTz parent prev older(w2n ev+280)G ltac:(lia))end. }
assert(High:w2n ev+280<=w2n(snd f+n2w i)%w).
{ apply(proj2(H f In));cbv[YaxU List.In YayC]in*;tauto. }
split;[now right|];intro Eq;rewrite Eq in High;rewrite Yo in High by(pose proof(w2n_lt ev);lia);lia.
- split;[apply Y6W;try assumption;lia|].
intros p In off I;apply Y6W;[exact Gap|exact(Older p In)| |];cbn[List.In]in I;intuition lia.
Qed.
Theorem YWY {F}(start s t:state 64 F)root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->spill_chain s ev rec((ev,rec)::tail) ->launch_chain start s root rec stack ->clock t<=clock s ->(forall a,YOo ev rec a ->memory t a=memory s a) ->spill_chain t ev rec((ev,rec)::tail) /\launch_chain start t root rec stack.
Proof.
intros Nest Spill Launch Time Mem;destruct(YqF _ _ _ _ _ Nest)as(Links&Root&Others);split.
- exact(Yqp s t ev rec _ _ Spill Links Mem).
- apply(YbM8 start s t root rec stack Launch Time);split;[exact(Mem _ Root)|].
intros p In i I;exact(Mem _(Others p In i I)).
Qed.
End Qhv.
Module QbZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal.
Import Qhj QZ Qaa Qfd QaU QeR QfX QaF QaA Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QEH Qd3 Qqh Qcp Qcc Qbn Qtn Qa6 QQZ QDw Qwf Qu3.
Definition YaB {F}(s:state 64 F)child rec:=Ya6 s child rec/\Yu8 s child rec/\Y3d s.
Lemma Yey {F}(s t:state 64 F)child rec:Yx t=Yx s ->YaB s child rec ->YaB t child rec.
Proof.
intros Eq(Stack&Bank&P);split;[exact(YiC s t child rec Eq Stack)|split;[exact(Ydev s t child rec Eq Bank)|exact(QDw.YdyU s t Eq P)]].
Qed.
Lemma Y9G {F}(s t:state 64 F)child rec err rv:mapped s ->YH child ->w2n rec+104<=w2n child ->YaB s child rec ->Ya s(strlit "err")err ->evaluate(Ynl,s)=(Some(panSem.Return rv),t) ->YaB t child rec.
Proof.
intros M Fc Gap((Ev&Cur&Empty&Pl) & (base&cap&top&B&C&T&Geo) &P)Err Run.
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 M);apply(Ycm s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,Ye3 child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(Ycym s t child rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
split;[exact(YX6 s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(YdyP s t err rv M Empty P Err Run)]].
assert(H:forall i,List.In i[8;232] ->Yj t child i=Yj s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply Ydy in Eq;destruct I as[<-|[<-|[]]],J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yo in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt"))_(Ynl,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem Ydyj {F}(s t:state 64 F)child rec op fuel:Yxl YcP fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH child ->w2n rec+104<=w2n child ->YaB s child rec ->evaluate(Yz,s)=(None,t) ->YaB t child rec.
Proof.
intros Check Fetch M Fc Gap(Stack&Bank&P)Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaB z child rec).
{ intros z r Run Flow;unfold Yxl in Check;destruct(Yf6 op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yly _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(Y09 leaf en z child rec fuel r Check M Fc Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(Yey u t child rec(f_equal(@Yx _)End)).
exact(Y9G entry u child rec err v Mz Fc Gap Live Arg Body).
Qed.
End QbZ.
Module QNb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QbF QaAP Qbn Qjb Qot Qao Qbv QaJw QB8 Qu5 QZ Qa3 QT.
Open Scope N_scope.
Lemma Ydyk root stack ev rec tail:nested_frames root stack((ev,rec)::tail) ->YWv tail(fun a=>w2n ev<=w2n a).
Proof.
intros Fm;inversion Fm;subst.
- intros f I;contradiction.
- match goal with H:nested_frames _ _((?parent,?prev)::?older) |- _=>destruct(YaM _ _ _ H)as(Geo&_);refine(Yaya _ _ _ _(YbTz parent prev older(w2n prev)Geo(N.le_refl _)))end;intros a High;lia.
Qed.
Theorem Ydyl {F}(s:state 64 F)root stack ev rec tail base height cap scratch:nested_frames root stack((ev,rec)::tail) ->Yj s ev 8=panSem.Word base ->Yj s ev 16=panSem.Word height ->Yj s ev 232=panSem.Word cap ->w2n base+32*w2n cap<=w2n ev -> (w2n base+32*w2n cap<=w2n rec \/w2n rec+104<=w2n base) ->w2n height<=w2n cap ->0<w2n cap<=1024 ->w2n scratch<=w2n rec ->YcNO s ev rec tail/\YcBn(memory s)scratch ev rec tail=true/\ (w2n height<w2n cap ->YcNP(memory s)ev rec tail=true).
Proof.
intros Frames B H C High Side Sp Limit Order.
destruct(YaM _ _ _ Frames)as(Geo&_).
pose proof(YbV5 ev rec tail base(w2n cap)Geo(Ydyk _ _ _ _ _ Frames)High Side)as Region.
assert(Bank:YcNO s ev rec tail)by(exists base,height,cap;auto 8).
split;[exact Bank|split].
- assert(Read:forall i,Yj s ev i=panSem.Word(Y8(memory s)ev i))by(intros;apply loaded_word).
rewrite Read in B,H,C;injection B as B;injection H as H;injection C as C.
unfold YcBn;rewrite B,H,C,!Bool.andb_true_iff,YcBm,!N.leb_le,N.ltb_lt;intuition.
- intro Room;apply YcNQ;split;[exact Bank|unfold YiV,Ybk;rewrite H,C;cbn;lia].
Qed.
End QNb.
Module Qar3.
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
Import QT QN QjF QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QQ QbL Qab Qw5 QbR Qa3 Qa2j QaA7 QaA6 Qw4.
Import QRz Qer FrameIterationWork Qa5 QJ.
Import QaFK Qa61 Qap Qcn QLY QVO QIr Qbn QFX.
Import SourceSemantics.
Import QxS Q9a QxY QaFX QaFW QaFV QaFb QxG QbR.
Lemma Ydym {F}(s t:state 64 F)n:mapped s ->empty_word s ->YayZ s -> (forall e,YsQ(dec_clock s)t e ->YQH e=true ->Ybt9 s) -> (forall e,YsQ(dec_clock s)t e ->YQl e=true ->Ybt9 s/\Qas.Y7 s) -> (forall e,YsQ(dec_clock s)t e ->YQt e ->YQH e=false ->YQl e=false ->YeY s n ->exists m,YeY t m/\m<n) ->evaluate(YR,dec_clock s)=(None,t) ->YeY s n ->exists m,YeY t m/\m<n.
Proof.
intros M Em Geo Operands Immediate Other Run Pot.
destruct(QaA.YaD YF YR(dec_clock s))as(j&W).
assert(Cleanup:YbE(dec_clock s)t j ->exists m,YeY t m/\m<n).
{ intro Step;apply(Other(frame_cleanup j)Step);[split;exact Logic.I|reflexivity|reflexivity|exact Pot]. }
destruct(YC6(dec_clock s)t j Run W)as[Clean|Live];[exact(Cleanup Clean)|].
destruct(YayJ(dec_clock s)t j(proj1 M)Run W)as[Clean|[(b&z&Ret)|(b&z&h&Failed&Path)]];[exact(Cleanup Clean)| |].
- destruct(Ybso b)eqn:Quoted.
+unfold Ybso in Quoted;destruct(Ybsi b)as[w|]eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
destruct(Ybsk s t b w z n M Geo Q Pot Ret)as(m&P&B);exists m;split;[exact P|lia].
+destruct(YbtF b)eqn:Push.
{ pose proof(Operands _ Ret Push)as Layout;unfold YbtF in Push;destruct(YbtA b)as[w|]eqn:Q;[apply N.ltb_lt in Push|discriminate].
destruct(YbtC s t b w z n M Geo Layout Q Pot Ret)as(m&P&B);exists m;split;[exact P|lia]. }
destruct(YbtX b)eqn:Imm.
{ destruct(Immediate _ Ret Imm)as(Lay&Ar).
destruct(YbtW s t b z n M Geo Lay Ar(YbtY b Imm)Pot Ret)as(m&P&B);exists m;split;[exact P|unfold YbtT in B;destruct(_=?_)in B;lia]. }
destruct(classical_dec(b=n2w 0 \/b=n2w 91))as[Known|No].
*apply(YayG s t b z n(proj1 M)Known(YayX s Live(fun ev rec tail Ch=>Yayb _ _ _(Geo ev rec tail Ch)))Pot Ret).
*apply(Other(opcode_returned b z)Ret);[split;[exact Quoted|split;[exact(Yaxj(dec_clock s)t b z Ret)|tauto]]|exact Push|exact Imm|exact Pot].
- destruct(Ybso b)eqn:Quoted.
+unfold Ybso in Quoted;destruct(Ybsi b)as[w|]eqn:Q;[apply N.ltb_lt in Quoted|discriminate].
exact(Ybsn s t b w n M Em Geo Live Q Quoted Pot Path).
+destruct(YbtF b)eqn:Push.
{ pose proof(Operands _ Failed Push)as Layout;unfold YbtF in Push;destruct(YbtA b)as[w|]eqn:Q;[apply N.ltb_lt in Push|discriminate].
exact(YbtE s t b w n M Em Geo Layout Live Q Push Pot Path). }
destruct(YbtX b)eqn:Imm.
{ destruct(Immediate _ Failed Imm)as(Lay&Ar).
exact(Ybtk s t b n M Em Geo Lay Live Ar(YbtY b Imm)Pot Path). }
destruct(Yaxh b)eqn:B.
*assert(G:YayZ(Yl s)).
{ intros ev rec tail Ch;apply(Geo ev rec tail);exact(proj1(Ys5(Yl s)s _ _ _ eq_refl Ch)). }
exact(YayP(dec_clock s)t b n(proj1 M) (YayY(Yl s)Live(Yayc(Yl s)M Em G)) (YKV s(dec_clock s)n eq_refl eq_refl Pot)B Path).
*exact(Other(opcode_failed b z h)Failed(conj Quoted B)Push Imm Pot).
Qed.
End Qar3.
Module QPa.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QAi Qer Qg3 Qa3 Qa5 FrameIterationWork Qas QJ QN QT Qab Qbr QaR QaI QaJw.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QbZ QNb QbF QaG QB8.
Definition Ydyn {F}(s:state 64 F):=exists ev rec tail root stack,YaB s ev rec/\spill_chain s ev rec((ev,rec)::tail) /\nested_frames root stack((ev,rec)::tail).
Theorem Ydyo {F}(s:state 64 F)d ev rec tail:Ydyn s ->YcBs s d ev rec tail ->YcBj ev rec tail=true/\forall hp fp scratch,YaH s hp fp scratch ->YcNO s ev rec tail/\YcBn(memory s)scratch ev rec tail=true.
Proof.
intros(child&cur&rest&root&stack& ((E&R&Empty&Placed) &Bank&Record) &Chain&Nest) (Active&Cur&Read).
unfold YE in E;unfold YcBa in Active,Cur;rewrite E in Active;injection Active as<-;rewrite R in Cur;injection Cur as<-.
pose proof(Ymq s _ _ _ Chain _(YcBb d s _ _ _ Read))as Eq;injection Eq as<-.
split;[apply YcBk;exact(proj1(YaM _ _ _ Nest))|].
intros hp fp scratch(_&_&S).
destruct Bank as(base&cap&top&B&C&T&Order&Side).
destruct Placed as(b&h&c&f&sp&B' &H&C' &Size&Limit&Low&Gap&Rest).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite S in T;injection T as<-.
destruct(Ydyl s root stack child cur rest base h cap scratch Nest B H C Gap Side Size Limit Order)as(P&Check&_);exact(conj P Check).
Qed.
End QPa.
Module Qgi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qhj Qfd QaU QeR QfX QaF QaA Qap Qbm.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp Qa6 QDw Qhv QtQ QbZ Qwf Qj5 Qa3 QbF Qf0 Qea QPa.
Definition Yd9 {F}(s t:state 64 F)ev rec:=forall a,YOo ev rec a ->memory t a=memory s a.
Lemma Ydyp {F}(s t:state 64 F)ev rec err rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->Ya s(strlit "err")err ->evaluate(Ynl,s)=(Some(panSem.Return rv),t) ->Yd9 s t ev rec.
Proof.
intros M Fr Gap(Ev&R&Empty&_)Err Run a(Watch&Done).
destruct(YoS s t ev rec err rv[]eq_refl M Empty Ev R Fr Gap Err Run)as(_&Keep).
apply Keep;split;[|exact Done]. intros i I;apply YUD;[exact(Ydyg ev rec a Gap Watch)| |].
- destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia.
- cbn[List.In]in I;intuition lia.
Qed.
Lemma Ydyq {F}(s t:state 64 F)ev rec op fuel:Yxl YcP fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->Yd9 s t ev rec.
Proof.
intros Check Fetch M Fr Gap Live Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaB z ev rec/\Yd9 s z ev rec).
{ intros z r Run Good;unfold Yxl in Check;destruct(Yf6 op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yly _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
assert(Flow:YaZ r)by(destruct r;exact Good||contradiction).
destruct Live as(Stack&Bank&Record);split.
- exact(Y09 leaf en z ev rec fuel r Check M Fr Stack Bank Record Run Flow).
- intros a(Observe&_);exact(Ydyi leaf en z ev rec fuel r Check M Fr Gap(conj Stack(conj Bank Record))Run Flow a Observe). }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(proj2(Action z _ Run Logic.I)).
- destruct(Action z _ Run eq_refl)as(Lz&Before);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(Ydyp entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Before a Watch)).
Qed.
Definition Ydyr {F}(start s:state 64 F):=exists ev rec tail root stack,YaB s ev rec/\nested_frames root stack((ev,rec)::tail) /\ spill_chain s ev rec((ev,rec)::tail) /\launch_chain start s root rec stack.
End Qgi.
Module Qkh.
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
Import QG Qai Qb8 QJ QT QN QbK Qao QaI QaG Qab Qa5 FrameIterationWork.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qb4 QaR Qbr QC5 Qgi Qef Qtn QbF Qj5 Qa3.
Definition Y4m {F}(s:state 64 F):=forall ev rec,YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yg1 s ev/\Yu8 s ev rec.
Lemma Ydys input ctxt s0 k lower head:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start driver head ->lower<=clock head+1 ->Yn2 head ->Y4m head ->Ydyr start(Yc8 head).
Proof.
intros D start U P At Time Root Place;pose proof(YdyG input ctxt s0 k lower head D U P At Time Root)as Record.
destruct Root as(ev&rec&E&C&Tag).
destruct(YdyE input ctxt s0 k lower head ev rec D U P At Time E C)as(Fr&Floor&Gap).
destruct(Place ev rec E C)as(Stack&Bank).
pose proof(YeQ input ctxt s0 k QG.entry_call driver head(strlit "evm_empty")D At(or_introl eq_refl))as Empty.
exists ev,rec,[],rec,[];split.
- split;[exact(conj E(conj C(conj Empty Stack)))|exact(conj Bank Record)].
- split;[now constructor|split;constructor;exact Tag].
Qed.
Definition Ydyt {F}(start:state 64 F):=forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->forall head x,reached QG.entry_call start driver head ->Qbr.driver_prefix head x ->Yan Yaq x=true ->lower+1<=clock x ->Ydyr start x.
Lemma Ydyu {F}(start:state 64 F):Ydyt start ->forall lower,YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->YdyH start(lower+1).
Proof.
intros All lower U P head x y At Past On Step Active Time _.
destruct(All lower U P head y At(prefix_next head x y Past On Step)Active Time)as(ev&rec&tail&root&stack& (_&_&Record) &_);exact Record.
Qed.
End Qkh.
Module Qar4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal.
Import Qhj QZ Qaa Qfd QaU QeR QfX QaF QaA Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QEH QzM Qd3 Qqh Qcp Qcc Qbn Qtn QLv Qa6.
Definition YL6 {F}(s:state 64 F)child rec parent:=Ya6 s child rec/\Yu8 s child rec/\holds(suspended_output parent rec)(memory s).
Lemma Ydyv {F}(s t:state 64 F)child rec parent:Yx t=Yx s ->YL6 s child rec parent ->YL6 t child rec parent.
Proof.
intros Eq(Stack&Bank&P);split;[exact(YiC s t child rec Eq Stack)|split;[exact(Ydev s t child rec Eq Bank)|now rewrite(f_equal fst Eq:memory t=memory s)]].
Qed.
Lemma Ydyw {F}(s t:state 64 F)child rec parent err rv:mapped s ->YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->YL6 s child rec parent ->Ya s(strlit "err")err ->evaluate(Ynl,s)=(Some(panSem.Return rv),t) ->YL6 t child rec parent.
Proof.
intros M Fc Fp Gap Above((Ev&Cur&Empty&Pl) & (base&cap&top&B&C&T&Geo) &P)Err Run.
assert(Cells:Yd4 child)by(apply Ylw;rewrite<-(proj2 M);apply(Ycm s child _ M Fc);[lia|reflexivity|lia|reflexivity]).
assert(Keep:forall addr,Ye3 child rec addr ->memory t addr=memory s addr)by(intros addr Away;exact(proj2(proj2(Ycym s t child rec err rv addr(memory s addr)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run)))).
split;[exact(YX6 s t child rec err rv M Empty Ev Fc Cur Gap Pl Err Run)|split;[|exact(Ydeu s t child parent rec Fp Fc Gap Above Keep P)]].
assert(H:forall i,List.In i[8;232] ->Yj t child i=Yj s child i).
{ intros i I;apply Keep;split.
- intros j J Eq;apply Ydy in Eq;destruct I as[<-|[<-|[]]],J as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try discriminate Eq;reflexivity.
- pose proof(proj1 Cells)as Roof;intro Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[]]];rewrite !Yo in Eq by lia;lia. }
assert(Key:FLOOKUP(globals t)(strlit "scratch_ptr")=FLOOKUP(globals s)(strlit "scratch_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "refill_frame_state_gas")||bool_decide(f=strlit "frame_halt"))_(Ynl,s)(proj1 M)_ _ _ Run);vm_compute;reflexivity. }
exists base,cap,top;rewrite !H by(cbn;auto);now rewrite Key.
Qed.
Theorem Ydyx {F}(s t:state 64 F)child rec parent op fuel:Yxl YcP fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH child ->YH parent ->w2n rec+104<=w2n child ->w2n child+280<=w2n parent ->YL6 s child rec parent ->evaluate(Yz,s)=(None,t) ->YL6 t child rec parent.
Proof.
intros Check Fetch M Fc Fp Gap Above(Stack&Bank&P)Call;set(en:=YaY s op).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YL6 z child rec parent).
{ intros z r Run Flow;unfold Yxl in Check;destruct(Yf6 op dispatcher)as[[cost[leaf|]]|]eqn:R;try discriminate Check.
destruct(Yly _ _ _ R en eq_refl)as(_&Same&_);rewrite Same in Run.
apply(YdyN leaf en z child rec parent fuel r Check M Fc Fp Gap Above Stack Bank P Run);destruct r as[[| | | |rv|tag ex|evt]|];exact Flow||contradiction. }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- pose proof(Action z _ Run eq_refl)as Live;pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;apply(Ydyv u t child rec parent(f_equal(@Yx _)End)).
exact(Ydyw entry u child rec parent err v Mz Fc Fp Gap Above Live Arg Body).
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
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qad.
Import QZ Qaa QaU QbL Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMI QMP QMj Qbb QOz Qa6 Qn3 Qar4 QLv.
Lemma Ydyy {F}(s t:state 64 F)ev rec parent:YH ev ->YH parent ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->YL6 s ev rec parent ->YL6 t ev rec parent.
Proof.
intros(Lo&Roof&_) (_&RoofP&_)Gap Above Gl Mem((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof;change(w2n parent+280<=2965299200)in RoofP.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YE;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- eapply holds_local;[|exact Packet].
intros addr[(i&I& ->)|(i&I& ->)];apply Mem;destruct I as[<-|[<-|I]];try destruct I as[<-|[]];try contradiction;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Theorem Ydyz {F}(s t:state 64 F)ev rec parent hp nbytes r:mapped s ->YH ev ->YH parent ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->w2n ev+280<=w2n parent ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YL6 s ev rec parent ->evaluate(YRs,s)=(r,t) ->Yah r ->YL6 t ev rec parent.
Proof.
intros M Fr Fp Low Gap Above Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y5m,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAa s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAc s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdS x u(w2n hp)(w2n nbytes) /\evaluate(YSF,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAb x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAd x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:YL6 u ev rec parent).
{ apply(Ydyy s u ev rec parent Fr Fp Gap Above Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
destruct Lu as(Stack&Bank&Packet);apply(Ydyv z t ev rec parent(eq_trans End Last)).
apply(YdyN YSF u z ev rec parent 2 r immediate_tail_checked Mu Fr Fp Gap Above Stack Bank Packet Tail).
destruct r;exact Good||exact Logic.I.
Qed.
End Qar5.
Module Qfb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal Qad.
Import QZ Qaa QaU QfX QbL QaF QaA Qap Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMI QMP QMj Qbb QOz Qa6 Qn3 QbZ Qwf Qu3 Qbv.
Lemma Ydz0 {F}(s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s ->(forall addr,w2n rec<=w2n addr ->memory t addr=memory s addr) ->YaB s ev rec ->YaB t ev rec.
Proof.
intros(Lo&Roof&_)Gap Gl Mem((V&C&B&Stack) &Bank&Packet).
change(w2n ev+280<=2965299200)in Roof.
assert(Upper:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;unfold Yj;apply Mem;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[|split].
- split;[unfold YE;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;now rewrite Gl.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite(Upper 8 ltac:(lia)),(Upper 232 ltac:(lia)),Gl;exact Facts.
- destruct Packet as(ev' &rec' &E&R&Fr&Bound&G&Valid).
unfold YE in V,E;rewrite V in E;injection E as<-;rewrite C in R;injection R as<-.
exists ev,rec;unfold YE;rewrite Gl;split;[exact V|split;[exact C|split;[exact Fr|split;[exact Bound|split;[exact G|]]]]].
assert(K:forall off,off<64 ->Yj t rec off=Yj s rec off).
{ intros off Small;apply Mem;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
destruct Valid as[Tag|Safe];[left;now rewrite K by lia|right];unfold Y8 in*.
change(Y0k(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !K by lia.
Qed.
Import Qgi QtQ.
Theorem Ydz1 {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaB s ev rec ->evaluate(YRs,s)=(r,t) ->Yah r ->YaB t ev rec/\Yd9 s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size Live Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y5m,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAa s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAc s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdS x u(w2n hp)(w2n nbytes) /\evaluate(YSF,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAb x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAd x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Lu:YaB u ev rec).
{ apply(Ydz0 s u ev rec Fr Gap Gl);[|exact Live].
intros addr High;rewrite Outside;[now rewrite Mem|right;change(w2n Yy)with scratchStart in Fit;lia]. }
assert(Flow:YaZ r)by(destruct r;exact Good||exact Logic.I).
pose proof(Ydyi YSF u z ev rec 2 r immediate_tail_checked Mu Fr Gap Lu Tail Flow)as Cells.
destruct Lu as(Stack&Bank&Packet);split.
- apply(Yey z t ev rec(eq_trans End Last)).
exact(Y09 YSF u z ev rec 2 r immediate_tail_checked Mu Fr Stack Bank Packet Tail Flow).
- intros addr(Watch&_);rewrite(f_equal fst(eq_trans End Last):memory t=memory z), (Cells addr Watch).
rewrite Outside;[now rewrite Mem|right];change(w2n Yy)with scratchStart in Fit.
destruct Watch as[(off&Small& ->)|HiAddr];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Import QaY Q0A Q2y Q2L Qag QKE QCk.
Lemma Ydz2 {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->YaB s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->YaB t ev rec/\Yd9 s t ev rec.
Proof.
intros M Fr Low Gap Hp Hi Arg Size(Stack&Bank&Packet)Run Good;rewrite(YbVD s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YRs,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;split.
+exact(Y09(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Good).
+intros addr(W&_);exact(Ydyi _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Good addr W).
- pose proof(Y09(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Stack Bank Packet E Logic.I)as Lu.
pose proof(Ydyi _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Gap(conj Stack(conj Bank Packet))E Logic.I)as Before.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yh8 s u _ _ E);exact Arg).
assert(Ptr:FLOOKUP(globals u)(strlit "heap_ptr")=FLOOKUP(globals s)(strlit "heap_ptr")).
{ refine(Yap _(fun f=>bool_decide(f=strlit "charge_gas"))_(push_charge nbytes,s)(proj1 M)_ _ _ E);vm_compute;reflexivity. }
destruct(Ydz1 u t ev rec hp nbytes r(YI _ _ _ _ E M)Fr Low Gap(eq_trans Ptr Hp)Hi A Size Lu Run Good)as(Next&After);split;[exact Next|].
intros addr W;exact(eq_trans(After addr W)(Before addr(proj1 W))).
Qed.
Theorem Ydz3 {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaB s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YaB t ev rec/\Yd9 s t ev rec.
Proof.
intros Range O M Fr Low Gap Hp Hi Live Run Good;pose proof(YbtM b Range)as L.
unfold routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtP b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybti b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
destruct(Ydz2 en u ev rec hp _ result M Fr Low Gap Hp Hi A Size Live Body G)as(Next&Keep).
split;[exact(Yey u t ev rec End Next)|intros addr W;rewrite(f_equal fst End:memory t=memory u);exact(Keep addr W)].
Qed.
Theorem Ydz4 {F}(s t:state 64 F)ev rec hp b:YdAr b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->YaB t ev rec/\Yd9 s t ev rec.
Proof.
intros Test Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Test as[Imm|Static].
2:{ exact(conj(Ydyj s t ev rec _ 3 Static Fetch M Fr Gap Live Call)(Ydyq s t ev rec _ 3 Static Fetch M Fr Gap Live Call)). }
apply Bool.andb_true_iff in Imm as(A&B);apply N.leb_le in A,B.
set(en:=YaY s(n2w b)).
assert(Transfer:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaB z ev rec/\Yd9 s z ev rec).
{ intros z r Run Good;exact(Ydz3 b en z ev rec hp r(conj A B)eq_refl M Fr Low Gap Hp Hi Live Run Good). }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Transfer z _ Run Logic.I).
- destruct(Transfer z _ Run eq_refl)as(Lz&Before);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;split.
+apply(Yey u t ev rec(f_equal(@Yx _)End));exact(Y9G entry u ev rec err v Mz Fr Gap Lz Arg Body).
+intros addr Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u);exact(eq_trans(Ydyp entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body addr Watch)(Before addr Watch)).
Qed.
Lemma YcS {F}(s:state 64 F)ev rec:YaB s ev rec ->scratchStart<=w2n rec.
Proof.
intros((_&_&_&base&height&cap&fp&top&_&_&_&_&_&_&_&T&_&Low&Gap&_) & (b&c&top' &_&_&T' &Below&_) &_).
rewrite T in T';injection T' as<-;lia.
Qed.
End Qfb.
Module Q6B.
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
Import QN QT QU Qax QaP QhS Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qaf Qms QG.
Import Qhi Qgq Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl QdZ QoE Qjj Q0a QZO Q5o.
Import Qmp Qc5.
Import Qo9 Qbl Qez QaD Qo4 QwM.
Local Abbreviation optional_tail:=(YnA(Yh guestFn_get_account_optional)).
Local Abbreviation pre:=(Yh guestFn_get_pre_state_account_optional).
Import Qak QcQ QaN.
Local Abbreviation record_call:=(Call(Some(None,None))(strlit "record_pre_state_read")[Var Local(strlit "addr")]:prog 64).
Import QeP Qeg.
Local Abbreviation Ydz5:= (Yh guestFn_get_pre_tx_storage).
Definition Ycs:=match Ydz5 with DecCall _ _ _ _(Seq _(Seq _ q)) =>q|_=>Skip end.
Lemma Ydz6 {F}(s t:state 64 F)v:code s=Yi ->evaluate(Yh guestFn_stor_lookup,s)=(Some(panSem.Return v),t) ->Yl t=Yl s.
Proof.
intros C Run;set(p:=Yh guestFn_stor_lookup)in*.
refine(YNe p s(fun st=>st=Yl s)C(fun _=>false) (fun f=>bool_decide(f=strlit "htab_get"))_ ltac:(intros q H;discriminate H)p eq_refl s t _(reached_root _ _)Run I eq_refl).
intros f vs q ls rt H L entry finish r At E Initial;apply bool_decide_spec in H;subst f.
lookup_merge_table_body L(Yh guestFn_htab_get).
rewrite(YwX entry finish r(YJ _ _ C _ _ At)E);exact Initial.
Qed.
Theorem Ydz7 {F} root(start s t:state 64 F)addr val:reached root start Ydz5 s ->code s=Yi ->Ya s(strlit "addr")addr ->evaluate(Ydz5,s)=(Some(panSem.Return val),t) ->Yl t=Yl s \/exists en fin before last rv,reached root start(Yh guestFn_record_pre_state_read)en/\Yl en=Yl s/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_record_pre_state_read,en)=(Some(panSem.Return rv),fin) /\ Yl before=Yl fin/\Ya before(strlit "addr")addr/\ reached root start Ycs before/\evaluate(Ycs,before)=(Some(panSem.Return val),last) /\Yl t=Yl last.
Proof.
intros At C Key Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&p&ls&rt&v&mid&last&A&L&Get&Tail& ->).
destruct(Yzo _ _ _ _ _ _ _ _ _ _ At Run)as(vs1&b1&ls1&rt1&v1&mid1&last1&A1&L1&ReachEntry&Get1&Post&Tail1).
rewrite A in A1;injection A1 as<-;rewrite L in L1;injection L1 as<- <- <-;rewrite Get in Get1;injection Get1 as<- <-.
assert(D:FLOOKUP Yi(strlit "stor_lookup")=Some([(strlit "outer",One);(strlit "addr",One);(strlit "key",One)],(Yh guestFn_stor_lookup,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _ C D L)as ->.
lazymatch type of Get with evaluate(_,?st)=_=>pose proof(Ydz6 st mid v C Get)as Frame end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(after:=st)in*end.
assert(K:Ya after(strlit "addr")addr)by(unfold after,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Key).
change(evaluate(Seq(If(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0)))(panLang.Return(panLang.Load(Comb[One;One;One;One])(RField 1(Var Local(strlit "v")))))Skip)(Seq record_call Ycs),after)=(Some(panSem.Return val),last))in Tail.
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Tail;cbn[evaluate_body]in Tail.
destruct(eval after(Cmp NotEqual(RField 0(Var Local(strlit "v")))(Const(n2w 0))))as[[[w]| |]|]eqn:W;try discriminate Tail.
destruct(negb _)eqn:Zero in Tail.
- rewrite(evaluate_eqn(panLang.Return _))in Tail;cbn[evaluate_body]in Tail;destruct(eval after _)as[x|]in Tail;try discriminate Tail;destruct(_<=? 32)in Tail;try discriminate Tail;injection Tail as _<-;left;exact Frame.
- change(evaluate(Seq record_call Ycs,after)=(Some(panSem.Return val),last))in Tail.
destruct(YaE record_call _ _ _ _ eq_refl Tail)as(before&Mark&End).
assert(SeqVisit:reached root start(Seq record_call Ycs)after).
{ eapply reached_child;[exact Post|apply seq_right_run;rewrite evaluate_eqn;cbn[evaluate_body];rewrite W,Zero;reflexivity]. }
assert(Visit:reached root start Ycs before)by(eapply reached_child;[exact SeqVisit|apply seq_right_run;exact Mark]).
destruct(Ydi after before None _ _ Mark)as(pc&l&sh&rv&fin& (vs' &Args&Lookup&Tick) &Body&Exit&Loc).
assert(Enter:QJ.entry_call after(strlit "record_pre_state_read") [Var Local(strlit "addr")]pc l sh)by(exists vs';auto).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "record_pre_state_read")=Some([(strlit "addr",One)],(Yh guestFn_record_pre_state_read,One)))by(vm_compute;reflexivity).
assert(Ca:code after=Yi)by(change(code mid=Yi);rewrite(evaluate_code_invariant _ _ _ _ Get);exact C).
unfold lookup_code in Lookup;rewrite Ca,Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?en)=_=>right;exists en,fin,before,last,rv end.
split;[eapply reached_child;[eapply reached_child;[exact SeqVisit|apply seq_left_run]|eapply called_run;exact Enter]|].
split;[exact Frame|split;[reflexivity|split;[exact Body|split;[exact Exit|split;[unfold Ya;rewrite Loc;exact K|auto]]]]].
Qed.
End Q6B.
Module Qar6.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf.
Open Scope N_scope.
Import asm.
Import QO2 QG QPC Qof Qsu Q8C QbJ Qak Qcw Qav Qjs Qk5 Q6B.
Definition Ydz8:=Eval vm_compute in grow_preparation 18[strlit "ws_get_storage"].
Definition Ydz9 f:=negb(bool_decide(f=strlit "htab_set")) &&existsb(fun k=>bool_decide(f=k))Ydz8.
Definition YdzA:=excludes_site YGd Ydz9.
Definition YwA:=Yh guestFn_ws_storage_trie.
Definition YdzB(d:funname*(list(varname*shape)*(prog 64*shape))):=bool_decide(fst d=strlit "ws_storage_trie")||YaG YGd Ydz9 d.
Example closed_cache_call_check:forallb YdzB(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example cache_decl:FLOOKUP Yi(strlit "ws_storage_trie")=Some([(strlit "root",One)],(YwA,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma YdzC fs f ps b sh:FLOOKUP(FUPDATE_LIST FEMPTY fs)f=Some(ps,(b,sh)) ->forallb YdzB fs=true ->f<>strlit "ws_storage_trie" ->Ydz9 f=true ->YdzA b=true.
Proof.
intros L T N A;rewrite FLOOKUP_FUPDATE_LIST in L;destruct(ALOOKUP _ _)as[v|]eqn:V;[|discriminate L];injection L as ->.
apply ALOOKUP_In in V;apply List.in_rev in V;rewrite forallb_forall in T;specialize(T _ V).
unfold YdzB,YaG in T;cbn[fst snd]in T;rewrite A in T;destruct(bool_decide _)eqn:B;[apply bool_decide_spec in B;contradiction|exact T].
Qed.
Local Opaque guestAst.
Lemma YdzD {F}(s:state 64 F)f args b ls rt:code s=Yi ->QJ.entry_call s f args b ls rt ->Ydz9 f=true ->YdzA b=true \/b=YwA.
Proof.
intros C(vs&_&L&_)A;destruct(decide(f=strlit "ws_storage_trie"))as[->|N];[right;exact(Yak _ _ _ _ _ _ _ _ _ C cache_decl L)|left].
unfold lookup_code in L;rewrite C in L;destruct(FLOOKUP Yi f)as[[ps[q sh]]|]eqn:D;[|discriminate L];destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdzC _ _ _ _ _ D closed_cache_call_check N A).
Qed.
Lemma YdzE {F} p(s:state 64 F)q u:code s=Yi ->child_run p s q u ->YdzA p=true ->YdzA q=true \/q=YwA.
Proof.
intros C Step;destruct Step;unfold YdzA;cbn[excludes_site];intros Q;try solve[left;exact Q];apply andb_true_iff in Q as[_ Q];try solve[left;exact Q].
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;destruct(negb _);tauto.
- apply(YdzD _ _ _ _ _ _ C H);destruct kind as[[dst[[tag[k h]]|]]|];try exact Q;apply andb_true_iff in Q;tauto.
- apply(YdzD _ _ _ _ _ _ C H);apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
- apply andb_true_iff in Q;tauto.
Qed.
Theorem YdzF {F}(start s:state 64 F):code start=Yi ->reached Ycs start(Yh guestFn_htab_set)s ->exists en,reached Ycs start YwA en/\reached YwA en(Yh guestFn_htab_set)s.
Proof.
intros C R;assert(All:forall p u,reached Ycs start p u ->YdzA p=true \/exists en,reached Ycs start YwA en/\reached YwA en p u).
{ intros p u Site;induction Site;[left;reflexivity|].
destruct IHSite as[Safe|(en&At&Within)].
- destruct(YdzE _ _ _ _(YJ _ _ C _ _ Site)H Safe)as[S| ->];[left;exact S|right;eexists;split;[eapply reached_child;eassumption|apply reached_root]].
- right;exists en;split;[exact At|eapply reached_child;eassumption]. }
destruct(All _ _ R)as[Bad|Ok];[discriminate Bad|exact Ok].
Qed.
End Qar6.
Module Qar7.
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
Import Qj0 Qk5 Qdc QT QJ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Definition merge_helpers:=Eval vm_compute in grow_preparation 18[strlit "htab_union_into";strlit "htab_new";strlit "htab_get";strlit "htab_item";strlit "htab_set"].
Definition YdzG f:=existsb(fun k=>bool_decide(f=k))merge_helpers.
Definition YdzH:=match declaration_named(strlit "bouter")body with Some(Dec _ _ _ q)=>q|_=>Skip end.
End Qar7.
Module Q6t.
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
Import QN QT QU Qdc QhT Qaa QaD QaH Qt7 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition YdzI:=Op Sub[loc "n";Const(n2w 1)].
Definition YdzJ i:=Op Add[loc "p";Panop Mul[i;loc "esz"]].
Definition YdzK:=If(Cmp NotEqual(loc "i")YdzI) (copy_call(YdzJ(loc "i"))(YdzJ YdzI)(loc "esz"))Skip.
Definition YdzL:=Store(Op Add[loc "l";Const(n2w 8)])YdzI.
Definition YdzM:=Seq YdzK(Seq YdzL(panLang.Return(Const(n2w 0)))).
Lemma YdzN {F}(s t:state 64 F)data i n width:code s=Yi ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "esz")(n2w width) ->i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->evaluate(YdzK,s)=(None,t) ->locals t=locals s/\YdS s t(w2n data)(n*width).
Proof.
intros C P I W Less Pos Small Fit E.
unfold YdzK in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s(Cmp NotEqual(loc "i")YdzI))as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|rewrite(evaluate_eqn Skip)in E;injection E as<-;split;[reflexivity|intros a _;reflexivity]].
assert(D:eval s(YdzJ(loc "i"))=Some(ValWord(data+n2w(i*width))%w)).
{ unfold YdzJ;cbn[eval extra.OPT_MMAP loc];rewrite P,I,W.
change(Some(ValWord(data+((n2w i*n2w width)+n2w 0))%w)=Some(ValWord(data+n2w(i*width))%w));rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity. }
assert(End:(i+1)*width<=n*width)by(apply N.mul_le_mono_r;lia).
assert(Addr:w2n(data+n2w(i*width))%w=w2n data+i*width)by(apply Yo;nia).
destruct(copy_call_range s t(YdzJ(loc "i")) (YdzJ YdzI) (loc "esz")_ width C D W Small ltac:(rewrite Addr;nia)E)as(L&Writes).
split;[exact L|intros a[Before|After];apply Writes;rewrite Addr;[left|right];nia].
Qed.
Theorem YdzO {F}(s t:state 64 F)l data i n width ret:code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->i<n ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->evaluate(YdzM,s)=(Some(panSem.Return ret),t) ->forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L P I Nn W Less Pos Small Fit E a NotHeader Outside.
destruct(YaE YdzK _ s t ret eq_refl E)as(u&Move&Tail).
destruct(YdzN s u data i n width C P I W Less Pos Small Fit Move)as(Loc&Frame).
destruct(YaE YdzL _ u t ret eq_refl Tail)as(z&Store&Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
assert(A:eval u(Op Add[loc "l";Const(n2w 8)])=Some(ValWord(l+n2w 8)%w)).
{ cbn[eval extra.OPT_MMAP loc];rewrite Loc,L;reflexivity. }
assert(V:eval u YdzI=Some(ValWord(n2w n-n2w 1)%w)).
{ unfold YdzI;cbn[eval extra.OPT_MMAP loc];rewrite Loc,Nn;reflexivity. }
destruct(YbS u z _ _ _ _ A V Store)as(_&_&Other).
change(memory z a=memory s a);rewrite Other by exact NotHeader;exact(Frame a Outside).
Qed.
End Q6t.
Module Q5i.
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
Import QN QT QU Qdc Qa1 Qt7 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6t QcE QfC QaZ.
Definition YdzP:=Cmp Equal(panLang.Load One(YdzJ(loc "i")))(loc "idx").
Definition YNF:=Seq(If YdzP YdzM Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition remove_guard:=Cmp Less(loc "i")(loc "n").
Lemma YdzQ {F}(s t:state 64 F)r:evaluate(YdzM,s)=(r,t) ->match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold YdzM;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(YdzK,s))as[[z|]u]eqn:A.
- intros[= <- <-];pose proof(YiI YdzK eq_refl _ _ _ A)as E;destruct z;simpl in*;auto.
- rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(YdzL,u))as[[z|]v]eqn:B.
+intros[= <- <-];pose proof(YiI YdzL eq_refl _ _ _ B)as E;destruct z;simpl in*;auto.
+rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma YdzR {F}(s t:state 64 F)i r:Ya s(strlit "i")(n2w i) ->evaluate(YNF,s)=(r,t) ->match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s|Some(panSem.Return rv)=>evaluate(YdzM,s)=(Some(panSem.Return rv),t) |Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold YNF in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s YdzP)as[[[w]| | ]|]in E;try solve[injection E as<- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(YdzM,s))as[[res|]u]eqn:R in E;[|contradiction(YdzQ _ _ _ R)].
injection E as<- <-;pose proof(YdzQ _ _ _ R)as X;destruct res;cbn in*;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybh _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem YdzS {F}(l data:word 64)n width a:0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->forall i(s t:state 64 F)r,i<=n ->code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->evaluate(While remove_guard YNF,s)=(r,t) ->(r=None \/exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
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
destruct(evaluate(YNF,dec_clock s))as[[res|]u]eqn:Row in E;pose proof(YdzR(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
injection E as<- <-;eapply(YdzO(dec_clock s)u l data i n width);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply(IH C);try exact E;try exact G;unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Import QZ Qc8 QUo Qec.
Lemma YJ5 {F}(s:state 64 F)l off value v:Ya s(strlit "l")l ->Yj s l off=panSem.Word value ->eval s(Ykf(strlit "l")off)=Some v ->v=ValWord value.
Proof.
intros L H E;destruct(Yhi _ _ _ E)as(w& ->).
destruct(YMu s _ _ w E)as(p&P&Cell);unfold Ya in P;rewrite L in P;injection P as<-;congruence.
Qed.
Theorem YdzT {F}(s t:state 64 F)l data n width ret:code s=Yi ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Yj s l 0=panSem.Word data ->Yj s l 8=panSem.Word(n2w n) ->0<width ->width+32<dimword 64 ->w2n data+n*width<=dimword 64 ->evaluate(Yh guestFn_bal_list_remove_idx,s)=(Some(panSem.Return ret),t) ->forall a,a<>(l+n2w 8)%w ->(w2n a+8<=w2n data \/w2n data+n*width<=w2n a) ->memory t a=memory s a.
Proof.
intros C L W D Nn Pos Small Fit E a Head Away.
destruct(returned_decl _ _ _ _ _ _ _ E)as(count&u&Read&Tail& ->).
pose proof(YJ5 s l 8(n2w n)count L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w n))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YJ5 _ l 0 data p L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq(While remove_guard YNF)(panLang.Return(Const(n2w 0))),start)=(Some(panSem.Return ret),z))in Final.
assert(H:forall u r,evaluate(While remove_guard YNF,start)=(r,u) ->(r=None \/exists v,r=Some(panSem.Return v)) ->memory u a=memory s a).
{ intros q r Run Flow;apply(YdzS l data n width a Pos Small Fit Head Away 0 start q r ltac:(lia)C);try assumption;unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption. }
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard YNF,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;apply(H z _ R);right;eauto.
- pose proof(return_state _ _ _ _ Final)as ->;apply(H q _ R);auto.
Qed.
End Q5i.
Module QZP.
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
Import QN QT QU QZ QaH QaM Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQM QQ Qae Qad QhT Qbb QqB QaB QUf QaZ.
Theorem YdzU {F}(s t:state 64 F)l hp count width:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->width*count*2<dimword 64 ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w count) ->Ya s(strlit "n")(n2w count) ->Ya s(strlit "l")l ->evaluate(YdTx,s)=(None,t) ->Yj t l 0=panSem.Word hp/\Yj t l 16=panSem.Word(n2w(count*2)) /\ (forall key,FLOOKUP(locals t)key=FLOOKUP(locals s)key) /\w2n hp+width*count*2<=w2n Yy/\ forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) ->a<>(l+n2w 0)%w ->a<>(l+n2w 16)%w ->memory t a=memory s a.
Proof.
intros M Hp Limit Size Es Cap N L Run.
cbv[YdTx Yh guestFn_lst_push body]in Run.
lazymatch type of Run with evaluate(DecCall _ _ _[?e] ?tail,_)=_=>assert(A:eval s e=Some(ValWord(n2w(width*count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Es,Cap;change(Some(ValWord((((n2w width:word 64)*n2w count)*n2w 2)%w))=Some(ValWord(n2w(width*count*2))));now rewrite !word_mul_n2w);destruct(YcUo s t _ e tail _ hp M Hp Limit A Run)as(b&fin&Mb&Lb&Mem&H&Room&Hi&Tail&Mt&_&_&End)end.
rewrite w2n_n2w in Room;rewrite N.mod_small in Room by exact Size.
destruct(Ya1 _ _ _ _ Tail)as(u&Copy&Stores);destruct(Ya1 _ _ _ _ Stores)as(v&Put&SetCap).
assert(B:Ya b(strlit "np")hp/\Ya b(strlit "esz")(n2w width) /\Ya b(strlit "n")(n2w count) /\Ya b(strlit "cap")(n2w count) /\Ya b(strlit "l")l)by(unfold Ya;rewrite Lb,!FLOOKUP_UPDATE;auto).
destruct B as(Np&Esb&Nb&Cb&Lb').
lazymatch type of Copy with evaluate(Call _ _[?dst;?src;?len],_)=_=>assert(Len:eval b len=Some(ValWord(n2w(width*count))))by(cbn[eval extra.OPT_MMAP];rewrite Esb,Nb;change(Some(ValWord(((n2w width:word 64)*n2w count)%w))=Some(ValWord(n2w(width*count))));now rewrite word_mul_n2w);destruct(copy_call_range b u dst src len hp(width*count) (proj1 Mb)Np Len ltac:(change(w2n(Yac hp(n2w(width*count*2)))<=2952790016)in Hi;change(dimword 64)with 18446744073709551616;lia)ltac:(pose proof(w2n_lt Yy);lia)Copy)as(Loc&Keep)end.
assert(Lu:Ya u(strlit "l")l)by(unfold Ya;now rewrite Loc).
assert(Npu:Ya u(strlit "np")hp)by(unfold Ya;now rewrite Loc).
destruct(YbS u v _(Var Local(strlit "np"))_ hp(Ybh u _ l(n2w 0)Lu)Npu Put)as(_&Base&Other).
pose proof(proj1(Ybl _ _ _ _ Put))as Lv.
assert(Lv':Ya v(strlit "l")l)by(unfold Ya;now rewrite Lv,Loc).
assert(Cv:Ya v(strlit "cap")(n2w count))by(unfold Ya;now rewrite Lv,Loc).
lazymatch type of SetCap with evaluate(Store _ ?e,_)=_=>assert(Val:eval v e=Some(ValWord(n2w(count*2))))by(cbn[eval extra.OPT_MMAP];rewrite Cv;change(Some(ValWord(((n2w count:word 64)*n2w 2)%w))=Some(ValWord(n2w(count*2))));now rewrite word_mul_n2w);destruct(YbS _ _ _ _ _ _(Ybh v _ l(n2w 16)Lv')Val SetCap)as(_&NewCap&OtherCap)end.
split;[unfold Yj;rewrite Mt,OtherCap;[exact Base|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[unfold Yj;now rewrite Mt|]].
split.
- intro key;rewrite End;unfold YcU;cbn[locals set_locals];rewrite FLOOKUP_pan_res_var_thm,(proj1(Ybl _ _ _ _ SetCap)),Lv,Loc,Lb,FLOOKUP_UPDATE;repeat destruct(decide _);congruence.
- split;[lia|intros a Side NotBase NotCap;rewrite Mt,OtherCap,Other by assumption;rewrite Keep by exact Side;now rewrite Mem].
Qed.
End QZP.
Module QZ3.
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
Import QN QT QU Qam QZ Qa1 QaH QaM QmX Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb QqB QaD QZP.
Theorem YdzV {F}(s t:state 64 F)l hp count width rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->width*count*2<dimword 64 ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Yj s l 8=panSem.Word(n2w count) ->Yj s l 16=panSem.Word(n2w count) ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->rv=ValWord(hp+n2w count*n2w width)%w/\Yj t l 0=panSem.Word hp/\Yj t l 8=panSem.Word(n2w(count+1)) /\Yj t l 16=panSem.Word(n2w(count*2)) /\w2n hp+width*count*2<=w2n Yy/\ forall a,(w2n a+8<=w2n hp \/w2n hp+width*count<=w2n a) -> (forall i,List.In i[0;8;16] ->a<>(l+n2w i)%w) ->memory t a=memory s a.
Proof.
intros M H Lim Room List Size N Cap Run.
set(n:=n2w count:word 64)in*;set(esz:=n2w width:word 64)in*.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&B& ->).
pose proof(YtG s _ l 8 _ _ List N Read)as ->.
set(one:=set_var(strlit "n")(ValWord n)s)in*.
assert(L:Ya one(strlit "l")l)by(unfold one,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact List).
destruct(returned_decl _ _ _ _ _ _ _ B)as(v&last&ReadCap&SeqRun& ->).
pose proof(YtG one _ l 16 _ _ L Cap ReadCap)as ->.
lazymatch type of SeqRun with evaluate(_,?en)=_=>set(entry:=en)in SeqRun end.
assert(Bind:Ya entry(strlit "l")l/\Ya entry(strlit "n")n/\Ya entry(strlit "cap")n/\Ya entry(strlit "esz")esz).
{ unfold entry,one,Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;auto. }
destruct Bind as(Le&Ne&Ce&Se).
lazymatch type of SeqRun with evaluate(Seq ?p ?q,_)=_=>destruct(YaE p q _ _ _ eq_refl SeqRun)as(g&Guard&Tail)end.
rewrite evaluate_eqn in Guard;cbn[evaluate_body eval]in Guard;rewrite Ne,Ce in Guard;cbn[ValWord word_cmp]in Guard.
assert(Low:(n<+n)%w=false)by(rewrite word_lo_w2n,N.ltb_irrefl;reflexivity).
rewrite Low in Guard;cbn iota in Guard.
destruct(YdzU entry g l hp count width M H Lim Room Se Ce Ne Le Guard)as(Data&Cap' &Bindings&Span&Keep).
assert(Lg:Ya g(strlit "l")l/\Ya g(strlit "n")n/\Ya g(strlit "esz")esz)by(unfold Ya;rewrite !Bindings;auto).
destruct Lg as(Lg&Ng&Sg).
destruct(YcY _ _ _ _ _ _ Tail)as(u&Put&End).
destruct(YbS _ _ _ _ _ _(Ybh g _ l(n2w 8)Lg) (Ybh g _ n(n2w 1)Ng)Put)as(_&New&Other).
pose proof(proj1(Ybl _ _ _ _ Put))as Loc.
assert(Lu:Ya u(strlit "l")l/\Ya u(strlit "n")n/\Ya u(strlit "esz")esz)by(unfold Ya;rewrite Loc;auto).
destruct Lu as(Lu&Nu&Su).
assert(Du:Yj u l 0=panSem.Word hp).
{ unfold Yj;rewrite Other;[exact Data|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]. }
rewrite evaluate_eqn in End;cbn[evaluate_body]in End.
lazymatch type of End with context[eval u(Op Add[?a;?b])]=>set(addr:=a)in End;set(scale:=b)in End end.
assert(Bs:eval u scale=Some(ValWord(n*esz)%w)).
{ unfold scale;cbn[eval extra.OPT_MMAP];rewrite Nu,Su;reflexivity. }
cbn[eval extra.OPT_MMAP]in End;destruct(eval u addr)as[base|]eqn:R;[|discriminate End].
pose proof(YtG u _ l 0 _ _ Lu Du R)as ->.
rewrite Bs in End;cbn in End;rewrite(proj1 WORD_ADD_0)in End.
injection End as<- <-;split;[reflexivity|split;[exact Du|split]].
- change(memory u(l+n2w 8)%w=panSem.Word(n2w(count+1)));rewrite New;unfold n;now rewrite word_add_n2w.
- split;[change(memory u(l+n2w 16)%w=panSem.Word(n2w(count*2)));rewrite Other;[exact Cap'|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate]|split;[exact Span|]].
intros a Side Apart;change(memory u a=memory entry a);rewrite Other by(apply Apart;cbn;auto);apply Keep;[exact Side|apply Apart;cbn;auto|apply Apart;cbn;auto].
Qed.
End QZ3.
Module QuD.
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
Import QN QT QU Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qvs QQ Qae Qad Qbb QqB Qaa QZ3 QaP Qf4.
Definition outside_bytes(a ptr:word 64)(bytes:N):=w2n a+8<=w2n ptr \/w2n ptr+bytes<=w2n a.
Definition YCJ {F}(s:state 64 F)l data(hp:word 64)count cap width frame:=Ye4 s l data count cap/\count<=cap/\0<cap/\0<width/\w2n data+cap*width<=w2n Yy/\ forall a,cells frame a ->w2n a+8<=w2n hp/\outside_bytes a data(cap*width) /\forall off,List.In off[0;8;16] ->a<>(l+n2w off)%w.
Theorem YdzW {F}(s t:state 64 F)l data hp count cap width frame rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->YCJ s l data hp count cap width frame ->evaluate(Yh guestFn_lst_push,s)=(Some(panSem.Return rv),t) ->exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yy/\ forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Proof.
intros M H Limit L W((D&Nn&K) &Size&Cap&Width&Span&Apart)Run.
assert(Fit:cap<dimword 64/\width*cap*2<dimword 64).
{ change(w2n Yy)with 2952790016 in Span;change(dimword 64)with 18446744073709551616;nia. }
destruct(N.lt_ge_cases count cap)as[Spare|Full].
- assert(Lt:w2n(n2w count:word 64)<w2n(n2w cap:word 64))by(rewrite !w2n_n2w,!N.mod_small by lia;exact Spare).
destruct(YcMq s t l data(n2w count)(n2w cap)(n2w width)rv L W D Nn K Lt Run)as(-> &New&Keep).
exists(data+n2w count*n2w width)%w;split;[reflexivity|].
assert(R:count*width+width<=cap*width)by nia.
rewrite word_mul_n2w;assert(Index:w2n(data+n2w(count*width))%w=w2n data+count*width)by(apply Yo;pose proof(w2n_lt Yy);lia).
split;[rewrite Index;lia|intros a Own;destruct(Apart a Own)as(Old&Away&Head);split;[unfold outside_bytes in*;rewrite Index;lia|apply Keep,Head;cbn;auto]].
- assert(Eq:count=cap)by lia;subst cap.
destruct(YdzV s t l hp count width rv M H Limit(proj2 Fit)L W Nn K Run)as(-> &_&_&_&Room&Keep).
exists(hp+n2w count*n2w width)%w;split;[reflexivity|];rewrite word_mul_n2w.
assert(End:count*width+width<=width*count*2)by nia.
assert(Index:w2n(hp+n2w(count*width))%w=w2n hp+count*width)by(apply Yo;pose proof(w2n_lt Yy);nia).
split;[rewrite Index;nia|intros a Own;destruct(Apart a Own)as(Old&Away&Head);split;[left;rewrite Index;lia|apply Keep;[left;exact Old|exact Head]]].
Qed.
End QuD.
Module Q9B.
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
Import QN QT QU Qdc Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Q6t QfC Q5i Qab.
Definition YdzX:=panLang.Return(YdzJ(loc "i")).
Definition YdzY:=Seq(If YdzP YdzX Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Definition YBK:=While remove_guard YdzY.
Lemma YdzZ {F}(s t:state 64 F)data i width r:Ya s(strlit "i")(n2w i) ->Ya s(strlit "p")data ->Ya s(strlit "esz")(n2w width) ->evaluate(YdzY,s)=(r,t) ->match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s|Some(panSem.Return rv)=>rv=ValWord(data+n2w(i*width))%w|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id P W E;unfold YdzY in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s YdzP)as[[[test]| | ]|]in E;try solve[injection E as<- <-;exact I].
destruct(negb _)in E.
- unfold YdzX in E;rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body YdzJ loc eval extra.OPT_MMAP]in E;rewrite P,Id,W in E.
injection E as<- <-;change(ValWord(data+((n2w i*n2w width)+n2w 0))%w=ValWord(data+n2w(i*width))%w);rewrite(proj1 WORD_ADD_0),word_mul_n2w;reflexivity.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybh _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem Ydza {F}data n width i(s t:state 64 F)rv:i<=n ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "esz")(n2w width) ->evaluate(YBK,s)=(Some(panSem.Return rv),t) ->exists j,j<n/\rv=ValWord(data+n2w(j*width))%w.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->Le P Id Nn W E.
unfold YBK in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]eqn:Guard in E;try discriminate E.
destruct(negb _)eqn:On in E;[|discriminate E].
assert(Lt:i<n).
{ destruct(N.eq_dec i n)as[->|Ne];[|lia];cbn[remove_guard loc eval]in Guard;rewrite Id,Nn in Guard.
cbn[ValWord word_cmp]in Guard;rewrite word_lt_Zs,Z.ltb_irrefl in Guard;injection Guard as<-;discriminate On. }
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(YdzY,dec_clock s))as[[res|]u]eqn:Row in E;pose proof(YdzZ(dec_clock s)u data i width _ Id P W Row)as Case.
- destruct res;try discriminate E;try contradiction;injection E as<- <-;exists i;auto.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Q9B.
Module Qar8.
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
Import QN QT QU Qdc QaM QaH Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC Qab QuD Qam QaP QQ Qad Qae QaH Qax.
Definition Ydzb:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";loc "esz"] (Seq(Store(loc "e")(loc "idx"))(panLang.Return(loc "e"))).
Lemma Ydzc {F}(s t:state 64 F)l data hp count cap width frame idx rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->YCJ s l data hp count cap width frame ->evaluate(Ydzb,s)=(Some(panSem.Return rv),t) ->exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yy/\forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Proof.
intros M H High L W Id Layout E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&body&ls&rt&slot&z&last&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L,W in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(entry:=en)in*end.
assert(En:YCJ entry l data hp count cap width frame)by exact Layout.
destruct(YdzW entry z l data hp count cap width frame slot M H High eq_refl eq_refl En Call)as(ptr& -> &End&Keep).
destruct(YcY _ _ _ _ _ _ Tail)as(u&Put&Back).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(S:Ya writer(strlit "e")ptr)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
destruct(YbS writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_&_&Cells).
pose proof(proj1(Ybl _ _ _ _ Put))as LU.
rewrite evaluate_eqn in Back;cbn[evaluate_body loc eval]in Back;rewrite LU,S in Back;injection Back as<- <-.
exists ptr;split;[reflexivity|split;[exact End|]].
intros a Owned;destruct(Keep a Owned)as(Away&Before);split;[exact Away|change(memory u a=memory s a);rewrite Cells;[exact Before|]].
intros ->;destruct Layout as(_&_&_&Pos&_);unfold outside_bytes in Away;lia.
Qed.
End Qar8.
Module Q4g.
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
Import QN QT QU Qaa Qa1 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC QaO Qab QrI QuD Q9B QZ QmX QaP Qf4 QQ Qad Qae Qar8.
Theorem Ydzd {F}(s t:state 64 F)l data hp count cap width frame idx rv:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "idx")idx ->YCJ s l data hp count cap width frame ->evaluate(Yh guestFn_lst_upsert_idx,s)=(Some(panSem.Return rv),t) ->exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yy/\forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Proof.
intros M H High L W Id Layout Run;pose proof Layout as((D&Nn&K) &Count&Cap&Width&Span&Apart).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&Tail& ->).
pose proof(YtG s _ l 8 _ _ L Nn Read)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(p&v&ReadP&Rest& ->).
assert(L1:Ya(set_var(strlit "n")(ValWord(n2w count))s)(strlit "l")l)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact L).
pose proof(YtG _ _ l 0 _ _ L1 D ReadP)as ->.
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(i&z&ReadI&Final& ->);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(start:=st)in*end.
change(evaluate(Seq YBK Ydzb,start)=(Some(panSem.Return rv),z))in Final.
assert(At:Ya start(strlit "p")data/\Ya start(strlit "i")(n2w 0) /\Ya start(strlit "n")(n2w count) /\Ya start(strlit "esz")(n2w width) /\Ya start(strlit "l")l/\Ya start(strlit "idx")idx).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto 8. }
destruct At as(P&J&N&Sz&Ll&Ix).
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(YBK,start))as[[res|]q]eqn:R in Final.
- injection Final as -> ->.
destruct(Ydza data count width 0 start z rv ltac:(lia)P J N Sz R)as(j&Lt& ->).
pose proof(YF5 YBK eq_refl start z _(proj1 M)R)as Fr.
assert(End:j*width+width<=cap*width)by nia.
assert(Addr:w2n(data+n2w(j*width))%w=w2n data+j*width)by(apply Yo;pose proof(w2n_lt Yy);lia).
exists(data+n2w(j*width))%w;split;[reflexivity|split;[rewrite Addr;lia|]].
intros a A;destruct(Apart a A)as(_&Away&_);split;[unfold outside_bytes in*;rewrite Addr;lia|exact(f_equal(fun x=>memory x a)Fr)].
- pose proof(YF5 YBK eq_refl start q _(proj1 M)R)as Fr.
assert(Mem:memory q=memory s)by exact(f_equal(@memory 64 F)Fr).
assert(G:globals q=globals s)by exact(f_equal(@globals 64 F)Fr).
assert(Lq:Ya q(strlit "l")l)by(unfold Ya;rewrite(Ybf(strlit "l")YBK eq_refl _ _ _ R Logic.I);exact Ll).
assert(Wq:Ya q(strlit "esz")(n2w width))by(unfold Ya;rewrite(Ybf(strlit "esz")YBK eq_refl _ _ _ R Logic.I);exact Sz).
assert(Iq:Ya q(strlit "idx")idx)by(unfold Ya;rewrite(Ybf(strlit "idx")YBK eq_refl _ _ _ R Logic.I);exact Ix).
assert(Hq:Yn q hp)by(unfold Yn;rewrite G;exact H).
assert(Aq:YCJ q l data hp count cap width frame)by(unfold YCJ,Ye4,Yj;rewrite Mem;exact Layout).
destruct(Ydzc q z l data hp count cap width frame idx rv(YI _ _ _ _ R M)Hq High Lq Wq Iq Aq Final)as(ptr&V&End&Keep).
exists ptr;split;[exact V|split;[exact End|]];intros a Own;destruct(Keep a Own)as(SlotAway&E);split;[exact SlotAway|change(memory z a=memory s a);now rewrite E,Mem].
Qed.
End Q4g.
Module Q8E.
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
Import QN QT QU Qdc QhT Qaa Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC QaZ Qab QaP QJ QaHo.
Definition Ydze:=Yc3b(strlit "st_le64")(loc "kb")(Var Global(strlit "bal_index")).
Definition Ydzf src off len:=copy_call(increment(strlit "kb")(n2w off))(Var Local src)(Const(n2w len)).
Definition YBw p:=p=Ydze \/p=Ydzf(strlit "addr")8 20 \/p=Ydzf(strlit "key")28 32.
Lemma YMe {F}(s t:state 64 F)buf p:YBw p ->code s=Yi ->Ya s(strlit "kb")buf ->w2n buf+64<=dimword 64 ->evaluate(p,s)=(None,t) ->locals t=locals s/\YdS s t(w2n buf)64.
Proof.
intros Piece C K Fit Run.
assert(Part:forall src off len,0<len ->off+len<=64 ->evaluate(Ydzf src off len,s)=(None,t) ->locals t=locals s/\YdS s t(w2n buf)64).
{ intros src off len Pos Room E;assert(A:w2n(buf+n2w off)%w=w2n buf+off)by(apply Yo;lia).
destruct(QhT.copy_call_range s t _(Var Local src) (Const(n2w len))_ len C(Ybh s _ _(n2w off)K)eq_refl ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(rewrite A;lia)E)as(L&W).
split;[exact L|intros a Away;apply W;rewrite A;lia]. }
destruct Piece as[->|[->| ->]];[|apply(Part _ 8 20 ltac:(lia)ltac:(lia)Run)|apply(Part _ 28 32 ltac:(lia)ltac:(lia)Run)].
assert(Fn:FLOOKUP Yi(strlit "st_le64")=Some([(strlit "p",One);(strlit "v",One)],(Yh guestFn_st_le64,One)))by(vm_compute;reflexivity).
destruct(Yc3d _ _ _ _ _ Fn ltac:(discriminate)Yc3g F s t(loc "kb")_ buf C K ltac:(lia)Run)as(L&W).
split;[exact L|intros a Away;apply W;lia].
Qed.
End Q8E.
Module Qar9.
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
Import QN QT QU Qdc QhT Qaa Qaz Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC QaZ Qab QaP QQ QJ Qdx QdA Qbz Qad1.
Definition Ydzg off:exp 64:=match off with 0=>loc "rec"|_=>increment(strlit "rec")(n2w off)end.
Lemma Ydzh {F}(s:state 64 F)rec off:Ya s(strlit "rec")rec ->eval s(Ydzg off)=Some(ValWord(rec+n2w off)%w).
Proof. intros R;destruct off;[rewrite(proj1 WORD_ADD_0);exact R|apply Ybh;exact R]. Qed.
Lemma Ydzi {F}(s t:state 64 F)rec width off value a:mapped s ->Ya s(strlit "rec")rec ->off<width ->w2n rec+width<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(Store(Ydzg off)value,s)=(None,t) ->memory t a=memory s a.
Proof.
intros M R Off Fit Old Put.
eapply(YsW s t _ _ _(w2n rec)M(Ydzh s rec off R));[rewrite Yo by lia;lia|exact Put|lia].
Qed.
Lemma Ydzj {F}(s t:state 64 F)rec src a:code s=Yi ->Ya s(strlit "rec")rec ->w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32)),s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E;assert(A:w2n(rec+n2w 48)%w=w2n rec+48)by(apply Yo;lia).
destruct(QhT.copy_call_range s t _ src(Const(n2w 32))_ 32 C(Ybh s _ _(n2w 48)R)eq_refl ltac:(vm_compute;reflexivity)ltac:(rewrite A;lia)E)as(_&W).
apply W;left;rewrite A;lia.
Qed.
Definition Ydzk:prog 64:=Call(Some(None,None))(strlit "memzero")[loc "rec";Const(n2w 80)].
Lemma Ydzl {F}(s t:state 64 F)rec a:code s=Yi ->Ya s(strlit "rec")rec ->w2n rec+80<=dimword 64 ->w2n a+8<=w2n rec ->evaluate(Ydzk,s)=(None,t) ->memory t a=memory s a.
Proof.
intros C R Fit Old E.
destruct(YbM _ _ _ _ _ E Logic.I)as(vs&b&ls&rt&val&u&Args&Look&Run&_& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite R in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C,YYs in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in*end.
pose proof(YdA4 entry rec 80 a eq_refl eq_refl ltac:(vm_compute;reflexivity)Fit(or_introl Old))as Sep.
exact(YhB(Yh guestFn_memzero)entry a C Sep(_,entry) (reached_root _ _)eq_refl _ _ Run).
Qed.
End Qar9.
Module QarA.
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
Import QN QT QU QhT QaD Qt7 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcE QfC QaZ Qab QaP QQ QJ Qaf QaO Qar9 QQ2 Qbl Qac.
Section Fill.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf rec:word 64)(width:N).
Hypothesis M:mapped start.
Hypothesis Key:w2n buf+64<=w2n a.
Hypothesis Old:w2n a+8<=w2n rec.
Hypothesis Fit:w2n rec+width<=dimword 64.
Hypothesis Setter:forall(vs:list(panSem.v 64))body ls rt en u val,lookup_code Yi(strlit "htab_set")vs=Some(body,(ls,rt)) ->reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Definition Ydzm p:=forall(s t:state 64 F),reached root start p s ->Ya s(strlit "kb")buf ->Ya s(strlit "rec")rec ->evaluate(p,s)=(None,t) ->memory t a=memory s a.
Lemma Ydzn off value:off<width ->Ydzm(Store(Ydzg off)value).
Proof. intros Off s t At K R E;exact(Ydzi s t rec width off value a(path_mapped _ _ _ _ M At)R Off Fit Old E). Qed.
Lemma Ydzo src:80<=width ->Ydzm(copy_call(increment(strlit "rec")(n2w 48))src(Const(n2w 32))).
Proof. intros Size s t At K R E;apply(Ydzj s t rec src a(YJ _ _(proj1 M)_ _ At)R ltac:(lia)Old E). Qed.
Lemma Ydzp:80<=width ->Ydzm Ydzk.
Proof. intros Size s t At K R E;exact(Ydzl s t rec a(YJ _ _(proj1 M)_ _ At)R ltac:(lia)Old E). Qed.
Lemma Ydzq args:Ydzm(Call(Some(None,None))(strlit "htab_set")args).
Proof.
intros s t At K R E;destruct(Ydi s t None _ _ E)as(b&ls&rt&val&u&Entry&Run&End&Loc).
assert(Enter:reached root start b(set_locals ls(dec_clock s)))by(eapply reached_child;[exact At|eapply called_run;exact Entry]).
destruct Entry as(vs&A&Look&Tick);rewrite(YJ _ _(proj1 M)_ _ At)in Look.
exact(eq_trans(f_equal(fun x=>memory x a)End)(Setter vs b ls rt _ u val Look Enter Run)).
Qed.
Lemma Ydzr p q:framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->Ydzm p ->Ydzm q ->Ydzm(Seq p q).
Proof.
intros Fk Fr P Q s t At K R E;destruct(Ya1 _ _ _ _ E)as(u&A&B).
pose proof(P _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K R A)as First.
rewrite<-First;apply(Q _ _(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A)));[unfold Ya;rewrite(Ybf _ _ Fk _ _ _ A Logic.I)|unfold Ya;rewrite(Ybf _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma Ydzs g p:Ydzm p ->Ydzm(If g p Skip).
Proof.
intros P s t At K R E;destruct(YbMT _ _ _ _ _ _ _ At E)as[(Sub&A)|(_&SkipE)];[exact(P _ _ Sub K R A)|rewrite evaluate_eqn in SkipE;now injection SkipE as<-].
Qed.
Definition Ydzt p:=forall(s t:state 64 F)rv,reached root start p s ->Ya s(strlit "kb")buf ->Ya s(strlit "rec")rec ->evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
Lemma Ydzu p q:falls_through p=true ->framed(strlit "kb")p=true ->framed(strlit "rec")p=true ->Ydzm p ->Ydzt q ->Ydzt(Seq p q).
Proof.
intros Fall Fk Fr P Q s t rv At K R E;destruct(YaE _ _ _ _ _ Fall E)as(u&A&B).
pose proof(P _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))K R A)as First.
rewrite<-First;apply(Q _ _ rv(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ A)));[unfold Ya;rewrite(Ybf _ _ Fk _ _ _ A Logic.I)|unfold Ya;rewrite(Ybf _ _ Fr _ _ _ A Logic.I)|];assumption.
Qed.
Lemma Ydzv e:Ydzt(panLang.Return e).
Proof. intros s t rv At K R E;now rewrite(return_state _ _ _ _ E). Qed.
End Fill.
Definition Ydzw(p:prog 64):=match p with|Dec _ _ _(Seq _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q))))))=>q|Dec _ _ _(Seq _(Seq _(Seq _(DecCall _ _ _ _(Seq _(DecCall _ _ _ _(DecCall _ _ _ _ q)))))))=>q|_=>Skip end.
Definition Ydzx(storage:bool):=Ydzw(Yh(if storage then guestFn_idx_start_storage else guestFn_idx_start_account)).
Definition Ydzy(storage:bool):N:=if storage then 32 else 80.
End QarA.
Module Qew.
Import Base Classical.
Import finite_map alist.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import QeZ Qc4 Qbt Qgs QiY.
Import lemmas.
Import panProps.
Import Parameters.
Open Scope N_scope.
Import Qag QaY7 QaP.
Local Opaque guestAst Yi Ybe.
Import QqQ Qag Qc4.
Definition Ybt:=strlit "bal_key_buf".
Definition YhK:=fun f=>YnT f&&negb(bool_decide(f=strlit "bal_init")).
Example builder_key_checks:forallb(Qag.entry_ok Ybt YhK)(functions guestAst)=true/\ keeps_key Ybt YhK(Seq Skip Ylm)=true/\ YDZ(Seq Skip Ylm)=true/\ keeps_key Ybt YhK Ybe=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Import Qgq.
End Qew.
Module Qzv.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC Qab QaP QQ Qad Qae QJ QarA Qeg.
Definition index_pre_reader f:=List.In f[strlit "htab_get";strlit "get_pre_tx_account";strlit "get_pre_tx_storage"].
Definition YhT storage:=DecCall(strlit "rec")One(strlit "alloc")[Const(n2w(Ydzy storage))](Ydzx storage).
Section Index.
Context {F:Type}(root:prog 64)(start:state 64 F)(a buf:word 64).
Hypothesis M:mapped start.
Hypothesis Low:w2n buf+64<=w2n a.
Hypothesis Writers:forall f(vs:list(panSem.v 64))body ls rt en u val, (index_pre_reader f \/f=strlit "htab_set") ->lookup_code Yi f vs=Some(body,(ls,rt)) ->reached root start body en ->evaluate(body,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
Hypothesis Floor:forall storage u,reached root start(YhT storage)u ->exists hp,Yn u hp/\w2n a+8<=w2n hp<=w2n Yy.
Definition Ydzz p:=forall(s t:state 64 F)rv,reached root start p s ->Ya s(strlit "kb")buf ->evaluate(p,s)=(Some(panSem.Return rv),t) ->memory t a=memory s a.
End Index.
End Qzv.
Module QbW.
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
Import asm.
Import QO2 QPC Qof Qaq Qsu Q8C QbJ Qcw Qav Qk5 QcB Qjs QU.
Import extra.
Import Qzv Qeg.
Definition Yaf(storage:bool):=if storage then strlit "bal_idx_stor" else strlit "bal_idx_accts".
Definition Ye00:=Eval vm_compute in grow_preparation 18[strlit "alloc";strlit "memzero";strlit "memcpy";strlit "st_le64";strlit "htab_set"].
Definition YO4 f:=existsb(fun k=>bool_decide(f=k))Ye00.
Definition Ye01 storage(args:list(exp 64)):=match args with Var Global k::_=>bool_decide(k=Yaf storage)|_=>false end.
Definition Ye02 storage(p:prog 64):=match p with panLang.Call _ f args|DecCall _ _ f args _=>YJj f&&negb(Ye01 storage args)|_=>false end.
Example builder_fill_targets storage:forallb(YaG(Ye02 storage)YO4)(functions guestAst)=true/\ excludes_site(Ye02 storage)YO4(YhT storage)=true.
Proof. destruct storage;vm_compute;split;reflexivity. Qed.
Theorem Ye03 {F}storage(s en:state 64 F):code s=Yi ->reached(YhT storage)s(Yh guestFn_htab_set)en ->exists tab key value,FLOOKUP(globals en)(Yaf storage)=Some(ValWord tab) /\ Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")value.
Proof.
intros C At;destruct setter_incoming_checked as(Decl&Parent).
destruct(Ygd YGd(fun _=>false)YJj Decl Parent(YhT storage)s en(Yh guestFn_htab_set)C ltac:(destruct storage;reflexivity)ltac:(destruct storage;reflexivity)At eq_refl)as(site&caller&Site&_& [Bad|(fn&args&ls&rt&Name&Here& (vals&Args&Look&Tick) & ->)]);[discriminate|].
unfold YJj in Name;apply bool_decide_spec in Name;subst fn.
destruct(builder_fill_targets storage)as(Safe&Root).
pose proof(YaS _ _ Safe _ _ _ _ C Root Site)as Ok.
assert(Arg:Ye01 storage args=true).
{ destruct site;cbn[YN]in Here;try contradiction;destruct Here as[-> ->];cbn[Ye02 YJj]in Ok;apply Bool.negb_false_iff;exact Ok. }
rewrite(YJ _ _ C _ _ Site)in Look.
destruct(Y2p _ _ _ Look)as(tab&key&value& -> &T&K&V).
exists tab,key,value;split;[|auto].
destruct args as[|e es];[discriminate Arg|];destruct e;try discriminate Arg;destruct v;try discriminate Arg.
cbn[Ye01]in Arg;apply bool_decide_spec in Arg;subst.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller _)eqn:E;[|discriminate Args];destruct(extra.OPT_MMAP _ _)in Args;[injection Args as ->_|discriminate Args];exact E.
Qed.
End QbW.
Module QrL.
Import QaI Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa QgU Qag QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qfp Qfx.
Import QaI Qbn Qhj Qao Qqh Qd3 Qcc QbL Qbs Qag QaG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ Qag ProtectedGlobal.
Import Qds QbL Qhj Qmd QbW.
Definition Yi7:=YmO++[strlit "bal_accounts";Yaf false].
Definition YSe:=Yd8U++Yi7.
Local Opaque dispatcher evaluate Yi.
Lemma Yup {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->YE s ev ->YH ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(Ynl,s)=(Some(panSem.Return rv),t) -> (forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a<scratchStart ->memory t a=memory s a.
Proof.
intros M Empty Ev Fr Cur Low Gap Err Run;split.
- intros k Member;set(helpers:=fun f=>bool_decide(f=strlit "refill_frame_state_gas") ||bool_decide(f=strlit "frame_halt")).
refine(Yap k helpers _(Ynl,s)(proj1 M)_ _ _ Run);destruct Member as[<-|[<-|[<-|[<-|[<-|[]]]]]];vm_compute;reflexivity.
- intros a Bound;assert(Cells:Yd4 ev)by(apply Ylw;rewrite<-(proj2 M);apply(Ycm s ev _ M Fr);[lia|reflexivity|lia|reflexivity]).
assert(Away:Ye3 ev rec a).
{ destruct Fr as(Lo&Top&_);split.
- intros i In E;assert(I:i<=192)by(destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(proj1 Cells);lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite Yo in E by(pose proof(w2n_lt ev);lia);lia. }
exact(proj2(proj2(Ycym s t ev rec err rv a(memory s a)M Empty(conj Ev(conj Cur eq_refl))Gap Cells Away Err Run))).
Qed.
End QrL.
Module QKH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qcd Qa2 Qbz Qbd QaP Qao QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QmE Qbs QQ ProtectedGlobal.
Import Qe0 QlD Qmn QmB Qi0 Qfd QfK Qak QbD Qaq QaU Qac QeR Qmd Qbm Qaj Ql2 QmR Qef QkO.
Local Opaque Yi guestAst evaluate dispatcher.
Import QrL QDG QgT Qcp Qbz Qef ProtectedGlobal.
Example checked_stack_catalog_keys:forallb(fun k=>forallb(preserves_key k 7)Y5c)YSe=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye04 {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YE s ev ->Yg1 s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Stack Width Run Flow.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros addr Small;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run addr);[left;lia|apply YqX;try exact Fr;lia].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(Yd8a s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run addr Small).
*destruct(YbUb s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Ye05 {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YE s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros M Fr Ev Run Flow;destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- destruct(YDF s ev 16 M Fr Ev ltac:(lia)eq_refl)as(sp&Sp).
destruct(YFC s t ev sp rv Ev Sp Run)as(_&_&Words).
intros a Low;apply Words;exact(YqX ev 16 a Fr ltac:(lia)ltac:(lia)).
- pose proof(YQF s t tag exn(proj1 M)Run)as Eq;intros;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
Lemma Ye06 {F}(s t:state 64 F)f args p ls rt ev r:Ydx Yd38 f=true ->mapped s ->YE s ev ->YH ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Name M Ev Fr Enter Run;set(en:=set_locals ls(dec_clock s))in*.
destruct mark_slot_programs as(Calls&Globals).
pose proof Enter as(vs&A&L&_);rewrite(proj1 M)in L.
pose proof(Yw9 _ _ Calls f vs p ls rt Name L)as Check.
intros a Low;assert(Away:forall i,List.In i Y7U ->a<>(ev+n2w i)%w).
{ intros i[<-|[<-|[<-|[<-|[]]]]];apply YqX;try exact Fr;lia. }
pose proof(YCR p en ev _ _ a(proj1 M)Ev(YzP _ _ Globals) (Yw9 _ _ Calls)Check Away)as Safe.
exact(YhB p en a(proj1 M)Safe(p,en)(reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run).
Qed.
Definition Ye07 {F}(origin:state 64 F)ev rec(s:state 64 F):=Ya6 s ev rec/\(forall k,List.In k YSe ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\ forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma YEu {F} root(start origin:state 64 F)ev rec:mapped start ->YH ev ->forall site f args,YcP f=true ->YN site f args ->YcQ root start(Ye07 origin ev rec)site f args.
Proof.
intros M Fr.
intros site f args Check Here x p ls rt o z Visit((Ex&Cur&Empty&St) &Kx&Wx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(KeysZ:forall k,List.In k YSe ->FLOOKUP(globals z)k=FLOOKUP(globals x)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))checked_stack_catalog_keys k In)as Ks.
exact(YbL k 7 f((proj1(forallb_forall _ _))Ks f(YCi f Check))vs p ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Khandler:forall k,List.In k Yd8U ->FLOOKUP(globals z)k=FLOOKUP(globals x)k)by(intros k I;exact(KeysZ k(in_or_app _ _ _(or_introl I)))).
split.
{ split;[unfold YE;rewrite Khandler by(cbn;auto);exact Ex|split;[rewrite Khandler by(cbn;auto);exact Cur|split]].
- destruct Empty as(w&W);exists w;rewrite Khandler by(cbn;auto);exact W.
- unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+exact(Yd8o x z f args p ls rt ev o Slot Mx Ex St Enter Body).
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Yd8n(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Body Good).
+apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width);exact(Yd8m(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good). }
split;[intros k I;exact(eq_trans(KeysZ k I)(Kx k I))|].
intros a Small;rewrite<-(Wx a Small).
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
- exact(Ye06 x z f args p ls rt ev o Slot Mx Ex Fr Enter Body a Small).
- apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(vv&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
exact(Ye05(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good a Small).
- apply bool_decide_spec in Push;subst f;destruct(YEa x args p ls rt(proj1 Mx)Enter)as(-> &Width).
exact(Ye04(set_locals ls(dec_clock x))z ev o Mx Fr Ex St Width Body Good a Small).
Qed.
Theorem Yt1 {F} stmt(s t:state 64 F)ev rec fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->Ya6 s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->Ya6 t ev rec/\(forall k,List.In k YSe ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Static M Fr Live Run Flow.
set(P:=fun x:state 64 F=>Ya6 x ev rec/\(forall k,List.In k YSe ->FLOOKUP(globals x)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=scratchStart ->memory x a=memory s a).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y).
{ intros x y Eq D B(St&K&W);split;[exact(YiC x y ev rec Eq St)|split].
- intros key I;rewrite(f_equal snd Eq:globals y=globals x);exact(K key I).
- intros a L;rewrite(f_equal fst Eq:memory y=memory x);exact(W a L). }
refine(Yu9 stmt s P Transport _(YpQ stmt s P Transport YcP _ M fuel)M stmt Static s r t(reached_root _ _) (conj Live(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Flow).
exact(YEu stmt s s ev rec M Fr).
Qed.
End QKH.
Module QLw.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QdO QZ Qaa.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QdO QlW QjF QaM Qbb.
Import asm.
Import lemmas.
Import Qad4 QaNY Qa1 Qbc Qc2 Qbn.
  Theorem Ye08 {F}(s t:state 64 F)ev i j sp base(cap:word 64)rv:mapped s ->YH ev ->YE s ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->Yj s ev 8=panSem.Word base ->w2n base+32*w2n cap<=w2n ev ->w2n sp<=w2n cap ->w2n i<w2n sp ->w2n j<w2n sp ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->globals t=globals s/\forall a,Ymu(w2n base)(32*w2n cap)a ->memory t a=memory s a.
Proof.
intros M Fr Ev I J Height Ptr Gap Size Li Lj Run.
assert(Rd:forall k v,List.In k[8;16] ->Yj s ev k=panSem.Word v ->eval s(Ybb(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(Ye1 s ev k v Ev);[apply(Ycm s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Ybb(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Ybb(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ybb(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdAe(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaT).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaT]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdAg s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdAf base sp i);set(pb:=YdAf base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdAe(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdAg s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcRk _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcRk _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcY _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(YcY _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Band:forall k:word 64,w2n k<w2n sp ->w2n base<=w2n(YdAf base sp k) /\w2n(YdAf base sp k)+32<=w2n base+32*w2n cap).
{ intros k K;unfold YdAf;rewrite Yo by(pose proof(w2n_lt ev);lia);lia. }
destruct(Band i Li)as(LoA&HiA);destruct(Band j Lj)as(LoB&HiB);fold pa in LoA,HiA;fold pb in LoB,HiB.
destruct(YM8 _ _ s6 u None pa 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v H;rewrite VB in H;injection H as<-;lia)WriteA)as(Gu&Ku).
destruct(Ybl _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
destruct(YM8 _ _ u z None pb 32 B ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v H;rewrite VA in H;injection H as<-;lia)WriteB)as(Gz&Kz).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
split;[exact(eq_trans Gz Gu)|intros a Out;change(memory z a=memory s a)].
rewrite Kz,Ku;[reflexivity|unfold Ymu in*;lia..].
Qed.
End QLw.
Module QSa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao QZ Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QZ Qfd QfK QaU QeR Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import QlN QeR QKE QaY Qc2 Qbn.
Import asm.
Import lemmas.
Import QTJ Qad5 Qcp.
Section SwapInvariant.
Context {F:Type} (ev rec:word 64)(P:state 64 F->Prop).
Hypothesis data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis stack:forall s,P s ->Ya6 s ev rec.
Hypothesis phrase:forall stmt s t fuel r,Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaZ r ->P t.
Hypothesis positions:forall s t i j sp rv,mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P s ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->P t.
Lemma Ye09(s t:state 64 F)item sp r:mapped s ->YH ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->P s ->evaluate(swap_call,s)=(r,t) ->YaZ r ->P t.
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
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem Ye0A(s t:state 64 F)item r:mapped s ->YH ev ->Ya s(strlit "item")item ->P s ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(phrase _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YI _ _ _ _ Charge M)as Mx.
pose proof(stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yh8 _ _ _ _ Charge);exact Item).
assert(H:eval x(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye1 x ev _ _ V);[apply(Ycm x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ybb(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(data x(empty_locals x)eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Ye09 x u item sp _ Mx Fr It Height Test Lx Swap Flow).
*pose proof(Ye09 x u item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(phrase swap_end u t 1 r eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem Ye0B b(s t:state 64 F)r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->P s ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdAl b Range)as L.
unfold QTJ.routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdAn(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdAn;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdAp b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdAq b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Ye0A en u _ result M Fr A(data s en eq_refl Live)Body G)as Lu.
exact(data u t End Lu).
Qed.
End SwapInvariant.
End QSa.
Module QRx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qad.
Import QdO QZ Qaa QaU QfX QbL QaF QaA Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qcp Qa6 QDw Qu3 QtQ QbZ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qfb Qbr QaR Qa5.
Import SourceSemantics.
Import QLw QSa.
Lemma Ye0C {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YaB s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YaB t ev rec/\Yd9 s t ev rec.
Proof.
intros M Fr Gap I J Height Li Lj((Ev&R&Empty&Placed) &Bank&Record)Run.
destruct Placed as(b&h&c&fp&top&B&H&C&Size&Limit&Floor&Fit&Top&Fp&Lo&Order&End).
rewrite Height in H;injection H as<-.
destruct Bank as(base&cap&top' &B' &C' &T&Le&Side).
rewrite B in B';injection B' as<-;rewrite C in C';injection C' as<-;rewrite Top in T;injection T as<-.
destruct(Ye08 s t ev i j sp b c rv M Fr Ev I J Height B Fit Size Li Lj Run)as(G&Keep).
assert(Flds:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Bound;apply Keep;right;rewrite Yo by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Watch:forall a,Ydyf ev rec a ->memory t a=memory s a).
{ intros a[(off&Bound& ->)|Hi];apply Keep;unfold Ymu.
- rewrite Yo by(pose proof(w2n_lt ev);lia);lia.
- lia. }
split;[|intros a(W&_);exact(Watch a W)].
split.
- unfold Ya6,YE,empty_word in*;rewrite G;split;[exact Ev|split;[exact R|split;[exact Empty|]]].
exists b,sp,c,fp,top;rewrite !Flds by lia;rewrite G;auto 12.
- split;[exists b,c,top;rewrite !Flds by lia;rewrite G;auto|].
destruct Record as(child&r&A&Cur&_&Low&_&Valid);unfold YE in*;rewrite Ev in A;injection A as<-;rewrite R in Cur;injection Cur as<-.
exists ev,rec;unfold YE;rewrite G;split;[exact Ev|split;[exact R|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
assert(Cell:forall off,off<64 ->Yj t rec off=Yj s rec off)by(intros;apply Watch;left;eauto).
destruct Valid as[Tag|Safe];[left;now rewrite Cell by lia|right].
change(Y0k(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !Cell by lia.
Qed.
Theorem Ye0D {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YaB t ev rec/\Yd9 s t ev rec.
Proof.
intros Range O M Fr Gap Live Run Flow.
set(P:=fun x:state 64 F=>YaB x ev rec/\Yd9 s x ev rec).
refine(Ye0B ev rec P _ _ _ _ b s t r Range O M Fr _ Run Flow).
- intros x y D(S&K);split;[exact(Yey x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
- intros x(S&_);exact(proj1 S).
- intros stmt x y fuel rr Checked Mx Fx(S&Words)E Good.
destruct S as(St&Bk&R);split;[exact(Y09 stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Good)|].
intros a A;rewrite(Ydyi stmt x y ev rec fuel rr Checked Mx Fx Gap(conj St(conj Bk R))E Good a(proj1 A));exact(Words a A).
- intros x y i j sp rv Mx Fx I J H Li Lj(S&W)E.
destruct(Ye0C x y ev rec i j sp rv Mx Fx Gap I J H Li Lj S E)as(Sy&K).
exact(conj Sy(fun a A=>eq_trans(K a A)(W a A))).
- exact(conj Live(fun _ _=>eq_refl)).
Qed.
Import QvS.
Theorem Ye0E {F}(s t:state 64 F)ev rec hp b:YdBb b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->YaB t ev rec/\Yd9 s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Call;apply Bool.orb_true_iff in Check as[Swap|Other].
2:{ exact(Ydz4 s t ev rec hp b Other Fetch M Fr Low Gap Hp Hi Live Call). }
apply Bool.andb_true_iff in Swap as(Lo&Up);apply N.leb_le in Lo,Up.
set(en:=YaY s(n2w b)).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YaB z ev rec/\Yd9 s z ev rec).
{ intros z r Run Good;exact(Ye0D b en z ev rec r(conj Lo Up)eq_refl M Fr Gap Live Run Good). }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(n2w b)k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Keep);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;split.
+exact(Yey u t ev rec(f_equal(@Yx _)End)(Y9G entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(Ydyp entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.
End QRx.
Module QarB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qbm.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import QlN.
Import asm.
Import lemmas.
Import Qql Qako.
Lemma Ye0F {F}(s t:state 64 F)ev rec left_arg right_arg i j sp r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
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
apply(YkF u(set_locals(locals s)u)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl);exact(YdeD en u ev rec i j sp _ bs pl rows n bo arr tx log builder msg fence first M Fr eq_refl eq_refl Height FitsI FitsJ(YkF s en ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
End QarB.
Module QarC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QaU.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import Qc2 Qbn.
Import asm.
Import lemmas.
Import QarB Qql.
Definition Ye0G(key:mlstring):exp 64:=Op Add[Var Local key;panLang.Const(n2w 1)].
Definition Ye0H key:=Cmp Lower(Ybb(strlit "ev")16)(Ye0G key).
Definition Ye0I(a b:exp 64):prog 64:=panLang.Call(Some(None,None))(strlit "stack_swap_positions")[a;b].
Definition Ye0J:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "pc_add")[panLang.Const(n2w 2)])(panLang.Return(panLang.Const(n2w 0))).
Definition Ye0K key a b:prog 64:=Seq(If(Ye0H key)(Raise(strlit "EvmErr")(panLang.Const(n2w 2)))panLang.Skip)(Seq(Ye0I a b)Ye0J).
Theorem Ye0L {F}(x t:state 64 F)ev rec key a b i j mx r bs pl rows n bo arr tx log builder msg fence first:mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yer x ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye0K key a b,x)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(H:eval x(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye1 x ev _ _ V);[apply(Ycm x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye0G key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye0G eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye0H key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye0H;change(match eval x(Ybb(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye0G key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye0K in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(YkF x(empty_locals x)ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye0I a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Ye0F x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(Ye0F x u ev rec a b i j sp _ bs pl rows n bo arr tx log builder msg fence first Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(YrG Ye0J u t ev rec 1 r bs pl rows n bo arr tx log builder msg fence first eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
End QarC.
Module QarD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Definition Ye0M:exp 64:=Op And[Op Add[Var Local(strlit "x");panLang.Const(n2w 145)];panLang.Const(n2w 255)].
Lemma Ye0N {F}(s:state 64 F)w:Ya s(strlit "x")w ->exists n,eval s Ye0M=Some(ValWord n) /\ w2n n<256.
Proof.
intro X;cbn[Ye0M eval extra.OPT_MMAP];rewrite X.
exists(word_and(w+(n2w 145+n2w 0))%w(n2w 255));split;[reflexivity|].
unfold word_and;rewrite w2n_n2w;change(w2n(n2w 255:word 64))with(N.ones 8);rewrite N.land_ones.
assert(B:w2n(w+(n2w 145+n2w 0))%w mod 2^8<256)by(apply N.mod_lt;discriminate).
rewrite N.mod_small;[exact B|change(dimword 64)with 18446744073709551616;lia].
Qed.
Lemma Ye0O {F}(s t:state 64 F)w v:Ya s(strlit "x")w ->evaluate(Yh guestFn_decode_single,s)=(Some(panSem.Return v),t) ->exists n,v=ValWord n/\w2n n<256.
Proof.
intros X Run;destruct(Ye0N s w X)as(n&Decoded&Bound).
cbn[Yh guestFn_decode_single body]in Run;fold Ye0M in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run.
lazymatch type of Run with context[eval s ?guard]=>destruct(eval s guard)as[[[p]| | ]|]in Run end;try discriminate.
destruct(negb _)in Run.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Decoded in Run;injection Run as<- <-;exists n;auto.
- rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Raise _ _))in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)in Run;[destruct(_&&_)%bool in Run|];discriminate.
Qed.
End QarD.
Module QarE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMI Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import Qql QarC QarD Qbf.
Definition Ye0P:=Ye0K(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")).
Definition Ye0Q:=DecCall(strlit "n")One(strlit "decode_single")[Var Local(strlit "imm")]Ye0P.
Theorem Ye0R {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "imm")imm ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye0Q,s)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye0Q in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yer u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(Yde3 s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye0O en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye0P,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0P,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- Yer ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YkF last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye0L x last ev rec(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(YkF u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Yer ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YkF u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End QarE.
Module QarF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMI Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import QKE.
Import asm.
Import lemmas.
Import Qql Qbf QarE QbJ.
Definition Ye0S:=DecCall(strlit "imm")One(strlit "code_imm")[]Ye0Q.
Theorem Ye0T {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye0S,s)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye0S in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yer u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(Yde3 s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(YfC v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye0Q,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0Q,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- Yer ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YkF last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye0R x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval(YkF u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Yer ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YkF u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
Theorem Ye0U {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye0S,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(YrG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye0T x t ev rec r bs pl rows n bo arr tx log builder msg fence first(YI _ _ _ _ Charge M)Fr(YrG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End QarF.
Module QarG.
Import Base Classical.
Import words.
Import panLang.
Import panSem.
Import Ast.
Import QT QhO QaEi.
Open Scope N_scope.
Definition Ye0V(e:exp 64) :=match e with panLang.LoadByte _=>true|panLang.Const w=>w2n w<? 256|_=>false end.
Lemma Ye0W {F}(s t:state 64 F)v:evaluate(Yh guestFn_code_imm,s)=(Some(panSem.Return v),t) ->exists w,v=ValWord w/\ w2n w<256.
Proof.
apply(@YNX F Ye0V(fun v=>exists w,v=ValWord w/\w2n w<256));[|reflexivity].
intros e Test st val Read;destruct e;cbn[Ye0V]in Test;try discriminate Test.
- cbn[eval]in Read;injection Read as<-;eexists;split;[reflexivity|now apply N.ltb_lt].
- eapply YboL;exact Read.
Qed.
Definition Ye0X(imm:word 64):word 64*word 64:=let k:=word_xor imm(n2w 143)in let q:=word_lsr k 4 in let r:=word_and k(n2w 15)in if w2n q<? w2n r then((q+n2w 1)%w,(r+n2w 1)%w)else((r+n2w 1)%w,(n2w 29-q)%w).
Definition Ye0Y i:=let '(a,b):=Ye0X(n2w(N.of_nat i))in(w2n a<=?16) && (w2n b<=?29).
Example exchange_positions_checked:forallb Ye0Y(seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ye0Z(imm:word 64):w2n imm<256 ->let '(a,b):=Ye0X imm in w2n a<=16/\w2n b<=29.
Proof.
intro Byte;pose proof exchange_positions_checked as All.
apply forallb_forall with(x:=N.to_nat(w2n imm))in All.
- unfold Ye0Y in All;rewrite N2Nat.id,n2w_w2n in All.
destruct(Ye0X imm);apply andb_true_iff in All as(A&B);split;now apply N.leb_le.
- apply in_seq;lia.
Qed.
End QarG.
Module QarH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMI Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import Qql QarC Qbf Qa3D.
Definition Ye0a:=Ye0K(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m")).
Definition Ye0b:=DecCall(strlit "mx")One(strlit "max")[Var Local(strlit "n");Var Local(strlit "m")]Ye0a.
Theorem Ye0c {F}(s t:state 64 F)ev rec i j r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye0b,s)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye0b in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yer u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(Yde3 s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(YadB false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye0a,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0a,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YTc false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(YadF false i j)as Bound;cbn iota in Bound.
match goal with|- Yer ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YkF last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye0L x last ev rec(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YTc false i j)res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(YkF u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Yer ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YkF u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
End QarH.
Module QarI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs ProtectedGlobal.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import Qa3D.
Definition exlocal(k:mlstring):exp 64:=Var Local k.
Definition exinc(k:mlstring):exp 64:=Op Add[exlocal k;panLang.Const(n2w 1)].
Definition exsub:exp 64:=Op Sub[panLang.Const(n2w 29);exlocal(strlit "q")].
Definition Ye0d(a b:exp 64):prog 64:=Seq(Assign Local(strlit "n")a)(Assign Local(strlit "m")b).
Definition Ye0e:prog 64:=If(Cmp Lower(exlocal(strlit "q"))(exlocal(strlit "r"))) (Ye0d(exinc(strlit "q"))(exinc(strlit "r"))) (Ye0d(exinc(strlit "r"))exsub).
Lemma Ye0f {F}(s t:state 64 F)a b i j:eval s a=Some(ValWord i) ->(forall u:state 64 F,locals u=locals s|+ (strlit "n",ValWord i) ->eval u b=Some(ValWord j)) ->evaluate(Ye0d a b,s)=(None,t) ->Yl t=Yl s/\Ya t(strlit "n")i/\Ya t(strlit "m")j.
Proof.
intros A B Run;unfold Ye0d in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(Assign _ _ _))in Run;cbn[evaluate_body]in Run;rewrite A in Run.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite B in Run by reflexivity.
destruct(is_valid_value _ _ _ _)in Run;[|discriminate];injection Run as<-;repeat split;reflexivity.
Qed.
Lemma Ye0g {F}(s:state 64 F)k v:Ya s k v ->eval s(exinc k)=Some(ValWord(v+n2w 1)%w).
Proof. intro V;cbn[exinc exlocal eval extra.OPT_MMAP];rewrite V;change(Some(ValWord(v+(n2w 1+n2w 0))%w)=Some(ValWord(v+n2w 1)%w));rewrite(proj1 WORD_ADD_0);reflexivity. Qed.
Lemma Ye0h {F}(s t:state 64 F)q r:Ya s(strlit "q")q ->Ya s(strlit "r")r ->evaluate(Ye0e,s)=(None,t) ->let '(i,j):=if w2n q<?w2n r then((q+n2w 1)%w,(r+n2w 1)%w)else((r+n2w 1)%w,(n2w 29-q)%w)in Yl t=Yl s/\Ya t(strlit "n")i/\Ya t(strlit "m")j.
Proof.
intros Q R E;unfold Ye0e in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval exlocal]in E;rewrite Q,R in E;cbn[ValWord word_cmp]in E;rewrite word_lo_w2n in E.
destruct(w2n q<?w2n r).
- change(evaluate(Ye0d(exinc(strlit "q"))(exinc(strlit "r")),s)=(None,t))in E.
refine(Ye0f s t _ _ _ _(Ye0g s _ _ Q)_ E).
intros u Loc;apply Ye0g;unfold Ya;rewrite Loc,FLOOKUP_UPDATE;exact R.
- change(evaluate(Ye0d(exinc(strlit "r"))exsub,s)=(None,t))in E.
refine(Ye0f s t _ _ _ _(Ye0g s _ _ R)_ E).
intros u Loc;cbn[exsub exlocal eval extra.OPT_MMAP];rewrite Loc,FLOOKUP_UPDATE;change(FLOOKUP(locals s)(strlit "q")=Some(ValWord q))in Q;rewrite Q;reflexivity.
Qed.
End QarI.
Module QarJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import Qql Qa3D QarG QarH QarI.
Definition Ye0i:=Seq Ye0e Ye0b.
Theorem Ye0j {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->w2n imm<256 ->let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye0i,s)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye0i in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye0e,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(YrG Ye0e s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live Branch Flow).
- pose proof(Ye0h s x _ _ Q R Branch)as Facts.
pose proof(Ye0Z imm Small)as Fit;unfold Ye0X in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);exact(Ye0c x t ev rec _ _ r bs pl rows n bo arr tx log builder msg fence first(YI _ _ _ _ Branch M)Fr I J Bi Bj(YkF s x ev rec bs pl rows n bo arr tx log builder msg fence first E Live)Run Flow).
Qed.
End QarJ.
Module QarK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import asm.
Import lemmas.
Import Qql Qa3D QarI QarJ.
Definition exk:exp 64:=Op Xor[exlocal(strlit "imm");panLang.Const(n2w 143)].
Definition exq:exp 64:=panLang.Shift ast.Lsr(exlocal(strlit "k"))(panLang.Const(n2w 4)).
Definition exr:exp 64:=Op And[exlocal(strlit "k");panLang.Const(n2w 15)].
Definition Ye0k:prog 64:=Dec(strlit "k")One exk(Dec(strlit "q")One exq(Dec(strlit "r")One exr(Dec(strlit "n")One(panLang.Const(n2w 0))(Dec(strlit "m")One(panLang.Const(n2w 0))Ye0i)))).
Lemma Ye0l {F}(s t:state 64 F)key e p w r:eval s e=Some(ValWord w) ->evaluate(Dec key One e p,s)=(r,t) ->exists u,evaluate(p,set_var key(ValWord w)s)=(r,u) /\Yl t=Yl u.
Proof.
intros W E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite W in E.
assert(Shape:bool_decide(One=shape_of(ValWord w))=true)by(apply bool_decide_spec;reflexivity);rewrite Shape in E;cbn iota in E.
destruct(evaluate(p,set_var key(ValWord w)s))as[o u]eqn:H.
change(evaluate(p,set_locals(locals s|+ (key,ValWord w))s)=(o,u))in H;rewrite H in E;injection E as<- <-;exists u;auto.
Qed.
Theorem Ye0m {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye0k,s)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye0k in Run;destruct(Ye0l _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye0l _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye0l _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye0l _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye0l _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(YkF t5 t ev rec bs pl rows n bo arr tx log builder msg fence first ltac:(congruence)).
exact(Ye0j s5 t5 ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Small eq_refl eq_refl(YkF s s5 ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Live)E5 Flow).
Qed.
End QarK.
Module QarL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMI Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import QKE.
Import asm.
Import lemmas.
Import Qql Qbf QbJ QarG QarK.
Definition Ye0n:prog 64:=match Yh guestFn_op_exchange with Seq _(DecCall _ _ _ _(Seq g _))=>g|_=>panLang.Skip end.
Definition Ye0o:=Seq Ye0n Ye0k.
Lemma Ye0p {F}(s t:state 64 F)ev rec imm r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye0o,s)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye0o in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye0n,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(YrG Ye0n s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first eq_refl M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye0n Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(Ye0m s t ev rec imm r bs pl rows n bo arr tx log builder msg fence first M Fr Imm Small Live E Good).
Qed.
Definition Ye0q:=DecCall(strlit "imm")One(strlit "code_imm")[]Ye0o.
Theorem Ye0r {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Ye0q,s)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye0q in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:Yer u ev rec bs pl rows n bo arr tx log builder msg fence first).
{ apply(Yde3 s u ev rec bs pl rows n bo arr tx log builder msg fence first Eq);[rewrite(proj2 Mu),(proj2 M);reflexivity|exact(evaluated_byte_order _ _ _ _ Body)|exact Live]. }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye0W en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye0o,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0o,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- Yer ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>apply(YkF last dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl)end.
exact(Ye0p x last ev rec imm res bs pl rows n bo arr tx log builder msg fence first Mu Fr Nval Small(YkF u x ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- Yer ?dst _ _ _ _ _ _ _ _ _ _ _ _ _ _=>exact(YkF u dst ev rec bs pl rows n bo arr tx log builder msg fence first eq_refl Lu)end.
Qed.
Theorem Ye0s {F}(s t:state 64 F)ev rec r bs pl rows n bo arr tx log builder msg fence first:mapped s ->YH ev ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first ->evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye0q,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(YrG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye0r x t ev rec r bs pl rows n bo arr tx log builder msg fence first(YI _ _ _ _ Charge M)Fr(YrG _ s x ev rec 1 _ bs pl rows n bo arr tx log builder msg fence first(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End QarL.
Module QarM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import QZ Qaa QaU QbL Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMI QMP QMj Qbb QOz Qa6 Qn3 QKH QrL Qcp.
Theorem Ye0t {F}(s t:state 64 F)ev rec nbytes hp r:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Ya6 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(YRs,s)=(r,t) ->Yah r ->Ya6 t ev rec/\(forall k,List.In k YSe ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size(V&C&B&Stack)Hp Hi Run Good.
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y5m,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAa s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAc s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdS x u(w2n hp)(w2n nbytes) /\evaluate(YSF,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAb x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdAd x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yj u ev i=Yj s ev i).
{ intros i I;unfold Yj;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Ya6 u ev rec).
{ split;[unfold YE;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts.
}
destruct(Yt1 YSF u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as(St&Keys&Low).
pose proof(eq_trans End Last)as Exit;split;[exact(YiC z t ev rec Exit St)|split].
- intros k InK;rewrite(f_equal snd Exit:globals t=globals z),(Keys k InK),Gl;reflexivity.
- intros a Small;rewrite(f_equal fst Exit:memory t=memory z),(Low a ltac:(change(w2n Yy)with scratchStart in Hi;lia)).
rewrite Outside by(left;exact Small);now rewrite Mem.
Qed.
End QarM.
Module QarN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qae Qad.
Import Qfd QfK QaU QeR Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMj Qbb Qa6 QarM QKH QrL Qcp QaY Q0A Q2y Q2L.
Definition push_charge n:=panLang.Call(Some(None,None)) (strlit "charge_gas") [Const(YbVC n)].
Lemma push_charge_checked n:Yel(effect_function YcP 1)(push_charge n)=true.
Proof. reflexivity. Qed.
Lemma Ye0u {F}(s t:state 64 F)ev rec nbytes hp r:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->Ya6 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->Ya6 t ev rec/\(forall k,List.In k YSe ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros M Fr Arg Size Live Hp Hi Run Good;rewrite(YbVD s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YRs,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;destruct(Yt1 _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Good)as(S&K&W).
split;[exact S|split;[exact K|intros a Small;apply W;change(w2n Yy)with scratchStart in Hi;lia]].
- destruct(Yt1 _ s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Logic.I)as(S&K&W).
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yh8 s u _ _ E);exact Arg).
assert(H:Yn u hp)by(unfold Yn;rewrite K by(apply in_or_app;right;now left);exact Hp).
destruct(Ye0t u t ev rec nbytes hp r(YI _ _ _ _ E M)Fr A Size S H Hi Run Good)as(T&J&Y).
split;[exact T|split;[intros k I;exact(eq_trans(J k I)(K k I))|intros a Fit;rewrite(Y a Fit);apply W;change(w2n Yy)with scratchStart in Hi;lia]].
Qed.
Theorem Ye0v {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->Ya6 s ev rec ->Yn s hp ->w2n hp<=w2n Yy ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Ya6 t ev rec/\(forall k,List.In k YSe ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Range O M Fr Live Hp Hi Run Good;pose proof(YbtM b Range)as L.
unfold routed_leaf in L;destruct(Yf6 _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yly _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YbtP b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(Ybti b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
destruct(Ye0u en u ev rec _ hp result M Fr A Size Live Hp Hi Body G)as(S&K&W).
split;[exact(YiC u t ev rec End S)|split].
- intros k I;rewrite(f_equal(fun x=>FLOOKUP(snd x)k)End:FLOOKUP(globals t)k=FLOOKUP(globals u)k);exact(K k I).
- intros a Fit;rewrite(f_equal(fun x=>fst x a)End:memory t a=memory u a);exact(W a Fit).
Qed.
End QarN.
Module QvN.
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
Import Qcp Qab Qaj QQ Qbf QT QN Qao QZ Qbm QaU Qfd QfK QeR QU QJ QarC QarF QarE QarL QarH QarK QarJ QarI QarG QarD Qa3D QKE Qam Qc2 QbJ QarN Qbn.
Open Scope N_scope.
Local Opaque evaluate Yi.
Section ExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya6 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis Checked:forall stmt s t r,In stmt[Ye0J;Ye0e;Ye0n] ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaZ r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye0I a b,x)=(r,u) ->YaZ r ->P u.
Local Lemma Same(s t:state 64 F):Yl t=Yl s ->P s ->P t.
Proof. intros E;exact(Data s t(f_equal(@Yx F)E)). Qed.
Theorem Ye0w(x t:state 64 F)key a b i j mx r:mapped x ->YH ev ->Ya x key mx ->w2n mx+1<dimword 64 ->w2n i<=w2n mx ->w2n j<=w2n mx ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->P x ->evaluate(Ye0K key a b,x)=(r,t) ->Yah r ->P t.
Proof.
intros Mx Fr Max Fit I J A B Lx Run Flow.
pose proof(Stack x Lx)as(V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)).
assert(H:eval x(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye1 x ev _ _ V);[apply(Ycm x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Lim:eval x(Ye0G key)=Some(ValWord(n2w(w2n mx+1)))).
{ cbn[Ye0G eval extra.OPT_MMAP];rewrite Max;change(Some(ValWord(mx+(n2w 1+n2w 0))%w)=Some(ValWord(n2w(w2n mx+1))));rewrite(proj1 WORD_ADD_0);rewrite<-(n2w_w2n mx)at 1;now rewrite word_add_n2w. }
assert(Guard:eval x(Ye0H key)=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
{ unfold Ye0H;change(match eval x(Ybb(strlit "ev")16)with Some(Val(panSem.Word h))=>match eval x(Ye0G key)with Some(Val(panSem.Word l))=>Some(@ValWord 64(if word_cmp Lower h l then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<?w2n mx+1 then n2w 1 else n2w 0))).
rewrite H,Lim;cbn[ValWord word_cmp];rewrite word_lo_w2n,w2n_n2w,N.mod_small by exact Fit;reflexivity. }
unfold Ye0K in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<?w2n mx+1)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(Same x(empty_locals x)eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.ltb_ge in Test;destruct(evaluate(Ye0I a b,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Flow).
*pose proof(Positions x u a b i j sp _ Mx Fr A B Height ltac:(lia)ltac:(lia)Lx Swap Logic.I)as Lu.
exact(Checked Ye0J u t r(or_introl eq_refl) (YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem Ye0x(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->P s ->evaluate(Ye0Q,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "decode_single")=Some([(strlit "x",One)],(Yh guestFn_decode_single,One)))by(vm_compute;reflexivity).
unfold Ye0Q in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite Imm in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_decode_single,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_decode_single,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_decode_single)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(Ye0O en u imm v eq_refl Body)as(idx& -> &Small).
lazymatch type of E with context[evaluate(Ye0P,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0P,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "n")idx)by(reflexivity).
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye0w x last(strlit "n")(panLang.Const(n2w 0))(Var Local(strlit "n")) (n2w 0)idx idx res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia) (N.le_0_l _) (N.le_refl _)eq_refl Nval(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.
Theorem Ye0y(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Ye0S,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye0S in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(YfC v ltac:(congruence))as[imm ->].
lazymatch type of E with context[evaluate(Ye0Q,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0Q,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye0x x last imm res Mu Fr Nval(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.
Theorem Ye0z(s t:state 64 F)i j r:mapped s ->YH ev ->Ya s(strlit "n")i ->Ya s(strlit "m")j ->w2n i<=16 ->w2n j<=29 ->P s ->evaluate(Ye0b,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr I J Bi Bj Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "max")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_max,One)))by(vm_compute;reflexivity).
unfold Ye0b in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E;rewrite I,J in E;cbn[option.OPTION_BIND]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_max,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_max,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_max)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
pose proof(YadB false en i j eq_refl eq_refl _ _ Body)as ->.
lazymatch type of E with context[evaluate(Ye0a,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0a,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "mx")(YTc false i j))by(reflexivity).
assert(L:Ya x(strlit "n")i)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact I).
assert(R:Ya x(strlit "m")j)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact J).
pose proof(YadF false i j)as Bound;cbn iota in Bound.
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye0w x last(strlit "mx")(Var Local(strlit "n"))(Var Local(strlit "m"))i j(YTc false i j)res Mu Fr Nval ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)ltac:(lia)L R(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.
Theorem Ye10(s t:state 64 F)imm r:mapped s ->YH ev ->w2n imm<256 ->let k:=word_xor imm(n2w 143)in Ya s(strlit "q")(word_lsr k 4) ->Ya s(strlit "r")(word_and k(n2w 15)) ->P s ->evaluate(Ye0i,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Small k Q R Live Run Flow;unfold Ye0i in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(Ye0e,s))as[[err|]x]eqn:Branch in Run.
- injection Run as<- <-;exact(Checked Ye0e s x _(or_intror(or_introl eq_refl))M Fr Live Branch Flow).
- pose proof(Ye0h s x _ _ Q R Branch)as Facts.
pose proof(Ye0Z imm Small)as Fit;unfold Ye0X in Fit;fold k in Fit.
destruct(w2n(word_lsr k 4)<?w2n(word_and k(n2w 15)))eqn:Choose;cbn iota in Facts,Fit;destruct Facts as(E&I&J);destruct Fit as(Bi&Bj);exact(Ye0z x t _ _ r(YI _ _ _ _ Branch M)Fr I J Bi Bj(Same s x E Live)Run Flow).
Qed.
Theorem Ye11(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->evaluate(Ye0k,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Small Live Run Flow.
set(k:=word_xor imm(n2w 143)).
assert(K:eval s exk=Some(ValWord k))by(cbn[exk exlocal eval extra.OPT_MMAP];rewrite Imm;reflexivity).
unfold Ye0k in Run;destruct(Ye0l _ _ _ _ _ _ _ K Run)as(t1&E1&F1).
lazymatch type of E1 with evaluate(_,?st)=_=>set(s1:=st)in E1 end.
assert(Q:eval s1 exq=Some(ValWord(word_lsr k 4)))by reflexivity.
destruct(Ye0l _ _ _ _ _ _ _ Q E1)as(t2&E2&F2).
lazymatch type of E2 with evaluate(_,?st)=_=>set(s2:=st)in E2 end.
assert(R:eval s2 exr=Some(ValWord(word_and k(n2w 15))))by reflexivity.
destruct(Ye0l _ _ _ _ _ _ _ R E2)as(t3&E3&F3).
destruct(Ye0l _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E3)as(t4&E4&F4).
destruct(Ye0l _ _ _(panLang.Const(n2w 0))_(n2w 0)_ eq_refl E4)as(t5&E5&F5).
lazymatch type of E5 with evaluate(_,?st)=_=>set(s5:=st)in E5 end.
apply(Same t5 t ltac:(congruence)).
exact(Ye10 s5 t5 imm r M Fr Small eq_refl eq_refl(Same s s5 eq_refl Live)E5 Flow).
Qed.
Lemma Ye12(s t:state 64 F)imm r:mapped s ->YH ev ->Ya s(strlit "imm")imm ->w2n imm<256 ->P s ->evaluate(Ye0o,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Imm Small Live E Good;unfold Ye0o in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(evaluate(Ye0n,s))as[[err|]x]eqn:G in E.
- injection E as<- <-;exact(Checked Ye0n s x _(or_intror(or_intror(or_introl eq_refl)))M Fr Live G Good).
- assert(x=s)as ->.
{ rewrite evaluate_eqn in G;cbn[Ye0n Yh guestFn_op_exchange body evaluate_body]in G.
lazymatch type of G with context[eval s ?e]=>destruct(eval s e)as[[[w]| | ]|]in G end;try discriminate.
destruct(negb _)in G;rewrite evaluate_eqn in G;cbn[evaluate_body eval]in G.
- destruct(FLOOKUP _ _)in G;[destruct(_&&_)%bool in G|];discriminate.
- now injection G. }
exact(Ye11 s t imm r M Fr Imm Small Live E Good).
Qed.
Theorem Ye13(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Ye0q,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live E Flow.
assert(Fn:FLOOKUP Yi(strlit "code_imm")=Some([],(Yh guestFn_code_imm,One)))by(vm_compute;reflexivity).
unfold Ye0q in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP eval]in E.
unfold lookup_code in E;rewrite(proj1 M),Fn in E;destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
destruct(clock s=?0)in E;[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(Yh guestFn_code_imm,?st)]=>set(en:=st)in E end.
destruct(evaluate(Yh guestFn_code_imm,en))as[o u]eqn:Body.
assert(Mu:mapped u)by(exact(YI _ _ _ _ Body M)).
assert(Eq:Yx u=Yx en).
{ apply(YdA(arithmetic_reader 1)(Yb2 1)(Yh guestFn_code_imm)ltac:(vm_compute;reflexivity)en u o(proj1 M)Body). }
assert(Lu:P u).
{ exact(Data s u Eq Live). }
destruct o as[[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(_&&_)%bool eqn:Shapes in E;[|injection E as<- <-;contradiction].
apply andb_true_iff in Shapes as(S&T);apply bool_decide_spec in S,T.
destruct(Ye0W en u v Body)as(imm& -> &Small).
lazymatch type of E with context[evaluate(Ye0o,?st)]=>set(x:=st)in E end.
destruct(evaluate(Ye0o,x))as[res last]eqn:Tail;injection E as<- <-.
assert(Nval:Ya x(strlit "imm")imm)by(reflexivity).
match goal with|- P ?dst=>apply(Same last dst eq_refl)end.
exact(Ye12 x last imm res Mu Fr Nval Small(Same u x eq_refl Lu)Tail Flow).
- injection E as<- <-;match goal with|- P ?dst=>exact(Same u dst eq_refl Lu)end.
Qed.
End ExtendedSwaps.
Section ChargedExtendedSwaps.
Context {F:Type}(ev rec:word 64)(P:state 64 F->Prop).
Hypothesis Stack:forall s,P s ->Ya6 s ev rec.
Hypothesis Data:forall s t,Yx t=Yx s ->P s ->P t.
Hypothesis Checked:forall stmt s t fuel r,Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaZ r ->P t.
Hypothesis Positions:forall x u a b i j sp r,mapped x ->YH ev ->eval x a=Some(ValWord i) ->eval x b=Some(ValWord j) ->Yj x ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->P x ->evaluate(Ye0I a b,x)=(r,u) ->YaZ r ->P u.
Local Lemma Ye14 stmt s t r:In stmt[Ye0J;Ye0e;Ye0n] ->mapped s ->YH ev ->P s ->evaluate(stmt,s)=(r,t) ->YaZ r ->P t.
Proof. intros[<-|[<-|[<-|[]]]];apply(Checked _ s t 1 r);reflexivity. Qed.
Theorem Ye15(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Yh guestFn_op_swapn,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye0S,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye0y ev rec P Stack Data Ye14 Positions x t r(YI _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
Theorem Ye16(s t:state 64 F)r:mapped s ->YH ev ->P s ->evaluate(Yh guestFn_op_exchange,s)=(r,t) ->Yah r ->P t.
Proof.
intros M Fr Live Run Flow;change(evaluate(Seq(push_charge(n2w 1))Ye0q,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Flow).
- exact(Ye13 ev rec P Stack Data Ye14 Positions x t r(YI _ _ _ _ Charge M)Fr(Checked _ s x 1 _(push_charge_checked _)M Fr Live Charge Logic.I)Run Flow).
Qed.
End ChargedExtendedSwaps.
End QvN.
Module QYL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QZ Qaa QbL Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import Qcp QrL.
Definition YRY {F}(origin s:state 64 F)ev rec:=Ya6 s ev rec/\ (forall k,List.In k YSe ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\ forall a,w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma Ye17 {F}(origin s t:state 64 F)ev rec:Yx t=Yx s ->YRY origin s ev rec ->YRY origin t ev rec.
Proof.
intros E(S&K&W);split;[exact(YiC s t ev rec E S)|split].
- intros k In;rewrite(f_equal snd E:globals t=globals s);exact(K k In).
- intros a B;rewrite(f_equal fst E:memory t=memory s);exact(W a B).
Qed.
Import QLw.
Lemma Ye18 {F}(origin s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YRY origin s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->YRY origin t ev rec.
Proof.
intros M Fr I J Height Li Lj((Ev&R&Empty&St) &Keys&Words)Run.
destruct St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
destruct(Ye08 s t ev i j sp base cap rv M Fr Ev I J Height Ptr Gap Size Li Lj Run)as(G&Keep).
assert(Fields:forall off,off<=232 ->Yj t ev off=Yj s ev off).
{ intros off Bound;apply Keep;right;rewrite Yo by(destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- split;[unfold YE in*;now rewrite G|split;[now rewrite G|split;[unfold empty_word in*;now rewrite G|]]].
exists base,sp,cap,fp,top;rewrite !Fields by lia;rewrite G;auto 9.
- split;[intros k In;rewrite G;exact(Keys k In)|].
intros a A;rewrite Keep;[exact(Words a A)|left;lia].
Qed.
End QYL.
Module QarO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qfd QfK QaU QeR Qbm.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import QeR.
Import asm.
Import lemmas.
Import QKH QYL.
Lemma Ye19 {F}(origin:state 64 F)stmt(s t:state 64 F)ev rec fuel r:Yel(effect_function YcP fuel)stmt=true ->mapped s ->YH ev ->YRY origin s ev rec ->evaluate(stmt,s)=(r,t) ->YaZ r ->YRY origin t ev rec.
Proof.
intros Static M Fr(St&K&W)Run Flow.
destruct(Yt1 stmt s t ev rec fuel r Static M Fr St Run Flow)as(St' &K' &W').
exact(conj St'(conj(fun k H=>eq_trans(K' k H)(K k H))(fun a H=>eq_trans(W' a H)(W a H)))).
Qed.
Import QSa.
Theorem Ye1A {F} b(origin s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->YRY origin s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->YRY origin t ev rec.
Proof. exact(Ye0B ev rec(fun x=>YRY origin x ev rec) (fun x y=>Ye17 origin x y ev rec)(fun _ H=>proj1 H) (fun stmt x y=>Ye19 origin stmt x y ev rec) (fun x y=>Ye18 origin x y ev rec)b s t r). Qed.
End QarO.
Module QQC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU QfX QaF QaA Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QEH Qcp QrL QYL QarO.
Definition Ye1B {F}(origin s:state 64 F)ev rec lo:=Ya6 s ev rec/\(forall k,List.In k YSe ->FLOOKUP(globals s)k=FLOOKUP(globals origin)k) /\ forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory s a=memory origin a.
Lemma Ye1C {F}(origin s t:state 64 F)ev rec lo:Yx t=Yx s ->Ye1B origin s ev rec lo ->Ye1B origin t ev rec lo.
Proof.
intros D(St&K&W);split;[exact(YiC s t ev rec D St)|split].
- intros k In;rewrite(f_equal snd D:globals t=globals s);exact(K k In).
- intros a Above Below;rewrite(f_equal fst D:memory t=memory s);exact(W a Above Below).
Qed.
Theorem Ye1D {F}(s t:state 64 F)ev rec op lo:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->Ye1B s z ev rec lo) ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,lo<=w2n a ->w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Transfer Call;set(en:=YaY s op)in*.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- destruct(Transfer z _ Run Logic.I)as(S&K&Words);split;[exact(YiC z _ ev rec eq_refl S)|split;[intros key I;exact(K key(in_or_app _ _ _(or_intror I)))|exact Words]].
- destruct(Transfer z _ Run eq_refl)as((Ez&Cz&Bz&Sz) &Keys&Words).
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
pose proof(YX6 entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as Su.
destruct(Yup entry u ev rec err v Mz Bz Ez Fr Cz Low Gap Arg Body)as(Ku&Wu).
split;[apply(YiC u t ev rec(f_equal(@Yx F)End));exact Su|split].
+intros key I;rewrite(f_equal(fun x=>FLOOKUP(globals x)key)End:FLOOKUP(globals t)key=FLOOKUP(globals u)key).
exact(eq_trans(Ku key I)(Keys key(in_or_app _ _ _(or_intror I)))).
+intros a Above Small;rewrite(f_equal(fun x=>memory x a)End:memory t a=memory u a).
exact(eq_trans(Wu a ltac:(lia))(Words a Above Small)).
Qed.
Theorem Ye1E {F}(s t:state 64 F)ev rec op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->YRY s z ev rec) ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St Pass Run.
destruct(Ye1D s t ev rec op 0 Fetch M Fr Low Gap St(fun z r E G=>let h:=Pass z r E G in conj(proj1 h)(conj(proj1(proj2 h))(fun a _=>proj2(proj2 h)a)))Run)as(Seen&Keys&W).
exact(conj Seen(conj Keys(fun a=>W a(N.le_0_l _)))).
Qed.
Theorem Ye1F {F}(s t:state 64 F)ev rec b:144<=b<=159 ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Range Fetch M Fr Low Gap St.
apply(Ye1E s t ev rec(n2w b)Fetch M Fr Low Gap St).
intros z r Run Good;exact(Ye1A b s(YaY s(n2w b))z ev rec r Range eq_refl M Fr(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Run Good).
Qed.
End QQC.
Module QarP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao Qaa QZ QaG Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QdO QZ Qaa Qfd QfK QbD Qac QeR QbL Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QdO QlW QjF Qbb.
Import asm.
Import lemmas.
Import QadR QadT Qdu QadU QYL QarO QKH.
Lemma Ye1G {F}(origin s t:state 64 F)ev rec a e r:YH ev ->eval s a=Some(ValWord(ev+n2w 0)%w) ->(forall v,eval s e=Some v ->exists w,v=ValWord w) ->YRY origin s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->YRY origin t ev rec.
Proof.
intros Fr A Width((V&C&B&Stack) &Keys&Words)E;pose proof(proj1 Fr)as Low;pose proof(proj1(proj2 Fr))as Top;change(w2n ev+280<=2965299200)in Top.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);reflexivity).
destruct(YM8 a e s t r(ev+n2w 0)%w 8 A ltac:(rewrite Off by lia;change(dimword 64)with 18446744073709551616;lia)ltac:(intros v Read;destruct(Width v Read)as(w& ->);cbn;lia)E)as(Gl&Keep).
split.
{ split;[unfold YE;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite !Off by lia;lia. }
split;[intros k In;rewrite Gl;exact(Keys k In)|].
intros a0 Below;rewrite Keep;[exact(Words a0 Below)|left;rewrite Off by lia;lia].
Qed.
Import Q2Y Qbf.
Section Regions.
Context {F:Type}(root:prog 64)(start origin:state 64 F)(ev rec:word 64).
Local Abbreviation P:=(fun x=>YRY origin x ev rec).
Lemma Ye1H(leaf:prog 64->bool)fuel:mapped start ->YH ev -> (forall p,leaf p=true ->Yea root start P p) ->forall p,Ye9(fun q=>leaf q||Yel(effect_function YcP fuel)q) (YFM(effect_function YcP fuel))p=true ->Yea root start P p.
Proof.
intros M Fr Special p Check.
assert(T:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(Ye17 origin x y ev rec E)).
refine(YdBg root start P T _ _ _ _ M p Check).
- intros q H;apply orb_true_iff in H as[Chosen|Old];[exact(Special q Chosen)|].
intros x r t At L Run Flow;exact(Ye19 origin q x t ev rec fuel r Old(path_mapped _ _ _ _ M At)Fr L Run Flow).
- intros site f args H Here;apply orb_true_iff in H as[Read|Write].
+intros x body ls rt r z At L Enter E Flow;pose proof(path_mapped _ _ _ _ M At)as Mx.
destruct Enter as(vs&A&Look&_);rewrite(proj1 Mx)in Look;pose proof(Yb2 5 f Read vs body ls rt Look(set_locals ls(dec_clock x))z r(proj1 Mx)E)as Eq.
exact(T x z Eq(proj1(evaluate_invariants _ _ _ _ E))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))L).
+exact(YpQ root start P T YcP(YEu root start origin ev rec M Fr)M fuel site f args Write Here).
Qed.
End Regions.
Theorem Ye1I {F} conditional(origin s t:state 64 F)ev rec r:mapped s ->YH ev ->YRY origin s ev rec ->evaluate(jump_body conditional,s)=(r,t) ->YaZ r ->YRY origin t ev rec.
Proof.
intros M Fr L Run Flow.
refine(Ye1H _ s origin ev rec jump_dest_write 2 M Fr _ _(jump_checked_dest conditional)s r t(reached_root _ _)L Run Flow).
intros q Ch x res y At Live E Good;pose proof(jump_mark_shape q Ch)as ->.
pose proof(proj1(proj1 Live))as Ev.
refine(Ye1G origin x y ev rec _ _ res Fr(YdJ x _ ev 0 Ev)_ Live E).
exact(YdBe jump_dest_write jump_dest_helpers jump_helpers_exclude_dest(jump_body conditional)FEMPTY(jump_scoped_dest conditional)s x _ _(proj1 M)ltac:(intros k sh Bad;discriminate Bad)At Ch).
Qed.
End QarP.
Module QwR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import extra.
Import QQ QaU Qaj QarP QadU QYL QQC Qcp QrL Qfr.
Lemma YzH {F}(s t:state 64 F)op f p(P:state 64 F->Prop)r: (exists cost,Yf6 op dispatcher=Some(cost,Some(Yki f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->Ya s(strlit "op")op ->mapped s -> (forall x y,Yx y=Yx x ->P x ->P y) -> (forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yah out ->P z) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros(cost&Route)Look Op M Move Body Run Flow.
destruct(Yly _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Yki in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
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
Definition YGu(conditional:bool):N:=if conditional then 87 else 86.
Definition Ye1J(conditional:bool):=if conditional then strlit "op_jumpi" else strlit "op_jump".
Lemma Ye1K conditional: (exists cost,Yf6(n2w(YGu conditional))dispatcher=Some(cost,Some(Yki(Ye1J conditional)))) /\ lookup_code Yi(Ye1J conditional) (@nil(panSem.v 64))=Some(jump_body conditional,(FEMPTY,One)).
Proof.
destruct conditional;split;try solve[vm_compute;eexists;reflexivity];unfold lookup_code;match goal with|-context[FLOOKUP Yi ?f]=>match goal with|-_=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Ye1L {F} conditional(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(YGu conditional))) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(Ye1E s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=YaY s(n2w(YGu conditional)))in*.
destruct(Ye1K conditional)as(Route&Look).
apply(YzH en z _ _ _(fun x=>YRY s x ev rec)r Route Look eq_refl M(fun x y=>Ye17 s x y ev rec));[|exact Run|exact Good].
intros t' out Body Flow;apply(Ye1I conditional s(set_locals FEMPTY(dec_clock en))t' ev rec out M Fr(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Body).
destruct out as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QwR.
Module QarQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qfr Qql.
Lemma Ye1M {F}(s t:state 64 F)op f p ev rec r bs pl rows n bo arr tx log builder msg fence first: (exists cost,Yf6 op dispatcher=Some(cost,Some(Yki f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->Ya s(strlit "op")op ->mapped s ->Yer s ev rec bs pl rows n bo arr tx log builder msg fence first -> (forall z out,evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yah out ->Yer z ev rec bs pl rows n bo arr tx log builder msg fence first) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Yer t ev rec bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(cost&Route)Look Op M Live Body Run Flow.
destruct(Yly _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Yki in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0);[injection Run as<- <-;contradiction|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(YkF u);[reflexivity|exact(Body u _ eq_refl Logic.I)].
- injection Run as<- <-;eapply(YkF u);[reflexivity|exact(Body u _ eq_refl Flow)].
Qed.
End QarQ.
Module QM4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import QaU.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qfr.
Lemma Ye1N {F}(s t:state 64 F)op f p r(P:state 64 F->Prop): (forall x y,Yl y=Yl x ->P x ->P y) -> (exists cost,Yf6 op dispatcher=Some(cost,Some(Yki f))) ->lookup_code Yi f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) ->Ya s(strlit "op")op ->mapped s -> (forall z out,clock s<>0 ->evaluate(p,set_locals FEMPTY(dec_clock s))=(out,z) ->Yah out ->P z) ->evaluate(dispatcher,s)=(r,t) ->Yah r ->P t.
Proof.
intros Frame(cost&Route)Look Op M Body Run Flow.
destruct(Yly _ _ _ Route s Op)as(_&Eq&_);rewrite Eq in Run.
unfold Yki in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(proj1 M),Look in Run;destruct(clock s=?0)eqn:Tick;[injection Run as<- <-;contradiction|];apply N.eqb_neq in Tick;rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,set_locals FEMPTY(dec_clock s)))as[[o|]u]eqn:Inner.
2:{ injection Run as<- <-;contradiction. }
destruct o;try solve[injection Run as<- <-;contradiction].
- destruct(negb _)in Run;[injection Run as<- <-;contradiction|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;[|contradiction].
eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Logic.I)].
- injection Run as<- <-;eapply(Frame u);[reflexivity|exact(Body u _ Tick eq_refl Flow)].
Qed.
End QM4.
Module QEy.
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
Import QvN QQC QarO QYL QwR QrL Qbd QaF Qab Qbm Qcp QQ QZ QT QN Qao QlN FrameIterationWork.
Import Qfr.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher.
Lemma Ye1O {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YRY origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->YRY origin t ev rec.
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
apply(Ye17 origin u(set_locals(locals s)u)ev rec eq_refl);exact(Ye18 origin en u ev rec i j sp _ M Fr eq_refl eq_refl Height FitsI FitsJ(Ye17 origin s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Local Transparent dispatcher Yi.
Definition YMk(exchange:bool):N:=if exchange then 232 else 231.
Definition Ye1P(exchange:bool):=if exchange then strlit "op_exchange" else strlit "op_swapn".
Definition Ye1Q(exchange:bool):=if exchange then Yh guestFn_op_exchange else Yh guestFn_op_swapn.
Lemma Ye1R exchange: (exists cost,Yf6(n2w(YMk exchange))dispatcher=Some(cost,Some(Yki(Ye1P exchange)))) /\ lookup_code Yi(Ye1P exchange) (@nil(panSem.v 64))=Some(Ye1Q exchange,(FEMPTY,One)).
Proof.
destruct exchange;split;try solve[vm_compute;eexists;reflexivity];unfold lookup_code;match goal with|-context[FLOOKUP Yi ?f]=>match goal with|-_=Some(?p,_) =>assert(H:FLOOKUP Yi f=Some([],(p,One)))by(vm_compute;reflexivity);rewrite H end end;match goal with|-context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Ye1S {F} exchange(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(YMk exchange))) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->Ya6 s ev rec ->evaluate(Yz,s)=(None,t) ->Ya6 t ev rec/\(forall k,List.In k Yi7 ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) /\ forall a,w2n a+8<=scratchStart ->memory t a=memory s a.
Proof.
intros Fetch M Fr Low Gap St.
apply(Ye1E s t ev rec _ Fetch M Fr Low Gap St).
intros z r Run Good;set(en:=YaY s(n2w(YMk exchange)))in*.
destruct(Ye1R exchange)as(Route&Look).
apply(YzH en z _ _ _(fun x=>YRY s x ev rec)r Route Look eq_refl M(fun x y=>Ye17 s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow.
set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(Live:YRY s entry ev rec)by(exact(conj St(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))).
destruct exchange; [refine(Ye16 ev rec(fun x=>YRY s x ev rec)_ _ _ _ entry u out M Fr Live Body Flow)|refine(Ye15 ev rec(fun x=>YRY s x ev rec)_ _ _ _ entry u out M Fr Live Body Flow)];first[exact(fun x(h:YRY s x ev rec)=>proj1 h) |exact(fun x y=>Ye17 s x y ev rec) |exact(fun stmt x y=>Ye19 s stmt x y ev rec) |exact(fun x y=>Ye1O s x y ev rec)].
Qed.
End QEy.
Module QlQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qbd QaP Qao QZ Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qad.
Import QZ QaU QfX QaF QaA Qap Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QDw QtQ QbZ Qwf Qj5 Qa3 QbF QPa Qgi Qkh Qbr QaR Qa5.
Import SourceSemantics.
Import QRx QEy QvN QwR QlN QvS.
Definition YdL {F}(origin x:state 64 F)ev rec:=YaB x ev rec/\Yd9 origin x ev rec.
Lemma Ysc {F}(origin x y:state 64 F)ev rec:Yx y=Yx x ->YdL origin x ev rec ->YdL origin y ev rec.
Proof.
intros D(S&K);split;[exact(Yey x y ev rec D S)|].
intros a A;rewrite(f_equal fst D:memory y=memory x);exact(K a A).
Qed.
Lemma Ye1T {F}(origin s t:state 64 F)ev rec left_arg right_arg i j sp r:w2n rec+104<=w2n ev ->mapped s ->YH ev ->eval s left_arg=Some(ValWord i) ->eval s right_arg=Some(ValWord j) ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->YdL origin s ev rec ->evaluate(panLang.Call(Some(None,None))(strlit "stack_swap_positions")[left_arg;right_arg],s)=(r,t) ->YaZ r ->YdL origin t ev rec.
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
apply(Ysc origin u(set_locals(locals s)u)ev rec eq_refl).
destruct Live as(L&W).
destruct(Ye0C en u ev rec i j sp v M Fr Gap eq_refl eq_refl Height FitsI FitsJ L Body)as(N&K).
exact(conj N(fun a A=>eq_trans(K a A)(W a A))).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem Ye1U {F} exchange(s t:state 64 F)ev rec:eval s Yar=Some(ValWord(n2w(YMk exchange))) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->YaB t ev rec/\Yd9 s t ev rec.
Proof.
intros Fetch M Fr Gap Live Call.
set(en:=YaY s(n2w(YMk exchange))).
assert(Action:forall z r,evaluate(dispatcher,en)=(r,z) ->Yah r ->YdL s z ev rec).
{ intros z r Run Good;destruct(Ye1R exchange)as(Route&Look).
apply(YzH en z _ _ _(fun x=>YdL s x ev rec)r Route Look eq_refl M(fun x y=>Ysc s x y ev rec));[|exact Run|exact Good].
intros u out Body Flow;set(entry:=set_locals FEMPTY(dec_clock en))in*.
assert(S:YdL s entry ev rec)by(exact(conj Live(fun _ _=>eq_refl))).
destruct exchange; [refine(Ye16 ev rec(fun x=>YdL s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)|refine(Ye15 ev rec(fun x=>YdL s x ev rec)_ _ _ _ entry u out M Fr S Body Flow)];first[exact(fun x(w:YdL s x ev rec)=>proj1(proj1 w)) |exact(fun x y=>Ysc s x y ev rec) |exact(fun x y a b i j sp r=>Ye1T s x y ev rec a b i j sp r Gap)|idtac].
all:intros stmt x y fuel rr Checked Mx Fx((St&Bk&R) &W)E Fw;split; [exact(Y09 stmt x y ev rec fuel rr Checked Mx Fx St Bk R E Fw)|].
all:intros a A;rewrite(Ydyi stmt x y ev rec fuel rr Checked Mx Fx Gap(conj St(conj Bk R))E Fw a(proj1 A));exact(W a A). }
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t(n2w(YMk exchange))k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(Action z _ Run Logic.I).
- destruct(Action z _ Run eq_refl)as(Lz&Keep);pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*;split.
+exact(Yey u t ev rec(f_equal(@Yx _)End)(Y9G entry u ev rec err v Mz Fr Gap Lz Arg Body)).
+intros a Watch;rewrite(f_equal(@memory 64 F)End:memory t=memory u).
exact(eq_trans(Ydyp entry u ev rec err v Mz Fr Gap(proj1 Lz)Arg Body a Watch)(Keep a Watch)).
Qed.
Definition YqV b:=(b=?231)||(b=?232)||YdBb b.
Theorem Ye1V {F}(s t:state 64 F)ev rec hp b:YqV b=true ->eval s Yar=Some(ValWord(n2w b)) ->mapped s ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->YaB s ev rec ->evaluate(Yz,s)=(None,t) ->YaB t ev rec/\Yd9 s t ev rec.
Proof.
intros Check Fetch M Fr Low Gap Hp Hi Live Run;apply orb_true_iff in Check as[Ext|Old].
- apply orb_true_iff in Ext as[A|A];apply N.eqb_eq in A;subst b.
+exact(Ye1U false s t ev rec Fetch M Fr Gap Live Run).
+exact(Ye1U true s t ev rec Fetch M Fr Gap Live Run).
- exact(Ye0E s t ev rec hp b Old Fetch M Fr Low Gap Hp Hi Live Run).
Qed.
End QlQ.
Module QarR.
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
Import QT Qaa QZ Qao QbI Qbv QfS Qcp QbL Qa6 QaG.
Open Scope N_scope.
Import QlQ Qgi QtQ Qu3 QdY Qbb Qa3.
Theorem Ye1W {F}(origin s t:state 64 F)ev rec:YH ev ->w2n rec+104<=w2n ev ->globals t=globals s -> (forall a,w2n rec<=w2n a ->memory t a=memory s a) ->YdL origin s ev rec ->YdL origin t ev rec.
Proof.
intros Fr Gap G Keep(((V&Cur&Empty&Stack) &Bank&Rc) &Old).
destruct Rc as(ev' &rec' &E0&C0&_&Low&_&Tag);unfold YE in*;rewrite V in E0;injection E0 as<-;rewrite Cur in C0;injection C0 as<-.
assert(Fields:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros i Small;apply Keep;rewrite Yo;[lia|].
destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(R:forall i,i<64 ->Yj t rec i=Yj s rec i)by(intros;apply Keep;rewrite Yo by(pose proof(w2n_lt ev);lia);lia).
split;[split;[|split]|].
- unfold Ya6,YE,empty_word in*;rewrite G;split;[exact V|split;[exact Cur|split;[exact Empty|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Fields by lia;now rewrite G.
- destruct Bank as(base&cap&top&Facts);exists base,cap,top;rewrite !Fields by lia;now rewrite G.
- exists ev,rec;unfold YE;rewrite G;split;[exact V|split;[exact Cur|split;[exact Fr|split;[exact Low|split;[exact Gap|]]]]].
destruct Tag as[Root|Safe];[left;now rewrite R by lia|right].
change(Y0k(theWord(Yj t rec 48))(theWord(Yj t rec 56))=true);now rewrite !R by lia.
- intros a W;rewrite Keep;[exact(Old a W)|];destruct W as[[(i&I& ->)|Hi]_];[rewrite Yo by(pose proof(w2n_lt ev);lia)|];lia.
Qed.
Lemma Ye1X {F}(origin s t:state 64 F)ev rec(dst:word 64)addr rhs:YH ev ->w2n rec+104<=w2n ev ->YdL origin s ev rec ->Yad s ev ->eval s addr=Some(ValWord dst) ->w2n dst<w2n rec ->evaluate(StoreByte addr rhs,s)=(None,t) ->YdL origin t ev rec/\Yad t ev/\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Below Run.
destruct(YFR addr rhs s t dst(w2n dst)1 At ltac:(lia)Run)as(_&G&W).
assert(High:forall a,w2n rec<=w2n a ->memory t a=memory s a)by(intros;apply W;right;lia).
assert(Field:forall i,i<=232 ->Yj t ev i=Yj s ev i).
{ intros;apply High;rewrite Yo;[lia|];destruct Fr as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
split;[exact(Ye1W origin s t ev rec Fr Gap G High Live)|split].
- apply(Yjm s t ev);[now rewrite G|intros i I;apply Field;unfold Ynv in I;lia|exact Buf].
- unfold spendable,Qa3.Ybk;rewrite !Field by lia;reflexivity.
Qed.
Lemma Ye1Y {F}(origin s:state 64 F)ev rec off:YdL origin s ev rec ->Yad s ev ->dimword 64<=w2n(Y8(memory s)ev 24)+w2n off ->w2n(Y8(memory s)ev 24+off)%w<w2n rec.
Proof.
intros Live(fp&Fp&Floor&Length&Fit)High.
destruct Live as(((_&_&_&base&height&capacity&other&top&_&_&_&_&_&_&_&Sp&Fp' &_&Ord&_) & (unused&cap&top' &_&_&Sp' &Side&_) &_) &_).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
set(mem:=Y8(memory s)ev 24)in*;pose proof(w2n_lt mem);pose proof(w2n_lt off).
unfold word_add;rewrite w2n_n2w.
replace(w2n mem+w2n off)with((w2n mem+w2n off-dimword 64)+1*dimword 64)at 1 by lia.
rewrite N.mod_add by discriminate;rewrite N.mod_small by lia;lia.
Qed.
Lemma Ye1Z {F}(origin s t:state 64 F)ev rec offset addr rhs:YH ev ->w2n rec+104<=w2n ev ->YdL origin s ev rec ->Yad s ev ->eval s addr=Some(ValWord(Y8(memory s)ev 24+offset)%w) ->w2n offset<w2n(Y8(memory s)ev 32) ->evaluate(StoreByte addr rhs,s)=(None,t) ->YdL origin t ev rec/\Yad t ev/\ spendable t ev=spendable s ev.
Proof.
intros Fr Gap Live Buf At Off Run.
pose proof Buf as(fp&Fp&Floor&Length&Fit).
pose proof Live as(((_&_&_&base&height&capacity&other&top&_&_&_&_&_&_&_&Sp&Fp' &_&Ord&_) & (unused&cap&top' &_&_&Sp' &Side&_) &_) &_).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in Sp';injection Sp' as<-.
set(mem:=Y8(memory s)ev 24)in*;set(len:=Y8(memory s)ev 32)in*.
assert(Sum:w2n(mem+offset)%w=w2n mem+w2n offset)by(rewrite<-(n2w_w2n offset)at 1;apply Yo;pose proof(w2n_lt top);lia).
eapply(Ye1X origin s t ev rec(mem+offset)%w addr rhs Fr Gap Live Buf At);[rewrite Sum;lia|exact Run].
Qed.
End QarR.
Module QarS.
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
Import QT.
Open Scope N_scope.
Import QZ Qao Qa3 QnV Qa6 QaZ QJ QaN.
Import alignment.
Import Qas Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE Q0g Qa6 QaG Qbs Qae9 QdN QdI.
Theorem Ye1a {F}(s t:state 64 F)ev rec bs pl rows n bo arr tx log builder msg fence first a b:YH ev ->Y7 t -> (forall k,List.In k expansion_global_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k) ->memaddrs t=memaddrs s ->be t=be s ->expansion_memory s t ev ->YgH s ev rec bs pl rows n bo arr tx log builder msg fence first a b ->YgH t ev rec bs pl rows n bo arr tx log builder msg fence first a b.
Proof.
intros Fr(h&fp&top& (Hp&Fp&Top) &_&_&Start&Order&Roof&_)Keys D Byte(Heap&High) ((Ev&Cur&Empty&Stack) &G).
assert(Field:forall off,List.In off[8;16;168;176;232] ->Yj t ev off=Yj s ev off).
{ intros off I;unfold Yj;apply High;[destruct Fr as(_&Fit&_);change(w2n ev+280<=2965299200)in Fit;rewrite Yo by(change(dimword 64)with 18446744073709551616;cbn in I;intuition lia);lia| |];intro E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;cbn in I;intuition lia. }
split.
- split;[unfold YE;rewrite Keys by(cbn;auto 9);exact Ev|split;[rewrite Keys by(cbn;auto 9);exact Cur|split;[destruct Empty as(v&Ve);exists v;rewrite Keys by(cbn;auto 9);exact Ve|]]].
destruct Stack as(base&height&cap&old&sp&B&S&C&Le&Cap&Place&Bound&OldTop&_&_&_&Upper).
rewrite Keys in Top by(cbn;auto 9);rewrite OldTop in Top;injection Top as<-.
exists base,height,cap,fp,sp;rewrite !Field by(cbn;auto 6);split;[exact B|split;[exact S|split;[exact C|]]].
repeat first[assumption|split|rewrite Keys by(cbn;auto 9)].
- apply(YzE s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G);try assumption.
+intros k In;apply Keys;cbn in In|-*;tauto.
+intros off I;apply Field;cbn;intuition congruence.
Qed.
End QarS.
Module QarT.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qae9 Qph QQ QaH Qam Qao QaD.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QaeA QU QT Qa1 Qbc QZ Qbn Qc2 QiN Ql4 QaB9 QiP.
Local Opaque evaluate.
Import Q4W Qae9 QaG Qaa.
Lemma Ye1b {F}(s t:state 64 F)dst len base size newlen rv ev:mapped s ->YH ev ->YE s ev ->eval s dst=Some(ValWord base) ->eval s len=Some(ValWord(n2w size)) ->scratchStart<=w2n base ->w2n base+size<=w2n ev ->Ya s(strlit "nlen")newlen ->evaluate(YdFC dst len,s)=(Some(panSem.Return rv),t) ->expansion_memory s t ev.
Proof.
intros M Fr Ev D N Low High New Run.
destruct(YaE(YGo dst len)_ _ _ _ eq_refl Run)as(u&Clear&Rest).
destruct(YaE(panLang.Store(YfK(strlit "ev")32) (Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(YQd s u dst len base size(proj1 M)D N ltac:(change(size+32<18446744073709551616);lia)ltac:(pose proof(w2n_lt ev);lia)Clear)as(Loc&G&W).
assert(V:eval u(Var Local(strlit "nlen"))=Some(ValWord newlen))by(change(Ya u(strlit "nlen")newlen);unfold Ya in*;now rewrite Loc).
assert(Eu:YE u ev)by(unfold YE;now rewrite G).
destruct(YbS u v _ _ _ _(YdJ u _ ev 32 Eu)V Store)as(_&_&Keep).
assert(Final:memory t=memory v)by(rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity).
split.
- intros x X;rewrite Final,Keep;[apply W;left;lia|intro Eq;subst x;rewrite Yo in X by(change(dimword 64)with 18446744073709551616;lia);pose proof(proj1 Fr);lia].
- intros x X N32 N40;rewrite Final,Keep by exact N32;apply W;right;lia.
Qed.
Theorem Ye1c {F}(s t:state 64 F)ev(base len cap size:N)rv:mapped s ->YH ev ->YE s ev ->Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->evaluate(Ydb,s)=(Some(panSem.Return rv),t) ->expansion_memory s t ev.
Proof.
intros M Fr Ev Base Len Cap Size NZ Floor Enough Limit Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYo in Run by(rewrite YWN by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Ye1 s ev 32 _ Ev(Ycm s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(YgT 40)=Some v2)in R2.
rewrite(Ye1 s ev 40 _ Ev(Ycm s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaT]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y6O "len" "expand_by")=Some v3)in R3.
rewrite(Y4M _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaT]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaT.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YbYo in B3 by(rewrite YWN by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Ye1 entry ev 24 _ Ev(Ycm s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(YgT 24)as expr in Slot|-;unfold clear_address;fold expr||idtac;rewrite<-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Ye1b entry u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New B3)as Pu.
exact Pu.
Qed.
End QarT.
Module QarU.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qae9 Qph QQ QaM QaH Qam Qao Qas Qaj QaD.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QU QT Qa1 Qbc QZ Qbn Qc2 QiN Ql4 QaB9 QiP.
Local Opaque evaluate.
Import Qak7 Q4W QaZ Qph Qi0 Qak9 QakC QarT QaG Qaa.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qae9 Qph QQ QaM QaH Qam Qao Qas Qaj QaD.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qa1 Qbc QZ Qbn Qc2 QiN Ql4 QaB9 QiP Qak7 Q4W QaZ Qph Qi0 Qaa Qak9 QaB.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qae9 Qph QQ QaM QaH Qam Qao Qas Qaj QaD.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qa1 Qbc QZ Qbn Qc2 QiN Ql4 QaB9 QiP Q4W QakC QaG.
Lemma Ye1d {F}(s t:state 64 F)ev(fp sp base cap nc:word 64):mapped s ->YH ev ->YE s ev ->Y7 s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->evaluate(reserve_and_clear,s)=(None,t) ->expansion_memory s t ev/\YE t ev/\locals t=locals s/\Yj t ev 24=Word base/\w2n base+w2n nc<=w2n ev.
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
destruct(Ya1 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya1 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Ydct s u _ fp sp(nc-cap)%w(proj1 M)Arena Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Active).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YI _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(YgT 24)=Some(ValWord base)).
{ apply(Ye1 u ev);[exact Ev|apply(Ycm u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(YgT 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YQd u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv&Gv&W).
pose proof(proj1(Ybl _ _ _ _ Store))as Lt;pose proof(proj2(Ybl _ _ _ _ Store))as Gt.
assert(Addr:eval v(YfK(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply YdJ;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
pose proof(proj2(proj2(YbS _ _ _ _ _ _ Addr Nv Store)))as Wt.
assert(At:Y7 t).
{ destruct Au as(h&f&top&Ptr&Good);exists h,f,top;split;[unfold YaH;rewrite Gt,Gv;exact Ptr|exact Good]. }
assert(High:forall a,w2n ev<=w2n a ->a<>(ev+n2w 40)%w ->memory t a=memory s a).
{ intros a H Diff;rewrite Wt by exact Diff;rewrite W by(right;lia);now rewrite Mu. }
split;[split|split;[unfold YE;now rewrite Gt,Gv|split;[congruence|split;[|lia]]]].
- intros a H;rewrite Wt by(apply YqX;try exact Fr;lia);rewrite W by(left;lia);now rewrite Mu.
- intros a H _ Dif;exact(High a H Dif).
- unfold Yj;rewrite High;[exact Base|rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia|intro E;apply(proj1(Qa6.Ydy ev 24 40 eq_refl eq_refl))in E;discriminate E].
Qed.
Theorem Ye1e {F}(s t:state 64 F)ev(fp sp base cap newlen:word 64):mapped s ->YH ev ->YE s ev ->Y7 s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->evaluate(growth_arm,s)=(None,t) ->expansion_memory s t ev/\YE t ev/\Yj t ev 24=Word base/\w2n base+w2n newlen<=w2n ev/\ (forall k w,k<>cap_name ->Ya s k w ->Ya t k w).
Proof.
intros M Fr Active Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya1 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaT _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaT).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
assert(Aa:Y7 after)by(unfold after,choice_state;destruct(_<? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(Ye1d after u ev fp sp base cap nc Ma Fr ltac:(unfold YE;rewrite Gl;exact Active)Aa ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest)as(Pu&ActiveU&Lu&Bu&Room).
split;[|split;[exact ActiveU|]].
{ change(expansion_memory s u ev);unfold expansion_memory in*;rewrite<-(f_equal fst Same:memory after=memory s);exact Pu. }
split;[exact Bu|split;[lia|]].
intros k w Dif H;apply Ycw;[congruence|unfold Ya;rewrite Lu;apply Keep;assumption].
Qed.
Theorem Ye1f {F}(s t:state 64 F)ev(base len cap size:N)(fp sp:word 64)rv:mapped s ->YH ev ->YE s ev ->Y7 s ->Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->cap<len+size ->len+size+1024<dimword 64 ->evaluate(Ydb,s)=(Some(panSem.Return rv),t) ->expansion_memory s t ev.
Proof.
intros M Fr Ev Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYo in Run by(rewrite YWN by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Ye1 s ev 32 _ Ev(Ycm s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(YgT 40)=Some v2)in R2.
rewrite(Ye1 s ev 40 _ Ev(Ycm s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaT]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y6O "len" "expand_by")=Some v3)in R3.
rewrite(Y4M _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaT]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaT.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaE(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Branch&Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
destruct(Ye1e entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev Arena Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as(Pm&ActiveM&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Ye1 mid ev 24 _ ActiveM(Ycm mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(YgT 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Ye1b mid u3 clear_address expand_quantity(n2w(base+len))size(n2w(len+size))rv ev Mm Fr ActiveM A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Tail)as Pu.
change(expansion_memory entry u3 ev);destruct Pm as(Lo&Hi),Pu as(Lo' &Hi');split.
- intros x X;rewrite Lo' by exact X;exact(Lo x X).
- intros x X N32 N40;rewrite Hi' by assumption;exact(Hi x X N32 N40).
Qed.
End QarU.
Module QarV.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qae9 Qph QQ QaM QaH Qam Qao Qas Qaj QaD.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qa1 Qbc Qbn Qc2 QiN Ql4 QaB9 QiP QN Qak7 QaZ Qph Qak8 Qad Qak9 QaB.
Import Qbv QZ Q4W QakC QakB QbI QakA QakE QaG QarU.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Ye1g {F}(s t:state 64 F)ev(fp sp base cap nc:word 64):mapped s ->YH ev ->YE s ev ->Y7 s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n nc ->Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "ncap")nc ->evaluate(reserve_and_clear,s)=(None,t) ->Ydcw t ev base nc.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run.
pose proof(Ye1d s t ev fp sp base cap nc M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Grow Base Cap New Run)as(_&_&_&Bt&_).
destruct(Ya1 _ _ _ _ Run)as(u&Alloc&Rest);destruct(Ya1 _ _ _ _ Rest)as(v&Clear&Store).
destruct(Ydct s u _ fp sp(nc-cap)%w(proj1 M)Arena Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Room&Au&Lu&Mu&ptr&Gu).
pose proof(w2n_lt ev)as Fit;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite word_sub_w2n in Room by(apply WORD_LS;exact Grow).
assert(Keys:forall k,List.In k expansion_global_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k I;rewrite Gu,FLOOKUP_UPDATE;destruct(decide _)as[Eq|];[subst k;cbn in I;intuition discriminate|reflexivity]. }
assert(Ev:FLOOKUP(globals u)(strlit "ev")=Some(ValWord ev))by(rewrite Keys by(cbn;auto 9);exact Ev0).
assert(Cu:Ya u(strlit "cap")cap)by(unfold Ya;now rewrite Lu).
assert(Nu:Ya u(strlit "ncap")nc)by(unfold Ya;now rewrite Lu).
pose proof(YI _ _ _ _ Alloc M)as Mapped.
assert(D:eval u slack_start=Some(ValWord(base+cap)%w)).
{ assert(Slot:eval u(YgT 24)=Some(ValWord base)).
{ apply(Ye1 u ev);[exact Ev|apply(Ycm u ev 24 Mapped Fr ltac:(lia)eq_refl)|unfold Yj;rewrite Mu;exact Base]. }
unfold slack_start;remember(YgT 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Cu.
change(Some(ValWord(base+(cap+n2w 0))%w)=Some(ValWord(base+cap)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
set(amount:=w2n(nc-cap)%w).
assert(Count:eval u capacity_delta=Some(ValWord(n2w amount)))by(unfold amount;rewrite n2w_w2n;exact(eval_capacity_delta u cap nc Cu Nu)).
assert(Bytes:amount=w2n nc-w2n cap)by(unfold amount;rewrite word_sub_w2n by(apply WORD_LS;exact Grow);reflexivity).
assert(Start:w2n(base+cap)%w=w2n base+w2n cap)by(unfold word_add;rewrite w2n_n2w,N.mod_small by lia;reflexivity).
destruct(YQd u v slack_start capacity_delta(base+cap)%w amount(proj1 Mapped)D Count ltac:(change(amount+32<18446744073709551616);lia)ltac:(lia)Clear)as(Lv&Gv&W).
pose proof(proj1(Ybl _ _ _ _ Store))as Lt;pose proof(proj2(Ybl _ _ _ _ Store))as Gt.
assert(Addr:eval v(YfK(strlit "ev")40)=Some(ValWord(ev+n2w 40)%w))by(apply YdJ;now rewrite Gv).
assert(Nv:eval v(Var Local(strlit "ncap"))=Some(ValWord nc))by(change(Ya v(strlit "ncap")nc);unfold Ya;now rewrite Lv).
assert(SP:w2n sp<=scratchEnd)by(change scratchEnd with 2965299200;lia).
destruct(Ydcu s u _ fp sp(nc-cap)%w(proj1 M)SP Fp Sp Ord(eval_capacity_delta s cap nc Cap New)Alloc)as(Gp&FitQ).
exists nc,(Yac fp(nc-cap)%w);split;[exact Bt|split;[exact(proj1(proj2(YbS _ _ _ _ _ _ Addr Nv Store)))|]].
split;[rewrite Gt,Gv,Gp,FLOOKUP_UPDATE;reflexivity|];rewrite word_sub_w2n in FitQ by(apply WORD_LS;exact Grow);repeat split;lia.
Qed.
Theorem Ye1h {F}(s t:state 64 F)ev(fp sp base cap newlen:word 64):mapped s ->YH ev ->YE s ev ->Y7 s ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=w2n base ->w2n base+w2n cap<=w2n fp ->w2n cap<=w2n newlen ->w2n newlen+1024<dimword 64 ->Yj s ev 24=Word base ->Ya s(strlit "cap")cap ->Ya s(strlit "nlen")newlen ->evaluate(growth_arm,s)=(None,t) ->Ydcw t ev base newlen.
Proof.
intros M Fr Ev0 Arena Fp Sp Ord Below Floor Covered Increase Safe Base Cap New Run.
change(evaluate(Dec cap_name One initial_capacity(Seq growth_choice reserve_and_clear),s)=(None,t))in Run.
destruct(YdV _ _ _ _ _ _ Run)as(v&u&Calc&Body& ->).
rewrite(doubled_capacity s cap Cap)in Calc;injection Calc as<-.
set(d:=(cap*n2w 2)%w);set(en:=set_var cap_name(ValWord d)s).
change(evaluate(Seq growth_choice reserve_and_clear,en)=(None,u))in Body.
destruct(Ya1 _ _ _ _ Body)as(mid&Choose&Rest).
assert(L:Ya en(strlit "nlen")newlen)by(apply Yat;[discriminate|exact New]).
pose proof(capacity_choice_run en mid d newlen(YaT _ _ _)L Choose)as Eq;subst mid.
set(after:=choice_state en d newlen)in*;set(nc:=proposed_capacity d newlen).
assert(Cover:w2n newlen<=w2n nc)by apply(proposed_room _ _ Safe).
assert(Keep:forall k w,k<>cap_name ->Ya s k w ->Ya after k w).
{ intros k w Dif H;unfold after,choice_state;destruct(_<? _);repeat(apply Yat;[congruence|]);exact H. }
assert(Nc:Ya after cap_name nc)by(unfold after,choice_state,nc,proposed_capacity;destruct(_<? _);apply YaT).
assert(Ca:Ya after(strlit "cap")cap)by(apply Keep;[discriminate|exact Cap]).
assert(Same:Yx after=Yx s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Dom:memaddrs after=memaddrs s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Endian:be after=be s)by(unfold after,choice_state;destruct(_<? _);reflexivity).
assert(Ma:mapped after)by(unfold after,choice_state;destruct(_<? _);exact M).
assert(Aa:Y7 after)by(unfold after,choice_state;destruct(_<? _);exact Arena).
assert(Gl:globals after=globals s)by exact(f_equal snd Same).
assert(Ba:Yj after ev 24=Word base)by(unfold Yj;rewrite(f_equal fst Same:memory after=memory s);exact Base).
destruct(Ye1g after u ev fp sp base cap nc Ma Fr ltac:(unfold YE;rewrite Gl;exact Ev0)Aa ltac:(now rewrite Gl)ltac:(now rewrite Gl)Ord Below Floor Covered ltac:(lia)Ba Ca Nc Rest)as(c&f&Bc&Cc&PtrFinal&Low&Le&Fits).
exists c,f;repeat split;try assumption;lia.
Qed.
Theorem Ye1i {F}(s t:state 64 F)ev(base len cap size:N)rv:mapped s ->YH ev ->YE s ev ->Y7 s ->Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->scratchStart<=base ->len+size<=cap ->base+cap<=w2n ev ->evaluate(Ydb,s)=(Some(panSem.Return rv),t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Floor Enough Limit Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYo in Run by(rewrite YWN by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Ye1 s ev 32 _ Ev(Ycm s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(YgT 40)=Some v2)in R2.
rewrite(Ye1 s ev 40 _ Ev(Ycm s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaT]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y6O "len" "expand_by")=Some v3)in R3.
rewrite(Y4M _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaT]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaT.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 0))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[apply N.ltb_lt in H;lia|reflexivity]. }
unfold capacity_body in B3;rewrite YbYo in B3 by(rewrite YWN by exact Test;rewrite evaluate_eqn;reflexivity).
assert(A:eval entry clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Ye1 entry ev 24 _ Ev(Ycm s ev 24 M Fr ltac:(lia)eq_refl)Base)as Slot.
remember(YgT 24)as expr in Slot|-;unfold clear_address;fold expr||idtac;rewrite<-Heqexpr;cbn[eval extra.OPT_MMAP];rewrite Slot,L.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
assert(R:Ydcw entry ev(n2w base) (n2w(len+size))).
{ destruct Buf as(f&Fp&_&_&EndCap);exists(n2w cap),f;split;[exact Base|split;[exact Cap|split;[exact Fp|]]].
unfold Y8 in EndCap;unfold Yj in Base,Cap;rewrite Base,Cap in EndCap;cbn[theWord]in EndCap;rewrite !w2n_n2w,!N.mod_small in EndCap|- *by lia;repeat split;try assumption;repeat rewrite w2n_n2w,N.mod_small by lia;lia. }
change(Yad u3 ev);exact(Ydcy entry u3 clear_address expand_quantity(n2w(base+len))size(n2w base)(n2w(len+size))rv ev M Fr Ev A Sz ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)New R B3).
Qed.
Theorem Ye1j {F}(s t:state 64 F)ev(base len cap size:N)(fp sp:word 64)rv:mapped s ->YH ev ->YE s ev ->Y7 s ->Yj s ev 24=Word(n2w base) ->Yj s ev 32=Word(n2w len) ->Yj s ev 40=Word(n2w cap) ->Ya s(strlit "expand_by")(n2w size) ->n2w size<>(n2w 0:word 64) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->scratchStart<=base ->base+cap<=w2n fp ->cap<len+size ->len+size+1024<dimword 64 ->evaluate(Ydb,s)=(Some(panSem.Return rv),t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev0 Arena Base Len Cap Size NZ Fp Sp Ord Below Floor Limit Growing Safe Run Buf.
pose proof Ev0 as Ev.
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYo in Run by(rewrite YWN by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Ye1 s ev 32 _ Ev(Ycm s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(YgT 40)=Some v2)in R2.
rewrite(Ye1 s ev 40 _ Ev(Ycm s ev 40 M Fr ltac:(lia)eq_refl)Cap)in R2;injection R2 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaT]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y6O "len" "expand_by")=Some v3)in R3.
rewrite(Y4M _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(C:Ya entry(strlit "cap")(n2w cap))by(apply Yat;[discriminate|apply YaT]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaT.
assert(Sz:Ya entry(strlit "expand_by")(n2w size))by(repeat(apply Yat;[discriminate|]);exact Size).
pose proof(w2n_lt ev)as Fit.
assert(Test:eval entry expansion_cond=Some(ValWord(n2w 1))).
{ cbn[expansion_cond eval];rewrite C,New;change(Some(ValWord(if((n2w cap:word 64) <+n2w(len+size))%w then n2w 1 else n2w 0))=Some(ValWord(n2w 1:word 64)));rewrite(@word_lo_w2n 64),!w2n_n2w;rewrite !N.mod_small by lia;destruct(_<? _)eqn:H;[reflexivity|apply N.ltb_ge in H;lia]. }
unfold capacity_body in B3.
destruct(YaE(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Branch&Tail).
rewrite(evaluate_eqn(If _ _ _))in Branch;cbn[evaluate_body]in Branch;rewrite Test in Branch.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Branch;cbn iota in Branch.
destruct(Ye1e entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev0 Arena Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as(_&ActiveM&Bm&Room&Keep).
rewrite !w2n_n2w,!N.mod_small in Room by lia.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Branch(M:mapped entry)).
assert(Lm:Ya mid(strlit "len")(n2w len))by(apply Keep;[discriminate|exact L]).
assert(A:eval mid clear_address=Some(ValWord(n2w(base+len)))).
{ pose proof(Ye1 mid ev 24 _ ActiveM(Ycm mid ev 24 Mm Fr ltac:(lia)eq_refl)Bm)as Slot.
unfold clear_address;remember(YgT 24)as expr in Slot|- *;cbn[eval extra.OPT_MMAP];rewrite Slot,Lm.
change(Some(ValWord(n2w base+(n2w len+n2w 0))%w)=Some(ValWord(n2w(base+len):word 64)));rewrite(proj1 WORD_ADD_0),word_add_n2w;reflexivity. }
pose proof(Ye1h entry mid ev fp sp(n2w base)(n2w cap)(n2w(len+size))M Fr Ev0 Arena Fp Sp Ord Below ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite !w2n_n2w,!N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)Base C New Branch)as Reservation.
change(Yad u3 ev).
exact(Ydcy mid u3 clear_address expand_quantity(n2w(base+len))size(n2w base) (n2w(len+size))rv ev Mm Fr ActiveM A(Keep(strlit "expand_by")(n2w size)ltac:(discriminate)Sz)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia)ltac:(rewrite w2n_n2w,N.mod_small by lia;lia) (Keep(strlit "nlen")(n2w(len+size))ltac:(discriminate)New)Reservation Tail).
Qed.
End QarV.
Module QarW.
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
Import QQ Qao QaG Qas QbI QN QT QU QdY QarV QiP QZ Qcq Qbv Qaj Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ye1k {F}(s t:state 64 F)r:Ya s(strlit "expand_by")(n2w 0) ->evaluate(Yh guestFn_extend_memory,s)=(r,t) ->Yl t=Yl s.
Proof.
intros Zero Run;rewrite evaluate_eqn in Run;cbn[Yh guestFn_extend_memory body evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body eval]in Run.
unfold Ya in Zero;rewrite Zero in Run;change(word_cmp Equal(n2w 0)(n2w 0:word 64))with true in Run;cbn[ValWord]in Run.
change(bool_decide(n2w 1=n2w 0:>word 64))with false in Run;cbn iota in Run.
rewrite(evaluate_eqn(panLang.Return _))in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;injection Run as<- <-;reflexivity.
Qed.
Theorem Ye1l {F}(v out:state 64 F)ev amount rv fp sp:mapped v ->YH ev ->YE v ev ->Y7 v ->FLOOKUP(globals v)(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals v)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->Yad v ev ->Ya v(strlit "expand_by")amount ->w2n amount<274877906944 ->evaluate(Ydb,v)=(Some(panSem.Return rv),out) ->Yad out ev.
Proof.
intros Mv Ev Active Arena Fp Sp Ord Below Buf Sz Small Expand.
destruct(classic(amount=n2w 0))as[->|Nonzero].
- apply(Yed v out ev);[|exact Buf].
pose proof(Ye1k v out _ Sz Expand)as E;change(Yx(Yl out)=Yx(Yl v));now rewrite E.
- pose proof Buf as(f&Fp' &Floor&Length&Cap);rewrite Fp in Fp';injection Fp' as<-.
pose proof(proj1(proj2 Ev))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Safe:w2n(Y8(memory v)ev 32)+w2n amount+1024<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
set(base:=Y8(memory v)ev 24)in*;set(len:=Y8(memory v)ev 32)in*;set(cap:=Y8(memory v)ev 40)in*.
assert(B:Yj v ev 24=Word(n2w(w2n base)))by(rewrite n2w_w2n;apply Ybs).
assert(L:Yj v ev 32=Word(n2w(w2n len)))by(rewrite n2w_w2n;apply Ybs).
assert(C:Yj v ev 40=Word(n2w(w2n cap)))by(rewrite n2w_w2n;apply Ybs).
assert(Sz':Ya v(strlit "expand_by")(n2w(w2n amount)))by(now rewrite n2w_w2n).
assert(NZ:n2w(w2n amount)<>(n2w 0:word 64))by(now rewrite n2w_w2n).
destruct(N.le_gt_cases(w2n len+w2n amount)(w2n cap))as[Within|Grow].
+exact(Ye1i v out ev(w2n base)(w2n len)(w2n cap)(w2n amount)rv Mv Ev Active Arena B L C Sz' NZ Floor Within ltac:(lia)Expand Buf).
+exact(Ye1j v out ev(w2n base)(w2n len)(w2n cap)(w2n amount)fp sp rv Mv Ev Active Arena B L C Sz' NZ Fp Sp Ord ltac:(lia)Floor Cap Grow Safe Expand Buf).
Qed.
End QarW.
Module QarX.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qph QQ QaH Qam Qao QaD.
Import string.
Import mlstring.
Import Ast.
Import asm.
Import QU QT Qa1 Qbc Qbn Qc2 QiN Ql4 QaB9 QiP QN Qph.
Import QZ Q4W QakE QaG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QarW QJ Qab Qa2 QaO.
Lemma expansion_result_length {F}(s t:state 64 F)ev(len size:N)rv:mapped s ->YH ev ->YE s ev ->Yj s ev 32=Word(n2w len) ->Ya s(strlit "expand_by")(n2w size) ->evaluate(Ydb,s)=(Some(panSem.Return rv),t) ->Yj t ev 32=Word(n2w(len+size)).
Proof.
intros M Fr Ev Len Size Run.
destruct(classic(n2w size=(n2w 0:word 64)))as[Zero|NZ].
{ rewrite Zero in Size;pose proof(Ye1k s t _ Size Run)as Eq.
change(Yj(Yl t)ev 32=Word(n2w(len+size)));rewrite Eq,<-word_add_n2w,Zero,(proj1 WORD_ADD_0);exact Len. }
assert(Guard:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(n2w 0))).
{ cbn[expand_quantity eval];rewrite Size;cbn[word_cmp];change(Some(ValWord(if bool_decide(n2w size=n2w 0:>word 64)then n2w 1 else n2w 0))=Some(ValWord(n2w 0:word 64)));destruct(bool_decide(n2w size=n2w 0:>word 64))eqn:E;[apply bool_decide_spec in E;contradiction|reflexivity]. }
rewrite expansion_split,YbYo in Run by(rewrite YWN by exact Guard;rewrite evaluate_eqn;reflexivity).
unfold expansion_decls in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&R1&B1& ->).
rewrite(Ye1 s ev 32 _ Ev(Ycm s ev 32 M Fr ltac:(lia)eq_refl)Len)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
change(eval s(YgT 40)=Some v2)in R2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cstate:=st)in R3 end.
assert(CL:Ya cstate(strlit "len")(n2w len))by(apply Yat;[discriminate|apply YaT]).
assert(CS:Ya cstate(strlit "expand_by")(n2w size))by(apply Yat;[discriminate|apply Yat;[discriminate|exact Size]]).
change(eval cstate(Y6O "len" "expand_by")=Some v3)in R3.
rewrite(Y4M _ _ _ _ _ CL CS),word_add_n2w in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?v)=_=>set(entry:=v)in B3 end.
assert(L:Ya entry(strlit "len")(n2w len))by(apply Yat;[discriminate|apply Yat;[discriminate|apply YaT]]).
assert(New:Ya entry(strlit "nlen")(n2w(len+size)))by apply YaT.
unfold capacity_body in B3.
destruct(YaE(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(mid&Grow&Tail).
destruct(YaE(YGo clear_address expand_quantity)_ _ _ _ eq_refl Tail)as(u&Clear&Rest).
destruct(YaE(panLang.Store(YfK(strlit "ev")32)(Var Local(strlit "nlen")))_ _ _ _ eq_refl Rest)as(v&Store&End).
assert(Em:YE mid ev).
{ assert(K:FLOOKUP(globals mid)(strlit "ev")=FLOOKUP(globals entry)(strlit "ev")).
{ refine(YbP(strlit "ev")_(YbL _ 5) (If expansion_cond growth_arm panLang.Skip)_ entry mid None(proj1 M)Grow);vm_compute;reflexivity. }
unfold YE;rewrite K;exact Ev. }
assert(Mm:mapped mid)by exact(YI _ entry _ _ Grow M).
assert(Eu:YE u ev).
{ assert(K:FLOOKUP(globals u)(strlit "ev")=FLOOKUP(globals mid)(strlit "ev")).
{ refine(YbP(strlit "ev")_(YbL _ 5) (YGo clear_address expand_quantity)_ mid u None(proj1 Mm)Clear);vm_compute;reflexivity. }
unfold YE;rewrite K;exact Em. }
assert(Lm:Ya mid(strlit "nlen")(n2w(len+size))).
{ unfold Ya;rewrite(Ybf(strlit "nlen") (If expansion_cond growth_arm panLang.Skip)eq_refl entry mid None Grow Logic.I);exact New. }
assert(Lu:Ya u(strlit "nlen")(n2w(len+size))).
{ unfold Ya;rewrite(Ybf(strlit "nlen") (YGo clear_address expand_quantity)eq_refl mid u None Clear Logic.I);exact Lm. }
destruct(QaH.YbS u v _(Var Local(strlit "nlen"))_ _(YdJ u _ ev 32 Eu)Lu Store)as(_&Val&_).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-.
all:exact Val.
Qed.
End QarX.
Module QarY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe3.
Import Ast.
Import QdP Qa1 Qa1T.
Import backend_common.
Import Qep Qax Qu6 QnV QuG.
Local Opaque Yi evaluate.
Import Qvl.
  Lemma Ye1m {F}(s t:state 64 F)x z:code s=Yi ->Ya s(strlit "v")x ->evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->z<>YjO ->w2n x<=w2n z/\w2n z mod 32=0/\(w2n x mod 32=0 ->z=x).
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
- destruct(Ybd _ _ _ _ _ _ _ _ Path)as(vs&pc&ls&sh&val&mid&last&Args&L&Body&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply Yuw in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
lazymatch type of Body with evaluate(_,?en)=_=>destruct(Y76 en mid x((n2w 32)-(n2w r))%w(ValWord z)eq_refl eq_refl Body ltac:(intro Eq;injection Eq as Eq;contradiction))as(w&Eq&Exact)end.
injection Eq as<-;assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
rewrite word_sub_w2n in Exact by(apply WORD_LS;rewrite Rw;change(r<=32);lia).
rewrite Rw in Exact;change(w2n(n2w 32:word 64))with 32 in Exact.
pose proof(N.div_mod(w2n x)32 ltac:(discriminate))as Parts;fold r in Parts.
assert(Rnz:r<>0).
{ intro R0;assert(T:bool_decide((n2w r:word 64)=n2w 0)=true)by(apply bool_decide_spec;rewrite R0;reflexivity);congruence. }
split;[lia|split;[replace(w2n z)with((w2n x/32+1)*32)by lia;apply N.mod_mul;discriminate|intro Al;unfold r in Rnz;contradiction]].
Qed.
End QarY.
Module QarZ.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe3.
Import Ast.
Import QdP Qa1 Qa1T.
Import backend_common.
Import Qep Qax QnV QuG Qa5z.
Local Opaque Yi evaluate.
Lemma Ye1n {F}(s t:state 64 F)x z:code s=Yi ->Ya s(strlit "v")x ->evaluate(Yh guestFn_ceil32,s)=(Some(panSem.Return(ValWord z)),t) ->w2n x<=68719476736 ->w2n z<=w2n x+32.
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
- destruct(Ybd _ _ _ _ _ _ _ _ Path)as(vs&pc&ls&sh&val&mid&last&Args&L&Body&End&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite V,Rem in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code st)with(code s)in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
apply Yuw in End;cbn[eval set_var set_locals locals]in End;rewrite FLOOKUP_UPDATE in End;injection End as ->.
assert(Rw:w2n(n2w r:word 64)=r)by(rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Sub:w2n((n2w 32)-(n2w r):word 64)%w=32-r).
{ rewrite word_sub_w2n by(apply WORD_LS;rewrite Rw;change(r<=32);lia);now rewrite Rw. }
assert(Fit:w2n x+w2n((n2w 32)-(n2w r):word 64)%w<dimword 64)by(rewrite Sub;change(dimword 64)with 18446744073709551616;lia).
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(Yaxz en mid x((n2w 32)-(n2w r))%w(ValWord z)eq_refl eq_refl Fit Body)as Eq end.
injection Eq as ->;unfold word_add;rewrite w2n_n2w,N.mod_small by exact Fit;rewrite Sub;lia.
Qed.
End QarZ.
Module Qara.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe3.
Import Ast.
Import QdP Qa1T.
Import backend_common.
Import Qep Qu6 QnV QuG.
Local Opaque Yi evaluate.
Import QaeF QaeS QaeT QaeU.
Lemma Ye1o {F}(s t:state 64 F)x v:code s=Yi ->Ya s(strlit "size")x ->w2n x mod 32=0 ->w2n x/32<4294967296 ->evaluate(Yh guestFn_memory_gas_cost,s)=(Some(panSem.Return v),t) ->v<>ValWord YjO.
Proof.
intros C X Al Small Run ->.
destruct(YdHD s t x YjO C X Run(or_intror(conj Al Small)))as(n&_&Price&N);rewrite(N Al)in Price.
assert(B:w2n x/32<=4294967295)by lia;pose proof(YdHI _ _ B)as Cap.
change(YVs 4294967295)with 36028809887088637 in Cap.
change(w2n YjO)with 18446744073709551615 in Price;lia.
Qed.
Lemma Ye1p {F}(s t:state 64 F)before after fee delta:code s=Yi ->Ya s(strlit "before")before ->Ya s(strlit "after")after ->w2n after mod 32=0 ->w2n after/32<4294967296 ->evaluate(YdG9,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->w2n after<=w2n before+w2n delta.
Proof.
intros C B A Al Small Run;destruct(N.lt_ge_cases(w2n before)(w2n after))as[Grow|Bound];[|lia].
unfold YdG9,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
assert(G:eval s(Cmp NotLower(Var Local(strlit "before"))(Var Local(strlit "after")))=Some(ValWord(n2w 0))).
{ cbn[eval];rewrite B,A;cbn[ValWord word_cmp];rewrite word_lo_w2n;assert(T:(w2n before<? w2n after)=true)by(now apply N.ltb_lt);rewrite T;reflexivity. }
pose proof(guard_return _ _ _ _ _ _ _ G Run)as Tail.
destruct(YdHG _ _ _ _ _ _ _ C A Tail)as(post&sz&cv&u&zz&Cpost&Apost&After&Cu&Lu&More).
assert(Bu:Ya u(strlit "before")before)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact B).
destruct(YdHG _ _ _ _ _ _ _ Cu Bu More)as(pre&pz&bv&v&endp&Cpre&Bpre&Before&Cv&Lv&Guard).
pose proof(Ye1o post sz after cv Cpost Apost Al Small After)as Fin.
destruct(Y7A _ _ _(panLang.Return _)_ _ eq_refl Guard)as(w&Test&Branch).
cbn[eval]in Test;rewrite Lv,FLOOKUP_UPDATE in Test;cbn in Test;rewrite Lu,FLOOKUP_UPDATE in Test.
destruct cv as[[ca]| |];try discriminate Test.
assert(NotMax:bool_decide(ca=YjO)=false)by(destruct(bool_decide(ca=YjO))eqn:H;[apply bool_decide_spec in H;exfalso;apply Fin;rewrite H;reflexivity|reflexivity]).
change(Some(ValWord(if bool_decide(ca=YjO)then n2w 1 else n2w 0))=Some(ValWord w))in Test.
rewrite NotMax in Test;injection Test as<-.
cbn iota in Branch.
apply Yuw in Branch;cbn[eval extra.OPT_MMAP]in Branch;rewrite Lv,!FLOOKUP_UPDATE in Branch;cbn in Branch;rewrite Lu,!FLOOKUP_UPDATE in Branch.
unfold Ya in A,B;rewrite A,B in Branch.
destruct bv as[[cb]| |];try discriminate Branch;injection Branch as _<-.
rewrite word_sub_w2n by(apply WORD_LS;lia);lia.
Qed.
End Qara.
Module Qarb.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe3.
Import Ast.
Import QdP Qa1T.
Import backend_common.
Import Qep Qax Qu6 QnV QuG.
Local Opaque Yi evaluate.
Import QaeQ QarZ Qara QarY.
Lemma Ye1q {F}(s t:state 64 F)key x name q rv:w2n x<=68719476736 ->code s=Yi ->Ya s name x ->evaluate(DecCall key One(strlit "ceil32")[Var Local name]q,s)=(Some(panSem.Return rv),t) ->exists z(u last:state 64 F),code u=Yi/\locals u=locals s|+ (key,ValWord z) /\w2n x<=w2n z/\ (w2n z mod 32=0/\ w2n z<=w2n x+32) /\evaluate(q,u)=(Some(panSem.Return rv),last).
Proof.
intros Small C X Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "ceil32")=Some([(strlit "v",One)],(Yh guestFn_ceil32,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>destruct(YaL3 en mid x out C eq_refl Body)as(z& -> &Le);pose proof(Ye1n en mid x z C eq_refl Body Small)as Upper;assert(Fin:z<>YjO)by(intro H;rewrite H in Upper;change(w2n YjO)with 18446744073709551615 in Upper;lia);destruct(Ye1m en mid x z C eq_refl Body Fin)as(_&Al&_)end.
lazymatch type of Tail with evaluate(_,?st)=_=>exists z,st,last end;split;[exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)|auto 8].
Qed.
Theorem Ye1r {F}(s t:state 64 F)cur endpoint fee delta:code s=Yi ->Ya s(strlit "cur")cur ->Ya s(strlit "endp")endpoint ->w2n cur mod 32=0 ->evaluate(YdH1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->w2n endpoint<=68719476736 ->w2n endpoint<=w2n cur+w2n delta.
Proof.
intros C Cur Ep Al Run Small.
destruct(YdH0 _ _ _ _ _ _ _ C Cur Run)as(before&u&last&Cu&Lu&_&Same&Tail);specialize(Same Al);subst before.
assert(E:Ya u(strlit "endp")endpoint)by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;exact Ep).
destruct(Ye1q _ _ _ _ _ _ _ Small Cu E Tail)as(after&v&z&Cv&Lv&Le& (Aligned&Upper) &Decision).
assert(B:Ya v(strlit "before")cur)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
assert(A:Ya v(strlit "after")after)by(unfold Ya;rewrite Lv,FLOOKUP_UPDATE;reflexivity).
assert(W:w2n after/32<4294967296)by lia.
pose proof(Ye1p v z cur after fee delta Cv B A Aligned W Decision);lia.
Qed.
End Qarb.
Module Qarc.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe3.
Import Ast.
Import QdP QaZ Qa1 Qa1T.
Import backend_common.
Import Qep Qax Qu6 QnV QuG Qa5z.
Local Opaque Yi evaluate.
Import Qaj QZ QaG Qao Qc2 Qbn QiN QaeR Qarb.
Theorem Ye1s {F}(s t:state 64 F)ev cur off size fee delta:mapped s ->YH ev ->YE s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->Ya s(strlit "s")off ->Ya s(strlit "n")size ->evaluate(YTP,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->w2n off+w2n size<=68719476736 ->w2n off+w2n size<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Off Size Run Small.
unfold YTP,Yh in Run;cbn[guestFn_extend_memory_cost1 body]in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&out&mid&last&Args&L&Body&Tail&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Off,Size in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
assert(Fit:w2n off+w2n size<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
pose proof(Yaxz entry mid off size out eq_refl eq_refl Fit Body)as ->.
set(endpoint:=(off+size)%w)in*.
assert(Exact:w2n endpoint=w2n off+w2n size)by(unfold endpoint,word_add;rewrite w2n_n2w,N.mod_small by exact Fit;reflexivity).
pose proof(@Ygj F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Ep:Ya u(strlit "endp")endpoint)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(G:eval u(Cmp Equal(Var Local(strlit "endp"))(panLang.Const YjO))=Some(ValWord(if bool_decide(endpoint=YjO)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Ep;reflexivity).
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Branch;destruct(bool_decide(endpoint=YjO))eqn:Z.
{ apply bool_decide_spec in Z;rewrite Z in Exact;change(w2n YjO)with 18446744073709551615 in Exact;lia. }
destruct(returned_decl _ _ _ _ _ _ _ Branch)as(value&z&Read&More&_).
assert(Mu:mapped u)by(exact(YI _ entry mid _ Body M)).
assert(Eu:YE u ev)by(unfold YE;rewrite(f_equal snd Data:globals u=globals s);exact Ev).
assert(Cu:Yj u ev 32=panSem.Word cur)by(unfold Yj;rewrite(f_equal fst Data:memory u=memory s);exact Len).
change(eval u(YgT 32)=Some value)in Read;rewrite(Ye1 u ev 32 cur Eu(Ycm u ev 32 Mu Fr ltac:(lia)eq_refl)Cu)in Read;injection Read as<-.
lazymatch type of More with evaluate(_,?st)=_=>set(v:=st)in More end.
assert(Cv:Ya v(strlit "cur")cur)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Ev':Ya v(strlit "endp")endpoint)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Ep).
pose proof(Ye1r v z cur endpoint fee delta(proj1 Mu)Cv Ev' Al More ltac:(lia));lia.
Qed.
Import QvW Qrf Qqu QFc.
Local Opaque YTP.
Theorem Ye1t {F}(s t:state 64 F)ev cur a b c d h i j k fee delta:mapped s ->YH ev ->YE s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->FLOOKUP(locals s)(strlit "start")=Some(Yjp a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjp h i j k) ->evaluate(Yh guestFn_extend_memory_cost1,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->w2n(Yhv a b c d)+w2n(Yhv h i j k)<=68719476736 ->Yhv h i j k=n2w 0 \/w2n(Yhv a b c d)+w2n(Yhv h i j k)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Al Start Size E Fin.
destruct(decide(Yjp h i j k=YKk))as[Z|NZ].
{ injection Z as -> -> -> ->;left;reflexivity. }
right;unfold Yh in E;cbn[guestFn_extend_memory_cost1 body]in E.
lazymatch type of E with evaluate(DecCall _ _ _ _ ?q,_)=_=>destruct(YdH5 s t(strlit "z")(strlit "size")(strlit "u256_is_zero")(strlit "a")(Yh guestFn_u256_is_zero)q(Yjp h i j k)(n2w 0)_ M Size ltac:(vm_compute;reflexivity)eq_refl ltac:(intros en mid out A;exact(YaSh en mid h i j k out A NZ))E)as(u&z&Mu&Du&Lu&Guard)end.
assert(Z:Ya u(strlit "z")(n2w 0))by(unfold Ya;rewrite Lu,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Guard with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval u g=Some(ValWord(n2w 0)))by(cbn[eval];rewrite Z;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Guard)as Calls.
assert(St:FLOOKUP(locals u)(strlit "start")=Some(Yjp a b c d))by(rewrite Lu,FLOOKUP_UPDATE;exact Start).
destruct(YdH6 _ _ _ _ _ _ _ _ _ _ Mu St Calls)as(v&last&Mv&Dv&Lv&Next).
assert(Sz:FLOOKUP(locals v)(strlit "size")=Some(Yjp h i j k))by(rewrite Lv,FLOOKUP_UPDATE;cbn;rewrite Lu,FLOOKUP_UPDATE;exact Size).
destruct(YdH6 _ _ _ _ _ _ _ _ _ _ Mv Sz Next)as(w&final&Mw&Dw&Lw&Run).
pose proof(eq_trans Dw(eq_trans Dv Du))as Data.
apply(Ye1s w final ev cur _ _ fee delta Mw Fr);try assumption.
+unfold YE;rewrite(f_equal snd Data:globals w=globals s);exact Ev.
+unfold Yj;rewrite(f_equal fst Data:memory w=memory s);exact Len.
+unfold Ya;rewrite Lw,FLOOKUP_UPDATE;cbn;rewrite Lv,FLOOKUP_UPDATE;reflexivity.
+unfold Ya;rewrite Lw,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qarc.
Module Qard.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe3.
Import Ast.
Import QdP Qa1T.
Import backend_common.
Import Qax Qu6 QnV QuG.
Local Opaque Yi evaluate.
Import Qaj QZ QaG Qao QaeR Qrf Qqu Qfu.
Local Opaque YTP.
Import QvW QaeH Qbf Qwe Qarc QaeW.
Lemma Ye1u {F}(s t:state 64 F)q rv a b c d h i j k:mapped s ->FLOOKUP(locals s)(strlit "start")=Some(Yjp a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjp h i j k) ->evaluate(DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost1")[Var Local(strlit "start");Var Local(strlit "size")]q,s)=(Some(panSem.Return rv),t) ->exists f dl(mid last:state 64 F),mapped mid/\Yx mid=Yx s/\ locals mid=locals s|+ (strlit "x",panSem.RStruct[ValWord f;ValWord dl]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\memory t=memory last/\globals t=globals last/\ w2n dl<137438953472/\w2n dl mod 32=0/\ forall ev cur,YH ev ->YE s ev ->Yj s ev 32=panSem.Word cur ->w2n cur mod 32=0 -> (f<>YjO \/w2n(Yhv a b c d)+w2n(Yhv h i j k)<=68719476736) ->Yhv h i j k=n2w 0 \/w2n(Yhv a b c d)+w2n(Yhv h i j k)<=w2n cur+w2n dl.
Proof.
intros M Sa Sz Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&Et).
cbn[extra.OPT_MMAP eval]in Args;rewrite Sa,Sz in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",Yhr);(strlit "size",Yhr)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool eqn:Well in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YdFM entry z val(proj1 M)Body)as(f&dl& -> &Bound).
destruct(YdGD entry z _(proj1 M)Body)as(f' &d' &Eq&Al);injection Eq as<- <-.
pose proof(YdA _(Yb2 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,dl,mid,u end.
split;[exact(YI _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[rewrite Et;reflexivity|split;[rewrite Et;reflexivity|split;[exact Bound|split;[exact Al|]]]]]]]].
intros ev cur Fr Ev Cell A[Fin|Small].
- eapply(YdH7 entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Fin].
- eapply(Ye1t entry z ev cur);[exact M|exact Fr|exact Ev|exact Cell|exact A|reflexivity|reflexivity|exact Body|exact Small].
Qed.
End Qard.
Module Qare.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QU QQ.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT Qe3.
Import Ast.
Import QdP Qa1T.
Import backend_common.
Import Qax Qu6 QnV QuG.
Local Opaque Yi evaluate.
Import Qvl QZ QaG Qao Qc2 Qbn QaeR Qrf Qqu.
Local Opaque YTP.
Import QaeH Qbf Qwe QarX QiQ Qvo Qjo Qam Qvl QdA Qn5 Qc2 Qbn QiP Qaa.
Local Opaque Yi evaluate.
Import Qard.
Theorem Ye1v {F}(s t:state 64 F)rv ev(cur gas base:word 64)a b c d h i j k:mapped s ->YH ev ->YE s ev ->FLOOKUP(locals s)(strlit "base")=Some(ValWord base) ->FLOOKUP(locals s)(strlit "start")=Some(Yjp a b c d) ->FLOOKUP(locals s)(strlit "size")=Some(Yjp h i j k) ->Yj s ev 32=panSem.Word cur ->Yj s ev 64=panSem.Word gas -> (w2n gas<18446744073709551615 \/w2n(Yhv a b c d)+w2n(Yhv h i j k)<=w2n cur \/w2n(Yhv a b c d)+w2n(Yhv h i j k)<=68719476736) ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->evaluate(Yh guestFn_charge_with_memory,s)=(Some(panSem.Return rv),t) ->Yhv h i j k=n2w 0 \/exists len,Yj t ev 32=panSem.Word len/\w2n(Yhv a b c d)+w2n(Yhv h i j k)<=w2n len/\w2n len mod 32=0.
Proof.
intros M Fr Ev Bs Sa Sz M32 M64 Gb Al Limit Run.
destruct(YtE ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
unfold Yh in Run;cbn[guestFn_charge_with_memory body]in Run.
destruct(Ye1u s t _ rv a b c d h i j k M Sa Sz Run)as(f&dl&mid&last&Mm&MG&Lmid&Tail&Mtl&Gtl&Bd&Ald&Cov).
specialize(Cov ev cur Fr Ev M32 Al).
pose proof(f_equal fst MG:memory mid=memory s)as Mmid;pose proof(f_equal snd MG:globals mid=globals s)as Gmid.
  destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(vs&pc&ls&rt&val&z&u&Args&Look&Add&Tail2&Elast).
cbn[extra.OPT_MMAP eval]in Args;rewrite Lmid in Args;rewrite !FLOOKUP_UPDATE in Args;cbn in Args;rewrite Bs in Args;cbn in Args;injection Args as<-.
assert(FnA:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mm),FnA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Add with evaluate(_,?en)=_=>set(aen:=en)in Add end.
assert(Ha:Ya aen(strlit "a")base)by(unfold aen,Ya;cbn;reflexivity).
assert(Hb:Ya aen(strlit "b")f)by(unfold aen,Ya;cbn;reflexivity).
pose proof(evaluate_code_invariant _ _ _ _ Add)as Cz.
  lazymatch type of Tail2 with evaluate(_,?st)=_=>set(w:=st)in Tail2 end.
destruct(Yre _ _ _ _ _ _ Tail2)as(vs2&pc2&ls2&sh2&v2&z2&Ar2&Lr2&Cr2&Tail3).
cbn[extra.OPT_MMAP eval]in Ar2;unfold w in Ar2;cbn[set_var set_locals locals]in Ar2;rewrite FLOOKUP_UPDATE in Ar2;cbn in Ar2.
assert(Vw:exists tot,val=ValWord tot).
{ destruct(decide(val=ValWord YjO))as[->|NE];[eexists;reflexivity|].
destruct(Y76 aen z base f val Ha Hb Add NE)as(sum& -> &_);eexists;reflexivity. }
destruct Vw as(tot& ->);injection Ar2 as<-.
assert(FnG:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
assert(Cw:code w=Yi)by(unfold w;cbn[set_var set_locals code];rewrite Cz;exact(proj1 Mm)).
unfold lookup_code in Lr2;rewrite Cw,FnG in Lr2;destruct(_&&_)%bool in Lr2;[injection Lr2 as<- <- <-|discriminate Lr2].
lazymatch type of Cr2 with evaluate(_,?en)=_=>set(gen:=en)in Cr2 end.
pose proof(YdA _(Yb2 5)_ add_read_only aen z _ ltac:(exact(proj1 Mm))Add)as DataA.
pose proof(f_equal fst DataA:memory z=memory aen)as Mz;pose proof(f_equal snd DataA:globals z=globals aen)as Gz.
assert(Mgen:memory gen=memory s)by(unfold gen,w;cbn[memory set_var set_locals dec_clock set_clock];rewrite Mz;exact Mmid).
assert(Ggen:globals gen=globals s)by(unfold gen,w;cbn[globals set_var set_locals dec_clock set_clock];rewrite Gz;exact Gmid).
assert(EvG:FLOOKUP(globals gen)(strlit "ev")=Some(ValWord ev))by(rewrite Ggen;exact Ev).
assert(Amt:Ya gen(strlit "amount")tot)by(unfold gen,Ya;cbn;reflexivity).
assert(Ld:eval gen(Ybb(strlit "ev")64)=Some(ValWord gas)).
{ assert(Mz':mapped z)by exact(YI _ aen z _ Add Mm).
assert(Mgn:mapped gen)by exact Mz'.
apply(Ye1 gen ev 64 gas EvG);[exact(Ycm gen ev 64 Mgn Fr ltac:(lia)eq_refl)|unfold Yj;transitivity(memory s(ev+n2w 64)%w);[rewrite<-Mgen;reflexivity|exact M64]]. }
destruct(YZe gen z2 ev gas tot v2 EvG Amt Ld Cr2)as(after&_&Debit).
assert(Span:Yhv h i j k=n2w 0 \/w2n(Yhv a b c d)+w2n(Yhv h i j k)<=w2n cur+w2n dl).
{ destruct Gb as[Gb|[Within|Small]];[apply Cov;left|right;lia|apply Cov;now right].
intro Ff;subst f;destruct(decide(ValWord tot=ValWord YjO))as[Eq|NE].
- injection Eq as ->;change(w2n YjO)with 18446744073709551615 in Debit;lia.
- destruct(Y76 aen z base YjO(ValWord tot)Ha Hb Add NE)as(sum&Es&Ex);injection Es as<-.
change(w2n YjO)with 18446744073709551615 in Ex;pose proof(w2n_lt tot);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct Span as[Zero|Cover];[left;exact Zero|right].
destruct(YIX gen z2 ev v2 EvG Cr2)as(Gz2&Mz2).
  destruct(Yre _ _ _ _ _ _ Tail3)as(vs3&pc3&ls3&sh3&v3&z3&Ar3&Lr3&Cr3&Tail4).
cbn[extra.OPT_MMAP eval set_locals locals]in Ar3;unfold w in Ar3;cbn[set_var set_locals locals]in Ar3;rewrite FLOOKUP_UPDATE in Ar3;cbn in Ar3.
rewrite Lmid,FLOOKUP_UPDATE in Ar3;cbn in Ar3;injection Ar3 as<-.
assert(FnE:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Yh guestFn_extend_memory,One)))by(vm_compute;reflexivity).
assert(Cz2:code z2=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Cr2);exact Cw).
unfold lookup_code in Lr3;cbn[code set_locals]in Lr3;rewrite Cz2,FnE in Lr3;destruct(_&&_)%bool in Lr3;[injection Lr3 as<- <- <-|discriminate Lr3].
lazymatch type of Cr3 with evaluate(_,?en)=_=>set(een:=en)in Cr3 end.
change(evaluate(Ydb,een)=(Some(panSem.Return v3),z3))in Cr3.
assert(Ne:forall o,o=24 \/o=32 \/o=40 ->memory een(ev+n2w o)%w=memory s(ev+n2w o)%w).
{ intros o Ko;change(memory z2(ev+n2w o)%w=memory s(ev+n2w o)%w);rewrite Mz2;[rewrite<-Mgen;reflexivity| |];intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ge:globals een=globals s)by(change(globals z2=globals s);rewrite Gz2;exact Ggen).
assert(Me:mapped een)by exact(YI _ gen z2 _ Cr2(YI _ aen z _ Add Mm)).
assert(Active:YE een ev)by(unfold YE;now rewrite Ge).
assert(L:Yj een ev 32=Word(n2w(w2n cur)))by(unfold Yj;rewrite Ne by auto;now rewrite n2w_w2n).
assert(SzE:Ya een(strlit "expand_by")(n2w(w2n dl)))by(rewrite n2w_w2n;unfold een,Ya;cbn;reflexivity).
pose proof(expansion_result_length een z3 ev(w2n cur) (w2n dl)v3 Me Fr Active L SzE Cr3)as L32.
rewrite<-word_add_n2w,!n2w_w2n in L32.
change(w2n cur<=2965299200)in Limit.
destruct(YdHR _ _ _ _ Tail4)as(Mt&_).
exists(cur+dl)%w;split;[unfold Yj;rewrite Mtl,Elast;transitivity(memory u(ev+n2w 32)%w);[reflexivity|rewrite Mt;exact L32]|].
rewrite wadd by(change(dimword 64)with 18446744073709551616;lia).
split;[lia|rewrite N.Div0.add_mod,Al,Ald;reflexivity].
Qed.
  Definition Ye1w {F}(s:state 64 F)(cur:word 64)(width:N):Prop:=forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock s))= (Some(panSem.Return(Yjp a b c d)),z) ->w2n(Yhv a b c d)+width<=w2n cur.
End Qare.
Module Qarf.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ QZ Qc2 Qao Qa3 QnV Qa6 QaZ QJ QaN Qbn.
Import alignment.
Import Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE.
Import QnV Qbo Q0g QuG.
Import alist.
Import Qul Qro Qn5 QJ Qaa QDB QCH QGM Qrf Qe0 Qbo Qqu Qbf QiQ Qc2 Qbn QaG Qbc Qh9 Qfu Q8W Qare QagG.
Local Opaque evaluate Yi guestAst.
Theorem Ye1x {F}(P:word 64->Prop)(e u:state 64 F)tg(ev cur gas:word 64):mapped e ->YH ev ->YE e ev ->Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(Yjp a b c d)),z) ->w2n(Yhv a b c d)+1<=w2n cur \/w2n(Yhv a b c d)+1<=68719476736 \/P(Yhv a b c d))) ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->reached YdHW e tg u ->YdHY tg=true ->tg=YdHX/\exists len offset,Yj u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev M32 M64 Gb Al Limit R Mq;destruct(Yj e ev 16)as[sp0]eqn:S16.
pose proof(proj1 M)as C;destruct(YtE ev Fr)as(Hi&_);change scratchEnd with 2965299200 in Hi.
destruct ms_shape as(B0&B1&B2&Bc&B3&B4&Bs&B5).
destruct mr_callees as(Mp&Mc&Msw&Mpc&_).
assert(Off:forall o o',o<280 ->o'<280 ->o<>o' ->(ev+n2w o)%w<>(ev+n2w o')%w).
{ intros o o' H1 H2 Ne Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yo in Eq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(FSP:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Yhr)))by(vm_compute;reflexivity).
  rewrite B0 in R.
destruct(YdHc e _ _ _ _ _ _ u C Mp Mq R)as(v1&z1&b1&ls1&rt1&E1&Run1&Sh1&R1).
rewrite(entry_body e _ _ _ _ _ _ _ _ C E1 FSP)in Run1.
assert(M1:mapped(set_locals ls1(dec_clock e)))by exact M.
destruct(YFC(set_locals ls1(dec_clock e))z1 ev sp0 v1 Ev(Ye1 _ ev 16 sp0 Ev(Ycm _ ev 16 M1 Fr ltac:(lia)eq_refl)S16)Run1)as(G1&C16&Mem1).
set(e1:=set_var(strlit "start")v1(set_locals(locals e)z1))in R1.
assert(Me1:mapped e1)by exact(YI _ _ _ _ Run1 M1).
assert(Ge1:globals e1=globals e)by exact G1.
assert(Ke1:forall o,o<280 ->o<>16 ->memory e1(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;exact(Mem1 _(Off o 16 Ho ltac:(lia)N)). }
  rewrite B1 in R1.
assert(C1:code e1=Yi)by exact(proj1 Me1).
destruct(YdHc e1 _ _ _ _ _ _ u C1 Mp Mq R1)as(v2&z2&b2&ls2&rt2&E2&Run2&Sh2&R2).
rewrite(entry_body e1 _ _ _ _ _ _ _ _ C1 E2 FSP)in Run2.
assert(Ev1:FLOOKUP(globals e1)(strlit "ev")=Some(ValWord ev))by(rewrite Ge1;exact Ev).
assert(M2:mapped(set_locals ls2(dec_clock e1)))by exact Me1.
destruct(YFC(set_locals ls2(dec_clock e1))z2 ev(sp0-n2w 1)%w v2 Ev1(Ye1 _ ev 16 _ Ev1(Ycm _ ev 16 M2 Fr ltac:(lia)eq_refl)C16)Run2)as(G2&_&Mem2).
set(e2:=set_var(strlit "value")v2(set_locals(locals e1)z2))in R2.
assert(Me2:mapped e2)by exact(YI _ _ _ _ Run2 M2).
assert(Ge2:globals e2=globals e)by(transitivity(globals e1);[exact G2|exact Ge1]).
assert(Ke2:forall o,o<280 ->o<>16 ->memory e2(ev+n2w o)%w=memory e(ev+n2w o)%w).
{ intros o Ho N;transitivity(memory e1(ev+n2w o)%w);[exact(Mem2 _(Off o 16 Ho ltac:(lia)N))|exact(Ke1 o Ho N)]. }
assert(Ls2:FLOOKUP(locals e2)(strlit "start")=Some v1).
{ unfold e2,e1;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
  rewrite B2,Bc in R2.
assert(C2:code e2=Yi)by exact(proj1 Me2).
destruct(YdHd e2 _ _ _ _ u C2 Mc Mq R2)as(e3&Call3&R3).
destruct(call_none _ _ _ _ Call3)as(b&ls&rt&vr&z&Entry&Run& ->).
assert(FCW:FLOOKUP Yi(strlit "charge_with_memory")=Some([(strlit "base",One);(strlit "start",Yhr);(strlit "size",Yhr)],(Yh guestFn_charge_with_memory,One)))by(vm_compute;reflexivity).
rewrite(entry_body e2 _ _ _ _ _ _ _ _ C2 Entry FCW)in Run.
destruct(YFA v1 Sh1)as(a1&b1' &c1&d1& ->).
assert(Locs:FLOOKUP ls(strlit "base")=Some(ValWord(n2w 3)) /\FLOOKUP ls(strlit "start")=Some(Yjp a1 b1' c1 d1) /\ FLOOKUP ls(strlit "size")=Some(Yjp(n2w 1)(n2w 0)(n2w 0)(n2w 0))).
{ destruct Entry as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Ls2 in Args;cbn in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C2,FCW in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate Look].
cbn;repeat split;reflexivity. }
destruct Locs as(Lb&Lst&Lsz).
set(en:=set_locals ls(dec_clock e2))in Run.
assert(Men:mapped en)by exact Me2.
assert(Evn:YE en ev)by(unfold YE;change(FLOOKUP(globals e2)(strlit "ev")=Some(ValWord ev));rewrite Ge2;exact Ev).
assert(Kn:forall o,o<280 ->o<>16 ->Yj en ev o=Yj e ev o).
{ intros o Ho N;unfold Yj;exact(Ke2 o Ho N). }
assert(Safe:w2n gas<18446744073709551615 \/ (w2n(Yhv a1 b1' c1 d1)+1<=w2n cur \/w2n(Yhv a1 b1' c1 d1)+1<=68719476736 \/P(Yhv a1 b1' c1 d1))).
{ destruct Gb as[Low|Fits];[now left|right].
destruct E1 as(vs& [= <-] &Look&_).
pose proof(proj1(proj2(YdRt e(strlit "stack_pop") [] [] (Yh guestFn_stack_pop)Yhr b1 ls1 rt1 C FSP Look)))as Empty.
change(ls1=FEMPTY)in Empty;rewrite Empty in Run1.
exact(Fits z1 a1 b1' c1 d1 Run1). }
set(off:=Yhv a1 b1' c1 d1)in*.
assert(Class:exists len,Yj z ev 32=panSem.Word len/\(w2n off<w2n len \/P off)).
{ destruct(classic(P off))as[Hp|Hn].
- destruct(Yj z ev 32)as[len];exists len;auto.
- assert(Bound:w2n gas<18446744073709551615 \/w2n off+1<=w2n cur \/w2n off+1<=68719476736)by tauto.
destruct(Ye1v en z vr ev cur gas(n2w 3)a1 b1' c1 d1(n2w 1)(n2w 0)(n2w 0)(n2w 0)Men Fr Evn Lb Lst Lsz ltac:(rewrite Kn by lia;exact M32)ltac:(rewrite Kn by lia;exact M64)Bound Al Limit Run)as[Zero|(len&Z32&Cov&_)].
{ vm_compute in Zero;discriminate Zero. }
change(w2n(Yhv(n2w 1)(n2w 0)(n2w 0)(n2w 0)))with 1 in Cov.
exists len;split;[exact Z32|left;unfold off;lia]. }
destruct Class as(len&Z32&Cov);unfold off in Cov.
set(e3:=set_locals(locals e2)z)in R3.
assert(Me3:mapped e3)by exact(YI _ _ _ _ Run Men).
assert(C3:code e3=Yi)by exact(proj1 Me3).
  rewrite B3 in R3.
destruct(YdHc e3 _ _ _ _ _ _ u C3 Msw Mq R3)as(v4&z4&b4&ls4&rt4&E4&Run4&Sh4&R4).
assert(FSW:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",Yhr)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
rewrite(entry_body e3 _ _ _ _ _ _ _ _ C3 E4 FSW)in Run4.
assert(Lv:FLOOKUP ls4(strlit "v")=Some(Yjp a1 b1' c1 d1)).
{ destruct E4 as(vs&Args&Look&_).
cbn[extra.OPT_MMAP eval]in Args;unfold e3 in Args;cbn[set_locals locals]in Args;rewrite Ls2 in Args;injection Args as<-.
unfold lookup_code in Look;rewrite C3,FSW in Look;destruct(_&&_)%bool in Look;[injection Look as _<- _|discriminate Look].
cbn;reflexivity. }
pose proof(YdH4(set_locals ls4(dec_clock e3))z4 a1 b1' c1 d1 v4 Lv Run4)as ->.
pose proof(YdA _(Yb2 5)_ sat_read_only(set_locals ls4(dec_clock e3))z4 _ C3 Run4)as Data4.
pose proof(f_equal fst Data4:memory z4=memory e3)as Mz4;pose proof(f_equal snd Data4:globals z4=globals e3)as Gz4.
set(e4:=set_var(strlit "s")(ValWord(Yhv a1 b1' c1 d1))(set_locals(locals e3)z4))in R4.
  assert(C4:code e4=Yi)by(unfold e4;cbn[set_var set_locals code];rewrite(evaluate_code_invariant _ _ _ _ Run4);exact C3).
rewrite B4 in R4.
assert(Ue:tg=YdHX/\u=e4).
{ destruct(Ya4 _ _ _ _ R4)as[(Eq&_)|(p&st&Step&More)];[rewrite<-Eq in Mq;discriminate Mq|].
inversion Step;subst.
- destruct(Ya4 _ _ _ _ More)as[(<- & <-)|(p' &st' &Step' &_)];[split;reflexivity|rewrite Bs in Step';inversion Step'].
- exfalso;rewrite B5 in More.
assert(Cst:code st=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ H4);exact C4).
destruct(YdHd st _ _ _ _ u Cst Mpc Mq More)as(t' &_&Rr).
destruct(Ya4 _ _ _ _ Rr)as[(Eq&_)|(p' &st' &Step' &_)];[rewrite<-Eq in Mq;discriminate Mq|inversion Step']. }
destruct Ue as(-> & ->).
split;[reflexivity|exists len,(Yhv a1 b1' c1 d1);split].
- unfold Yj;change(memory z4(ev+n2w 32)%w=panSem.Word len);rewrite Mz4;exact Z32.
- split;[apply YaT|exact Cov].
Qed.
Theorem Ye1y {F}(P:word 64->Prop)(e u:state 64 F)tg(ev cur gas:word 64):mapped e ->YH ev ->YE e ev ->Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(Yjp a b c d)),z) ->w2n(Yhv a b c d)+1<=w2n cur \/P(Yhv a b c d))) ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->reached YdHW e tg u ->YdHY tg=true ->tg=YdHX/\exists len offset,Yj u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\(w2n offset<w2n len \/P offset).
Proof.
intros M Fr Ev L G[Low|Fits]Al Roof At Mark.
- exact(Ye1x P e u tg ev cur gas M Fr Ev L G(or_introl Low)Al Roof At Mark).
- apply(Ye1x P e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d R;destruct(Fits z a b c d R);tauto.
Qed.
Lemma Ye1z {F}(e u:state 64 F)tg(ev cur gas:word 64):mapped e ->YH ev ->YE e ev ->Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->reached YdHW e tg u ->YdHY tg=true ->tg=YdHX/\exists len offset,Yj u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\(w2n offset<w2n len \/heapEnd<=w2n offset).
Proof.
intros M Fr Ev L G Al Roof At Mark;apply(Ye1x(fun off=>heapEnd<=w2n off)e u tg ev cur gas M Fr Ev L G);try assumption.
right;intros z a b c d Run;change heapEnd with 33806089704;lia.
Qed.
Theorem Ye20 {F}(e u:state 64 F)tg(ev cur gas:word 64):mapped e ->YH ev ->YE e ev ->Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->(w2n gas<18446744073709551615 \/Ye1w e cur 1) ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->reached YdHW e tg u ->YdHY tg=true ->tg=YdHX/\exists len offset,Yj u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\w2n offset<w2n len.
Proof.
intros M Fr Ev Len Gas Funds Al Limit At Mark.
assert(Class:w2n gas<18446744073709551615 \/(forall z a b c d,evaluate(Yh guestFn_stack_pop,set_locals FEMPTY(dec_clock e))=(Some(panSem.Return(Yjp a b c d)),z) ->w2n(Yhv a b c d)+1<=w2n cur \/False)).
{ destruct Funds as[Low|Fits];[auto|right;intros;left;eapply Fits;eassumption]. }
destruct(Ye1y(fun _=>False)e u tg ev cur gas M Fr Ev Len Gas Class Al Limit At Mark)as(-> &len&off&L&O& [Fit|Bad]);[split;[reflexivity|exists len,off;auto]|contradiction].
Qed.
Theorem Ye21 {F}(e u:state 64 F)tg(ev cur gas:word 64):mapped e ->YH ev ->YE e ev ->Yj e ev 32=panSem.Word cur ->Yj e ev 64=panSem.Word gas ->w2n gas<18446744073709551615 ->w2n cur mod 32=0 ->w2n cur<=scratchEnd ->reached YdHW e tg u ->YdHY tg=true ->tg=YdHX/\exists len offset,Yj u ev 32=panSem.Word len/\Ya u(strlit "s")offset/\w2n offset<w2n len.
Proof. intros;eapply(Ye20 e u tg ev cur gas);eauto. Qed.
End Qarf.
Module Qarg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qa3 Qa5 Qbr FrameIterationWork QN QJ Qab QaI QaG QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Lemma Ye22 {F}(s:state 64 F)ev n:YE s ev ->YeY s n ->Ybk s ev 64<n.
Proof.
intros Active(child&rec&chain&E&C&Spill& ->);unfold YE in Active;rewrite Active in E;injection E as<-.
assert(Shape:exists tail,chain=(ev,rec)::tail)by(inversion Spill;subst;eauto).
destruct Shape as(tail& ->);change(Ybk s ev 64<Ybk s ev 64+Ybk s ev 192+1+Ygn s ev rec+YgY s tail);lia.
Qed.
End Qarg.
Module QkT.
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
Import QT QZ Qao QbI Qcq Qbv Qcp Qa6 QaG.
Open Scope N_scope.
Import Qgi QtQ Qbb Qa3.
Import asm.
Import extra.
Import Qarf QJ Qcq QQL Qg3 Qarg Qa3 Qcp Qet.
Import Parameters.
Definition YL5(mem:YEr) (ev:word 64):bool:= (w2n(Y8 mem ev 32)mod 32=? 0) && (w2n(Y8 mem ev 64) <? 18446744073709551615).
Lemma Ye23 {F}(s:state 64 F)ev:YdH s ev ->w2n(Y8(memory s)ev 64)<=200000000 ->YL5(memory s)ev=true.
Proof.
intros(cur&L&A)Gas;unfold YL5;apply andb_true_iff;split;[apply N.eqb_eq|apply N.ltb_lt;lia].
unfold Yj in L;unfold Y8;rewrite L;exact A.
Qed.
Lemma Ye24 {F}(s:state 64 F)ev d n:YE s ev ->YdH s ev ->YAa d s=Some n ->n<=200000001 ->YL5(memory s)ev=true.
Proof.
intros Ev Len Check Limit;apply(Ye23 s ev Len).
assert(P:YeY s n)by(apply YZ9;exists d;exact Check).
pose proof(Ye22 s ev n Ev P)as Below;rewrite YcBf;lia.
Qed.
Lemma Ye25 {F}(s:state 64 F)ev rec:YH ev ->Ya6 s ev rec ->Yad s ev ->YL5(memory s)ev=true ->exists cur gas,Yj s ev 32=Word cur/\Yj s ev 64=Word gas/\w2n gas<18446744073709551615/\ w2n cur mod 32=0/\w2n cur<=scratchEnd.
Proof.
intros Fr(_&_&_&b&h&c&f&top&_&_&_&_&_&_&_&_&Fp&_&Ord&Below) (fp&Fp' &Floor&Count&Fit)Test;rewrite Fp in Fp';injection Fp' as<-.
apply andb_true_iff in Test as(Al&Cap);apply N.eqb_eq in Al;apply N.ltb_lt in Cap.
exists(Y8(memory s)ev 32),(Y8(memory s)ev 64).
split;[apply Ybs|split;[apply Ybs|split;[exact Cap|split;[exact Al|]]]].
pose proof(proj1(proj2 Fr))as Bound;change(w2n ev+280<=scratchEnd)in Bound;lia.
Qed.
End QkT.
Module QDH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QFX Qa3 Qh7 Qa5 Qbr Qb8 FrameIterationWork QN QJ Qab QY QG QQ Qac QaI Qhh QaR.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qcs Qg3 QuR Qp3 Qet Qai.
Definition Ye26 {F} root(start:state 64 F)credit:=forall s t n,reached root start Yb7 s ->mapped s ->Ymw s ->clock s<>0 ->YeY s n ->n<=credit ->evaluate(YR,dec_clock s)=(None,t) ->Ymw t ->exists m,YeY t m/\m<n.
Lemma Ye27 {F} root(start head pre:state 64 F)credit:mapped start ->reached root start driver head ->(exists n,YeY head n/\n<=credit) ->Ye26 root start credit ->Qbr.driver_prefix head pre ->Ymw pre ->exists n,YeY pre n/\n<=credit.
Proof.
intros M H(n&Seed&Initial)Next Prefix;induction Prefix as[|x y Past IH On Step].
- intros _;exists n;split;[exact(YKV head(Yc8 head)n eq_refl eq_refl Seed)|exact Initial].
- intro Active;destruct(Ye8 x On)as(w&G&Pos&Tick).
destruct(IH(ex_intro _ w(conj G Pos)))as(m&P&Bound).
pose proof(reached_trans _ _ _ _ _ _ H(Yck head x Past))as At.
destruct(Next x y m At(path_mapped _ _ _ _ M At)(ex_intro _ w(conj G Pos))Tick P Bound Step Active)as(last&End&Less);exists last;split;[exact End|lia].
Qed.
Theorem Ye28 {F}(start:state 64 F)credit:mapped start ->Ydxx start credit ->YC QG.entry_call start 0 ->YB QG.entry_call start 0 ->Ye26 QG.entry_call start credit -> (forall s,reached QG.entry_call start Yb7 s ->Ymw s ->exists n,YeY s n/\n<=credit) /\YUF QG.entry_call start.
Proof.
intros M Roots U P Next.
assert(Heads:forall s,reached QG.entry_call start Yb7 s ->Ymw s ->exists n,YeY s n/\n<=credit).
{ intros s At Active;destruct(YLR start s(proj1 M)At)as(head&Driver&Path).
destruct(Roots 0 U P head(N.le_0_l _)Driver)as(n&Read&Limit).
refine(Ye27 _ start head s credit M Driver _ Next Path Active).
exists n;split;[apply YZ9;exists 1%nat;exact Read|exact Limit]. }
split;[exact Heads|].
intros s t n At Ms Active Tick Pot Run End;destruct(Heads s At Active)as(m&Init&Bound).
rewrite(YEp s m n Init Pot)in Bound;exact(Next s t n At Ms Active Tick Pot Bound Run End).
Qed.
End QDH.
Module Qarh.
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
Import QG Qg1 Q1Z Qmo.
Open Scope N_scope.
Import QJ QaMx QT QN QaMz QQ Q5n Qj4 QjY Qah Qaw QcH Qb6 Qcj Qas Qa5 QaKo QHF QH7 QaKe QDR Qqm.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QG QJ SiteTracker QT QN Qab QQ Qaw Qah QcH Qb6.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QafI Qafa.
Import Base.
Import panSem panProps.
Import ffi.
Import Ast GasLimit.
Import Challenge NatE Observations SourceSemantics SubmissionModel.
Import Submission.
Import Q5n QT Qg1 Qaw Qah Qb6 QQ QJ Qj4 QN QDR Q1Z QG Qmo QjY.
Open Scope N_scope.
Import QafH Qafb Qaff QahF Qah4.
Import Qahm Qafa.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QG Qg1 Q1Z Qmo.
Open Scope N_scope.
Import QaMx QaMz Qaw QcH Qcj Qas Qa5 QaKo QHF QH7 QaKe.
Import QaI Qer Qa3 QQ QG QT QN QJ Qah Qg1 Qb6 Q1Z QafI QDR Q5n Qmo Qj4 QjY.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Opaque Yc9l baselineSubmission YXy.
Import QahF Qah4.
  Definition Ye29 {F}(start:state 64 F):=Yg3 start ->YdVP start.
Theorem Ye2A input ctxt s0 k:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in Yg3 start ->YcHv start ->Ye29 start ->YdVs start ->YdPk start ->Yd5f start ->let root:=QG.entry_call in Yb0 root start(Yh guestFn_mpt_set)YcCf/\ Yb0 root start(Yh guestFn_mpt_root)YcA8/\ Yb0 root start(Yh guestFn_htab_truncate)(8+Yaa9(2^64)) /\ (forall u,reached root start(Yh guestFn_decode_witness_to_mpt)u ->mapped u ->Y7 u).
Proof.
intros Initial start Sites Witness Arrays Withdrawals Pools Repair root.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 Initial)(YQ guestAst _ s0 Initial)).
pose proof(Yab _ _ _ Initial)as B;change(base_addr start=n2w sourceBase)in B.
destruct(Ygb start M B(Ygc _(proj1 M)Sites))as(P&S).
assert(Entries:Y7p start).
{ apply(YdVt input ctxt s0 k Initial Sites(Arrays Sites)).
exact Withdrawals. }
pose proof(YdXl input ctxt s0 k Initial Sites Entries Witness)as Trees.
pose proof(YcHR start M B Sites Trees)as Rows.
pose proof(YcDJ start M(YcGL start M B Sites(YcGv start M B Rows)))as U.
pose proof(YdPj start M B Sites(YdQU input ctxt s0 k Initial Sites(initialized_execution_index_rows input ctxt s0 k Initial)Entries Pools))as R.
pose proof(YcPJ start(proj1 M)(Yd5g start M Repair))as Truncate.
refine(conj U(conj R(conj Truncate _))).
intros u At _;exact(Yma start u(Yh guestFn_decode_witness_to_mpt)0 M B P S eq_refl At(N.le_0_l _)).
Qed.
End Qarh.
Module Qari.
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
Lemma Ye2B {F}(s:state 64 F)args b ls rt:code s=Yi ->entry_call s(strlit "set_retdata")args b ls rt ->exists p n,extra.OPT_MMAP(eval s)args=Some[ValWord p;ValWord n] /\b=Yh guestFn_set_retdata/\ FLOOKUP ls(strlit "n")=Some(ValWord n).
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
End Qari.
Module QLx.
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
Import QT Qbc QaP QaE QDQ QwT QaN QJ Qab QN Qa1.
Import alignment.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Definition Ye2C:list(N*exp 64):=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,Const(n2w 1));(24,RField 1(Var Local(strlit "old")))].
Definition YMH:prog 64:=Seq(Assign Global(strlit "journal_n")(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])) (Seq(Call(Some(None,None))(strlit "htab_del")[Var Local(strlit "t");Var Local(strlit "key")])(panLang.Return(Const(n2w 0)))).
Definition Ye2D:=Dec(strlit "r")One Yd2Q(Yd2L Ye2C YMH).
Theorem Ye2E {F} root(start s t:state 64 F)log n table copy x y ret:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbN ->w2n log+YP<=dimword 64 ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val x;Val y]) ->reached root start Ye2D s ->evaluate(Ye2D,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start YMH z/\evaluate(YMH,z)=(Some(panSem.Return ret),fin) /\ Yl t=Yl fin/\clock t=clock fin/\globals z=globals s/\memaddrs z=memaddrs s/\be z=be s/\ locals z=locals s|+(strlit "r",ValWord(YhA log n)) /\ YvP(fun a=>w2n log<=w2n a<w2n log+YP)(memory s)(memory z).
Proof.
intros J N Room Fit T K O At Run;pose proof(Yd2S s log n J N)as Addr.
destruct(YC4 _ _ _ _ _ _ _ _ _ At Run)as(slot&last&Read&Shape&In&Ev);rewrite Addr in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&fin&E&Body& ->);rewrite Addr in E;injection E as<-;rewrite Ev in Body;injection Body as<-.
set(en:=set_var(strlit "r")(ValWord(YhA log n))s)in*.
destruct(YyS log n Room Fit)as(Pos&End).
assert(Sizes:forall off e,List.In(off,e)Ye2C ->off+8<=32)by(intros off e[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;lia).
assert(Types:forall(u:state 64 F)off e,locals u=locals en ->List.In(off,e)Ye2C ->exists v,eval u e=Some(Val v)).
{ intros u off e L[Q|[Q|[Q|[Q|[]]]]];injection Q as<- <-;cbn[eval];try rewrite L;unfold en;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;first[exists table;exact T|exists copy;exact K|exists(Word(n2w 1));reflexivity|rewrite O;exists y;reflexivity]. }
destruct(Yd2P root start en last Ye2C YMH(YhA log n)ret Sizes ltac:(lia)ltac:(apply YaT)Types In Ev)as(z&Next&Final&L&G&D&B&W).
exists z,last;split;[exact Next|split;[exact Final|split;[reflexivity|split;[reflexivity|split;[exact G|split;[exact D|split;[exact B|split;[exact L|]]]]]]]].
intros a Away;apply(W a);unfold Yd2N;intro Inside;apply Away;lia.
Qed.
End QLx.
Module Qarj.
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
Import Qa1 Qaa QT QN Qbc QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qab QaZh QaN QaD Qa1 QaX QuO QaE QaP Qaa QaM QDQ QLx QwT.
Definition Ye2F {F}(s:state 64 F)slot table copy flag old:=Yj s slot 0=table/\Yj s slot 8=copy/\Yj s slot 16=flag/\Yj s slot 24=old.
Definition Ye2G(deleting:bool):=if deleting then Ye2C else Yd2M.
Definition Ye2H(deleting:bool)(oldFlag:word_lab 64):=if deleting then Word(n2w 1)else oldFlag.
Lemma Ye2I {F} root(start s t:state 64 F)(deleting:bool)tail slot table copy flag old ret:w2n slot+32<=dimword 64 ->Ya s(strlit "r")slot ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->reached root start(Yd2L(Ye2G deleting)tail)s ->evaluate(Yd2L(Ye2G deleting)tail,s)=(Some(panSem.Return ret),t) ->exists z,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),t) /\globals z=globals s/\Ye2F z slot table copy(Ye2H deleting flag)old/\ YvP(Yd2N slot)(memory s)(memory z).
Proof.
intros Room R T K O At Run.
set(fe:=if deleting then Const(n2w 1):exp 64 else RField 0(Var Local(strlit "old"))).
assert(Fields:Ye2G deleting=[(0,Var Local(strlit "t"));(8,Var Local(strlit "kc"));(16,fe);(24,RField 1(Var Local(strlit "old")))])by(destruct deleting;reflexivity).
assert(Fe:forall st:state 64 F,locals st=locals s ->eval st fe=Some(Val(Ye2H deleting flag))).
{ intros st L;unfold fe;destruct deleting;cbn[Ye2H eval];[reflexivity|rewrite L,O;reflexivity]. }
rewrite Fields in At,Run;cbn[Yd2L fold_right]in Run,At.
let step:=ltac:(fun st off exp val Run At=>let u:=fresh "next" in let Write:=fresh "Write" in let Tail:=fresh "Tail" in destruct(YaE(Store(Yd2K off)exp)_ st t ret eq_refl Run)as(u&Write&Tail);let Next:=fresh "Visit" in pose proof(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Write))as Next;let A:=fresh "Address" in assert(A:eval st(Yd2K off)=Some(ValWord(slot+n2w off)%w))by(apply Yd2O;unfold Ya in*;repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;exact R);let V:=fresh "Value" in assert(V:eval st exp=Some(Val val))by(cbn[eval];repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;first[exact T|exact K|rewrite O;reflexivity|apply Fe;repeat match goal with Eq:locals ?q=locals ?p|- context[locals ?q]=>rewrite Eq end;reflexivity]);let Hit:=fresh "Hit" in let Miss:=fresh "Miss" in destruct(Yblr _ _ _ _ _ _ A V Write)as(_&Hit&Miss);let Global:=fresh "G" in pose proof(proj2(Ybl _ _ _ _ Write))as Global;let Eq:=fresh "Loc" in pose proof(proj1(Ybl _ _ _ _ Write))as Eq;clear Run At Write A V)in repeat lazymatch goal with Run:evaluate(Seq(Store(Yd2K ?off)?e)?q,?st)=_,At:reached ?root ?start(Seq(Store(Yd2K ?off)?e)?q)?st|- _=>lazymatch off with 0=>step st off e table Run At|8=>step st off e copy Run At|16=>step st off e(Ye2H deleting flag)Run At|24=>step st off e old Run At end end.
lazymatch goal with At:reached root start tail ?z,Ev:evaluate(tail,?z)=_|- _=>exists z;refine(conj At(conj Ev(conj _(conj _ _))))end.
all:try solve[congruence].
all:try solve[unfold Ye2F,Yj;repeat split;repeat first[assumption|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a|- memory ?v ?addr=_=>rewrite H by(intro E;apply(f_equal(@w2n 64))in E;rewrite !Yo in E by lia;lia)end]].
all:intros a Outside;unfold Yd2N in Outside;repeat first[reflexivity|match goal with H:forall a,a<>?written ->memory ?v a=memory ?u a|- memory ?v ?addr=_=>rewrite H by(intros ->;apply Outside;rewrite Yo by lia;lia)end].
Qed.
Definition Ye2J deleting tail:=Dec(strlit "r")One Yd2Q(Yd2L(Ye2G deleting)tail).
Theorem Ye2K {F} root(start s t:state 64 F)deleting tail log n table copy flag old ret:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->w2n n<YbN ->w2n log+YP<=dimword 64 ->FLOOKUP(locals s)(strlit "t")=Some(Val table) ->FLOOKUP(locals s)(strlit "kc")=Some(Val copy) ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->reached root start(Ye2J deleting tail)s ->evaluate(Ye2J deleting tail,s)=(Some(panSem.Return ret),t) ->exists z fin,reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\ globals z=globals s/\Ye2F z(YhA log n)table copy(Ye2H deleting flag)old/\ forall i off,w2n i<w2n n ->off+8<=32 ->Yj z(YhA log i)off=Yj s(YhA log i)off.
Proof.
intros J N Room Fit T K O At Run;pose proof(Yd2S s log n J N)as Addr.
unfold Ye2J in At,Run.
destruct(YC4 _ _ _ _ _ _ _ _ _ At Run)as(slot&last&Read&Sh&In&Ev);rewrite Addr in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&fin&E&Body& ->);rewrite Addr in E;injection E as<-;rewrite Ev in Body;injection Body as<-.
set(en:=set_var(strlit "r")(ValWord(YhA log n))s)in*.
destruct(YyS log n Room Fit)as(Pos&End).
destruct(Ye2I root start en last deleting tail(YhA log n)table copy flag old ret ltac:(lia)ltac:(apply YaT)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K)ltac:(unfold en;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact O)In Ev)as(z&Next&Final&Names&Payload&Away).
exists z,last;refine(conj Next(conj Final(conj eq_refl(conj Names(conj Payload _))))).
intros i off Earlier Size;destruct(YyS log i ltac:(lia)Fit)as(I&Ei).
unfold Yj;apply Away;unfold Yd2N;rewrite Yo by lia;lia.
Qed.
End Qarj.
Module QWi.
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
Import QN QT QU Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qae Qad Qbb QqB Qaa QaP QuD QBD.
Theorem Ye2L {F}(s t:state 64 F)l width cap frame rv:code s=Yi ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w cap) ->0<width ->0<cap ->width*cap<dimword 64 -> (forall a,cells frame a ->w2n a+8<=w2n l) ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->exists data hp,rv=ValWord l/\w2n l+24<=w2n data/\Yn t hp/\w2n data+cap*width<=w2n hp<=w2n Yy/\ YCJ t l data hp 0 cap width frame.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Older Run.
destruct(YdJA s t l rv C Hp Limit Run)as(w&k&A&B&Stop&Room& -> &Header&Words).
unfold Ya in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as<-;injection B as<-.
set(data:=Yac l(n2w 24))in*;set(hp:=Yac data((n2w width*n2w cap)%w))in*.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,hp;split;[reflexivity|split;[exact(proj1 Header)|split;[exact Stop|split;[rewrite N.mul_comm;exact Room|]]]].
split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[nia|]]]]].
intros a A;specialize(Older a A);split;[lia|split;[left;lia|]].
intros off In Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq;destruct In as[<-|[<-|[<-|[]]]];pose proof(w2n_lt data);lia.
Qed.
End QWi.
Module QIT.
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
Import QN QT QU Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qae Qad Qbb QqB QaP Qf4 QBD Qv5.
Definition YRU {F}(s:state 64 F)out l data used slots width:=Ye4 s l data used slots/\used<=slots/\0<slots/\0<width/\w2n l+24<=w2n data/\ YdU5 out l 24/\YdU5 out data(slots*width).
Theorem Ye2M {F}(s t:state 64 F)l width cap rv:code s=Yi ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "esz")(n2w width) ->Ya s(strlit "cap")(n2w cap) ->0<width ->0<cap ->width*cap<dimword 64 ->evaluate(Yh guestFn_lst_new,s)=(Some(panSem.Return rv),t) ->exists data stop,rv=ValWord l/\Yn t stop/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yy/\ forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->YRU t out l data 0 cap width.
Proof.
intros C Hp Limit Width Cap Wpos Cpos Fit Run.
destruct(YdJA s t l rv C Hp Limit Run)as(w&k&A&B&Stop&Room& -> &Header&Words).
unfold Ya in Width,Cap,A,B;rewrite Width in A;rewrite Cap in B;injection A as<-;injection B as<-.
set(data:=Yac l(n2w 24))in*;set(stop:=Yac data((n2w width*n2w cap)%w))in*.
rewrite word_mul_n2w,w2n_n2w,N.mod_small in Room by exact Fit.
exists data,stop;split;[reflexivity|split;[exact Stop|split;[exact(proj1 Header)|split;[rewrite N.mul_comm;exact Room|]]]].
intros out Order;split;[exact Words|split;[lia|split;[exact Cpos|split;[exact Wpos|split;[exact(proj1 Header)|]]]]].
unfold YdU5;rewrite N.mul_comm;intuition lia.
Qed.
End QIT.
Module QV1.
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
Import QN QT QU QZ QaH Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb QqB Qaa QaP Qf4 QIT QaH QZ.
Definition Ye2N(l data:word 64)(count cap:N):heap_assertion.
Proof.
refine {|cells:=fun a=>exists off,List.In off[0;8;16] /\a=(l+n2w off)%w;holds:=fun m=>m(l+n2w 0)%w=panSem.Word data/\m(l+n2w 8)%w=panSem.Word(n2w count) /\m(l+n2w 16)%w=panSem.Word(n2w cap)|}.
intros m m' Same(D&Nn&K);split;[rewrite Same;[exact D|exists 0;cbn;auto]|split;rewrite Same;[exact Nn|exists 8;cbn;auto|exact K|exists 16;cbn;auto]].
Defined.
Definition Ye2O(ad:word 64)off l data count cap:=YbBl(Yi6(ad+n2w off)%w(panSem.Word l))(Ye2N l data count cap).
Theorem Ye2P {F}(s t:state 64 F)out ad off l data count cap width:Ya s(strlit "ad")ad ->Ya s(strlit "l")l ->off+8<=40 ->w2n ad+40<=w2n l ->YRU s out l data count cap width ->evaluate(Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")),s)=(None,t) ->holds(Ye2O ad off l data count cap)(memory t) /\YRU t out l data count cap width.
Proof.
intros A L Small Before Layout Put;pose proof Layout as(Words&Rest).
destruct(YbS s t _(Var Local(strlit "l"))_ l(Ybh s _ _(n2w off)A)L Put)as(_&Field&Other).
assert(Away:forall i,List.In i[0;8;16] ->(l+n2w i)%w<>(ad+n2w off)%w).
{ intros i Member Eq;apply(f_equal w2n)in Eq;destruct Layout as(_&_&_&_&Below&_);destruct Member as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:Ye4 t l data count cap).
{ destruct Words as(D&Nn&K);unfold Ye4,Yj;rewrite !Other;auto;apply Away;cbn;auto. }
split;[|exact(conj Post Rest)].
split;[|exact(conj Field Post)].
intros x -> (i&Member&Eq);exact(Away i Member(eq_sym Eq)).
Qed.
Theorem Ye2Q {F}(s t:state 64 F)out ad off l data count cap width:holds(Ye2O ad off l data count cap)(memory s) ->YRU s out l data count cap width -> (forall a,cells(Ye2O ad off l data count cap)a ->memory t a=memory s a) ->Yj t ad off=panSem.Word l/\YRU t out l data count cap width.
Proof.
intros Owned(_&Rest)Frame;destruct(holds_local _ _ _ Frame Owned)as(_&Field&Words);exact(conj Field(conj Words Rest)).
Qed.
End QV1.
Module QZg.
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
Import QN QT QU QZ QaH QaM Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb QqB Qaa QaP QaH QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT Qca Qaa.
Definition Ye2R off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "t")).
Lemma Ye2S {F}(s t:state 64 F)ad tab stop off:Ya s(strlit "ad")ad ->Ya s(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->Yys s tab stop 32 32 ->evaluate(Ye2R off,s)=(None,t) ->YBE t ad tab stop(Build_record_table off 32 32 4) /\globals t=globals s/\locals t=locals s/\ forall a,a<>(ad+n2w off)%w ->memory t a=memory s a.
Proof.
intros A T Small Below(Hp&Al&Bounds&Layout)Run.
destruct(YbS s t _(Var Local(strlit "t"))_ tab(Ybh s _ _(n2w off)A)T Run)as(D&Field&Other).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom;pose proof(Ybl _ _ _ _ Run)as Bind.
split;[split;[split;[rewrite Dom;exact D|exact Field]|split;[exact(proj1 Bounds)|]]|tauto].
apply(YPh s t stop stop tab 32 32 YA5 Layout(N.le_refl _)Dom).
intros i I;unfold Yj;apply Other;intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Definition Ye2T:list(exp 64):=YHL 32 4.
Lemma Ye2U {F}(s t:state 64 F)tab b ls sh rv:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->QJ.entry_call s(strlit "htab_new")Ye2T b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->rv=ValWord tab/\exists stop,Yys t tab stop 32 32/\forall a,w2n a+8<=w2n tab ->memory t a=memory s a.
Proof.
intros M H Low High Al(vs&A&Look&Tick)Run.
cbn[Ye2T YHL extra.OPT_MMAP eval]in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Y4l entry t tab 32 32 4 rv M H Low High Al ltac:(vm_compute;reflexivity)eq_refl eq_refl Run)as(-> &stop&New).
split;[reflexivity|exists stop;split;[exact New|intros a Bound;exact(YbjK entry t tab _ a M H High Bound Run)]].
Qed.
End QZg.
Module QYw.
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
Import QN QT QU Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb QqB QaD QaP QJ Qbl Qab.
Import alignment.
Import Parameters.
Import Qhi QaT Qca QZg QdF Qfn.
Definition Ye2V {F}(s t:state 64 F)off ad tab stop:=mapped t/\Yn t stop/\aligned 3 stop/\Ya t(strlit "ad")ad/\w2n tab+88<=w2n stop<=w2n Yy/\ YBE t ad tab stop(Build_record_table off 32 32 4) /\forall a,w2n a+8<=w2n tab ->a<>(ad+n2w off)%w ->memory t a=memory s a.
Lemma Ye2W {F}(s writer t:state 64 F)off ad tab stop:mapped writer ->Ya writer(strlit "ad")ad ->Ya writer(strlit "t")tab ->off+8<=40 ->w2n ad+40<=w2n tab ->Yys writer tab stop 32 32 ->(forall a,w2n a+8<=w2n tab ->memory writer a=memory s a) ->evaluate(Ye2R off,writer)=(None,t) ->Ye2V s t off ad tab stop.
Proof.
intros M A T Small Old New Prior Put;pose proof New as(H&Al&Size&_).
destruct(Ye2S writer t ad tab stop off A T Small Old New Put)as(Owned&G&L&Keep).
split;[exact(YI _ writer _ _ Put M)|split;[unfold Yn;rewrite G;exact H|split;[exact Al|split;[unfold Ya;rewrite L;exact A|split;[exact Size|split;[exact Owned|]]]]]].
intros a Low Away;rewrite Keep by exact Away;exact(Prior a Low).
Qed.
Definition Ye2X off p:prog 64:=DecCall(strlit "t")One(strlit "htab_new")Ye2T(Seq(Ye2R off)p).
Definition Ye2Y off p:prog 64:=Seq(YbnN 32 4)(Seq(Ye2R off)p).
Lemma Ye2Z {F}(s t:state 64 F)off p ad tab ret:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "ad")ad ->off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(Ye2X off p,s)=(Some(panSem.Return ret),t) ->exists u fin stop,reached(Ye2X off p)s p u/\Ye2V s u off ad tab stop/\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros M H Low High Al A Small Old Run;pose proof(Y0d _ _ _ _ _ s t ret Run)as Tick.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root(Ye2X off p)s)Run)as(vs&b&ls&rt&val&z&fin&Args&Look&Enter&Get&At&Body&EndMem&_).
assert(Entry:QJ.entry_call s(strlit "htab_new")Ye2T b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(Ye2U s z tab b ls rt val M H Low High Al Entry Get)as(-> &stop&New&Prior).
destruct(YaE(Ye2R off)p _ _ _ eq_refl Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(T:Ya writer(strlit "t")tab)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
exists u,fin,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[exact(Ye2W s writer u off ad tab stop(YI _ _ _ _ Get M)Aw T Small Old New Prior Put)|split;[exact Tail|exact EndMem]]].
Qed.
Lemma Ye2a {F}(s t:state 64 F)off p ad tab ret:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->Ya s(strlit "ad")ad ->off+8<=40 ->w2n ad+40<=w2n tab ->evaluate(Ye2Y off p,s)=(Some(panSem.Return ret),t) ->exists u stop,reached(Ye2Y off p)s p u/\Ye2V s u off ad tab stop/\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H Low High Al A Small Old Run.
destruct(YaE(YbnN 32 4)_ _ _ _ eq_refl Run)as(mid&Call&Rest).
destruct(YaE(Ye2R off)p _ _ _ eq_refl Rest)as(u&Put&Tail).
destruct(YbnO s mid tab 32 32 4 M H Low High Al ltac:(vm_compute;reflexivity)Call)as(T& (stop&New) &Prior).
destruct(Ydi s mid(Some(strlit "t"))_ _ Call)as(b&ls&sh&v&fin&Entry&E&Frame&Loc).
assert(Am:Ya mid(strlit "ad")ad)by(unfold Ya;rewrite Loc;cbn[YEY];rewrite FLOOKUP_UPDATE;exact A).
exists u,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[exact(Ye2W s mid u off ad tab stop(YI _ _ _ _ Call M)Am T Small Old New Prior Put)|exact Tail]].
Qed.
End QYw.
Module Qark.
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
Import QN QT QU QaH QaM Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb QqB QaP QIT QaH Qyg QV1 QJ Qbl Qab.
Definition Ye2b width cap:list(exp 64):=[Const(n2w width);Const(n2w cap)].
Lemma Ye2c {F}(s t:state 64 F)width cap b ls sh l rv:mapped s ->Yn s l ->w2n l<=w2n Yy ->0<width ->0<cap ->width*cap<dimword 64 ->QJ.entry_call s(strlit "lst_new")(Ye2b width cap)b ls sh ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return rv),t) ->exists data stop,rv=ValWord l/\Yn t stop/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n l ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->YRU t out l data 0 cap width.
Proof.
intros M Hp Limit W K Fit(vs&A&Look&Tick)Run;pose proof(proj1 M)as C.
cbn[Ye2b extra.OPT_MMAP eval]in A;injection A as<-.
assert(Decl:FLOOKUP Yi(strlit "lst_new")=Some([(strlit "esz",One);(strlit "cap",One)],(Yh guestFn_lst_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Run with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(Ye2M entry t l width cap rv C Hp Limit eq_refl eq_refl W K Fit Run)as(data&stop& -> &End&Below&Span&New).
exists data,stop;split;[reflexivity|split;[exact End|split;[exact Below|split;[exact Span|split;[|exact New]]]]].
intros a Low;exact(YdJ9 entry t l _ a M Hp Limit Low Run).
Qed.
Definition Ye2d off:=Store(increment(strlit "ad")(n2w off))(Var Local(strlit "l")).
Theorem Ye2e {F}(s u t:state 64 F)width cap off l ad:mapped s ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->evaluate(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ye2b width cap),s)=(None,u) ->evaluate(Ye2d off,u)=(None,t) ->exists data stop,Yn t stop/\Ya t(strlit "ad")ad/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->holds(Ye2O ad off l data 0 cap)(memory t) /\YRU t out l data 0 cap width.
Proof.
intros C Hp Limit Ad Before Small W K Fit Make Put.
destruct(Ydi s u(Some(strlit "l"))_ _ Make)as(b&ls&sh&rv&z&Entry&Run&Same&Loc).
destruct(Ye2c s z width cap b ls sh l rv C Hp Limit W K Fit Entry Run)as(data&stop& -> &End&Below&Span&Old&New).
assert(L:Ya u(strlit "l")l)by(unfold Ya;rewrite Loc;cbn[YEY];rewrite FLOOKUP_UPDATE;reflexivity).
assert(A:Ya u(strlit "ad")ad)by(unfold Ya;rewrite Loc;cbn[YEY];rewrite FLOOKUP_UPDATE;exact Ad).
destruct(Ybl _ _ _ _ Put)as(LocT&GT).
assert(Ht:Yn t stop).
{ unfold Yn;rewrite GT;change(Yn(Yl u)stop);rewrite Same;exact End. }
assert(At:Ya t(strlit "ad")ad)by(unfold Ya;rewrite LocT;exact A).
exists data,stop;split;[exact Ht|split;[exact At|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(YbS u t _(Var Local(strlit "l"))_ l(Ybh u _ _(n2w off)A)L Put)as(_&_&Cells).
rewrite Cells by exact Away;rewrite(f_equal(fun x=>memory x a)Same:memory u a=memory z a);exact(Old a Low).
- intros out Order.
refine(Ye2P u t out ad off l data 0 cap width A L Small Before _ Put).
change(YRU(Yl u)out l data 0 cap width);rewrite Same;exact(New out Order).
Qed.
End Qark.
Module Qarl.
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
Import QN QT QU QaH QaM Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb QqB QaD QaP QIT QaH QV1 QJ Qab Qark QdF Qfn.
Definition Ye2f {F}(s t:state 64 F)width cap off l ad data stop:=mapped t/\Yn t stop/\Ya t(strlit "ad")ad/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n l ->a<>(ad+n2w off)%w ->memory t a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->holds(Ye2O ad off l data 0 cap)(memory t) /\YRU t out l data 0 cap width.
Definition Ye2g width cap off p:prog 64:=Seq(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ye2b width cap))(Seq(Ye2d off)p).
Definition Ye2h width cap off p:prog 64:=DecCall(strlit "l")One(strlit "lst_new")(Ye2b width cap)(Seq(Ye2d off)p).
Lemma Ye2i {F}(s t:state 64 F)width cap off p l ad ret:mapped s ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->evaluate(Ye2g width cap off p,s)=(Some(panSem.Return ret),t) ->exists u data stop,reached(Ye2g width cap off p)s p u/\Ye2f s u width cap off l ad data stop/\evaluate(p,u)=(Some(panSem.Return ret),t).
Proof.
intros M H High A Old Small W K Fit Run.
destruct(YaE(Call(Some(Some(Local,strlit "l"),None))(strlit "lst_new")(Ye2b width cap))_ _ _ _ eq_refl Run)as(mid&Call&Rest).
destruct(YaE(Ye2d off)p _ _ _ eq_refl Rest)as(u&Put&Tail).
destruct(Ye2e s mid u width cap off l ad M H High A Old Small W K Fit Call Put)as(data&stop&Post).
exists u,data,stop;split;[eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Call)]|exact(seq_right_run _ _ _ _ Put)]|split;[split;[exact(YI _ mid _ _ Put(YI _ s _ _ Call M))|exact Post]|exact Tail]].
Qed.
Lemma Ye2j {F}(s t:state 64 F)width cap off p l ad ret:mapped s ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->off+8<=40 ->0<width ->0<cap ->width*cap<dimword 64 ->evaluate(Ye2h width cap off p,s)=(Some(panSem.Return ret),t) ->exists u fin data stop,reached(Ye2h width cap off p)s p u/\Ye2f s u width cap off l ad data stop/\evaluate(p,u)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin.
Proof.
intros M H High A Old Small W K Fit Run.
pose proof(Y0d _ _ _ _ _ s t ret Run)as Tick.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root(Ye2h width cap off p)s)Run)as(vs&b&ls&rt&val&z&fin&Args&Look&Enter&Get&At&Body&EndMem&_).
assert(Entry:QJ.entry_call s(strlit "lst_new")(Ye2b width cap)b ls rt)by(exists vs;repeat split;try assumption;lia).
destruct(Ye2c s z width cap b ls rt l val M H High W K Fit Entry Get)as(data&stop& -> &End&Below&Span&Older&New).
destruct(YaE(Ye2d off)p _ _ _ eq_refl Body)as(u&Put&Tail).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Aw:Ya writer(strlit "ad")ad)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
assert(L:Ya writer(strlit "l")l)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybl _ _ _ _ Put)as(Loc&G).
assert(Hp:Yn u stop)by(unfold Yn;rewrite G;exact End).
assert(Au:Ya u(strlit "ad")ad)by(unfold Ya;rewrite Loc;exact Aw).
exists u,fin,data,stop;split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Put))|split;[|split;[exact Tail|exact EndMem]]].
split;[exact(YI _ writer _ _ Put(YI _ _ _ _ Get M))|].
split;[exact Hp|split;[exact Au|split;[exact Below|split;[exact Span|split]]]].
- intros a Low Away;destruct(YbS writer u _(Var Local(strlit "l"))_ l(Ybh writer _ _(n2w off)Aw)L Put)as(_&_&Cells).
rewrite Cells by exact Away;exact(Older a Low).
- intros out Order;exact(Ye2P writer u out ad off l data 0 cap width Aw L Small Old(New out Order)Put).
Qed.
End Qarl.
Module QWm.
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
Import QN QT QU Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb QqB Qaa QaP QIT QV1 QJ Qab QY Qarl.
Definition YZp:prog 64:=Seq(Call(Some(None,None))(strlit "htab_set")[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")])(panLang.Return(Var Local(strlit "ad"))).
Definition Ye2k:=Ye2h 40 4 16(Ye2g 16 4 24(Ye2g 24 2 32 YZp)).
Definition Ye2l {F}(s:state 64 F)out ad off l data cap width:=holds(Ye2O ad off l data 0 cap)(memory s) /\YRU s out l data 0 cap width.
Lemma Ye2m {F}(s t:state 64 F)w k off l ad data stop oldoff oldlist olddata cap width out:Ye2f s t w k off l ad data stop ->off+8<=40 ->oldoff+8<=40 ->oldoff<>off ->w2n ad+40<=w2n oldlist ->w2n oldlist+24<=w2n l ->Ye2l s out ad oldoff oldlist olddata cap width ->Ye2l t out ad oldoff oldlist olddata cap width.
Proof.
intros(_&_&_&Below&Span&Older&_)NewOff OldOff Diff Order Low(Owned&Layout).
assert(Frame:forall a,cells(Ye2O ad oldoff oldlist olddata 0 cap)a ->memory t a=memory s a).
{ intros a[->|(j&In& ->)];apply Older.
- rewrite Yo by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt l);lia);lia.
- destruct In as[<-|[<-|[<-|[]]]];rewrite Yo by(pose proof(w2n_lt l);lia);lia.
- intro Eq;apply(f_equal w2n)in Eq;destruct In as[<-|[<-|[<-|[]]]];rewrite !Yo in Eq by(pose proof(w2n_lt l);lia);lia. }
split;[exact(holds_local _ _ _ Frame Owned)|exact(proj2(Ye2Q s t out ad oldoff oldlist olddata 0 cap width Owned Layout Frame))].
Qed.
Theorem Ye2n {F}(s t:state 64 F)ad l ret:mapped s ->Yn s l ->w2n l<=w2n Yy ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n l ->evaluate(Ye2k,s)=(Some(panSem.Return ret),t) ->exists(caller fin:state 64 F)nonce code balance_data nonce_data code_data stop,reached Ye2k s YZp caller/\evaluate(YZp,caller)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yn caller stop/\ w2n l+24<=w2n balance_data/\w2n balance_data+160<=w2n nonce/\ w2n nonce+24<=w2n nonce_data/\w2n nonce_data+64<=w2n code/\ w2n code+24<=w2n code_data/\w2n code_data+48<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n l ->(forall off,List.In off[16;24;32] ->a<>(ad+n2w off)%w) ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l ->Ye2l caller out ad 16 l balance_data 4 40/\ Ye2l caller out ad 24 nonce nonce_data 4 16/\Ye2l caller out ad 32 code code_data 2 24.
Proof.
intros M H High A Old Run.
destruct(Ye2j s t 40 4 16 _ l ad ret M H High A Old ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Run)as(u&fin&bd&nonce&P1&First&Rest&Mem).
pose proof First as(Mu&Hu&Au&Hd1&Span1&_);change(w2n bd+160<=w2n nonce<=w2n Yy)in Span1.
destruct(Ye2i u fin 16 4 24 _ nonce ad ret Mu Hu(proj2 Span1)Au ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)Rest)as(v&nd&code&P2&Second&More).
pose proof Second as(Mv&Hv&Av&Hd2&Span2&_);change(w2n nd+64<=w2n code<=w2n Yy)in Span2.
destruct(Ye2i v fin 24 2 32 YZp code ad ret Mv Hv(proj2 Span2)Av ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(change(dimword 64)with 18446744073709551616;lia)More)as(caller&cd&stop&P3&Third&Last).
pose proof Third as(Mc&Hc&Ac&Hd3&Span3&_);change(w2n cd+48<=w2n stop<=w2n Yy)in Span3.
exists caller,fin,nonce,code,bd,nd,cd,stop;split;[exact(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Last|split;[exact Mem|split;[exact Mc|split;[exact Ac|split;[exact Hc|]]]]].
split;[exact Hd1|split;[exact(proj1 Span1)|split;[exact Hd2|split;[exact(proj1 Span2)|split;[exact Hd3|split;[exact Span3|]]]]]].
split.
{ intros a Low Away;destruct First as(_&_&_&_&_&F1&_);destruct Second as(_&_&_&_&_&F2&_);destruct Third as(_&_&_&_&_&F3&_).
rewrite F3,F2,F1;try reflexivity;first[lia|apply Away;cbn;auto]. }
intros out Order;pose proof First as(_&_&_&_&_&_&B);pose proof Second as(_&_&_&_&_&_&Nn);pose proof Third as(_&_&_&_&_&_&C).
pose proof(B out ltac:(intuition lia))as LB;pose proof(Nn out ltac:(intuition lia))as LN;pose proof(C out ltac:(intuition lia))as LC.
assert(Bv:Ye2l v out ad 16 l bd 4 40)by(eapply Ye2m;[exact Second|lia|lia|discriminate|exact Old|lia|exact LB]).
split;[eapply Ye2m;[exact Third|lia|lia|discriminate|exact Old|lia|exact Bv]|split;[|exact LC]].
eapply Ye2m;[exact Third|lia|lia|discriminate|lia|lia|exact LN].
Qed.
End QWm.
Module QYM.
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
Import QN QT Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC Qab QaP QJ.
Definition Ye2o f:=f=strlit "htab_new" \/f=strlit "lst_new".
Definition Ye2p f:=Ye2o f \/f=strlit "htab_set".
Definition Ye2q(p:prog 64):=match p with DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YIk:=match Ye2q(Yh guestFn_bal_ensure_account)with Seq _ p=>p|_=>Skip end.
Definition Y7n:=Ye2q YIk.
Section Fields.
Context {F:Type} (root:prog 64)(start:state 64 F)(ad a:word 64).
Hypothesis Code:code start=Yi.
Hypothesis Low:w2n a+8<=w2n ad.
Hypothesis Cap:w2n ad+40<=dimword 64.
Hypothesis Writers:forall f(vs:list(panSem.v 64))b ls rt en u val,Ye2p f ->lookup_code Yi f vs=Some(b,(ls,rt)) ->reached root start b en ->evaluate(b,en)=(Some(panSem.Return val),u) ->memory u a=memory en a.
End Fields.
End QYM.
Module Qarm.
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
Import QN QT Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT Qca.
Import Qc5 Qg9.
Definition Ye2r {F}(s:state 64 F)tab bound size stride:=YAD s bound tab size stride YA5 \/YHX s bound tab size stride(fun _ _ _ _=>True).
End Qarm.
Module Q2a.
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
Import QN QT QU QZ Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QQ Qae Qad Qbb QqB Qaa QaP QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT Qca Qaa QY QYw QWm QYM.
Lemma Ye2s {F}(s t:state 64 F)ad tab stop next off(writes:list N):mapped s ->mapped t ->YBE s ad tab stop(Build_record_table off 32 32 4) ->off+8<=40 ->w2n ad+40<=w2n tab ->w2n stop<=w2n next ->~List.In off writes -> (forall j,List.In j writes ->j+8<=40) -> (forall a,w2n a+8<=w2n stop ->(forall j,List.In j writes ->a<>(ad+n2w j)%w) ->memory t a=memory s a) ->YBE t ad tab next(Build_record_table off 32 32 4).
Proof.
intros Ms Mt((Domain&Field) &Bounds&Table)Small Above Grow Diff Which Stable.
assert(Dom:memaddrs t=memaddrs s)by(rewrite(proj2 Ms);exact(proj2 Mt)).
split;[split;[rewrite Dom;exact Domain|]|split;[lia|]].
- unfold Yj;cbn[record_offset];rewrite Stable;[exact Field|rewrite Yo by(pose proof(w2n_lt tab);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt tab);lia).
assert(j=off)by lia;subst;contradiction.
- apply(YPh s t stop next tab 32 32 YA5 Table Grow Dom).
intros i I;unfold Yj;rewrite Stable;[reflexivity|rewrite Yo by(pose proof(w2n_lt stop);lia);lia|].
intros j J Eq;pose proof(Which j J)as Size;apply(f_equal w2n)in Eq;rewrite !Yo in Eq by(pose proof(w2n_lt stop);lia);lia.
Qed.
Example ensure_fields_schedule:Y7n=Ye2X 0(Ye2Y 8 Ye2k).
Proof. reflexivity. Qed.
Definition Ye2t {F}(s:state 64 F)out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop:=YBE s ad tab1 stop(Build_record_table 0 32 32 4) /\YBE s ad tab2 stop(Build_record_table 8 32 32 4) /\ Ye2l s out ad 16 l1 d1 4 40/\Ye2l s out ad 24 l2 d2 4 16/\Ye2l s out ad 32 l3 d3 2 24.
Theorem Ye2u {F}(s t:state 64 F)ad tab1 ret:mapped s ->Yn s tab1 ->sourceBase<=w2n tab1 ->w2n tab1<=w2n Yy ->aligned 3 tab1 ->Ya s(strlit "ad")ad ->w2n ad+40<=w2n tab1 ->evaluate(Y7n,s)=(Some(panSem.Return ret),t) ->exists(caller fin:state 64 F)tab2 l1 l2 l3 d1 d2 d3 stop,reached Y7n s YZp caller/\evaluate(YZp,caller)=(Some(panSem.Return ret),fin) /\ Yl t=Yl fin/\mapped caller/\Ya caller(strlit "ad")ad/\Yn caller stop/\w2n tab1+88<=w2n tab2/\w2n tab2+88<=w2n l1/\ w2n l1+24<=w2n d1/\w2n d1+160<=w2n l2/\w2n l2+24<=w2n d2/\w2n d2+64<=w2n l3/\w2n l3+24<=w2n d3/\w2n d3+48<=w2n stop<=w2n Yy/\ (forall a,w2n a+8<=w2n ad ->memory caller a=memory s a) /\forall out,w2n stop<=w2n out \/w2n out+96<=w2n l1 ->Ye2t caller out ad tab1 tab2 l1 l2 l3 d1 d2 d3 stop.
Proof.
intros M H Low High Al A Old Run;rewrite ensure_fields_schedule in Run.
destruct(Ye2Z s t 0 _ ad tab1 ret M H Low High Al A ltac:(lia)Old Run)as(u&fin1&tab2&P1& (Mu&Hu&Au&AdU&Space1&T1&Keep1) &Tail1&Mem).
destruct(Ye2a u fin1 8 _ ad tab2 ret Mu Hu ltac:(lia) (proj2 Space1)Au AdU ltac:(lia)ltac:(lia)Tail1)as(v&l1&P2& (Mv&Hv&Av&AdV&Space2&T2&Keep2) &Tail2).
destruct(Ye2n v fin1 ad l1 ret Mv Hv(proj2 Space2)AdV ltac:(lia)Tail2)as(caller&fin&l2&l3&d1&d2&d3&stop&P3&Publish&Exit&Mc&AdC&Hc&L1&S1&L2&S2&L3&S3&Keep3&Lists).
assert(T1v:YBE v ad tab1 l1(Build_record_table 0 32 32 4)).
{ apply(Ye2s u v ad tab1 tab2 l1 0[8]Mu Mv T1);try lia;try solve[cbn;intuition lia].
intros a Bound Off;apply Keep2;[exact Bound|apply Off;cbn;auto]. }
assert(Carry:forall off tab,(off=0 \/off=8) ->w2n ad+40<=w2n tab ->YBE v ad tab l1(Build_record_table off 32 32 4) ->YBE caller ad tab stop(Build_record_table off 32 32 4)).
{ intros off tab Id Below T;apply(Ye2s v caller ad tab l1 stop off[16;24;32]Mv Mc T);try lia;try solve[cbn;intuition lia];exact Keep3. }
exists caller,fin,tab2,l1,l2,l3,d1,d2,d3,stop;split;[rewrite ensure_fields_schedule;exact(reached_trans _ _ _ _ _ _ P1(reached_trans _ _ _ _ _ _ P2 P3))|].
split;[exact Publish|split;[exact(eq_trans Mem Exit)|split;[exact Mc|split;[exact AdC|split;[exact Hc|]]]]].
split;[lia|split;[lia|split;[exact L1|split;[exact S1|split;[exact L2|split;[exact S2|split;[exact L3|split;[exact S3|]]]]]]]].
split.
{ intros a LowA;assert(Away:forall i,i<=32 ->a<>(ad+n2w i)%w).
{ intros i Bound Eq;rewrite Eq in LowA;rewrite Yo in LowA by(pose proof(w2n_lt tab1);lia);lia. }
rewrite Keep3,Keep2,Keep1;try reflexivity;try lia;try(apply Away;lia).
intros i[<-|[<-|[<-|[]]]];apply Away;lia. }
intros out Order;split;[apply Carry;[now left|exact Old|exact T1v]|split;[apply Carry;[now right|lia|exact T2]|exact(Lists out Order)]].
Qed.
End Q2a.
Module QuH.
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
Import QN QT Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT Qca.
Import Qc5 Qg9.
Definition Ye2v {F}(s:state 64 F)tab bound:=YAD s bound tab 20 24 YA5 \/YHX s bound tab 20 24(fun _ _ _ _=>True).
Lemma reached_byte_order {F} root(s:state 64 F)p t:reached root s p t ->be t=be s.
Proof.
intros R;induction R as[|q u b v Visit IH Edge];[reflexivity|rewrite<-IH].
destruct Edge;try reflexivity;match goal with Run:evaluate(_,_)=_|- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))end.
Qed.
End QuH.
Module Q5j.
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
Import QN QT Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb QqB Qaa QaP QV1 QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT Qaa QWm.
Lemma Ye2w {F}(s t:state 64 F)out ad off l data cap width(stop:word 64):Ye2l s out ad off l data cap width ->off+8<=40 ->w2n ad+40<=w2n l ->w2n l+24<=w2n stop -> (forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory t a=memory s a) ->Ye2l t out ad off l data cap width.
Proof.
intros(Owned&Layout)Small Before End Frame.
assert(Keep:forall a,cells(Ye2O ad off l data 0 cap)a ->memory t a=memory s a).
{ intros a[->|(j&In& ->)];[apply Frame;rewrite Yo by(pose proof(w2n_lt l);lia);lia|].
destruct In as[<-|[<-|[<-|[]]]];apply Frame;rewrite Yo by(pose proof(w2n_lt stop);lia);lia. }
split;[exact(holds_local _ _ _ Keep Owned)|exact(proj2(Ye2Q s t out ad off l data 0 cap width Owned Layout Keep))].
Qed.
End Q5j.
Module QEf.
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
Import QN QT QU Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb QqB QaD QaP QJ Qbl Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import QWm QYM Qew Qag.
Import list.
Lemma Ye2x {F}(s t:state 64 F)rv:code s=Yi ->evaluate(YZp,s)=(Some(panSem.Return rv),t) ->exists tab key,FLOOKUP(globals s)(strlit "bal_accounts")=Some(ValWord tab) /\Ya s(strlit "addr")key.
Proof.
intros C Run;destruct(YaE(Call(Some(None,None))_ _)_ _ _ _ eq_refl Run)as(mid&Call&Back).
destruct(Ydi s mid None _ _ Call)as(b&ls&sh&v&z& (vs&Args&Look&Tick) &E&Frame&Loc).
change(extra.OPT_MMAP(eval s)[Var Global(strlit "bal_accounts");Var Local(strlit "addr");Var Local(strlit "ad")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;destruct(FLOOKUP(globals s)(strlit "bal_accounts"))as[tab|]eqn:T in Args;[|discriminate Args].
destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Args;[|discriminate Args];destruct(FLOOKUP(locals s)(strlit "ad"))as[ad|]in Args;[injection Args as<-|discriminate Args].
assert(Decl:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Decl in Look;destruct(_&&_)%bool eqn:Shape in Look;[|discriminate Look].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Ty Rest];subst;inversion Rest as[|? ? ? ? Ky Rest2];subst.
destruct tab as[[w]| |];try discriminate Ty;destruct key as[[q]| |];try discriminate Ky;exists w,q;auto.
Qed.
Example accounts_key_preserved:forallb(Qag.entry_ok(strlit "bal_accounts")YhK)(functions guestAst)=true/\keeps_key(strlit "bal_accounts")YhK Y7n=true.
Proof. vm_compute;split;reflexivity. Qed.
End QEf.
Module Qarn.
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
Import QN QT QZ Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb QqB QaP QIT QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT.
Import list.
Local Opaque guestAst.
Import Qeg.
Definition Ye2y {F}(s:state 64 F)out ad off width:=exists l data count cap,Yj s ad off=Word l/\YRU s out l data count cap width.
Definition account_lists {F}(s:state 64 F)out ad:=Ye2y s out ad 16 40/\ Ye2y s out ad 24 16/\Ye2y s out ad 32 24.
End Qarn.
Module QB2.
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
Import QN QT QU QQ QaP Qad QhS Qeg Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qd0 Qae Qjs Qj0 Qab.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl Qf9 Qar Qg9 Qct Qc5 QwM Qr1 QZO Qn8 Qp2.
Definition Y9g {F}(s t:state 64 F)(segments:word 64->N->Prop):=forall b len a,segments b len ->YA b len a ->memory t a=memory s a.
Definition Ye2z {F}(s:state 64 F)segments(owns:state 64 F->word 64->Prop)value:=forall t,Y9g s t segments ->owns t value.
Definition Yon {F}(s:state 64 F)heap tab size stride segments owns:=YAD s heap tab size stride segments \/ (YHX s heap tab size stride(Ywa segments tab stride) /\ YhL s tab(n2w size*n2w 8)%w(Ye2z s segments owns)).
Theorem Ye30 {F}(s t:state 64 F)tab heap key value ret size stride lanes segments owns:Yon s heap tab size stride segments owns ->Ye2z s segments owns value -> (forall b len,segments b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n heap) -> (forall a,YcJ key size a ->exists b len,segments b len/\YA b len a) ->w2n key+size<=dimword 64 ->Yn s heap ->aligned 3 heap ->w2n heap<=w2n Yy ->sourceBase<=w2n tab ->Ylf size ->stride=8*lanes ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop,Yn t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yy/\ Yon t stop tab size stride segments owns/\Yp6 t tab(owns t).
Proof.
intros In New Bounds Query Fit Hp A Limit Base Width Str M T K V Run.
assert(Write:exists stop,Yn t stop/\aligned 3 stop/\w2n heap<=w2n stop<=w2n Yy/\ YHX t stop tab size stride(Ywa segments tab stride) /\ forall b len a,segments b len ->YA b len a ->memory t a=memory s a).
{ destruct In as[Empty|(Live&_)].
- destruct(Yblq s t tab heap size stride segments key value ret Empty Bounds Hp Limit M T K V Run)as(H&Live&Frame).
exists heap;split;[exact H|split;[exact A|split;[lia|auto]]].
- destruct(Ybll s t tab heap key value ret size stride lanes segments Live Bounds Query Fit Hp A Limit Base Width Str M T K V Run)as((stop&Ptr&Al&End&Post) &Frame);exists stop;auto 7. }
destruct Write as(stop&Ptr&Al&End&Post&Frame).
assert(Move:forall v,Ye2z s segments owns v ->Ye2z t segments owns v).
{ intros v Old u Next;apply Old;intros b len a Segment Within;rewrite(Next b len a Segment Within);exact(Frame b len a Segment Within). }
assert(Rows:YhL t tab(n2w size*n2w 8)%w(Ye2z t segments owns)).
{ apply(Ybme s t tab heap size stride segments key value ret _);try assumption;[|apply Move;exact New].
destruct In as[Empty|(Table&Old)];[now left|right;split;[exact Table|exact(Ybmf s tab _ _ _ Move Old)]]. }
exists stop;split;[exact Ptr|split;[exact Al|split;[exact End|split;[right;auto|]]]].
apply(Ybmd t tab stop size stride _ _ Post).
exact(Ybmf t tab _ _ _(fun v Known=>Known t(fun _ _ _ _ _=>eq_refl))Rows).
Qed.
End QB2.
Module QDN.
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
Import QN QT QaP Qaa QhS Qeg Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QJ Qms.
Import Qhi Qgq Qd0 QdG Qjs Qj0 Qab QgH.
Import alignment.
Import Qh8.
Import QlP Qnk.
Import QnZ Qn0.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Import Qnl Qf9 Qar QdZ QoE QeU QZ Qjj Qc5 Qp2 Qr1.
Lemma table_segments_fit {F}(s:state 64 F)tab ks ns ord pos size stride cap(heap:word 64):YdT s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->forall b len,Yth tab ks ns ord cap stride b len ->w2n b+len<=w2n heap.
Proof.
intros((Nfloor&Nodes&_) &KeyFloor&Keys&_)End b len Cases;destruct Cases as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];lia.
Qed.
Import Qmp QB2 QaT.
Definition Yqg(segments:word 64->N->Prop) (base stop b:word 64)len:=segments b len \/(b=base/\len=w2n stop-w2n base).
Theorem Ye31 {F}(s t:state 64 F)heap stop tab size stride lanes segments owns floor:Yon s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->Ylf size ->floor<=w2n tab ->(forall b len,segments b len ->floor<=w2n b/\w2n b+len<=w2n heap) -> (forall a,floor<=w2n a ->w2n a+8<=w2n heap ->memory t a=memory s a) ->Yon t stop tab size stride(Yqg segments heap stop)owns.
Proof.
intros In Grows Dom Endian Step Width TabFloor Bounds Same.
set(more:=Yqg segments heap stop).
assert(Widen:forall ks ns ord pos cap,YdT s tab ks ns ord pos size stride cap ->w2n ord+(cap+1)*8<=w2n heap ->Ywa segments tab stride ks ns ord cap ->Ywa more tab stride ks ns ord cap).
{ intros ks ns ord pos cap Layout End Sep b len[Old|(-> & ->)];[exact(Sep b len Old)|].
destruct Layout as((LowN&NR&OR) &LowK&KR&_);unfold YoF;repeat split;right;lia. }
assert(Move:forall v,Ye2z s segments owns v ->Ye2z t more owns v).
{ intros v Owned future Next;apply Owned;intros b len a Old InCell.
rewrite(Next b len a(or_introl Old)InCell);apply Same;destruct InCell;specialize(Bounds b len Old);lia. }
destruct In as[Empty|(Pop&Rows)].
- left;apply(YPh s t heap stop tab size stride more);[|exact Grows|exact Dom|].
destruct Empty as(ks&ns&ord&half&Layout&Head&Root&Min&Ak&An&Ao&End&Sep).
exists ks,ns,ord,half;split;[exact Layout|split;[exact Head|split;[exact Root|split;[exact Min|]]]].
split;[exact Ak|split;[exact An|split;[exact Ao|split;[exact End|exact(Widen _ _ _ _ _ Layout End Sep)]]]].
intros off O;unfold Yj;apply Same;destruct Empty as(ks&ns&ord&half& ((Nf&Nr&_) &Kf&Kr&_) &_&_&_&_&_&_&End&_);rewrite Yo by(pose proof(w2n_lt ns);lia);lia.
- right.
destruct Pop as(ks&ns&ord&half&pos&next&Sep&Ready&Nx&Twice&Min&Ak&An&Ao&End).
pose proof Ready as((Layout&H) &_).
pose proof Layout as((Floor&NR&OR) &_&_&_&_&_&_&_&Nodes&_).
assert(Ready2:Yws t tab ks ns ord size stride(2*half)pos next).
{ apply(Yblp s t tab ks ns ord size stride lanes(2*half)pos next Ready ltac:(lia)Ak Step Width Dom Endian).
intros b len a Seg[In1 In2];pose proof(table_segments_fit s _ _ _ _ _ _ _ _ heap Layout End b len Seg)as Bound.
pose proof Layout as((Tn&No&_) &Tk&Kn&_);destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];apply Same;lia. }
split.
+exists ks,ns,ord,half,pos,next;split;[exact(Widen _ _ _ _ _ Layout End Sep)|split;[exact Ready2|]];repeat split;try assumption;lia.
+pose proof Ready2 as(((_&_&_&_&_&_&_&_&N2&_) &H2) &_).
exists ns,next;split;[exact N2|split;[apply H2;right;left;reflexivity|]].
pose proof(Ybmc s tab ns next _ _ Nodes(H 64 next(or_intror(or_introl eq_refl)))Rows)as Records.
intros i v I Tag Val;apply Move.
assert(C:forall k,k<32 ->memory t(YbZ ns i(n2w k))=memory s(YbZ ns i(n2w k))).
{ intros k B;assert(O:w2n(n2w k:word 64)=k)by(rewrite w2n_n2w,N.mod_small;[reflexivity|change(k<18446744073709551616);lia]).
apply Same;rewrite(Yr4 ns i(n2w k) (2*half)ltac:(pose proof(w2n_lt ord);lia)ltac:(lia)ltac:(lia)),O;lia. }
apply(Records i v I);unfold YfR in Tag,Val|- *;[rewrite<-(C 24 ltac:(lia));exact Tag|rewrite<-(C 8 ltac:(lia));exact Val].
Qed.
Theorem Ye32 {F}(s t:state 64 F)heap stop tab size stride lanes segments owns:Yon s heap tab size stride segments owns ->w2n heap<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->stride=8*lanes ->Ylf size -> (forall b len,segments b len ->w2n b+len<=w2n heap) -> (forall a,w2n a+8<=w2n heap ->memory t a=memory s a) ->Yon t stop tab size stride(Yqg segments heap stop)owns.
Proof.
intros In Grow Dom Byte Step Width Bounds Same.
apply(Ye31 s t heap stop tab size stride lanes segments owns 0 In Grow Dom Byte Step Width(N.le_0_l _)).
- intros b len Seg;exact(conj(N.le_0_l _)(Bounds b len Seg)).
- intros a _;apply Same.
Qed.
End QDN.
Module Q9C.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import finite_map.
Import Ast.
Import QN QT QJ QaP Qaf Qeg Qkb Qf2.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Q5i QU QZ QkY QaZf Q0s QrI Qab.
Definition Ye33:=YuC(map strlit["htab_get";"bal_list_remove_idx";"htab_del"]).
Definition Ye34 p:=p=Yh guestFn_bal_remove_change \/p=Yh guestFn_remove_storage_write.
Lemma Ye35 p:Ye34 p ->cell_body(fun _ _=>false)Ye33 p=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Definition Ye36 {F}(s:state 64 F)(frame:heap_assertion):=exists l data n width,Ya s(strlit "l")l/\Ya s(strlit "esz")(n2w width) /\Yj s l 0=panSem.Word data/\Yj s l 8=panSem.Word(n2w n) /\ 0<width/\width+32<dimword 64/\w2n data+n*width<=dimword 64/\ forall a,cells frame a ->a<>(l+n2w 8)%w/\(w2n a+8<=w2n data \/w2n data+n*width<=w2n a).
Definition Ye37 {F}(en:state 64 F)(frame:heap_assertion):=exists tab nodes order root bytes current cap live tag,Ya en(strlit "t")tab/\YDP en tab nodes order root bytes current cap live tag/\0<w2n current/\ Yiy(cells frame)(YcyK tab nodes order cap).
Theorem Ye38 {F} root(s t:state 64 F)frame ret:Ye34 root ->code s=Yi -> (forall u,reached root s(Yh guestFn_bal_list_remove_idx)u ->Ye36 u frame) -> (forall u v,reached root s(Yh guestFn_htab_del)u ->evaluate(Yh guestFn_htab_del,u)=(Some(panSem.Return(ValWord(n2w 1))),v) ->Ye37 u frame) ->evaluate(root,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros Helper C Rows Deletes Run a Owned.
refine(YbkG root s a C(fun _=>false)(fun _ _=>false)Ye33 _ ltac:(intros;discriminate)ltac:(intros;discriminate)_(Ye35 root Helper)_ _ _(reached_root _ _)Run I).
intros f vs body ls rt Allowed Lookup u v rv At E.
apply existsb_exists in Allowed as(g&Member&Eq);apply bool_decide_spec in Eq;subst f.
change(List.In g[strlit "htab_get";strlit "bal_list_remove_idx";strlit "htab_del"])in Member.
pose proof(YJ _ _ C _ _ At)as Cu.
destruct Member as[<-|[<-|[<-|[]]]].
- lookup_merge_table_body Lookup(Yh guestFn_htab_get).
exact(YbfO(Yh guestFn_htab_get)u v _ a Cu ltac:(vm_compute;reflexivity) (f_equal snd table_reader_effects)E).
- lookup_merge_table_body Lookup(Yh guestFn_bal_list_remove_idx).
destruct(Rows u At)as(l&data&n&width&L&W&D&Nn&Pos&Small&Fit&Apart).
destruct(Apart a Owned)as(H&A);exact(YdzT u v l data n width rv Cu L W D Nn Pos Small Fit E a H A).
- lookup_merge_table_body Lookup(Yh guestFn_htab_del).
destruct(classical_dec(rv=ValWord(n2w 1)))as[->|Miss].
+destruct(Deletes u v At E)as(tab&ns&ord&root' &bytes&current&cap&live&tag&T&Index&Pos&Sep).
change(holds(Yi6 a(memory u a))(memory v)).
apply(YcyU u v tab ns ord root' bytes current cap live tag _ Index Pos Cu T E);[|reflexivity].
intros x ->Hit;exact(Sep a Owned Hit).
+pose proof(YaXt u v rv Cu E Miss)as Same;rewrite(f_equal(@memory 64 F)Same:memory v=memory u);reflexivity.
Qed.
End Q9C.
Module Qaro.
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
Import QN QT QU Qdc Qaa QaM QaD QaH Qt7 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC Qab QuD Qam QaP Qad QaH Qbc Qfn Qak QJ Qaf.
Definition Ye39:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "code")) (Seq(Store(increment(strlit "e")(n2w 16))(loc "code_len"))(panLang.Return(Const(n2w 0)))).
Lemma Ye3A {F}(s t:state 64 F)ptr codeval len ret:Ya s(strlit "e")ptr ->Ya s(strlit "code")codeval ->Ya s(strlit "code_len")len ->w2n ptr+24<=w2n Yy ->evaluate(Ye39,s)=(Some(panSem.Return ret),t) ->forall a,outside_bytes a ptr 24 ->memory t a=memory s a.
Proof.
intros P C L Fit E a Away.
destruct(YaE(Store(increment(strlit "e")(n2w 8))(loc "code"))_ _ _ _ eq_refl E)as(u&Put&Tail).
destruct(YcY _ _ _ _ _ _ Tail)as(v&SetLen&End).
pose proof(return_state _ _ _ _ End)as ->.
destruct(YbS s u _(loc "code")_ _(Ybh s _ _(n2w 8)P)C Put)as(_&_&W).
pose proof(proj1(Ybl _ _ _ _ Put))as Loc.
assert(Pu:Ya u(strlit "e")ptr)by(unfold Ya;rewrite Loc;exact P).
assert(Lu:Ya u(strlit "code_len")len)by(unfold Ya;rewrite Loc;exact L).
destruct(YbS u v _(loc "code_len")_ _(Ybh u _ _(n2w 16)Pu)Lu SetLen)as(_&_&V).
change(memory v a=memory s a);rewrite V,W;try reflexivity;intros Eq;subst a;unfold outside_bytes in Away;rewrite Yo in Away by(pose proof(w2n_lt Yy);lia);lia.
Qed.
Definition Ye3B {F}(s t:state 64 F)width(frame:heap_assertion)rv:=exists ptr,rv=ValWord ptr/\w2n ptr+width<=w2n Yy/\forall a,cells frame a ->outside_bytes a ptr width/\memory t a=memory s a.
Definition Ye3C width listarg tail:=DecCall(strlit "ad")One(strlit "bal_ensure_account")[loc "addr"] (DecCall(strlit "e")One(strlit "lst_upsert_idx")[listarg;Const(n2w width);loc "idx"]tail).
Theorem Ye3D {F} root(start s t:state 64 F)frame width listarg tail ret:code start=Yi ->reached root start(Ye3C width listarg tail)s -> (forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) -> (forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w width) ->evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->Ye3B u v width frame rv) -> (forall(writer fin:state 64 F)ptr,Ya writer(strlit "e")ptr -> (forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k) ->w2n ptr+width<=w2n Yy ->evaluate(tail,writer)=(Some(panSem.Return ret),fin) ->forall a,outside_bytes a ptr width ->memory fin a=memory writer a) ->evaluate(Ye3C width listarg tail,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Ensure Upsert WriteRow Run a Own.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&ad&mid&last&A&Look&Enter&Get&Post&Tail&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ At)Fn Look)as ->.
pose proof(Ensure _ _ ad Enter Get a Own)as Before.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ Post Tail)as(vs2&body2&ls2&rt2&slot&z&fin&Args&Look2&Enter2&Push&Post2&Write&End&_).
assert(Decl:FLOOKUP Yi(strlit "lst_upsert_idx")=Some([(strlit "l",One);(strlit "esz",One);(strlit "idx",One)],(Yh guestFn_lst_upsert_idx,One)))by(vm_compute;reflexivity).
lazymatch type of Args with extra.OPT_MMAP(eval ?st)[?e;?w;?k]=_=>set(caller:=st)in*;change(extra.OPT_MMAP(eval caller)[listarg;Const(n2w width);loc "idx"]=Some vs2)in Args end.
cbn[extra.OPT_MMAP]in Args;destruct(eval caller listarg)as[listval|]in Args;[|discriminate Args];destruct(eval caller(loc "idx"))as[idx|]in Args;[|discriminate Args];injection Args as<-.
unfold lookup_code in Look2;rewrite(YJ _ _ C _ _ Post),Decl in Look2;destruct(_&&_)%bool eqn:Shape in Look2;[injection Look2 as<- <- <-|discriminate Look2].
apply Bool.andb_true_iff in Shape as(_&Sh);apply bool_decide_spec in Sh;inversion Sh as[|? ? ? ? Tl R1];subst;inversion R1 as[|? ? ? ? Tw R2];subst;inversion R2 as[|? ? ? ? Ti R3];subst.
destruct listval as[[l]| |];try discriminate Tl;destruct idx as[[iw]| |];try discriminate Ti.
destruct(Upsert _ _ _ l iw Enter2 eq_refl eq_refl eq_refl Push)as(ptr& -> &Fit&Keeps).
lazymatch type of Write with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(Same:forall k,k<>strlit "e" ->k<>strlit "ad" ->FLOOKUP(locals writer)k=FLOOKUP(locals s)k).
{ intros k Ekey Akey;unfold writer,caller;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);congruence. }
destruct(Keeps a Own)as(Away&Prior).
pose proof(WriteRow writer fin ptr(YaT _ _ _)Same Fit Write a Away)as Last.
exact(eq_trans(f_equal(fun x=>memory x a)Exit)(eq_trans(f_equal(fun x=>memory x a)End)(eq_trans Last(eq_trans Prior Before)))).
Qed.
Theorem Ye3E {F} root(start s t:state 64 F)frame codeval len ret:code start=Yi ->reached root start(Yh guestFn_add_code_change)s ->Ya s(strlit "code")codeval ->Ya s(strlit "code_len")len -> (forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) -> (forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w 24) ->evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->Ye3B u v 24 frame rv) ->evaluate(Yh guestFn_add_code_change,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Len Ensure Upsert Run.
refine(Ye3D root start s t frame 24 _ Ye39 ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(Ye3A writer fin ptr codeval len ret Slot);try assumption;unfold Ya;rewrite Bind by discriminate;assumption.
Qed.
End Qaro.
Module Qarp.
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
Import QN QT QU Qdc Qaa Qt7 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC Qab QuD Qam QaP Qad QJ.
Import list.
Import Qaro QdO.
Definition Ye3F:prog 64:=Seq(Store(increment(strlit "e")(n2w 8))(loc "post_balance"))(panLang.Return(Const(n2w 0))).
Lemma Ye3G {F}(s t:state 64 F)ptr key payload ret:Ya s(strlit "e")ptr ->FLOOKUP(locals s)key=Some payload ->shape_of payload=Comb[One;One;One;One] ->w2n ptr+40<=w2n Yy ->evaluate(Seq(Store(increment(strlit "e")(n2w 8))(Var Local key))(panLang.Return(Const(n2w 0))),s)=(Some(panSem.Return ret),t) ->forall a,outside_bytes a ptr 40 ->memory t a=memory s a.
Proof.
intros P Value Shape Fit Run a Away.
destruct(YcY _ _ _ _ _ _ Run)as(u&Put&Exit);pose proof(return_state _ _ _ _ Exit)as ->.
assert(Width:forall v,eval s(Var Local key)=Some v ->8*N.of_nat(List.length(flatten v))<=32).
{ intros v E;change(FLOOKUP(locals s)key=Some v)in E;rewrite Value in E;injection E as<-.
pose proof(length_flatten_eq_size_of_shape payload ltac:(rewrite Shape;reflexivity))as Size.
assert(Len:forall(xs:list(word_lab 64)),N.of_nat(List.length xs)=list.LENGTH xs)by(induction xs;[reflexivity|cbn[List.length list.LENGTH];rewrite Nat2N.inj_succ,IHxs;reflexivity]).
rewrite Len,Size,Shape;reflexivity. }
assert(Off:w2n(ptr+n2w 8)%w=w2n ptr+8)by(apply Yo;pose proof(w2n_lt Yy);lia).
destruct(YM8 _(Var Local key)s u None _ 32(Ybh s _ _(n2w 8)P)ltac:(rewrite Off;pose proof(w2n_lt Yy);lia)Width Put)as(_&Writes).
apply Writes;unfold Ymu,outside_bytes in*;rewrite Off;lia.
Qed.
Theorem Ye3H {F} root(start s t:state 64 F)frame payload ret:code start=Yi ->reached root start(Yh guestFn_add_balance_change)s ->FLOOKUP(locals s)(strlit "post_balance")=Some payload ->shape_of payload=Comb[One;One;One;One] -> (forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) -> (forall u v rv l idx,reached root start(Yh guestFn_lst_upsert_idx)u ->Ya u(strlit "l")l ->Ya u(strlit "idx")idx ->Ya u(strlit "esz")(n2w 40) ->evaluate(Yh guestFn_lst_upsert_idx,u)=(Some(panSem.Return rv),v) ->Ye3B u v 40 frame rv) ->evaluate(Yh guestFn_add_balance_change,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros C At Value Shape Ensure Upsert Run.
refine(Ye3D root start s t frame 40 _ Ye3F ret C At Ensure Upsert _ Run).
intros writer fin ptr Slot Bind Fit Write;apply(Ye3G writer fin ptr(strlit "post_balance")payload ret Slot);try assumption.
rewrite Bind by discriminate;exact Value.
Qed.
End Qarp.
Module Qarq.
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
Import QN QT QU Qdc Qaa QaD QaH Qt7 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QcE QfC Q5i QuD.
Definition Ye3I:=Panop Mul[loc "i";Const(n2w 16)].
Definition Ye3J:=Op Add[loc "p";Ye3I;Const(n2w 8)].
Definition Ye3K:=Cmp Lower(panLang.Load One Ye3J)(loc "new_nonce").
Definition Ye3L:=If Ye3K(Store Ye3J(loc "new_nonce"))Skip.
Definition Ye3M:=Seq Ye3L(panLang.Return(Const(n2w 0))).
Definition Ye3N:=Cmp Equal(panLang.Load One(Op Add[loc "p";Ye3I]))(loc "idx").
Definition nonce_step:=Seq(If Ye3N Ye3M Skip)(Assign Local(strlit "i")(increment(strlit "i")(n2w 1))).
Lemma Ye3O {F}(s t:state 64 F)r:evaluate(Ye3M,s)=(r,t) ->match r with None|Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
unfold Ye3M;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Ye3L,s))as[[z|]u]eqn:A.
- intros[= <- <-];pose proof(YiI Ye3L eq_refl _ _ _ A)as E;destruct z;simpl in*;auto.
- rewrite evaluate_eqn;cbn[evaluate_body];intros[= <- <-];exact I.
Qed.
Lemma Ye3P {F}(s t:state 64 F)data i n val ret:Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "new_nonce")val ->i<n ->w2n data+n*16<=dimword 64 ->evaluate(Ye3M,s)=(Some(panSem.Return ret),t) ->forall a,outside_bytes a data(n*16) ->memory t a=memory s a.
Proof.
intros P Id V Lt Fit Run a Away.
destruct(YaE Ye3L _ s t ret eq_refl Run)as(u&Put&Exit).
pose proof(return_state _ _ _ _ Exit)as ->.
unfold Ye3L in Put;rewrite evaluate_eqn in Put;cbn[evaluate_body]in Put.
destruct(eval s Ye3K)as[[[test]| | ]|]in Put;try discriminate Put.
destruct(negb _)in Put;[|rewrite(evaluate_eqn Skip)in Put;now injection Put as<-].
assert(Addr:eval s Ye3J=Some(ValWord(data+n2w(i*16+8))%w)).
{ unfold Ye3J,Ye3I;cbn[eval extra.OPT_MMAP loc];rewrite P,Id.
change(Some(ValWord(data+((n2w i*n2w 16)+(n2w 8+n2w 0)))%w)=Some(ValWord(data+n2w(i*16+8))%w)).
rewrite(proj1 WORD_ADD_0),word_mul_n2w,word_add_n2w;reflexivity. }
destruct(YbS s u _(loc "new_nonce")_ _ Addr V Put)as(_&_&Cells).
apply Cells;intro Eq;subst a;unfold outside_bytes in Away;rewrite Yo in Away by nia;lia.
Qed.
Lemma Ye3Q {F}(s t:state 64 F)i r:Ya s(strlit "i")(n2w i) ->evaluate(nonce_step,s)=(r,t) ->match r with None=>t=set_var(strlit "i")(ValWord(n2w(i+1)))s|Some(panSem.Return rv)=>evaluate(Ye3M,s)=(Some(panSem.Return rv),t) |Some panSem.Break|Some panSem.Continue=>False|_=>True end.
Proof.
intros Id E;unfold nonce_step in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body]in E.
destruct(eval s Ye3N)as[[[w]| | ]|]in E;try solve[injection E as<- <-;exact I].
destruct(negb _)in E.
- destruct(evaluate(Ye3M,s))as[[res|]u]eqn:R in E;[|contradiction(Ye3O _ _ _ R)].
injection E as<- <-;pose proof(Ye3O _ _ _ R)as X;destruct res;cbn in*;auto.
- rewrite(evaluate_eqn Skip)in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite(Ybh _ _ _ _ Id)in E.
destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[rewrite word_add_n2w;reflexivity|exact I].
Qed.
Theorem Ye3R {F}(data:word 64)n val a:w2n data+n*16<=dimword 64 ->outside_bytes a data(n*16) ->forall i(s t:state 64 F)r,i<=n ->Ya s(strlit "p")data ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "new_nonce")val ->evaluate(While remove_guard nonce_step,s)=(r,t) ->(r=None \/exists rv,r=Some(panSem.Return rv)) ->memory t a=memory s a.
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
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;pose proof(Ye3Q(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;try solve[injection E as<- <-;destruct G as[H|[rv H]];discriminate H].
injection E as<- <-;eapply(Ye3P(dec_clock s)u data i n val);eassumption.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl t r ltac:(lia));rewrite Case in IH,E;apply IH;try exact E;try exact G;unfold Ya in*;cbn[set_var set_locals locals dec_clock set_clock];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
Import Qab.
Lemma Ye3S {F} i(s t:state 64 F):Ya s(strlit "i")(n2w i) ->evaluate(While remove_guard nonce_step,s)=(None,t) ->Yl t=Yl s.
Proof.
remember(clock s)as fuel;revert i s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros i s ->Id E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s remove_guard)as[[[test]| | ]|]in E;try discriminate E.
destruct(negb _)in E;[|now injection E as<-].
destruct(clock s=?0)eqn:Tick in E;[discriminate E|apply N.eqb_neq in Tick].
destruct(evaluate(nonce_step,dec_clock s))as[[res|]u]eqn:Row in E;pose proof(Ye3Q(dec_clock s)u i _ Id Row)as Case.
- destruct res;try contradiction;discriminate E.
- pose proof(evaluate_clock _ _ _ _ Row)as Less;change(clock u<=clock s-1)in Less.
change(u=set_var(strlit "i")(ValWord(n2w(i+1)))(dec_clock s))in Case.
specialize(IH(clock u)ltac:(lia) (i+1)u eq_refl);rewrite Case in IH,E;apply IH;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact E].
Qed.
End Qarq.
Module Qarr.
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
Import QN QT QU Qdc Qaa QaM QaD QaH Qt7 Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC Qab QuD Qam QaP QQ Qad Qae QaH Qfn QJ.
Import list.
Import Qbc.
Definition Ye3T:=DecCall(strlit "e")One(strlit "lst_push")[loc "l";Const(n2w 16)] (Seq(Store(loc "e")(loc "idx"))(Seq(Store(increment(strlit "e")(n2w 8))(loc "new_nonce"))(panLang.Return(Const(n2w 0))))).
Lemma Ye3U {F}(s t:state 64 F)l data hp count cap frame idx val ret:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "l")l ->YCJ s l data hp count cap 16 frame ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val ->evaluate(Ye3T,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M H High L Layout Id Value Run a O.
destruct(Yfc _ _ _ _ _ _ _ _ _ _(reached_root Ye3T s)Run)as(vs&b&ls&rt&slot&z&last&Args&Look&Enter&Get&Post&Tail&End&_).
assert(Fn:FLOOKUP Yi(strlit "lst_push")=Some([(strlit "l",One);(strlit "esz",One)],(Yh guestFn_lst_push,One)))by(vm_compute;reflexivity).
cbn[extra.OPT_MMAP loc eval]in Args;rewrite L in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Get with evaluate(_,?en)=_=>set(entry:=en)in*end.
destruct(YdzW entry z l data hp count cap 16 frame slot M H High eq_refl eq_refl Layout Get)as(ptr& -> &Fit&Keeps).
destruct(YaE(Store(loc "e")(loc "idx"))_ _ _ _ eq_refl Tail)as(u&Put&Next).
lazymatch type of Put with evaluate(_,?st)=_=>set(writer:=st)in*end.
assert(S:Ya writer(strlit "e")ptr)by(apply YaT).
assert(Ix:Ya writer(strlit "idx")idx)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Id).
assert(Nv:Ya writer(strlit "new_nonce")val)by(unfold writer,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Value).
destruct(YbS writer u(loc "e")(loc "idx")ptr idx S Ix Put)as(_&_&Cells).
pose proof(proj1(Ybl _ _ _ _ Put))as LU.
assert(Su:Ya u(strlit "e")ptr)by(unfold Ya;rewrite LU;exact S).
assert(Vu:Ya u(strlit "new_nonce")val)by(unfold Ya;rewrite LU;exact Nv).
destruct(YcY _ _ _ _ _ _ Next)as(v&PutN&Exit);pose proof(return_state _ _ _ _ Exit)as ->.
destruct(YbS u v _(loc "new_nonce")_ _(Ybh u _ _(n2w 8)Su)Vu PutN)as(_&_&CellsN).
destruct(Keeps a O)as(Away&Before).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory v a),CellsN,Cells;[exact Before| |];intro Eq;subst a;unfold outside_bytes in Away;try rewrite Yo in Away by(pose proof(w2n_lt Yy);lia);lia.
Qed.
End Qarr.
Module Qars.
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
Import QN QT QU Qbb.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import QfC Q5i QaO Qab QuD QaP QQ Qad Qae Qfn Qak QJ Qaf.
Import list.
Import Qbc Qarq Qarr Qac Q9e QUo Qc8 QaO Qab.
Definition Ye3V:=Dec(strlit "n")One(Ykf(strlit "l")8) (Dec(strlit "p")One(Ykf(strlit "l")0) (Dec(strlit "i")One(Const(n2w 0))(Seq(While remove_guard nonce_step)Ye3T))).
Definition Ye3W {F}(s:state 64 F)l hp frame:=exists data n cap,YCJ s l data hp n cap 16 frame.
Ltac Ye3X:=unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Theorem Ye3Y {F} root(start s t:state 64 F)frame idx val ret:mapped start ->reached root start(Yh guestFn_add_nonce_change)s ->Ya s(strlit "idx")idx ->Ya s(strlit "new_nonce")val -> (forall u v rv,reached root start(Yh guestFn_bal_ensure_account)u ->evaluate(Yh guestFn_bal_ensure_account,u)=(Some(panSem.Return rv),v) ->forall a,cells frame a ->memory v a=memory u a) -> (forall u l,reached root start Ye3V u ->Ya u(strlit "l")l ->exists hp,Yn u hp/\w2n hp<=w2n Yy/\Ye3W u l hp frame) ->evaluate(Yh guestFn_add_nonce_change,s)=(Some(panSem.Return ret),t) ->forall a,cells frame a ->memory t a=memory s a.
Proof.
intros M At Id Value Ensure Layout Run a O;pose proof(proj1 M)as C.
destruct(Yfc _ _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&ad&mid&last&Args&Look&Enter&Get&Post&Tail&End&_).
assert(Fn:FLOOKUP Yi(strlit "bal_ensure_account")=Some([(strlit "addr",One)],(Yh guestFn_bal_ensure_account,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(YJ _ _ C _ _ At)Fn Look)as ->.
pose proof(Ensure _ _ _ Enter Get a O)as Account.
destruct(YbNY _ _ _ _ _ _ _ _ _ Post Tail)as(x&u&Read&Here&After&Mem).
destruct(Yhi _ _ _ Read)as(l& ->).
destruct(Layout _ l Here(YaT _ _ _))as(hp&H&High&data&n&cap&Lay).
pose proof Lay as((D&Nn&K) &Size&Pos&Width&Span&Apart).
assert(Fit:w2n data+n*16<=dimword 64)by(pose proof(w2n_lt Yy);lia).
destruct(YbNY _ _ _ _ _ _ _ _ _ Here After)as(count&u2&ReadN&Here2&Tail2&Mem2).
pose proof(YJ5 _ l 8(n2w n)count(YaT _ _ _)Nn ReadN)as ->.
destruct(YbNY _ _ _ _ _ _ _ _ _ Here2 Tail2)as(base&u3&ReadP&Here3&Tail3&Mem3).
lazymatch type of ReadP with eval ?st _=_=>set(count_st:=st)in*end.
pose proof(YJ5 count_st l 0 data base ltac:(unfold count_st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity)D ReadP)as ->.
destruct(YbNY _ _ _ _ _ _ _ _ _ Here3 Tail3)as(i&fin&ReadI&Here4&Final&Mem4);injection ReadI as<-.
lazymatch type of Final with evaluate(_,?st)=_=>set(scan:=st)in*end.
change(evaluate(Seq(While remove_guard nonce_step)Ye3T,scan)=(Some(panSem.Return ret),fin))in Final.
assert(Ps:Ya scan(strlit "p")data)by(unfold scan,count_st;Ye3X).
assert(Is:Ya scan(strlit "i")(n2w 0))by(apply YaT).
assert(Ns:Ya scan(strlit "n")(n2w n))by(unfold scan,count_st;Ye3X).
assert(Vs:Ya scan(strlit "new_nonce")val)by(unfold scan,count_st;Ye3X).
assert(Xs:Ya scan(strlit "idx")idx)by(unfold scan,count_st;Ye3X).
rewrite(f_equal(fun x=>memory x a)End:memory t a=memory last a),Mem,Mem2,Mem3,Mem4.
transitivity(memory scan a);[|exact Account].
rewrite evaluate_eqn in Final;cbn[evaluate_body]in Final;rewrite fix_clock_evaluate in Final.
destruct(evaluate(While remove_guard nonce_step,scan))as[[res|]q]eqn:R in Final.
- injection Final as -> ->;exact(Ye3R data n val a Fit ltac:(destruct(Apart a O)as(_&Away&_);unfold outside_bytes in*;lia)0 scan fin _ ltac:(lia)Ps Is Ns Vs R(or_intror(ex_intro _ ret eq_refl))).
- pose proof(Ye3S 0 scan q Is R)as Same.
assert(Lq:Ya q(strlit "l")l).
{ unfold Ya;rewrite(Ybf(strlit "l") (While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);unfold scan,count_st;Ye3X. }
assert(Mq:mapped q)by exact(path_mapped _ _ _ _ M(reached_child _ _ _ _ _ _ Here4(seq_right_run _ _ _ _ R))).
assert(Hq:Yn q hp)by(change(Yn(Yl q)hp);rewrite Same;exact H).
assert(Layq:YCJ q l data hp n cap 16 frame)by(change(YCJ(Yl q)l data hp n cap 16 frame);rewrite Same;exact Lay).
rewrite<-(f_equal(fun st=>memory st a)Same:memory q a=memory scan a).
refine(Ye3U q fin l data hp n cap frame idx val ret Mq Hq High Lq Layq _ _ Final a O).
all:unfold Ya;lazymatch goal with|- FLOOKUP _ ?key=_=>rewrite(Ybf key(While remove_guard nonce_step)eq_refl _ _ _ R Logic.I);assumption end.
Qed.
End Qars.
Module QpV.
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
Import QN QT QZ Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qad Qbb QqB Qaa QaP Qf4 QuD QZ QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT Qaa QWm.
Import Q2a.
Local Opaque guestAst.
Import QB2 QWm Qar QDN Q5j Qp2 Qars.
Definition YxC(regions:word 64->N->Prop)(b:word 64)(len:N):=exists base size,regions base size/\w2n base<=w2n b/\w2n b+len<=w2n base+size.
Definition YLW {F}(s:state 64 F)regions ad off width:=exists l data n cap,Yj s ad off=Word l/\Ye4 s l data n cap/\n<=cap/\0<cap/\0<width/\ w2n ad+40<=w2n l/\w2n l+24<=w2n data/\w2n data+cap*width<=w2n Yy/\YxC regions l 24/\YxC regions data(cap*width).
Definition YGK {F}(s:state 64 F)regions ad:=YLW s regions ad 16 40/\YLW s regions ad 24 16/\YLW s regions ad 32 24.
Lemma Ye3Z {F}(s:state 64 F)regions ad off width l hp frame:YLW s regions ad off width ->Yj s ad off=Word l ->owned_below frame hp -> (forall x,cells frame x ->forall base size,regions base size ->QuD.outside_bytes x base size) ->exists data n cap,w2n l+24<=w2n data/\YCJ s l data hp n cap width frame.
Proof.
intros(l' &data&n&cap&Slot&Words&Used&Cap&Width&Order&Before&Span& (h&k&Head&Hl&Hh) & (b&len&Buf&Bl&Bh))Local Bound Away.
rewrite Local in Slot;injection Slot as<-.
exists data,n,cap;split;[exact Before|split;[exact Words|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Span|]]]]]].
intros x Own;split;[exact(Bound x Own)|split].
- destruct(Away x Own b len Buf);unfold QuD.outside_bytes;lia.
- intros i I Eq;apply(f_equal w2n)in Eq;destruct I as[<-|[<-|[<-|[]]]];rewrite Yo in Eq by(pose proof(w2n_lt data);lia);destruct(Away x Own h k Head);lia.
Qed.
Lemma Ye3a {F}(s:state 64 F)out regions ad off l data cap width:w2n ad+40<=w2n l ->Ye2l s out ad off l data cap width ->YxC regions l 24 ->YxC regions data(cap*width) ->YLW s regions ad off width.
Proof.
intros Order((_&Field&Header) &Words&Used&Cap&Width&Before&SepH&SepD)H D.
exists l,data,0,cap;exact(conj Field(conj Words(conj Used(conj Cap(conj Width(conj Order(conj Before(conj(proj2 SepD)(conj H D))))))))).
Qed.
Theorem Ye3b {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop segments residents:Ye2t s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->Ye2z s(Yqg segments ad stop)(fun u=>YGK u(Yqg residents ad stop))ad.
Proof.
intros(_&_&Bal&Nonce&Code)Before L1 D1 L2 D2 L3 D3 u Same.
assert(Frame:forall a,w2n ad<=w2n a ->w2n a+8<=w2n stop ->memory u a=memory s a).
{ intros a Low High;apply(Same ad(w2n stop-w2n ad)a(or_intror(conj eq_refl eq_refl)));unfold YA;lia. }
assert(Cover:forall b len,w2n ad<=w2n b ->w2n b+len<=w2n stop ->YxC(Yqg residents ad stop)b len).
{ intros;exists ad,(w2n stop-w2n ad);split;[right;auto|lia]. }
split;[|split].
- apply(Ye3a u out _ ad 16 l1 d1 4 40);[lia|exact(Ye2w s u out ad 16 l1 d1 4 40 stop Bal ltac:(lia)Before ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
- apply(Ye3a u out _ ad 24 l2 d2 4 16);[lia|exact(Ye2w s u out ad 24 l2 d2 4 16 stop Nonce ltac:(lia)ltac:(lia)ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
- apply(Ye3a u out _ ad 32 l3 d3 2 24);[lia|exact(Ye2w s u out ad 32 l3 d3 2 24 stop Code ltac:(lia)ltac:(lia)ltac:(lia)Frame)|apply Cover;lia|apply Cover;lia].
Qed.
Lemma Ye3c {F}(s:state 64 F)regions ad lo hi:YGK s regions ad ->YGK s(Yqg regions lo hi)ad.
Proof.
intros(B&N&C);assert(Extend:forall off width,YLW s regions ad off width ->YLW s(Yqg regions lo hi)ad off width).
{ intros off width(l&d&n&cap&Slot&W&Used&Cap&Width&Order&Before&Span& (b&k&Head&L&R) & (b' &k' &Buf&L' &R')).
exists l,d,n,cap;split;[exact Slot|split;[exact W|split;[exact Used|split;[exact Cap|split;[exact Width|split;[exact Order|split;[exact Before|split;[exact Span|split]]]]]]]].
- exists b,k;split;[left;exact Head|auto].
- exists b',k';split;[left;exact Buf|auto]. }
split;[apply Extend;exact B|split;apply Extend;assumption].
Qed.
Lemma Ye3d {F}(s:state 64 F)hp tab segments regions lo hi:Yon s hp tab 20 24 segments(fun u=>YGK u regions) ->Yon s hp tab 20 24 segments(fun u=>YGK u(Yqg regions lo hi)).
Proof.
intros[Empty|(Layout&Values)];[left;exact Empty|right;split;[exact Layout|]].
refine(Ybmf s tab _ _ _ _ Values).
intros ptr Known u Same;apply Ye3c;exact(Known u Same).
Qed.
End QpV.
Module QBq.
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
Import QN QT Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb QqB QaP QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT QWm.
Import Q2a.
Local Opaque guestAst.
Import QWm Qar Qars QpV.
Inductive account_list_kind:=BalanceList|NonceList|CodeList.
Definition Yu6 kind:N:=match kind with BalanceList=>16|NonceList=>24|CodeList=>32 end.
Definition Yul kind:N:=match kind with BalanceList=>40|NonceList=>16|CodeList=>24 end.
Definition Ye3e(l data:word 64)bytes(b:word 64)len:= (b=l/\len=24) \/(b=data/\len=bytes).
Definition Ye3f(l1 l2 l3 d1 d2 d3:word 64)kind:=match kind with|BalanceList=>Ye3e l1 d1 160|NonceList=>Ye3e l2 d2 64|CodeList=>Ye3e l3 d3 48 end.
Theorem Ye3g {F}(s:state 64 F)out ad off l data cap width:w2n ad+40<=w2n l ->Ye2l s out ad off l data cap width ->YLW s(Ye3e l data(cap*width))ad off width.
Proof.
intros O L;apply(Ye3a s out _ ad off l data cap width O L).
- exists l,24;split;[left;auto|lia].
- exists data,(cap*width);split;[right;auto|lia].
Qed.
Theorem Ye3h {F}(s:state 64 F)out ad t1 t2 l1 l2 l3 d1 d2 d3 stop:Ye2t s out ad t1 t2 l1 l2 l3 d1 d2 d3 stop ->w2n ad+40<=w2n l1 ->w2n l1+24<=w2n d1 ->w2n d1+160<=w2n l2 ->w2n l2+24<=w2n d2 ->w2n d2+64<=w2n l3 ->w2n l3+24<=w2n d3 ->w2n d3+48<=w2n stop ->let regions:=Ye3f l1 l2 l3 d1 d2 d3 in(forall k,YLW s(regions k)ad(Yu6 k)(Yul k)) /\ (forall k b len,regions k b len ->w2n ad+40<=w2n b/\w2n b+len<=w2n stop) /\ forall k j,k<>j ->forall b len q size,regions k b len ->regions j q size ->YU b len q size.
Proof.
intros(_&_&Bal&Nonce&Code)Before L1 D1 L2 D2 L3 End regions;split.
- intros[];[apply(Ye3g s out ad 16 l1 d1 4 40)|apply(Ye3g s out ad 24 l2 d2 4 16)|apply(Ye3g s out ad 32 l3 d3 2 24)];try lia;assumption.
- split.
+intros[]b len[(-> & ->)|(-> & ->)];lia.
+intros[] []Distinct b len q size[(-> & ->)|(-> & ->)] [(-> & ->)|(-> & ->)];try contradiction;unfold YU;lia.
Qed.
End QBq.
Module Qart.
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
Import QN QT Qa6 QlW.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import Qbb QqB Qaa QaP QV1 QJ Qab.
Import alignment.
Import Parameters.
Import Qhi QaT Qaa.
Local Opaque guestAst.
Import QV1 Qar Qars QpV QBq.
Definition Ye3i(ad:word 64)k(zones:word 64->N->Prop) (a:word 64):=a=(ad+n2w(Yu6 k))%w \/exists b len,zones b len/\YA b len a.
Lemma Ye3j {F}(s t:state 64 F)zones ad k:YLW s zones ad(Yu6 k)(Yul k) -> (forall a,Ye3i ad k zones a ->memory t a=memory s a) ->YLW t zones ad(Yu6 k)(Yul k).
Proof.
intros(l&data&n&cap&Field&Words&Used&Cap&Width&Order&Before&Span&Head&Buf)Same.
assert(Pub:holds(Ye2O ad(Yu6 k)l data n cap)(memory s)).
{ split;[|exact(conj Field Words)].
intros x Own(i&Off&Eq);change(x=(ad+n2w(Yu6 k))%w)in Own;subst x;apply(f_equal w2n)in Eq.
assert(Small:Yu6 k<=32)by(destruct k;cbn;lia).
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite(Yo ad(Yu6 k)),(Yo l i)in Eq by(pose proof(w2n_lt data);lia);lia. }
assert(Post:holds(Ye2O ad(Yu6 k)l data n cap)(memory t)).
{ apply(holds_local _(memory s)(memory t));[|exact Pub].
intros x[F0|(i&Off& ->)];apply Same;[left;exact F0|right].
destruct Head as(b&len&R&Low&High);exists b,len;split;[exact R|unfold YA].
assert(B:i<=16)by(destruct Off as[<-|[<-|[<-|[]]]];lia).
rewrite Yo by(pose proof(w2n_lt data);lia);lia. }
destruct Post as(_&Fld&Hdr);exists l,data,n,cap;exact(conj Fld(conj Hdr(conj Used(conj Cap(conj Width(conj Order(conj Before(conj Span(conj Head Buf))))))))).
Qed.
End Qart.
Module QoQ.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QgU QbX Qab Qau Qfq Qat QbC Qa7.
Import alignment.
Import Qfq Qar.
Definition YEf bs pl rows n log bo arr(buf:word 64):=Ybz bs pl rows n log bo arr buf(buf+n2w 64)%w.
Lemma Ye3k bs pl rows n log bo arr builder hp buf:w2n(builder:word 64)<=w2n buf ->w2n buf+64<=w2n hp ->forall b len,YEf bs pl rows n log bo arr buf b len -> (exists base size,Ybz bs pl rows n log bo arr builder hp base size/\ w2n base<=w2n b/\ w2n b+len<=w2n base+size/\ 24<=len) \/Ybz bs pl rows n log bo arr builder hp b len.
Proof.
intros Low End b len[B|[P|[R|[J|[(-> & ->)|Cell]]]]];try solve[right;unfold Ybz;tauto].
left;exists builder,(w2n hp-w2n builder);split;[unfold Ybz;cbn[builder_base YqT];tauto|].
cbn[builder_base YqT];rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Ye3l {F}(s:state 64 F)bs pl rows n log bo arr builder hp buf members:w2n builder<=w2n buf ->w2n buf+64<=w2n hp ->Yd1 s hp(Ybz bs pl rows n log bo arr builder hp)members ->Yd1 s hp(YEf bs pl rows n log bo arr buf)members.
Proof.
intros Low End(Live&Peers);split;[|exact Peers].
intros r In;destruct(Live r In)as(Ready&Frame);split;[exact Ready|].
intros b len c k Own Seg;destruct(Ye3k bs pl rows n log bo arr builder hp buf Low End b len Own)as[(base&size&Cover&L&R&_)|Same];[|exact(Frame b len c k Same Seg)].
pose proof(Frame base size c k Cover Seg)as Away;unfold YU in*;lia.
Qed.
End QoQ.
Module Qaru.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qau Qa7 Q5o QdZ QbM Qar Qaa.
Open Scope N_scope.
Lemma Ye3m {F}(s:state 64 F)hp r:YaC s hp r ->Yblm(Yq r)(Yav r)(YV r)s.
Proof.
intros R.
assert(Head:YV r(Yq r)88)by(left;auto).
pose proof(proj2(Ydn s hp r _ _ R Head))as Room.
destruct R as(Base&Width&Wide&Min&Al&An&Ao&End& [E|P]).
- destruct E as(Layout&Header&Empty).
destruct Layout as(_&_&_&_&_&_&_&_&_&Count&_).
apply(YcPZ s(Yq r)(Yav r)(YV r));[pose proof(w2n_lt hp);lia|exact Count|].
exists(Yq r),88;split;[exact Head|unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- destruct P as(pos&next&Live&Range&Twice).
eapply(YcPa s(Yq r)_ _ _(Yav r) (table_stride r) (table_lanes r)_ pos next _ Live(proj2 Range)Al eq_refl).
intros b len a Seg In;exists b,len;exact(conj Seg In).
Qed.
End Qaru.
Module QDk.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import Qaru Qau Qg0 QdZ Qnl QlP Qa7 Qar QQ QG QJ Qaf QY Qab Qac QU Qad Qae QT.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Local Abbreviation setter:= (Yh guestFn_htab_set).
Section Union.
Context {F:Type}(initial start:state 64 F)(hp:word 64)(owns:word 64->N->Prop)(pre:list table_instance) (dst:table_instance)(post:list table_instance)(src:table_instance).
Hypothesis M:mapped initial.
Hypothesis Root:reached QG.entry_call initial union_body start.
Hypothesis Src:Ya start(strlit "src")(Yq src).
Hypothesis Dst:Ya start(strlit "dst")(Yq dst).
Hypothesis Peer:List.In src(pre++post).
Hypothesis Width:Yav src=Yav dst.
Hypothesis Unique:List.NoDup(map Yq(pre++dst::post)).
Hypothesis Bounds:forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp.
Definition Ye3n(s:state 64 F):=exists h a,Yn s h/\aligned 3 h/\w2n hp<=w2n h<=w2n Yy/\ Yd1 s h owns(pre++YdN dst a::post) /\ forall b n x,YnK owns(pre++post)b n ->YA b n x ->memory s x=memory start x.
Lemma Ye3o s t rv:reached union_body start setter s ->evaluate(setter,s)=(Some(panSem.Return rv),t) ->Ye3n(Yl s) ->Ye3n(Yl t).
Proof.
intros At Run(h&a&H&A& (Low&Hi) &Group&Same).
change(Yd1 s h owns(pre++YdN dst a::post))in Group.
assert(Inside:List.In src(pre++YdN dst a::post)).
{ apply in_app_or in Peer as[L|R];apply in_or_app;[left;exact L|right;right;exact R]. }
pose proof(proj1(proj1 Group src Inside))as Ready.
pose proof(Ye3m s h src Ready s eq_refl ltac:(reflexivity))as Rows.
destruct(Ybkp initial start s(Yq src)(Yq dst)_(proj1 M)Root Src Dst At Rows)as(key&value&T&K&V&Fit&Query).
assert(ND:List.NoDup(map Yq(pre++YdN dst a::post)))by(rewrite map_app in Unique|-*;exact Unique).
destruct(YcxU s t h owns pre(YdN dst a)post key value rv Group ND ltac:(intros b n O;specialize(Bounds b n O);lia)ltac:(change(Yav(YdN dst a))with(Yav dst);rewrite<-Width;intros x Q;destruct(Query x Q)as(b&n&Seg&Cell);exists b,n;split;[right;exists src;auto|exact Cell])ltac:(change(Yav(YdN dst a))with(Yav dst);rewrite<-Width;exact Fit)H A Hi(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Root At))T K V Run)as(stop&new&P&Al&Span&Kept&Keep).
exists stop,new;split;[exact P|split;[exact Al|split;[lia|split;[exact Kept|]]]].
intros b n x O In;change(memory t x=memory start x);rewrite(Keep b n x O In);exact(Same b n x O In).
Qed.
Theorem Ye3p t rv:Yn start hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yd1 start hp owns(pre++dst::post) ->evaluate(union_body,start)=(Some(panSem.Return rv),t) ->Ye3n t.
Proof.
intros H A Hi G Run;apply(YbkQ start Ye3n(YJ _ _(proj1 M)_ _ Root)Ye3o t rv Run).
exists hp,(table_arrays_at dst);split;[exact H|split;[exact A|split;[lia|split;[destruct dst;exact G|intros;reflexivity]]]].
Qed.
End Union.
End QDk.
Module Qarv.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import lemmas.
Import QDk Qau Qa7 Qar Qae QcJ QbC Qa0 Qbh Qde QbA QaT Qbk Qck QJ Qab Qad QT Qo9.
Open Scope N_scope.
Local Abbreviation union_body:= (Yh guestFn_htab_union_into).
Import alignment.
Import QdC.
Definition active_record_cells(bs tx:word 64)(members:list table_instance)(x:word 64):=YA bs 80 x \/YA tx 72 x \/exists r b len,List.In r members/\YV r b len/\YA b len x.
Lemma Ye3q {F}(en last:state 64 F)bs pl rows n bo arr tx log builder hp next:Ya2 en bs pl rows n bo arr tx log builder ->Yn en hp ->Yn last next ->aligned 3 next ->w2n hp<=w2n next<=w2n Yy ->FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") ->FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") ->memaddrs last=memaddrs en ->be last=be en -> (forall old fresh,List.Forall2(YaU en bs) (block_rows++[YaJ])old ->List.Forall2(YaU en tx)tx_rows fresh ->Yd1 en hp(YdC(Ybz bs pl rows n log bo arr builder tx)tx)(old++fresh) ->forall x,active_record_cells bs tx(old++fresh)x ->memory last x=memory en x) ->Ya2 last bs pl rows n bo arr tx log builder.
Proof.
intros(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds)Hp H Align Span G T Dom Byte Old.
unfold Yn in Ptr;rewrite Hp in Ptr;injection Ptr as<-.
specialize(Old old fresh Block Tx Gr).
exists next,old,fresh;split;[exact H|split;[exact Align|split;[lia|split;[exact BsFit|split;[lia|]]]]].
split;[rewrite G;exact Bs|split;[rewrite T;exact Ts|]].
split.
- apply(transfer_table_bindings en last bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;left;exact In]|exact Block].
intros r InR;apply in_app_or in InR as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings en last tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x In;apply Old;right;left;exact In]|exact Tx].
intros r InR;unfold tx_rows in InR;cbn[List.In]in InR;repeat destruct InR as[<-|InR];try contradiction;reflexivity|| (vm_compute;discriminate).
+split;[exact Unique|split;[|intros b len O;specialize(Bounds b len O);lia]].
apply(YxZ en last hp next _ _ Gr(proj1 Span)Dom Byte).
intros r b len a R Sg Cell;apply Old;right;right;exists r,b,len;auto.
Qed.
End Qarv.
Module QL7.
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
Import Qj0 QT QJ QZ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qar7 QaK QEx.
Definition Yqh {F}(s:state 64 F):=exists ts tab,FLOOKUP(globals s)(strlit "ts")=Some(ValWord ts) /\ Yao s ts 32 tab/\Yj s tab 24=Word(n2w 0).
Definition field_load name off:exp 64:=panLang.Load One(panLang.Op asm.Add[Var Global(strlit name);panLang.Const(n2w off)]).
Lemma Ye3r {F}(s:state 64 F)name base off tab:FLOOKUP(globals s)(strlit name)=Some(ValWord base) ->Yao s base off tab ->eval s(field_load name off)=Some(ValWord tab).
Proof. intros G(D&V);cbn[field_load eval extra.OPT_MMAP];rewrite G;change(mem_load One(base+(n2w off+n2w 0))%w(memaddrs s)(memory s)(structs s)=Some(ValWord tab));rewrite(proj1 WORD_ADD_0);cbn[mem_load mem_load_f];destruct(classical_dec _)as[Yes|No];[unfold Yj in V;now rewrite V|contradiction]. Qed.
Definition YUf:=Dec(strlit "outer")One(field_load "ts" 32) (Dec(strlit "bouter")One(field_load "bs" 32)YdzH).
Definition Ye3s(p:prog 64):=match p with|DecCall _ _ f[Var Local k;_]_=>bool_decide(f=strlit "htab_get" /\k=strlit "bouter") |panLang.Call _ f[Var Local k;_]=>bool_decide(f=strlit "htab_union_into" /\k=strlit "binner") |_=>false end.
Section Selected.
Variable site:prog 64.
Hypothesis selected:Ye3s site=true.
End Selected.
End QL7.
Module Qarw.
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
Import Qj0 QN QT QJ Qav Qbo.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qar7 QEx QL7.
Definition Ye3t(p:prog 64):=match p with|Dec k _(panLang.Load _(panLang.Op asm.Add[Var Global g;panLang.Const off]))_=>bool_decide(k=strlit "outer" /\g=strlit "ts" /\off=n2w 32) |_=>false end.
Example storage_decl_checks:forallb(YaG Ye3t YdzG)(functions guestAst)=true/\ excludes_site Ye3t YdzG(Dec(strlit "bouter")One(field_load "bs" 32)YdzH)=true.
Proof. vm_compute;split;reflexivity. Qed.
Lemma Ye3u {F}(s dest:state 64 F)p q:reached(Seq p q)s YUf dest ->code s=Yi ->excludes_site Ye3t YdzG p=true ->exists t,evaluate(p,s)=(None,t) /\reached(Seq p q)s q t/\reached q t YUf dest.
Proof.
intros R C Closed;destruct(Ya4 _ _ _ _ R)as[(Bad&_)|(part&t&E&Rest)];[discriminate Bad|].
inversion E;subst.
- pose proof(YaS _ _(proj1 storage_decl_checks)_ _ _ _ C Closed Rest)as Bad;discriminate Bad.
- exists t;split;[assumption|split;[eapply reached_child;[apply reached_root|exact E]|exact Rest]].
Qed.
End Qarw.
Module QWR.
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
Import Qj0 QT QJ QU QZ.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_merge_tx_into_block).
Import asm.
Import Qar7 QEx Qarw QL7 Qeg.
Local Abbreviation union_body:=(Yh guestFn_htab_union_into).
Local Abbreviation setter:=(Yh guestFn_htab_set).
Import Qa1 Qab.
Lemma Ye3v {F}(s t:state 64 F)rv:Yqh s ->evaluate(YUf,s)=(Some(panSem.Return rv),t) ->Yl t=Yl s.
Proof.
intros(ts&tab&Ts&Slot&Count)Run;unfold YUf in Run.
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&u&Read&A& ->);rewrite(Ye3r _ "ts" ts 32 tab Ts Slot)in Read;injection Read as<-.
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
End QWR.
Module Qarx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import alignment.
Import Qaap Qho QEx QbM QT QU QQ Qae Qad QdC Qau Qar QaP QaT.
Open Scope N_scope.
Theorem Ye3w {F}(s t:state 64 F)bo arr idx w dest key val ret hp a d e(owns:word 64->N->Prop):mapped s ->withdrawal_tables s bo arr idx w ->Yn s hp ->Yd1 s hp owns(Ycxx w a d e) -> (forall b n,YYW w bo arr b n ->owns b n) -> (forall b n,owns b n ->88<=w2n b/\24<=n/\w2n b+n<=w2n hp) -> (dest=w_bt w \/dest=w_rd w \/dest=w_wr w) ->sourceBase<=w2n key ->w2n key+27<=w2n(w_bs w) ->Ya s(strlit "t")dest ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop a' d' e',Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yd1 t stop owns(Ycxx w a' d' e') /\ (forall b n cell,owns b n ->YA b n cell ->memory t cell=memory s cell).
Proof.
intros M State Hp Group RowIncluded Bounds Select Low Before T K V Run.
destruct State as(old&aa&dd&ee&P&Al&Fit&_&_&_&_&_&_&_&_&_&_&_&Bgap&Bt&Lr&Lw&Ls&_).
unfold Yn in P;rewrite Hp in P;injection P as<-.
pose proof(Yd2Z w bo arr key Low Before)as Query.
assert(Span:w2n key+20<=dimword 64)by(pose proof(w2n_lt(w_bs w));lia).
assert(Work:forall target others,target=Yng dest a \/target=Yng dest d \/target=Yng dest e -> (forall q,List.In q others ->Yq target<>Yq q) -> (forall q,List.In q(target::others) ->List.In q(Ycxx w a d e)) ->exists stop new,Yn t stop/\aligned 3 stop/\w2n hp<=w2n stop<=w2n Yy/\ Yd1 t stop owns(YdN target new::others) /\(forall b n cell,owns b n ->YA b n cell ->memory t cell=memory s cell)).
{ intros target others Which Diff Included.
assert(Group':Yd1 s hp owns(target::others))by(exact(YcxM _ _ _ _ _ Included Group)).
assert(Addr:Yq target=dest)by(destruct Which as[->|[->| ->]];reflexivity).
assert(Bytes:Yav target=20)by(destruct Which as[->|[->| ->]];reflexivity).
destruct(YcTm s t hp owns target others key val ret Group' Diff Bounds ltac:(rewrite Bytes;intros cell Read;destruct(Query cell Read)as(b&n&O&C);exists b,n;split;[left;exact(RowIncluded _ _ O)|exact C])ltac:(rewrite Bytes;exact Span)Hp Al Fit M ltac:(rewrite Addr;exact T)K V Run)as(stop&new&H&A&R&Gr&Frame);exists stop,new;split;[exact H|split;[exact A|split;[exact R|split;[exact Gr|]]]].
intros b n cell Owned C;apply(Frame b n cell);[left;exact Owned|exact C]. }
Ltac withdrawal_suffix_diff:=intros q[<-|[<-|[]]]Eq;apply(f_equal w2n)in Eq;cbn[Yng Yq]in Eq;lia.
Ltac suffix_members:=intros q;cbn[Ycxx List.In];tauto.
destruct Select as[->|[->| ->]].
- destruct(Work(Yng(w_bt w)a)[Yng(w_rd w)d;Yng(w_wr w)e](or_introl eq_refl)ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop&new&H&A&Span' &G&W).
exists stop,new,d,e;auto 8.
- destruct(Work(Yng(w_rd w)d)[Yng(w_bt w)a;Yng(w_wr w)e](or_intror(or_introl eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop&new&H&A&Span' &G&W).
exists stop,a,new,e;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply YcxM;[|exact G];suffix_members.
- destruct(Work(Yng(w_wr w)e)[Yng(w_bt w)a;Yng(w_rd w)d](or_intror(or_intror eq_refl))ltac:(withdrawal_suffix_diff)ltac:(suffix_members))as(stop&new&H&A&Span' &G&W).
exists stop,a,d,new;split;[exact H|split;[exact A|split;[exact Span'|split;[|exact W]]]];eapply YcxM;[|exact G];suffix_members.
Qed.
End Qarx.
Module Qary.
Import Base.
Import words.
Import lemmas.
Import panSem.
Import Qau Qa7 Qgg.
Open Scope N_scope.
Lemma Ye3x {F}(s:state 64 F)h1 h2 tab key1 key2 stride1 stride2 a1 a2:YYM s h1 tab key1 stride1 a1 ->YYM s h2 tab key2 stride2 a2 ->a1=a2.
Proof.
destruct a1 as[k1 n1 o1 half1],a2 as[k2 n2 o2 half2].
intros(_&_&_&_&E1&pos1&next1&live1&slots1&L1&H1&_) (_&_&_&_&E2&pos2&next2&live2&slots2&L2&H2&_).
cbn[Yc9 array_keys array_nodes array_order array_half]in*.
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
End Qary.
Module Qarz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QaZY Qmc QcD QaE QaT Qa0 Qd9 QbM QeE QaK QZ Qa7 Qau Qgg Qary Qad QaP Qan.
Open Scope N_scope.
Lemma Ye3y {F}(s:state 64 F)buf log bs bt bo arr ts hp:YyY s ts bs bt(journal_output_regions buf log bo arr) ->w2n buf+64<=w2n log ->w2n log+YP<=w2n bo ->w2n bo+88<=w2n arr ->w2n arr+128<=w2n ts ->w2n(Yac ts(n2w 72))=w2n ts+72 ->records_in_order s ts(Yac ts(n2w 72))hp tx_rows ->exists rd wr storage a d e,Yao s ts 8 rd/\Yao s ts 16 wr/\Yao s ts 32 storage/\ w2n ts+72<=w2n rd/\w2n rd+88<=w2n wr/\w2n wr+88<=w2n storage/\w2n storage+88<=w2n hp/\ exists suffix,w2n wr+88<=w2n suffix/\w2n suffix<=w2n storage/\ (forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yao s ts(record_offset row)tab/\w2n suffix<=w2n tab/\w2n tab+88<=w2n hp/\Yj s tab 24=Word(n2w 0)) /\ Yd1 s hp(fun b n=>Ycxr buf log bs bo arr ts storage b n \/ (b=suffix/\n=w2n hp-w2n suffix))[Yng bt a;Yng rd d;Yng wr e].
Proof.
intros Block Key Log Out Buf Step Rows.
destruct(Ycxs s buf log bs bt bo arr ts hp Block Key Log Out Buf Step Rows)as(rd&wr&storage&a&d&e&Read&Write&Slot&Lr&Lw&Ls&End& (Items&Pairs)).
pose proof Block as(_&_&Floor&OldGap&OldEnd&_).
change(w2n YG)with 2701132496 in Floor.
destruct Rows as(rd' &endr&Rlo& (Rslot&Rsize&Rt) &Rtop&wr' &endw&Wlo& (Wslot&Wsize&Wt) &Wtop&More).
destruct Read as(Rdom&Rword);destruct Write as(Wdom&Wword).
destruct Rslot as(_&RA);destruct Wslot as(_&WA).
change(Yj s ts 8=Word rd')in RA;change(Yj s ts 16=Word wr')in WA.
rewrite Rword in RA;injection RA as<-;rewrite Wword in WA;injection WA as<-.
assert(Span:forall tab h rr aa aa',YaC s h(Yng tab aa') ->YaC s hp(Yng tab aa) ->YV(Yng tab aa)rr=YV(Yng tab aa')rr).
{ intros tab h rr aa aa' (B1&W1&L1&C1)(B2&W2&L2&C2).
assert(Eq:aa=aa')by(eapply Ye3x;[apply YKF;exact C2|apply YKF;exact C1]).
now subst. }
destruct(YclF _ _ _ _ _ Block)as(ab&BR&_).
destruct(YclE _ _ _ _ Rt ltac:(unfold sourceBase;lia))as(ar&RR&_).
destruct(YclE _ _ _ _ Wt ltac:(unfold sourceBase;lia))as(aw&WR&_).
assert(Later:forall row,List.In row(List.tl(List.tl tx_rows)) ->exists tab,Yao s ts(record_offset row)tab/\w2n endw<=w2n tab/\w2n tab+88<=w2n hp/\Yj s tab 24=Word(n2w 0)).
{ intros row In;destruct(YcR1 _ _ _ _ _ row In More)as(tab&end_&Lo& (Place&Size&ks&ns&ord&half&Layout&_) &Hi).
destruct Layout as(_&_&_&_&_&_&_&_&_& (_&Count) &_);exists tab;split;[exact Place|split;[exact Lo|split;[lia|exact Count]]]. }
assert(Suf:w2n endw<=w2n storage).
{ set(row:=Build_record_table 32 20 24 8).
destruct(Later row ltac:(unfold row;cbn[tx_rows List.tl List.In];tauto))as(x& (_&X) &Le&_).
change(Yj s ts 32=Word x)in X;rewrite(proj2 Slot)in X;injection X as<-;exact Le. }
exists rd,wr,storage,a,d,e;split;[exact(conj Rdom Rword)|split;[exact(conj Wdom Wword)|split;[exact Slot|split;[exact Lr|split;[exact Lw|split;[exact Ls|split;[exact End|]]]]]]].
exists endw;split;[lia|split;[exact Suf|split;[exact Later|]]].
split;[|exact Pairs];intros q In;destruct(Items q In)as(Ready&Apart).
split;[exact Ready|intros b n c k[Owned|(-> & ->)]Seg;[exact(Apart _ _ _ _ Owned Seg)|right]].
destruct In as[<-|[<-|[<-|[]]]];first[rewrite(Span _ _ _ _ _ BR Ready)in Seg;pose proof(Ydn _ _ _ _ _ BR Seg);lia|rewrite(Span _ _ _ _ _ RR Ready)in Seg;pose proof(Ydn _ _ _ _ _ RR Seg);lia|rewrite(Span _ _ _ _ _ WR Ready)in Seg;pose proof(Ydn _ _ _ _ _ WR Seg);lia].
Qed.
End Qarz.
