From Candidate Require Import ProofBatch0095 ProofBatch0098 ProofBatch0097 ProofBatch0092 ProofBatch0096 ProofBatch0090 ProofBatch0054 ProofBatch0006 ProofBatch0000 ProofBatch0067 ProofBatch0034 ProofBatch0014 ProofBatch0007 ProofBatch0036 ProofBatch0001 ProofBatch0083 ProofBatch0081 ProofBatch0035 ProofBatch0066 ProofBatch0004 ProofBatch0024 ProofBatch0039 ProofBatch0002 ProofBatch0018 ProofBatch0013 ProofBatch0047 ProofBatch0003 ProofBatch0058 ProofBatch0062 ProofBatch0023 ProofBatch0011 ProofBatch0025 ProofBatch0080 ProofBatch0029 ProofBatch0063 ProofBatch0022 ProofBatch0057 ProofBatch0043 ProofBatch0012 ProofBatch0005 ProofBatch0021 ProofBatch0046 ProofBatch0026 ProofBatch0009 ProofBatch0055 ProofBatch0078 ProofBatch0010 ProofBatch0037 ProofBatch0084 ProofBatch0085 ProofBatch0082 ProofBatch0089 ProofBatch0075 ProofBatch0070 ProofBatch0045 ProofBatch0086 ProofBatch0073 ProofBatch0032 ProofBatch0059 ProofBatch0008 ProofBatch0056 ProofBatch0028 ProofBatch0064 ProofBatch0091 ProofBatch0071 ProofBatch0093 ProofBatch0077 ProofBatch0038 ProofBatch0041 ProofBatch0052 ProofBatch0072 ProofBatch0040 ProofBatch0044 ProofBatch0074 ProofBatch0065 ProofBatch0087 ProofBatch0088 ProofBatch0069 ProofBatch0053 ProofBatch0051 ProofBatch0049 ProofBatch0076 ProofBatch0030 ProofBatch0019 ProofBatch0060 ProofBatch0068 ProofBatch0042 ProofBatch0020 ProofBatch0050 ProofBatch0031 ProofBatch0033 ProofBatch0061.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require Parameters SourceSemantics.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.compiler.backend.proofs Require stack_removeProof.
From Galette.cakeml.compiler.backend Require backend_common.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.coretypes Require option.
From Stdlib Require ZArith.
From Galette.cakeml.semantics.ffi Require ffi.
Module Qbe6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlu QbdW QbcG QbZJ QbZA QSf QbWs Qas QZ QT FrameIterationWork Qap QaG Qbu QJ Qab QN Qa7.
Import QWb Qbdx Qbdw Q9A QbcF Q7X QqS QbJ Qvj QfB Qae Qbdr QEF QbZ1 QbYz Qoa QdM QwM Qaa QbZ QbX9 QI8 QaQ QBa Qhh Qih Qa2 Qb2 Qct.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygcw(s pre:S)ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo:nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Yn s hp ->w2n hp<=scratchStart ->YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo ->Yp3 s pre ev ->record_words s pre rec ->Yl pre ev 112=Yl s ev 112 ->YCU s pre ev rec.
Proof.
intros Nest X Hp Hi Ok High Keep Slot.
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Packet:forall a,YeP s ev a ->scratchStart<=w2n a ->memory pre a=memory s a).
{ intros a Own Floor.
destruct(YgRR s root stack ev rec tail l hp a Nest X Hp Hi Own Floor)as(Cls&_&Cell).
destruct(YGF s root stack ev rec tail l hp Nest X Hp Hi a Own Floor)as(_&Hand&_).
exact(proj2(proj2(proj2(proj1 Ok rec a Fr Gap Cls Hand Cell)))). }
pose proof(proj1(proj1(proj2 X)))as(tab&k&n' &ord&cap&size&stride&Tab&_&_& (p&data&count&mx&L&_&Low&Room&_) &_).
pose proof Fr as(Floor&Roof&_).
change scratchEnd with 2965299200 in Roof.
change(scratchStart<=w2n ev)in Floor.
refine(conj High(conj Keep(conj _ _))).
- intros q P i I;rewrite L in P;injection P as<-;apply Packet.
+right;exists p;split;[exact L|exists i;split;[cbn;lia|reflexivity]].
+rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
- intros i[<-|[<-|I]].
+apply Packet;[left;exists tab;split;[exact Tab|now left]|].
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+exact Slot.
+destruct(Ygcu s ev rec i Fr Gap(proj1 X)ltac:(cbn in I;lia))as(K&Hand&Unt&Lev&Cell).
assert(Ne:forall j,j=32 \/j=40 ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j Off Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia. }
exact(proj2(proj2(proj2(proj1 Ok rec _ Fr Gap(conj K(conj Unt(conj Lev(conj(Ne 32(or_introl eq_refl))(Ne 40(or_intror eq_refl))))))Hand Cell)))).
Qed.
Lemma Ygcx(s x t:S)ev rec:YCU s x ev rec ->YCU x t ev rec ->YCU s t ev rec.
Proof.
intros(H&R&L&S0)(H' &R' &L' &S1).
refine(conj(fun a A=>eq_trans(H' a A)(H a A))(conj(YrM s x t rec R R') (conj _(fun i I=>eq_trans(S1 i I)(S0 i I))))).
intros p P i I.
exact(eq_trans(L' p(eq_trans(S0 88(or_introl eq_refl))P)i I) (L p P i I)).
Qed.
  Definition Ygcy(pre t:S)bs tx msg fence first:Prop:=exists ev rec tail child next,YaC pre ev rec tail/\YaC t child next((ev,rec)::tail) /\ YCU pre t ev rec/\Ycb pre t bs tx msg fence first/\ (forall i,List.In i[32;152;160] ->Yl t msg i=Yl pre msg i) /\ YgC t tx/\holds(suspended_output ev next)(memory t) /\ Yz8 t child msg bs/\ (Yl t next 16=panSem.Word(n2w 2) ->Yl t child 112=Yl t next 40).
Lemma Ygcz(s pre t:S)ev rec tail root stack bs tx msg fence first:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YzI s tail ->Ybi s ev msg ->YcG s ev rec ->Ykl s bs tx msg fence first ev ->Ya9 pre ev rec ->YCU s pre ev rec ->Yfz s pre bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl pre msg i=Yl s msg i) ->YEu bs tx msg fence first s ->Ygcy pre t bs tx msg fence first ->YEu bs tx msg fence first t.
Proof.
intros C N Full Links Packet Log(A&B&_)Up Pres Msg Old(p&r&fs&child&next& (A' &B' &Ch) &Ct&Up' &Pres' &Msg' &Marks&Out&Target&Tag).
unfold YF in A;rewrite A in A';injection A' as<-;rewrite B in B';injection B' as<-.
assert(Sp:spill_chain pre ev rec((ev,rec)::tail)).
{ refine(YqU s pre ev rec _ _(proj2(proj2 C)) (proj1(Yra _ _ _ _ _ N))_).
intros a([(i&Small& ->)|Hi] &_).
- apply(proj1(proj2 Up));lia.
- exact(proj1 Up a Hi). }
pose proof(YmQ _ ev rec _ Sp _ Ch)as Eq;injection Eq as<-.
exact(YgcM s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Links Packet Log(Ygcx s pre t ev rec Up Up') (Yfr s pre t _ _ _ _ _(Y6o _ _ _ _ _ _ _ Pres)Pres') (fun i I=>eq_trans(Msg' i I)(Msg i I)) (fun _=>Marks)Out Target Tag Old).
Qed.
End Qbe6.
Module Qbe7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QU QZ Qap Qaa Qbv Qco QaQ QKP QaM QT.
Open Scope N_scope.
Definition Ygd0 {F}(s:state 64 F)ev:Prop:=exists off size,Ya s(strlit "out_start")off/\Ya s(strlit "out_size")size/\ (size=n2w 0 \/w2n off+w2n size<=w2n(load_table(memory s)ev 32)).
Lemma Ygd1 {F}(s site ready entry:state 64 F)ev cr sp:YH ev ->w2n sp<=w2n ev ->Yl site ev 216=panSem.Word(n2w 0) ->Ya site(strlit "child_mark")sp ->YCO[strlit "out_start";strlit "out_size"]s site ->Yl site ev 32=Yl s ev 32 ->YCO[strlit "child_mark";strlit "out_start";strlit "out_size"]site ready -> (forall m,Ya ready(strlit "child_mark")m ->Yl entry cr 48=panSem.Word m) -> (forall m,Ya ready(strlit "out_start")m ->Yl entry cr 72=panSem.Word m) -> (forall m,Ya ready(strlit "out_size")m ->Yl entry cr 80=panSem.Word m) -> (forall a,w2n ev<=w2n a ->memory entry a=memory site a) ->Ygd0 s ev ->holds(suspended_output ev cr)(memory entry).
Proof.
intros(_&Roof&_)Le Zero Mark Keys Len Slots Child Off Size High(a&b&A&B&Bound).
change(w2n ev+280<=2965299200)in Roof.
assert(At:Yl entry cr 48=panSem.Word sp).
{ apply Child;unfold Ya;rewrite Slots by(cbn;auto);exact Mark. }
assert(O:Yl entry cr 72=panSem.Word a).
{ apply Off;unfold Ya;rewrite Slots,Keys by(cbn;auto);exact A. }
assert(Z:Yl entry cr 80=panSem.Word b).
{ apply Size;unfold Ya;rewrite Slots,Keys by(cbn;auto);exact B. }
assert(H:forall i,i<=216 ->Yl entry ev i=Yl site ev i).
{ intros i I;apply High;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[exact(eq_trans(H 216 ltac:(lia))Zero)|].
rewrite(Ybx entry cr 48)in At;injection At as Eq.
rewrite(Ybx entry cr 72)in O;injection O as EqO.
rewrite(Ybx entry cr 80)in Z;injection Z as EqZ.
pose proof(eq_trans(H 32 ltac:(lia))Len)as Same.
rewrite !Ybx in Same;injection Same as EqL.
rewrite Eq,EqO,EqZ,EqL;auto.
Qed.
End Qbe7.
Module Qbe8.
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
Import extra.
Import alignment.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import QdS Qma QCU QZ Qhw QT QU QAH Qap Qam QaY QaM QQ MessageFields Qtj QxP Qaf QzN QJ Qab Qaj Qnk QN Qa1 Qm9 QaA QcL.
Open Scope N_scope.
Lemma Ygd2 {F} root(start s t:state 64 F)m ret:code s=Yi ->Ya s(strlit "cm")m ->reached root start launch_tail s ->evaluate(launch_tail,s)=(Some(panSem.Return ret),t) ->exists entry pushed value,reached root start(Yh guestFn_start_child)entry/\ evaluate(Yh guestFn_start_child,entry)=(Some(panSem.Return value),pushed) /\ Yj t=Yj pushed/\Yj entry=Yj s/\Ya entry(strlit "cm")m/\Ya entry(strlit "kind")(n2w 1) /\ Yiz entry YfL/\YCO[strlit "child_mark";strlit "out_start";strlit "out_size"]s entry.
Proof.
intros C Cm Site E.
change(evaluate(Seq(discard "start_child" launch_args)(panLang.Return(panLang.Const(n2w 1))),s)=(Some(panSem.Return ret),t))in E.
destruct(YrT _ _ _ _ _ _ E)as(vs&p&ls&rt&rv&z&A&L&Body&Exit).
rewrite evaluate_eqn in Exit;cbn[evaluate_body eval]in Exit;injection Exit as _<-.
assert(Tick:clock s<>0).
{ destruct(YdO _ _ _ _ _(YnG(discard "start_child" launch_args)eq_refl)E)as(mid&Call&_).
intro Z;rewrite evaluate_eqn in Call;cbn[discard evaluate_body]in Call;rewrite A,L,Z in Call;discriminate. }
assert(Enter:QJ.entry_call s(strlit "start_child")launch_args p ls rt)by(exists vs;auto).
assert(Here:reached root start p(set_locals ls(dec_clock s))).
{ eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Enter)]. }
pose proof(Yb6m s vs p ls rt C L)as Keys.
cbn[launch_args launch_tail MessageFields.local_arg extra.OPT_MMAP eval]in A.
change(eval s(Var Local(strlit "cm")))with(FLOOKUP(locals s)(strlit "cm"))in A;rewrite Cm in A.
repeat lazymatch type of A with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)eqn:? in A;[|discriminate A]end.
unfold lookup_code in L;rewrite C in L.
assert(Fn:FLOOKUP Yi(strlit "start_child")=Some(List.map(fun key=>(strlit key,One)) ["cm";"kind";"child_mark";"child_mem_mark";"new_account_charged";"out_start";"out_size";"contract_address"],(YdDu,One)))by(vm_compute;reflexivity).
rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
injection A as<-.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in*end.
exists entry,z,rv;split;[exact Here|split;[exact Body|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Keys|]]]]]]].
intros key[<-|[<-|[<-|[]]]];symmetry;assumption.
Qed.
Local Opaque evaluate.
Theorem Ygd3 {F} root(start s t:state 64 F)msg ret:reached root start(Yh guestFn_start_child)s ->Ya s(strlit "cm")msg ->Ya s(strlit "kind")(n2w 1) ->Yiz s YfL ->evaluate(Yh guestFn_start_child,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start YeQ u/\evaluate(YeQ,u)=(Some(panSem.Return ret),last) /\ Yx u=Yx s/\Yx t=Yx last/\ Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1) /\Yiz u(strlit "csnap"::YfL) /\YCO[strlit "child_mark";strlit "out_start";strlit "out_size"]s u.
Proof.
intros Site M K Scalars E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(v&last& [= <-] &Body& ->).
set(u:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(Mu:Ya u(strlit "cm")msg/\Ya u(strlit "kind")(n2w 1))by(unfold u,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
assert(P:evaluate(Yf5,u)=(None,u)).
{ rewrite evaluate_eqn;cbn[Yf5 Yh guestFn_start_child body evaluate_body eval];rewrite(proj2 Mu).
change(negb(bool_decide((if bool_decide(n2w 1=n2w 2:>word 64)then n2w 1 else n2w 0)=n2w 0:>word 64)))with false.
rewrite evaluate_eqn;reflexivity. }
destruct(YdO Yf5 _ u last ret(fun a b x Bad=>YiM Yf5 eq_refl a b _ Bad)Body)as(z&First&Guard);rewrite P in First;injection First as<-.
lazymatch type of Guard with evaluate(Seq ?g ?q,_)=_=>pose proof(YcRl g q _ _ _ eq_refl Guard)as Pass end.
destruct(YPm _ _ _ _ _ _ _ Guard)as(_&Tail).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists u,last;split.
- eapply reached_child;[|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity].
eapply reached_child;[|exact(seq_right_run _ _ _ _ Pass)].
eapply reached_child;[|exact(seq_right_run _ _ _ _ P)].
eapply reached_child;[exact Site|apply dec_run;reflexivity].
- split;[exact Tail|split;[reflexivity|split;[reflexivity|split;[exact(proj1 Mu)|split;[exact(proj2 Mu)|]]]]].
split.
2:{ intros key[<-|[<-|[<-|[]]]];unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
intros key[<-|In].
+exists(n2w 0);unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
+destruct(Scalars key In)as(w&Val);exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
destruct(decide _)as[Eq|Diff];[subst key;cbn[YfL List.map List.In]in In;intuition discriminate|exact Val].
Qed.
Theorem Ygd4 {F} root(start s t:state 64 F)m ret:code start=Yi ->Ya s(strlit "cm")m ->reached root start Qtj.launch_tail s ->evaluate(Qtj.launch_tail,s)=(Some(panSem.Return ret),t) ->exists en opened frame ready endcall rv,reached root start(Yh guestFn_frame_open)en/\Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 1) /\Yx en=Yx s/\ evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return frame),opened) /\ reached root start YnP ready/\Yj ready=Yj opened/\Yiz ready(strlit "csnap"::YfL) /\ evaluate(YnP,ready)=(Some(panSem.Return rv),endcall) /\Yx t=Yx endcall/\YCO[strlit "child_mark";strlit "out_start";strlit "out_size"]s ready.
Proof.
intros C0 Cm0 Site Exec;pose proof(YN _ _ C0 _ _ Site)as C;destruct(Ygd2 root start s t m ret C Cm0 Site Exec)as(st&pushed&rv&Reach&Child&End&EntryFrame&Mc&Kind&Keys&Slots).
destruct(Ygd3 root start st pushed m rv Reach Mc Kind Keys Child)as(caller&endcall&At&Run&Data&Exit&Cm&K&Scalars&Kept).
assert(Cc:code caller=Yi)by(exact(YN _ _ C0 _ _ At)).
change(evaluate(Seq(discard "frame_open" Y1O)YnP,caller)=(Some(panSem.Return rv),endcall))in Run.
change(reached root start(Seq(discard "frame_open" Y1O)YnP)caller)in At.
destruct(YrT _ _ _ _ _ _ Run)as(vs&p&ls&sh&value&opened&Args&Look&Call&Rest).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ Run Args Look Call)as Normal.
assert(Tick:clock caller<>0).
{ intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate. }
assert(Enter:QJ.entry_call caller(strlit "frame_open")Y1O p ls sh)by(exists vs;auto).
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Reach0.
cbn[Y1O extra.OPT_MMAP eval]in Args;rewrite Cm,K in Args;injection Args as<-.
unfold lookup_code in Look;rewrite Cc,Yae7 in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?e)=_=>set(entry:=e)in*end.
lazymatch type of Rest with evaluate(_,?r)=_=>set(ready:=r)in*end.
exists entry,opened,value,ready,endcall,rv;split;[exact Reach0|split;[reflexivity|split;[reflexivity|split;[|split;[exact Call|]]]]].
- change(Yx caller=Yx s);exact(eq_trans Data(f_equal(@Yx _)EntryFrame)).
- split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[exact Scalars|split;[exact Rest|split;[exact(eq_trans(f_equal(@Yx _)End)Exit)|]]]]].
intros key I;change(FLOOKUP(locals caller)key=FLOOKUP(locals s)key);rewrite Kept,Slots by exact I;reflexivity.
Qed.
Local Opaque evaluate Yi.
  Theorem resume_output_marks_R {F}(R:prog 64->state 64 F->Prop)(Cl:YdAL R fs_ok)(s t:state 64 F)rec ret:R YnP s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yiz s(strlit "csnap"::YfL) ->evaluate(YnP,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,R(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\ (forall m,Ya s(strlit "child_mark")m ->Yl entry rec 48=panSem.Word m) /\ (forall m,Ya s(strlit "out_start")m ->Yl entry rec 72=panSem.Word m) /\ (forall m,Ya s(strlit "out_size")m ->Yl entry rec 80=panSem.Word m) /\ (forall k,k=0 \/k=8 \/k=16 ->Yl entry rec k=Yl s rec k) /\(forall a,~YIJ rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof.
intros Path Map Rec Keys E;pose proof(proj1 Map)as C;unfold YnP in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
rewrite(evaluate_eqn(Seq _ _))in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in E;cbn[evaluate_body]in E.
unfold YaxO in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
unfold lookup_code in E;rewrite C,Fn in E.
destruct(_&&_)%bool eqn:Good in E;[|discriminate E];destruct(clock s=?0)eqn:Tick in E;try discriminate E;rewrite fix_clock_evaluate in E.
rewrite(evaluate_eqn(panLang.Return _))in E;cbn[evaluate_body eval]in E.
cbn[globals set_locals dec_clock set_clock]in E.
destruct(FLOOKUP(globals s) (strlit "journal_n"))as[v|]eqn:J in E;try discriminate E.
destruct(size_of_sh_with_ctxt _ _<=? 32)eqn:Bound in E;try discriminate E.
destruct(bool_decide(shape_of v=One) &&bool_decide(shape_of v=One))%bool eqn:Shape in E;try discriminate E.
apply Bool.andb_true_iff in Shape as[OneV _];apply bool_decide_spec in OneV;destruct v as[[w]|fs|ty fs];try discriminate OneV.
lazymatch type of E with context[evaluate(fill_resume _,?st)]=>set(u:=st)in E end.
destruct(evaluate(fill_resume YII,u))as[result last]eqn:Tail in E;injection E as -> <-.
assert(Ks:forall off key,List.In(off,key)YII ->off<104/\ exists x,Ya u key x).
{
intros off key In;cbn[YII List.In]in In.
repeat destruct In as[Eq|In];try contradiction;injection Eq as<- <-;split;try(vm_compute;reflexivity).
all:try solve[exists w;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
all:lazymatch goal with|- exists _,Ya _ ?k _=>destruct(Keys k ltac:(cbn[YfL List.map List.In];intuition))as(x&X);exists x end;unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Here:R(fill_resume YII)u).
{ unfold u;eapply Cl.
- eapply Cl;[eapply Cl;[exact Path|apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate] |apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity|intros;discriminate|intros;discriminate].
- eapply continuation_run with(body:=panLang.Return(Var Global(strlit "journal_n"))) (rt:=One).
+exists[];split;[reflexivity|split;[unfold lookup_code;rewrite C,Fn,Good;reflexivity|apply N.eqb_neq;exact Tick]].
+rewrite evaluate_eqn;cbn[evaluate_body eval globals set_locals dec_clock set_clock];rewrite J;reflexivity.
+reflexivity.
+reflexivity.
- intros k0 sh0 f0 a0 tl0 Eq;left;injection Eq;intros;subst;reflexivity.
- intros;discriminate. }
destruct(fill_resume_record_frame_R R Cl YII u last rec ret Here Map Rec Ks Tail)as(entry&final&out&At&Me&Ge&Fields&Upper&Body&End).
exists entry,final,out;split;[exact At|split;[exact Me|split;[exact Ge|]]].
split;[|split;[|split;[|split;[|exact(conj Upper(conj Body End))]]]].
- intros x X;apply(Fields 48 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 72 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros x X;apply(Fields 80 ltac:(lia));unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X.
- intros k[->|[->| ->]];[exact(Fields 0 ltac:(lia))|exact(Fields 8 ltac:(lia))|exact(Fields 16 ltac:(lia))].
Qed.
Theorem Ygd5 {F} root(start s t:state 64 F)rec ret:reached root start YnP s ->mapped s ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yiz s(strlit "csnap"::YfL) ->evaluate(YnP,s)=(Some(panSem.Return ret),t) ->exists(entry final:state 64 F)out,reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals s/\ (forall m,Ya s(strlit "child_mark")m ->Yl entry rec 48=panSem.Word m) /\ (forall m,Ya s(strlit "out_start")m ->Yl entry rec 72=panSem.Word m) /\ (forall m,Ya s(strlit "out_size")m ->Yl entry rec 80=panSem.Word m) /\ (forall k,k=0 \/k=8 \/k=16 ->Yl entry rec k=Yl s rec k) /\(forall a,~YIJ rec a ->memory entry a=memory s a) /\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\Yx t=Yx final.
Proof. exact(resume_output_marks_R(reached root start)(YdAM root start fs_ok)s t rec ret). Qed.
End Qbe8.
Module QHO.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qj1 Qag QpW QN QT.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Example opening_registered:forallb(fun k=>forallb(entry_ok k Yd2F)(functions guestAst) &&keeps_key k Yd2F(Yh guestFn_frame_open))Yzh=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygd6 {F}(en opened entry s:state 64 F)frame:code en=Yi ->globals en=globals s|+ (strlit "scratch_ptr",ValWord frame) ->globals entry=globals opened ->forall v,evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return v),opened) ->forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key.
Proof.
intros M E G v Body key I.
pose proof(proj1(forallb_forall _ _)opening_registered key I)as Q;apply andb_true_iff in Q as[C B].
rewrite G,(Yao key _ C(Yh guestFn_frame_open,en)M B _ _ Body);cbn[snd];rewrite E.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QHO.
Module Qbe9.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qbdv QIw Q18 Qbdr Qbe6 QZ QT Qa4 Qb1 Qco Qc8 Qaa QbQ Qap QaG Q4N Quk QQ Qj1 Qg5 Qqk Qac QiX QJ Qab Qaj QjY Qlr QN Qlk QUA Qar QbJ Qbu Qih Qhh Qa2 Qbe7 Qbe8 QaQ QKP QHO QpW QbX5 QGJ Qxf QcS Qby Qbk Qae Qwz QiK Qil.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygd7(s t:S)ev rec tail root stack:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YCU s t ev rec ->spill_chain t ev rec((ev,rec)::tail).
Proof.
intros(_&_&C)N(Hi&Keep&_).
refine(YqU s t ev rec _ _ C(proj1(Yra _ _ _ _ _ N))_).
intros a([(i&Small& ->)|Above] &_).
- apply Keep;lia.
- exact(Hi a Above).
Qed.
Definition Ygd8(quiet:bool) (entry:S) (child cr msg:word 64):Prop:=if quiet then YiP entry msg else Yfz6 entry msg/\YeK(w2n cr)(globals entry) /\ Yhy entry child(cr+n2w 103)%w.
Definition Ygd9(quiet:bool) (s t:S)ev rec tail root stack:Prop:=exists entry final child cr msg out,reached Ybn s(Yh guestFn_frame_start)entry/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\ Yx t=Yx final/\ YF entry child/\FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ w2n child+280<=w2n msg/\w2n msg+176<=w2n rec/\ Yl entry child 112=panSem.Word msg/\Ygd8 quiet entry child cr msg/\ transfer_arguments s entry msg/\ Yl entry msg 152=Yl s ev 168/\Yl entry msg 160=Yl s ev 176/\ memory entry cr=panSem.Word ev/\Yl entry cr 8=panSem.Word rec/\ Yl entry cr 16=panSem.Word(n2w 1) /\ YaC entry child cr((ev,rec)::tail) /\ nested_frames root(cr::stack)((child,cr)::(ev,rec)::tail) /\ YCU s entry ev rec/\ (Ygd0 s ev ->holds(suspended_output ev cr)(memory entry)) /\ (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals s)key) /\ (forall a,w2n a<scratchStart ->memory entry a=memory s a).
Theorem YgdA(quiet:bool) (s t:S)ev rec tail root stack:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yqc s ev rec ->YgcU quiet s t ev rec -> (if quiet then True else YgMN s) ->Ygd9 quiet s t ev rec tail root stack.
Proof.
intros Chain Nest Ms Ga Fr0 Gap0((Ev&Old&Emp0&_) &_)Between(site&last&msg&fp' &sp' &R&Launch&Cm&Valid&S0&Fp' &Low&High&SpRec&G&Addr&Stor&Outer&Up&Older&Qt&Args&Zero&Mark&Keys&Len)Rows.
destruct Ga as(hp&fp&sp& (Hp&Fp&Sp) &Order).
rewrite Fp in Fp';injection Fp' as<-;rewrite Sp in S0;injection S0 as<-.
destruct(Ygd4 Ybn s site last msg _(proj1 Ms)Cm R Launch)as(en&opened&frame&ready&endcall&rv&LocalOpen&M&K&Data&Open&After&AF&Scalars&Resumed&Last&Slots).
pose proof(path_mapped _ _ _ _ Ms R)as Msite.
assert(Gen:globals en=globals s|+ (strlit "scratch_ptr",ValWord msg))by(rewrite<-G;exact(f_equal snd Data)).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite Gen,FLOOKUP_UPDATE;exact Ev).
assert(P:YaH en hp fp msg)by(unfold YaH;rewrite Gen,!FLOOKUP_UPDATE;auto).
assert(Ord:YbD hp fp msg).
{ destruct Order as(B1&B2&B3&B4&B5&H&F&_).
assert(Align:aligned 3 msg=true)by(apply YJZ;rewrite(proj2 Ms)in Valid;exact Valid).
unfold YbD;repeat split;assumption||lia. }
assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
pose proof Order as(_&Limit&Floor&_).
pose proof P as(_&Fe&Se).
pose proof(path_mapped _ _ _ _ Ms LocalOpen)as Me.
pose proof(YH7 en opened ev msg fp msg _ frame Me Ee M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)Open)as CodeRoom.
assert(Em:empty_word en)by(unfold empty_word;rewrite Gen;destruct Emp0 as(w&W);exists w;rewrite FLOOKUP_UPDATE;exact W).
assert(Prev:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite Gen,FLOOKUP_UPDATE;exact Old).
assert(Cont:Yrz en)by(exists rec;exact Prev).
assert(Before:w2n msg<=w2n ev)by lia.
destruct(Y7E en opened ev fp msg frame(proj1 Me)Ee Fe Se Floor Low Before Fr0 Open)as(child& -> &Fr&End&_).
pose proof(YI _ _ _ _ Open Me)as Mo.
pose proof(YIz en opened _ Me(ex_intro _ hp(ex_intro _ fp(ex_intro _ msg(conj P Ord))))Open Logic.I)as Post.
destruct(YV4 en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open Post)as(cc&cr& [= <-] &Act&Cur&Bottom&Gap&_&_).
assert(Mr:mapped ready)by(change(mapped(Yj ready));rewrite AF;exact Mo).
assert(CurR:FLOOKUP(globals ready)(strlit "cur_cont")=Some(ValWord cr))by(rewrite(f_equal globals AF:globals ready=globals opened);exact Cur).
assert(Room2:w2n cr+104<dimword 64)by(destruct Fr as(_&Rf&_);change scratchEnd with 2965299200 in Rf;change(dimword 64)with 18446744073709551616;lia).
destruct(Ygd5 Ybn s ready endcall cr rv After Mr CurR Scalars Resumed)as(entry&final&out&LocalStart&Men&Ge&Saved&OffArg&Sz&Marks&Keep&Body&Fin).
assert(Gentry:globals entry=globals opened)by(rewrite Ge;exact(f_equal globals AF)).
destruct(Y5o en opened ev rec(n2w 1)msg _(proj1 Me)Ee Prev K M Open)as(c&r& [= <-] &_&Cr& (Parent&OldRec&Tag&_)).
rewrite Cur in Cr;injection Cr as<-.
destruct(YVJ en opened ev(n2w 1)msg fp msg _ _ _ _ Me Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom(Ybx en msg 40)(Ybx en msg 48)Open)as(ch&Preserve& [= <-] &_&Cut&Msg&_).
destruct(YXu en opened ev(n2w 1)msg hp fp msg _ Me Em P Ord(or_intror(N.le_refl _))Room CodeRoom Ee Cont K M Open)as(Ho&Heap&_).
assert(Above:forall a,w2n cr+104<=w2n a ->memory entry a=memory opened a).
{ intros a A;rewrite(Keep a);[exact(f_equal(fun m=>m a)(f_equal memory AF:memory ready=memory opened))|].
intros(off&Off& ->);rewrite Yq in A by lia;lia. }
assert(HighCell:forall a,w2n msg<=w2n a ->memory entry a=memory site a).
{ intros a A;rewrite(Above a ltac:(lia)),(Preserve Em a A),(f_equal fst Data:memory en=memory site);reflexivity. }
assert(Fields:forall i,i<176 ->Yl entry msg i=Yl site msg i).
{ intros i I;apply HighCell;rewrite Yq by lia;lia. }
assert(Final:Yx t=Yx final).
{ transitivity(Yx last);[exact(f_equal(@Yx _)Outer)|rewrite Last;exact Fin]. }
assert(Ev':YF entry child)by(unfold YF;rewrite Gentry;exact Act).
assert(Cur':FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr))by(rewrite Gentry;exact Cur).
assert(Ptr:Yl entry child 112=panSem.Word msg).
{ unfold Yl;rewrite Above;[exact Msg|rewrite Yq by lia;lia]. }
assert(OlderEntry:forall a,w2n a<scratchStart ->memory entry a=memory s a).
{ intros a H;rewrite(Keep a),(f_equal memory AF:memory ready=memory opened),(Heap a H),(f_equal fst Data:memory en=memory site);[exact(Older a H)|].
intros(i&I& ->);rewrite Yq in H by lia;lia. }
pose proof(Ygd6 en opened entry s msg(proj1 Me)Gen Gentry _ Open)as Registered.
assert(Q:Ygd8 quiet entry child cr msg).
{ destruct quiet.
- exact(YdDf site entry msg(w2n msg)Room(N.le_refl _)(YCh site entry Msite Men)HighCell Qt).
- split.
+apply NNPP;intro Miss.
refine(YgMP s entry site msg hp _ _(fun i I=>Fields i ltac:(lia))Args Miss Rows).
*constructor.
-- exact Hp.
-- unfold Yn;rewrite Gentry;exact Ho.
-- exact(proj1(proj2(proj2(proj2(proj2(proj2 Order)))))).
-- exact(conj(N.le_refl _)Limit).
-- exact(Registered _(or_intror(or_introl eq_refl))).
-- exact(Registered _(or_intror(or_intror(or_introl eq_refl)))).
-- now rewrite(proj2 Men),(proj2 Ms).
-- exact(reached_byte_order _ _ _ _ LocalStart).
-- intros a A;apply OlderEntry;lia.
*assert(Check:call_global_check(strlit "journal")(preserves_key(strlit "journal")10)(Yh guestFn_frame_open)=true)by(vm_compute;reflexivity).
rewrite Gentry,(YbU _ _(YbM _ 10)_ Check en opened _(proj1 Me)Open),Gen,FLOOKUP_UPDATE;reflexivity.
+split.
2:{ destruct(YfS1 en opened ev(n2w 1)msg fp msg(ValWord child)Me Ee Cont K M Fe Se ltac:(destruct Ord as(_&_&O3&_);exact O3)Low ltac:(destruct Ord as(_&_&_&_&O5&_);exact O5)Open)as(c3&r3&R3&_&Cur3&_&_&Fo).
injection R3 as<-;rewrite Cur in Cur3;injection Cur3 as<-.
apply(YuF opened entry child _ Fr Fo);intros cell Later;apply Above.
rewrite Yq in Later by lia;lia. }
destruct(YbVf en opened ev(n2w 1)msg fp msg _ _ Me Em Ee Cont K M Fe Se Low(or_intror(N.le_refl _))Room(Ybx en msg 120)CodeRoom Open)as(ch&cr0&base& [= <-] &_&C0& (fp0&sp0&F0&S0&Ord0&Limit0) &_).
rewrite Cur in C0;injection C0 as<-.
rewrite Gentry;exists fp0,sp0;auto. }
assert(Offs:forall j,j=0 \/j=8 \/j=16 ->Yl entry cr j=Yl opened cr j).
{ intros j J;rewrite(Marks j J);unfold Yl;now rewrite(f_equal memory AF:memory ready=memory opened). }
assert(Par:memory entry cr=panSem.Word ev).
{ pose proof(Offs 0(or_introl eq_refl))as Z;unfold Yl in Z;rewrite !(proj1 WORD_ADD_0)in Z;exact(eq_trans Z Parent). }
exists entry,final,child,cr,msg,out.
refine(conj LocalStart(conj Body(conj Final(conj Ev'(conj Cur'(conj Fr(conj Bottom(conj Gap(conj Cut _))))))))).
split;[lia|];split;[exact Ptr|];split;[exact Q|];split.
- intros a b A B;rewrite !Fields by lia;exact(Args a b A B).
- rewrite(Fields 152 ltac:(lia)),(Fields 160 ltac:(lia)),(Offs 8 ltac:(auto)),(Offs 16 ltac:(auto)).
assert(Guard:YCU s entry ev rec).
{ refine(Ygcx s site entry ev rec Up _).
apply(YgcN site entry ev rec rec Fr0 Gap0(N.le_refl _) (YVY _ _ _ _ Up Between)).
intros a H _;apply HighCell;lia. }
refine(conj Addr(conj Stor(conj Par(conj OldRec(conj Tag _))))).
split.
+refine(conj Ev'(conj Cur' _)).
refine(spill_child _ _ _ ev rec(n2w 1)_ _ _ _(Ygd7 s entry ev rec tail root stack Chain Nest Guard)).
*discriminate.
*refine(conj Par(conj _(conj _(Ybx entry cr 40)))).
-- rewrite Offs by auto;exact OldRec.
-- rewrite Offs by auto;exact Tag.
+split;[apply allocated_child;assumption||lia|].
split;[exact Guard|].
split.
*refine(Ygd1 s site ready entry ev cr sp Fr0 ltac:(lia)Zero Mark Keys Len Slots Saved OffArg Sz _).
intros a H;apply HighCell;lia.
*exact(conj Registered OlderEntry).
Qed.
Definition YgdB:=Ygd9 true.
Theorem YgdC(s t:S)ev rec tail root stack:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->mapped s ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yqc s ev rec ->message_site s t ev rec ->YgdB s t ev rec tail root stack.
Proof.
intros C N M A F G S0 L Site.
exact(YgdA true s t ev rec tail root stack C N M A F G S0 L Site Logic.I).
Qed.
End Qbe9.
Module QbeA.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qbe9 QIw Q18 Qbe7 QbX1 Qbdr Qbe6 QZ QT Qea Qvj Qhh Qaa Qap QbJ QaG Qah QaQ QbP QbFQ QQ Qac QiX QJ Qab QY QN QG QbGE Qk1 Qih Qlk QKP Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma YgdD input ctxt s0 k(s t:S)child cr msg out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl s child 112=panSem.Word msg ->YiP s msg ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ (forall a,YPS child cr a ->memory t a=memory s a) /\ (forall i,i=72 \/i=80 ->Yl t cr i=Yl s cr i) /\ Yl t child 112=Yl s child 112.
Proof.
intros D R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(Ye8 input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Watch:forall a,YPS child cr a ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
refine(Y4x s t child cr a out M Em Ev Cur Fr Gap _(YfXr input ctxt s0 k D s child cr msg R Ev Cur Fr Lo Gap Ptr Q a(or_intror A))Run).
split;[|exact(proj2 A)];intros i I.
apply YWr;[exact(YdzQ child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(YfaS s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(Y4x s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+intros en z r Rp Frame Body Flow.
refine(YgM8 input ctxt s0 k en child msg _ r z D(reached_trans _ _ _ _ _ _ R Rp)_ Fr _ _ _ _ Body Flow).
*change(YF(Yj en)child);now rewrite Frame.
*rewrite Yq by lia;lia.
*left;left;left;rewrite Yq by lia;lia.
*change(Yl(Yj en)child 112=panSem.Word msg);now rewrite Frame.
*change(YiP(Yj en)msg);now rewrite Frame.
- refine(proj2(Y4x s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+intros en z r Rp Frame Body Flow.
refine(YgM8 input ctxt s0 k en child msg _ r z D(reached_trans _ _ _ _ _ _ R Rp)_ Fr _ _ _ _ Body Flow).
*change(YF(Yj en)child);now rewrite Frame.
*rewrite Yq by lia;lia.
*right;exists 112;auto.
*change(Yl(Yj en)child 112=panSem.Word msg);now rewrite Frame.
*change(YiP(Yj en)msg);now rewrite Frame. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Definition YgdE(s t:S)ev rec tail:Prop:=exists child cr msg,YaC t child cr((ev,rec)::tail) /\ Yl t cr 16=panSem.Word(n2w 1) /\ YCU s t ev rec/\ Yl t child 112=panSem.Word msg/\ transfer_arguments s t msg/\ w2n child+280<=w2n msg/\w2n msg+176<=w2n rec/\ (Ygd0 s ev ->holds(suspended_output ev cr)(memory t)).
Theorem YgdF input ctxt s0 k(s t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)Ybn s ->YH ev ->w2n rec+104<=w2n ev ->Yqc s ev rec ->YgdB s t ev rec tail root stack ->YgdE s t ev rec tail.
Proof.
intros D R Fr0 Sep Log(entry&final&child&cr&msg&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&Above&Size&Ptr&Q&Args&_&_&_&_&Tag&Chain&Nest&Up&Output&_).
destruct(YgdD input ctxt s0 k entry final child cr msg out D(reached_trans _ _ _ _ _ _ R At)Ev Cur Fr Lo Gap Ptr Q Run)as(E&C&Keep&Extra&Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,YPS child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite Yq in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(YqU entry t child cr _ _(proj2(proj2 Chain)) (proj1(Yra _ _ _ _ _ Nest))Same).
- split.
+refine(eq_trans(Same(cr+n2w 16)%w _)Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+split.
*refine(Ygcx s entry t ev rec Up _).
apply(YgcN entry t ev rec rec Fr0 Sep(N.le_refl _) (YVY _ _ _ _ Up Log)).
intros a H _;apply High;lia.
*split;[unfold Yl;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _(Output Fits)).
intros a[(i&I& ->)|(i&I& ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold Yl;rewrite !High by(rewrite Yq by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End QbeA.
Module QbeB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QbcK QIw QZ Qap Qaa QmG Qad.
Open Scope N_scope.
  Lemma YgdG {F}(en t:state 64 F)ev pm addr(child cm rec:word 64)bs:YH ev ->w2n rec+104<=w2n ev ->Yl en pm 32=panSem.Word addr ->Ycv bs addr ->YgXx en ev pm ->transfer_arguments en t cm ->w2n child+280<=w2n cm ->w2n cm+176<=w2n rec ->exists to,Yl t cm 32=panSem.Word to/\Ycv bs to/\ w2n child+280<=w2n(cm+n2w 32)%w.
Proof.
intros(Floor&Roof&_)Gap Cell Key(sender&recipient&From&To&Place)Args Above Size.
change(w2n ev+280<=2965299200)in Roof.
change(scratchStart<=w2n ev)in Floor.
exists recipient;split;[exact(proj2(Args sender recipient From To))|split].
- destruct Place as[->|Field].
+right;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with 2952790016;change scratchStart with 2952790016 in Floor.
change(dimword 64)with 18446744073709551616;lia.
+rewrite Cell in Field;injection Field as<-;exact Key.
- rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbeB.
Module QCi.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qoa QbeA Qbe9 QbcF Qbe7 QbX9 QbcK QbeB QEF QbZ Qbdr Qbe6 QqS QZ QBw Qaa Qap QbJ QQ Qac Qaj QpW Qnc QN QjX Qae.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition You(pre t:S)bs tx msg fence first:Prop:=Ycb pre t bs tx msg fence first/\ (forall i,List.In i[32;152;160] ->Yl t msg i=Yl pre msg i) /\ YgC t tx.
  Lemma YgdH(pre en t:S)ev rec tail pm bs tx msg fence first:Yx pre=Yx en ->YaC pre ev rec tail ->YH ev ->w2n rec+104<=w2n ev ->Yz8 en ev msg bs ->Yl en ev 112=panSem.Word pm ->YgXx en ev pm ->YgdE en t ev rec tail ->Ygd0 en ev ->You pre t bs tx msg fence first ->Ygcy pre t bs tx msg fence first.
Proof.
intros Data Chain Fr Gap(p&addr&Ptr&Field&Key&_)Pm Quiet(child&cr&cm&Now&Tag&Up&Slot&Args&Low&High&Out)Fits(Pres&Msg&Marks).
rewrite Pm in Ptr;injection Ptr as<-.
destruct(YgdG en t ev pm addr child cm rec bs Fr Gap Field Key Quiet Args Low High)as(to&Dest&Safe&Place).
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YCU,Yp3,record_words,Yl.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,to;exact(conj Slot(conj Dest(conj Safe(or_intror Place)))).
- rewrite Tag;discriminate.
Qed.
  Lemma YgdI(pre en t:S)ev rec tail root stack bs tx msg fence first hp:mapped en ->Yx pre=Yx en ->memaddrs t=memaddrs pre ->be t=be pre ->Yn pre hp ->w2n tx+72<=w2n hp ->w2n msg+176<=w2n hp ->w2n hp<=scratchStart ->YgC pre tx ->YgdB en t ev rec tail root stack -> ~You pre t bs tx msg fence first ->Yl3 t.
Proof.
intros M E Dom Byte Hp Tx Msg Hi Marks(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&Above&Size&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low)Bad.
destruct(YdED entry final child cm out(path_mapped _ _ _ _ M At)Ev Ptr Q Run)as[Done|Data];[exact(YdEA final t End Done)|].
exfalso;apply Bad.
pose proof(eq_trans End Data)as Back.
assert(K:forall k,List.In k Yzh ->FLOOKUP(globals t)k=FLOOKUP(globals pre)k).
{ intros k I;rewrite(f_equal snd Back:globals t=globals entry),(f_equal snd E:globals pre=globals en);exact(Keys k I). }
assert(H:forall a,w2n a+8<=scratchStart ->memory t a=memory pre a).
{ intros a A;rewrite(f_equal fst Back:memory t=memory entry),(f_equal fst E:memory pre=memory en);apply Low;lia. }
split;[intros owns Rt;exact(Yji pre t _ _ _ _ _ _ Rt Dom Byte K H)|split].
- intros i I;apply H;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
- assert(Key:FLOOKUP(globals t)(strlit "heap_ptr")=FLOOKUP(globals pre)(strlit "heap_ptr"))by(apply K;now left).
exact(YgXh pre t tx hp(eq_trans Key Hp)Tx Hi Key Dom Byte H Marks).
Qed.
End QCi.
Module QbeC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX6 QZ QT QU Qap QaG QmG QaM QQ Qbc QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbX7 Q3c Qaq Qac QWA QJ Q6Z.
Import extra.
Import QBv QbcS Qjf Qam QbcT.
Lemma YgdJ site(x:S)q h:caller_path account_mark site x q h ->forall p,preceding q=Some p ->exists y,caller_path account_mark site x p y.
Proof.
intros Path;induction Path;intros p EQ.
{ destruct site;cbn[preceding]in EQ;rewrite H in EQ;discriminate EQ. }
all:cbn[preceding]in EQ;rewrite H in EQ.
all:destruct(account_mark _)eqn:E in EQ;[injection EQ as<-;eexists;econstructor;eassumption|now apply IHPath].
Qed.
Lemma YgdK(h x:S)ev bs site args p ls rt:mapped h ->YF x ev ->reached(creation_prefix false)h site x ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args p ls rt ->current_key h x ev bs ->Yl x ev 112=Yl h ev 112 ->exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs addr.
Proof.
intros M Ev At Here(vs&Av&Look&_) (pm&addr&Ptr&Safe&Old&Now&Key)Cell.
destruct YgYU as(Sp&Prev&Mark&Args).
assert(Site:account_mark site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgYT YQl _ Sp h x site(proj1 M)At Site)as Path.
destruct(YgdJ _ _ _ _ Path _ Prev)as(y&To).
destruct(YYu _ _ _ _ _ _ _ _ To eq_refl)as(v&Read&Rest).
assert(X:x=set_var(strlit "msg")v y)by(inversion Rest;subst;try reflexivity;exfalso;revert Mark;vm_compute;discriminate).
assert(Msg:Ya x(strlit "msg")pm).
{ rewrite X in Ev,Cell|-*.
change(YF y ev)in Ev;change(Yl y ev 112=Yl h ev 112)in Cell.
unfold Yhb,Ybc in Read;cbn[eval]in Read;rewrite(YdQ y _ _ _ Ev)in Read.
cbn[ValWord mem_load mem_load_f]in Read.
destruct(classical_dec _)in Read;destruct(is_wf_shape _ _)in Read;try discriminate Read.
rewrite Ptr in Cell;unfold Yl in Cell;rewrite Cell in Read;injection Read as<-.
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
rewrite(YgYQ _ _ _ _ _ Path)in Args.
assert(A:args=[YVL]).
{ destruct site;try discriminate Site;cbn[binding_args]in Args;rewrite Site in Args;try discriminate Args.
destruct Here as(_& <-);now injection Args. }
subst args.
assert(Actual:vs=[ValWord addr]).
{ cbn[extra.OPT_MMAP]in Av;unfold YVL in Av;cbn[eval]in Av;rewrite(Ybj _ _ _ _ Msg)in Av.
cbn[ValWord mem_load mem_load_f]in Av.
destruct(classical_dec _)in Av;destruct(is_wf_shape _ _)in Av;try discriminate Av.
unfold Yl in Now;rewrite Now in Av;now injection Av. }
subst vs;exists addr;split;[|exact Key].
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1(path_mapped _ _ _ _ M At)),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-;reflexivity|discriminate Look].
Qed.
End QbeC.
Module QbeD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcG QbdQ QbX9 Q9A Qbca QSr QbdZ QO0 QbdR QEF QWb QHf QbZ2 QSf QL7 Qas QZ QT Qap QbD QaE QdJ QJ Qab QN QCO Qar Qa7 Qaa QBv QbdE Qfp Qbv QbcX QbZ1 Q7k Qka Qoa.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgdL ev rec(x z:S):YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YK6 x z ev ->Live ev rec(ev+n2w 112)%w x ->Live ev rec(ev+n2w 112)%w z/\record_words x z rec.
Proof.
intros Fr Gap Before After(G&D&B&W) ((Wa& ((Rows&Cache) &aa&ak&Linked) &Tx&Saved) &Bf&Ga).
assert(Low:forall a,w2n a+8<=scratchStart ->memory z a=memory x a).
{ intros a A;apply W;intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia]. }
assert(Slots:forall i,i<=232 ->i<>144 ->i<>152 ->i<>216 ->Yl z ev i=Yl x ev i).
{ intros i Bound N1 N2 N3;unfold Yl;apply W;intros j J Eq.
apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;lia. }
assert(High:Yp3 x z ev).
{ intros a A;apply W;intros i I;apply YdE0;[exact A|cbn in I;lia]. }
assert(Handles:forall i,i=168 \/i=176 ->Yl z ev i=Yl x ev i)by(intros;apply Slots;lia).
assert(Path:refund_path x z)by exact(refund_memory x z(conj G(conj D(conj B Low)))).
split.
2:{ intros i I;unfold Yl;apply W;intros j J Eq;apply(f_equal(@w2n 64))in Eq.
pose proof(w2n_lt ev);pose proof(w2n_lt rec);destruct Fr as(_&Top&_).
change(w2n ev+280<=2965299200)in Top;cbn in J;rewrite !Yq in Eq by(change(dimword 64)with 18446744073709551616 in*;lia);lia. }
split.
2:{ split.
- unfold Yad,load_table in Bf|-*;unfold Yl in Slots;rewrite G,!Slots by lia;exact Bf.
- unfold YZ,YaH;rewrite G;exact Ga. }
split.
- refine(proj1(YgRM s x bs tx msg fence first ev rec(ev+n2w 112)%w Fr Gap _ x z G D B _(conj Wa(YEd x x eq_refl)))).
+intros i I Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn[Ykg List.In]in I;lia.
+intros a Away;apply W;intros i I;apply Away;cbn[Ykg List.In]in*;tauto.
- split.
+split.
*split.
-- intros L Seed;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(Rows L Seed)).
-- intros w item kb Seed;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(Cache w item kb Seed)).
*exists aa,ak;exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)D B Low Handles).
+split;[exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)D B Low)|].
exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj(conj G(conj D(conj B Low)))(conj Handles High)))).
Qed.
End Loss.
End QbeD.
Module QbeE.
Import Base Classical.
Import words alignment.
Import lemmas.
Import panSem.
Import Qae QdJ Qwr QjU Qae9 Qbv Qat QZ.
Open Scope N_scope.
Import QbcX Qap Qka Qa7 Qa9.
Import HostMemory.
Import Parameters.
Import finite_map.
Lemma YgdM {F}(s:state 64 F)hp ev a b:YfF s hp ev a b ->let tab:=load_table(memory s)ev 168 in tab=Yo a/\load_table(memory s)tab 48=array_order(table_arrays_at a) /\ load_table(memory s)tab 80=n2w(Yde(table_arrays_at a)).
Proof.
intros(Pa&_&_&_&Ra&_)tab.
destruct(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots&Lay&Header&_).
destruct Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold tab;rewrite<-Pa;unfold load_table;unfold Yl in Order,Cap;rewrite Order,Cap;repeat split;reflexivity.
Qed.
Lemma YgdN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ev a b hp stop key:Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ydk t bs pl rows n bo arr tx log builder msg fence first ev a b ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->YyJ s(load_table(memory s)ev 168)key ->YyJ t(load_table(memory t)ev 168)key.
Proof.
intros(_& (p&R) &_)(_& (q&T) &_)H N Grow(x&X&K).
pose proof(Ydo s hp x H X)as ->.
destruct(YgdM s p ev a b R)as(A&B&C).
destruct(YgdM t q ev a b T)as(D&E&Fld).
exists stop;split;[exact N|].
rewrite B,C,A in K;rewrite E,Fld,D.
destruct K as[[Low|(Hi&Al&Room)]|Outer];[left;now left|left;right;repeat split;auto;lia|now right].
Qed.
Lemma YgdO(s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr tx log builder msg fence first ev a b:YH ev ->YK6 s t ev ->Ydk s bs pl rows n bo arr tx log builder msg fence first ev a b ->Ydk t bs pl rows n bo arr tx log builder msg fence first ev a b.
Proof.
intros Fr(G&D&B&W)Link.
refine(YAQ s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link ltac:(intros;now rewrite G)D B _ _).
- intros addr Low;apply W;intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia].
- intros i J;unfold Yl;apply W;intros j Small Eq.
apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in Small;lia.
Qed.
End QbeE.
Module QbeF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QEb QbX9 Q9A Qbca QO0 QEF QbcS QSf QE5 Qas QT QU Qan Qaa Qap Qah QmG QaE Qf8 Qfp QQ Qba Qac Qai QJ Qab QY QN QG QZ Qjr QaU Qlu QbeC QBv QbeD QbcX QWa QbcG Qb1 Qa7 Qkq QSr QbeE QbFs Qkc QP6 Qae9 Qbv Qae Qnc QYW Qka.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YgdP input ctxt s0 k sys lower kb ev rec pre en x ls z val target:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let g:=set_locals ls(dec_clock x)in reached QG.entry_call start main sys ->reached main sys Yby en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Yj pre=Yj en ->Live ev rec a pre ->YK6 en x ev ->reached Yby en(Yh guestFn_get_account)g ->Ya g(strlit "addr")target ->Ycv bs target ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in Live ev rec a post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\ (forall i,(i=168 \/i=176) \/i=88 ->Yl post ev i=Yl pre ev i) /\ Yl post ev 216=Yl x ev 216/\ Yfz pre post bs tx msg fence first/\ (forall key,YyJ pre(load_table(memory pre)ev 168)key ->YyJ post(load_table(memory post)ev 168)key).
Proof.
intros D start main a g Sys Site U P Time Floor Order Before After Layout Fr Gap Stack E L ClearStep Visit Addr Mode Run post.
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Frame:YK6 pre x ev).
{ destruct ClearStep as(G&Dom&Byte&Words).
unfold YK6;rewrite(f_equal globals E:globals pre=globals en),(f_equal(@memaddrs 64 _)E:memaddrs pre=memaddrs en), (f_equal(@be 64 _)E:be pre=be en),(f_equal memory E:memory pre=memory en);auto. }
destruct(YgdL s bs pl rows n bo arr tx log buf address msg fence first lo ev rec pre x Fr Gap Before After Frame L)as(Lx&Wx).
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After eq_refl eq_refl eq_refl Lx)as Le.
assert(KeyArg:Yet g bs tx target).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- refine(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a z post Fr Gap Clear Before After eq_refl eq_refl eq_refl _).
exact(YgSS input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Run in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Read).
destruct(Ygo g bs tx target Read KeyArg)as(Kp&Kb).
destruct(YgMW input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Run ltac:(lia)St RM Floor target Kp Kb Addr)as(Preserve&High).
split.
+intros q I;transitivity(memory x q).
*change(memory z q=memory g q);apply High;lia.
*apply(proj2(proj2(proj2 Frame)));intros i J Eq.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
subst q;cbn in J;rewrite Yq in I by(change(dimword 64)with 18446744073709551616;lia);lia.
+split.
2:{ split.
{ change(memory z(ev+n2w 216)%w=memory g(ev+n2w 216)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
- intros owns R.
assert(Rg:=Yji pre g bs tx msg fence first owns R(proj1(proj2 Frame)) (proj1(proj2(proj2 Frame)))ltac:(intros key _;rewrite<-(proj1 Frame);reflexivity)ltac:(intros q B;apply(proj2(proj2(proj2 Frame)));intros i I;apply Yrv;[exact Fr|cbn in I;lia|lia])).
destruct(Preserve owns Rg)as(more&Rz&Ext).
exists more;exact(conj(YhE z post bs tx msg fence first more eq_refl Rz)Ext).
- intros key Safe.
destruct L as((_& (_&aa&ak&Linked) &_) &_).
pose proof(YgdO pre g bs pl rows n bo arr tx log builder msg fence first ev aa ak Fr Frame Linked)as AtG.
destruct(Yft g ev rec St)as(sp&Sp&Low&Cap).
destruct(YfZf input ctxt s0 k sys g z target val ev sp lower bs pl rows n bo arr tx log builder msg fence first aa ak D Sys Path U P Time Floor Order Ix Addr KeyArg Fr AtG Sp ltac:(lia)Run)as(_&AtZ).
pose proof(proj1 Linked)as(hp&_&_&_&H&_&Hi&_).
assert(Hg:Yn g hp)by(change(Yn x hp);unfold Yn;rewrite(proj1 Frame);exact H).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Path))as Mg.
destruct(YfYp g z(w2n hp)val(proj1 Mg) (ex_intro _ hp(conj Hg(conj(N.le_refl _)Hi)))Run)as(stop&Ptr&Grow&_).
exact(YgdN pre z _ _ _ _ _ _ _ _ _ _ _ _ ev aa ak hp stop key Linked AtZ H Ptr Grow Safe). }
intros i J;unfold Yl;transitivity(memory x(ev+n2w i)%w).
*change(memory z(ev+n2w i)%w=memory g(ev+n2w i)%w);apply High.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*apply(proj2(proj2(proj2 Frame)));intros j Small Eq.
apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in Small;lia.
Qed.
End Loss.
End QbeF.
Module QbeG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbdV QbdU Q9A Qbca QbdR QbdY QSf Qas QzG QT QdX Qan Qap QzY Qbl Qft Qfp QmL QQ Qba QeU Qai QbG1 Qaq QJ Qab Qaj QN QG QCO Qar QKv.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgdQ(h:S)f0 ev:Prop:=exists u a site f args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\ Ye0 ev u a/\Yfq ev u a/\cellP s ev u a(memory s a) /\ (f=strlit "get_account" \/f=strlit "is_account_alive") /\YJ site f args/\ reached(before_mark Yb8(Yh f0))h site x/\Live ev u a x/\ QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ (f=strlit "get_account" ->sender_site site=true) /\ ~Live ev u a z.
Theorem YgdR input ctxt s0 k sys h op ev lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (op=241 \/op=242) ->mapped h ->Yj h=Yj s ->YZ s ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Yff s bs pl rows n bo arr tx log builder msg fence first ->YgYu s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgdQ h f0 ev.
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op Mh E Arena Root Ix(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Cold&Site&Bad&Sender&Lost).
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|Other].
{ exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split]. }
exfalso.
assert(Mark:price_leaf site=true).
{ destruct Names as[W|[->|N]];[rewrite(proj1(Site W));reflexivity| |contradiction].
unfold price_leaf;apply orb_true_iff;right;destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity. }
destruct(Ygaw price_site price_leaf Y6a price_leaf_closed _ _(proj1(YgbB op Op))h x site(proj1 Mh)At Mark)as(mid&Price&Tail).
assert(Entry:Ylj h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(YnQ s h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E) (conj(YMB bs pl rows n bo arr tx log buf msg fence first s s ev rec eq_refl Arena(proj1 Cell)Root)Ix)). }
destruct(YgbH op h mid _ ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr Entry Price eq_refl)as(Js&Orig).
apply(YgbL input ctxt s0 k sys h mid x f0 Yb8(YhS op) (paid_tail op)site lower ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order(proj2(YgbB op Op))Mh Fr Js Orig Price Tail Mark).
exists f,args,p,ls,rt;exact(conj Here(conj Enter(conj Cold(fun Eq _=>Bad Eq)))).
Qed.
End Loss.
End QbeG.
Module QbeH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Q9A Qbca QbdR QSf Qas QzG QT QdX Qan Qap Qbl Qfp QQ Qba Qai Qaq QJ Qab QN QG QCO QY Qac QU QEb QE5 QmG Qli Qah QaE Qak QbeG QKv.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgdS(h:S)f0 ev:Prop:=exists u a site f args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\ Ye0 ev u a/\Yfq ev u a/\cellP s ev u a(memory s a) /\ (f=strlit "get_account" \/f=strlit "is_account_alive") /\YJ site f args/\ reached(before_mark Yb8(Yh f0))h site x/\Live ev u a x/\ QJ.entry_call x f args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ (f=strlit "get_account" ->~exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\ Ycv bs addr) /\(f=strlit "get_account" ->sender_site site=true) /\ ~Live ev u a z.
Theorem YgdT input ctxt s0 k sys h f0 ev lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YgdQ s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgdS h f0 ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Sender&Lost).
exists rec,a,site,f,args,x,p,ls,rt,val,z;repeat first[assumption|split].
intros -> (target&Addr&Mode);apply Lost.
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
refine(YgSS input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr _ Le Run).
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
Qed.
End Loss.
End QbeH.
Module QbeI.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm Q9A Qbca QbdR QSf Qas QzG QT QdX Qap Qbl Qft Qfp QmL QQ Qaq QJ QN QG QCO Qar QU QbeG QbeH QbcS QbX9 QaG QO0 Qab QVs.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YgdU(h:S)f0 ev:Prop:=exists u a site args x p ls rt val z,YH ev/\w2n u+104<=w2n ev/\ Ye0 ev u a/\Yfq ev u a/\cellP s ev u a(memory s a) /\ YJ site(strlit "is_account_alive")args/\ reached(before_mark Yb8(Yh f0))h site x/\Live ev u a x/\ QJ.entry_call x(strlit "is_account_alive")args p ls rt/\evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ Ya(set_locals ls(dec_clock x))(strlit "addr")(ev+n2w 240)%w/\ ~Live ev u a z.
Theorem YgdV(h:S)op ev: (op=241 \/op=242) ->mapped h ->YF h ev ->Yj h=Yj s ->YZ s ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Ylc bs pl rows n bo arr tx log buf msg fence first s ->Yz8 s ev msg bs ->YgdS s bs pl rows n bo arr tx log buf address msg fence first lo h(Yax op)ev ->YgdU h(Yax op)ev.
Proof.
intros Op M Ev E Ga Root Tables Loc(rec&a&site&f&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Names&Here&At&LiveX&Enter&Run&Bad&Site&Lost).
destruct Names as[->| ->].
- exfalso;apply(Bad eq_refl).
refine(YgYR op h x ev bs site args p ls rt Op M Fr Ev At(Site eq_refl)Here Enter _).
exact(YgMf s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX))))).
- exists rec,a,site,args,x,p,ls,rt,val,z;repeat first[assumption|split].
exact(YYU op h ev rec bs pl rows n bo arr tx log builder msg fence first Op M Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec E Ga(proj1 Cell)Root)site x args p ls rt At Here Enter).
Qed.
End Loss.
End QbeI.
Module QbeJ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Q9A Qbca QbdR QSf Qas QzG QT Qan Qap Qfp QQ Qba Qai Qaq QJ Qab QN QG QCO QY Qac QE5 Qli Qah QaE Qak QbeG QbeI QbdP Qad Qaa.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YgdW input ctxt s0 k sys h f0 ev lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb -> ~YgdU s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev.
Proof.
intros D start main Sys Handler U P Time Floor Order Before After Layout(rec&a&site&args&x&p&ls&rt&val&z&Fr&Gap&Clear&Hand&Cell&Here&At&LiveX&Enter&Run&Addr&Lost).
apply Lost.
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_is_account_alive)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
refine(paid_alive input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo(ev+n2w 240)%w D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr _ Le Run).
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia).
change(w2n Yy)with scratchStart;change(dimword 64)with 18446744073709551616;lia.
Qed.
End Loss.
End QbeJ.
Module QbeK.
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
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import Qax Qwf Qpy QvR.
Local Opaque Yi evaluate.
Import Qaj QZ QaG Qap Qaea Qtc Qss QfR.
Local Opaque YVD.
Import QwZ QaeQ Qbf.
Example single_quote_read_only:arithmetic_read_only(arithmetic_reader 5)(Yh guestFn_extend_memory_cost1)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YgdX {F}(s t:state 64 F)key sh es q rv:mapped s ->evaluate(DecCall key sh(strlit "extend_memory_cost1")es q,s)=(Some(panSem.Return rv),t) ->exists f d(mid last:state 64 F),mapped mid/\Yx mid=Yx s/\ locals mid=locals s|+ (key,panSem.RStruct[ValWord f;ValWord d]) /\evaluate(q,mid)=(Some(panSem.Return rv),last) /\ w2n d<137438953472/\w2n d mod 32=0/\ forall ev cur a b c h i j k l,YH ev ->YF s ev ->Yl s ev 32=panSem.Word cur ->w2n cur mod 32=0 ->extra.OPT_MMAP(eval s)es=Some[YjS a b c h;YjS i j k l] ->f<>Ykj ->YhX i j k l=n2w 0 \/w2n(YhX a b c h)+w2n(YhX i j k l)<=w2n cur+w2n d.
Proof.
intros M Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&rt&val&z&u&Args&Look&Body&Tail&_).
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost1")=Some([(strlit "start",YhN);(strlit "size",YhN)],(Yh guestFn_extend_memory_cost1,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>set(entry:=en)in Body end.
destruct(YdFz entry z val(proj1 M)Body)as(f&d& -> &Bound).
destruct(YdGr entry z _(proj1 M)Body)as(f' &d' &Eq&Al);injection Eq as<- <-.
pose proof(YdJ _(Yb3 5)_ single_quote_read_only entry z _(proj1 M)Body)as Data.
lazymatch type of Tail with evaluate(_,?mid)=_=>exists f,d,mid,u end.
split;[exact(YI _ entry z _ Body M)|split;[exact Data|split;[reflexivity|split;[exact Tail|split;[exact Bound|split;[exact Al|]]]]]].
intros ev cur a b c h i j k l Fr Ev Cell A Operands Fin;rewrite Args in Operands;injection Operands as ->.
exact(YdHl entry z ev cur a b c h i j k l f d M Fr Ev Cell A eq_refl eq_refl Body Fin).
Qed.
End QbeK.
Module QbeL.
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
Import QN QT QeQ.
Import Ast.
Import QdH Qa1 Qa1S.
Import backend_common.
Import QeM Qwf Qpy QvR.
Local Opaque Yi evaluate.
Import QZ QaG Qap Qc9 Qbr QaK Qjf Qaea Qtc Qss.
Local Opaque YVD.
Import QbeK QaB QaO Qam.
Theorem YgdY {F}(s t:state 64 F)ev cur a b c h i j k l fee delta:mapped s ->YH ev ->YF s ev ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->FLOOKUP(locals s)(strlit "s2")=Some(YjS a b c h) ->FLOOKUP(locals s)(strlit "n2")=Some(YjS i j k l) ->evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->fee<>Ykj ->YhX i j k l=n2w 0 \/w2n(YhX a b c h)+w2n(YhX i j k l)<=w2n cur+w2n delta.
Proof.
intros M Fr Ev Len Roof Al Off Size Run Fin.
destruct(YgdX _ _ _ _ _ _ _ M Run)as(f&x&m&u&Mm&Dm&Lm&Tail&X&AX&_).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=Ykj)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=Ykj))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved&q&Read&B&_).
assert(Em:YF m ev)by(unfold YF;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yl m ev 32=panSem.Word cur)by(unfold Yl;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(Yhb 32)=Some saved)in Read;rewrite(Yfl m ev 32 cur Em(Ycr m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as<-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaG store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbT entry v _ _ _ _(YdQ entry _ ev 32 Em)W First)))as Cell.
destruct(Ybr _ _ _ _ First)as(Lv&Gv).
assert(EvV:YF v ev)by(unfold YF;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(YgdX _ _ _ _ _ _ _(YI _ entry _ _ First Mm)After)as(g&y&m2&u2&Mm2&D2&Lm2&Rest2&Y&AY&Cover).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaG store _ _ _ _ eq_refl Rest2)as(fin&Second&Last)end.
pose proof(proj1(Ybr _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=Ykj)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=Ykj))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply Yvs in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as<- <-.
assert(NZ:g<>Ykj)by(intro Eq;assert(T:bool_decide(g=Ykj)=true)by(now apply bool_decide_spec);congruence).
specialize(Cover ev(cur+x)%w a b c h i j k l Fr EvV Cell Align).
assert(Args:extra.OPT_MMAP(eval v)[Var Local(strlit "s2");Var Local(strlit "n2")]=Some[YjS a b c h;YjS i j k l]).
{ cbn[extra.OPT_MMAP eval];rewrite Lv;unfold entry;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;cbn;rewrite Lm,!FLOOKUP_UPDATE;cbn;rewrite Off,Size;reflexivity. }
destruct(Cover Args NZ)as[Z|H];[now left|right];rewrite Add in H;unfold word_add;rewrite w2n_n2w,N.mod_small by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End QbeL.
Module QbeM.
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
Import QT QN QU Qam Qax QkO QbX QeM QdS QfQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition log_base_expr:exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].
Import QaY Qxr QeM Qwx Qwf Qaj QaG.
Definition YgdZ tail:=DecCall(strlit "need")One(strlit "add_sat") [Var Local(strlit "access_cost");RField 0(Var Local(strlit "x"))] (Seq(discard "charge_gas"[Var Local(strlit "need")])tail).
Theorem Ygda {F}(s t:state 64 F)ev gas access fee delta tail rv:code s=Yi ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Ya s(strlit "access_cost")access ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(YgdZ tail,s)=(Some(panSem.Return rv),t) ->fee<>Ykj/\exists after:word 64,w2n after+w2n access+w2n fee=w2n gas.
Proof.
intros C Ev Gas Budget X Q Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Add&Tail&End).
cbn[extra.OPT_MMAP eval]in Args;rewrite X,Q in Args;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(YaKw entry mid access v eq_refl Add)as(need& -> &_).
pose proof(@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:Ya u(strlit "need")need)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Tail)as(args&sub&lx&rt&ret&paid&Arg&Lookup&Pay&Rest).
cbn[extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as<-.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)C)).
rewrite Cu,Y73 in Lookup;injection Lookup as<- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(Yae4 _ _ _ Pay)as(e&before&Active&Read&Old).
assert(Eu:YF pay ev)by(unfold YF;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold YF in Eu;rewrite Eu in Active;injection Active as<-.
unfold Yl in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as<-.
destruct(YWQ pay paid ev gas need ret Eu eq_refl Read Pay)as(after&Cell&Debit).
assert(NZ:ValWord need<>ValWord Ykj)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(YdGo entry mid access fee(ValWord need)eq_refl eq_refl Add NZ)as(sum&Eq&Total);injection Eq as<-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|exists after;lia].
Qed.
End QbeM.
Module QbeN.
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
Import QT QN QU Qa1 QkO QaA QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition log_base_expr:exp 64:=Op Add[Const(n2w 375);Panop Mul[Const(n2w 375);Var Local(strlit "ntopics")]].
Import Qxr Qwf QaG QbeM Qa52 Qap Qtb Qaj.
Lemma Ygdb {F}(s t:state 64 F)ev gas fee delta tail rv:code s=Yi ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(Y6P tail,s)=(Some(panSem.Return rv),t) ->fee<>Ykj/\w2n fee+100<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
destruct(YdO _ _ _ _ _(Qiv.YPp(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Yaob eq_refl)Run)as(after&Step&Next).
assert(Data:=@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Yaob eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yl after ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Yl4(strlit "x")Yaob eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
assert(Access:exists a,Ya after(strlit "access_cost")a/\100<=w2n a).
{ rewrite(evaluate_eqn Yaob)in Step;unfold Yaob at 1 in Step;cbn[evaluate_body]in Step.
destruct(eval first _)as[[[w]| |]|];try discriminate Step;destruct(negb _)in Step.
- rewrite(evaluate_eqn(panLang.Assign _ _ _))in Step;cbn[evaluate_body eval]in Step;destruct(is_valid_value _ _ _ _)in Step;[injection Step as<-|discriminate Step].
exists(n2w 3000);split;[unfold Ya;cbn[set_kvar set_var upd_locals set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|change(100<=3000);lia].
- rewrite(evaluate_eqn panLang.Skip)in Step;injection Step as<-;exists(n2w 100);split;[unfold first,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|reflexivity]. }
destruct Access as(a&A&Floor);destruct(Ygda after last ev gas a fee delta tail rv Ca Ea Ga Small A Xa Next)as(Fin&bal&Total);split;[exact Fin|lia].
Qed.
End QbeN.
Module QbeO.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import Qpy QvR.
Local Opaque Yi evaluate.
Import Qap.
Import Qaeb QaeQ.
Definition Ygdc(cur fee delta:word 64)(gas:N):=let extent:=w2n cur+w2n delta in YXp(extent/32)+(gas-w2n fee)<=200000000/\extent<=10215424.
Lemma Ygdd cur fee delta gas:w2n cur mod 32=0 ->w2n delta mod 32=0 ->YXp((w2n cur+w2n delta)/32)=YXp(w2n cur/32)+w2n fee ->YXp(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->Ygdc cur fee delta gas.
Proof.
intros Al D Price Budget Paid;unfold Ygdc.
assert(B:YXp((w2n cur+w2n delta)/32)<=200000000)by lia.
pose proof(YdHn _ _ B)as Words;rewrite block_memory_words_checked in Words.
assert(A:(w2n cur+w2n delta)mod 32=0)by(rewrite N.add_mod by discriminate;rewrite Al,D;reflexivity).
pose proof(N.div_mod(w2n cur+w2n delta)32 ltac:(discriminate));split;lia.
Qed.
End QbeO.
Module QbeP.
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
Import QN QT QeQ.
Import Ast.
Import QdH Qa1 Qa1S.
Import backend_common.
Import QeM Qwf Qpy QvR.
Local Opaque Yi evaluate.
Import QZ QaG Qap Qc9 Qbr QaK Qjf Qaea.
Local Opaque YVD.
Import QaB QaO Qam Qaef Qaeb QbeO.
Theorem Ygde {F}(s t:state 64 F)ev cur fee delta gas:mapped s ->YH ev ->YF s ev ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh guestFn_extend_memory_cost2,s)=(Some(panSem.Return(panSem.RStruct[ValWord fee;ValWord delta])),t) ->YXp(w2n cur/32)+gas<=200000000 ->w2n fee<=gas ->Ygdc cur fee delta gas.
Proof.
intros M Fr Ev Len Roof Al Run Budget Paid.
assert(Fin:fee<>Ykj)by(intro E;subst fee;change(w2n Ykj)with 18446744073709551615 in Paid;lia).
destruct(YdI1 _ _ _ _ _ _ _ M Run)as(f&x&m&u&Mm&Dm&Lm&Tail&X&AX&FirstPrice).
assert(A:FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(rewrite Lm,FLOOKUP_UPDATE;reflexivity).
lazymatch type of Tail with evaluate(Seq(If ?g _ _)_,_)=_=>assert(G:eval m g=Some(ValWord(if bool_decide(f=Ykj)then n2w 1 else n2w 0)))by(cbn[eval];rewrite A;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G Tail)as Rest;destruct(bool_decide(f=Ykj))eqn:S.
{ change(FLOOKUP(locals m)(strlit "a")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Rest;rewrite A in Rest;injection Rest as -> ->;apply bool_decide_spec in S;contradiction. }
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(saved&q&Read&B&_).
assert(Em:YF m ev)by(unfold YF;rewrite(f_equal snd Dm:globals m=globals s);exact Ev).
assert(LenM:Yl m ev 32=panSem.Word cur)by(unfold Yl;rewrite(f_equal fst Dm:memory m=memory s);exact Len).
change(eval m(Yhb 32)=Some saved)in Read;rewrite(Yfl m ev 32 cur Em(Ycr m ev 32 Mm Fr ltac:(lia)eq_refl)LenM)in Read;injection Read as<-.
lazymatch type of B with evaluate(Seq ?store _,?en)=_=>set(entry:=en)in B;destruct(YaG store _ _ _ _ eq_refl B)as(v&First&After)end.
assert(Sv:Ya entry(strlit "saved")cur)by reflexivity.
assert(Am:FLOOKUP(locals entry)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]))by(unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact A).
lazymatch type of First with evaluate(Store _ ?e,_)=_=>assert(W:eval entry e=Some(ValWord(cur+x)%w))by(cbn[eval extra.OPT_MMAP];rewrite Sv,Am;change(Some(ValWord(cur+(x+n2w 0))%w)=Some(ValWord(cur+x)%w));now rewrite(proj1 WORD_ADD_0))end.
pose proof(proj1(proj2(YbT entry v _ _ _ _(YdQ entry _ ev 32 Em)W First)))as Cell.
destruct(Ybr _ _ _ _ First)as(Lv&Gv).
assert(EvV:YF v ev)by(unfold YF;rewrite Gv;exact Em).
assert(Add:w2n(cur+x)%w=w2n cur+w2n x)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia).
assert(Align:w2n(cur+x)%w mod 32=0)by(rewrite Add,N.add_mod by discriminate;rewrite Al,AX;reflexivity).
destruct(YdI1 _ _ _ _ _ _ _(YI _ entry _ _ First Mm)After)as(g&y&m2&u2&Mm2&D2&Lm2&Rest2&Y&AY&SecondPrice).
lazymatch type of Rest2 with evaluate(Seq ?store _,_)=_=>destruct(YaG store _ _ _ _ eq_refl Rest2)as(fin&Second&Last)end.
pose proof(proj1(Ybr _ _ _ _ Second))as Lf.
assert(Pairs:FLOOKUP(locals fin)(strlit "a")=Some(panSem.RStruct[ValWord f;ValWord x]) /\FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord g;ValWord y])).
{ rewrite Lf,Lm2,Lv;rewrite !FLOOKUP_UPDATE;auto. }
destruct Pairs as[Af Bf].
lazymatch type of Last with evaluate(Seq(If ?guard _ _)_,_)=_=>assert(G2:eval fin guard=Some(ValWord(if bool_decide(g=Ykj)then n2w 1 else n2w 0)))by(cbn[eval];rewrite Bf;reflexivity)end.
pose proof(guard_return _ _ _ _ _ _ _ G2 Last)as Final;destruct(bool_decide(g=Ykj))eqn:S2.
{ change(FLOOKUP(locals fin)(strlit "b")=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite Bf in Final;injection Final as -> ->;apply bool_decide_spec in S2;contradiction. }
apply Yvs in Final;cbn[eval extra.OPT_MMAP]in Final;rewrite Af,Bf in Final.
change(Some(panSem.RStruct[ValWord(f+(g+n2w 0))%w;ValWord(x+(y+n2w 0))%w])=Some(panSem.RStruct[ValWord fee;ValWord delta]))in Final;rewrite !(proj1 WORD_ADD_0)in Final;injection Final as<- <-.
assert(NZ:g<>Ykj)by(intro Eq;assert(T:bool_decide(g=Ykj)=true)by(now apply bool_decide_spec);congruence).
assert(NF:f<>Ykj)by(intro Eq;assert(T:bool_decide(f=Ykj)=true)by(now apply bool_decide_spec);congruence).
destruct(FirstPrice ev cur Fr Ev Len Al NF)as(Px&Fx).
destruct(SecondPrice ev(cur+x)%w Fr EvV Cell Align NZ)as(Py&Gy).
assert(Fsum:w2n(f+g)%w=w2n f+w2n g)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Dsum:w2n(x+y)%w=w2n x+w2n y)by(unfold word_add;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
assert(Axy:w2n(x+y)%w mod 32=0)by(rewrite Dsum,N.add_mod by discriminate;rewrite AX,AY;reflexivity).
apply(Ygdd cur(f+g)%w(x+y)%w gas Al Axy);try assumption.
rewrite Add in Py;rewrite Dsum,Fsum,N.add_assoc,Py,Px;lia.
Qed.
End QbeP.
Module QbeQ.
Import Qab.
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
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import Qax Qpy QvR.
Local Opaque Yi evaluate.
Import Qaj QZ QaG Qap Qaea Qtc Qss QfR.
Local Opaque YVD.
Import QaeL QbeL QbeN Qa52 Qir QakG QaMt QacG QCO QaM Qer QJ QbeP.
Definition Ygdf key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2") [Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")] (DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](Y6P tail)).
Definition Ygdg(p:prog 64):=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "extend_memory_cost2")|_=>false end.
Theorem Ygdh {F}(s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Ygdf key tail,s)=(Some(panSem.Return rv),t) ->exists a b c d i j k l fee delta(u last:state 64 F),FLOOKUP(locals s)(strlit "out_start")=Some(YjS a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(YjS i j k l) /\ reached(Ygdf key tail)s(Y6P tail)u/\ FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y6P tail,u)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCO[strlit "out_start";strlit "out_size"]s u/\ Yx u=Yx s/\ w2n fee+100<=w2n gas/\w2n delta<274877906944/\ (Qaeb.YXp(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(Ygdf key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",YhN);(strlit "n1",YhN);(strlit "s2",YhN);(strlit "n2",YhN)],(YcOM,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,YhN)=shape_of ?v|- _=>destruct(YGR v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,YhN)=shape_of ?v|- _=>destruct(YGR v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdG2 entry z value C Body)as(f&delta& -> &Limit).
pose proof(YddY entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd71 st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yl u ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygdb u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin&Paid).
assert(Slots:YCO[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(Qaeb.YXp(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(Ygde entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(YgdY entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End QbeQ.
Module QbeR.
Import Qab.
Import Base Classical.
Import words.
Import finite_map alist.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QQR QK4 Qon QT QN QQ Qap QZ Qfh Qbe Qax Qer Qjf Qa2 Qak Qbr Qea Qc9 Qg0 Qa7 QJ.
Open Scope N_scope.
Lemma Ygdi {F}(s t:state 64 F)key f args ev cost:Ytk f=Some cost ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yzo s t key f args ->globals t=globals s/\forall off,off<232 ->off<>16 ->Yl t ev off=Yl s ev off.
Proof.
intros Check M Fm Ev(vs&b&ls&sh&rv&z&Args&Look&Run& ->).
assert(Room:w2n ev+280<=dimword 64)by(destruct Fm as(_&Hi&_);change(w2n ev+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia).
unfold Ytk in Check;destruct(bool_decide(f=strlit "stack_pop"))eqn:Pop.
- apply bool_decide_spec in Pop;subst f.
assert(Fn:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*;destruct(Yl en ev 16)as[sp]eqn:S.
assert(R:eval en(Yhb 16)=Some(ValWord sp))by(apply(Yfl en ev 16 sp Ev);[apply(Ycr en ev 16 M Fm);lia|exact S]).
destruct(YGT en z ev sp rv Ev R Run)as(G&_&Other);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory en(ev+n2w off)%w).
apply(Other(ev+n2w off)%w);intro Eq;apply(f_equal w2n)in Eq;rewrite !Qaa.Yq in Eq by lia;lia.
- destruct(bool_decide(f=strlit "to_address_masked"))eqn:Mask;[apply bool_decide_spec in Mask;subst f|discriminate].
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
destruct(Yxy(set_locals ls(dec_clock s))z ev rv(proj1 M)Ev ltac:(lia)Run)as(G&Mem);split;[exact G|intros off Bound Diff].
change(memory z(ev+n2w off)%w=memory s(ev+n2w off)%w).
apply(Mem(ev+n2w off)%w);left;rewrite YxH by lia;lia.
Qed.
Theorem Ygdj {F} fuel p root(start s t:state 64 F)ev ret tail n:scan_message_operands fuel p=(tail,n) ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->reached root start p s ->evaluate(p,s)=(Some(panSem.Return ret),t) ->exists u last,reached root start tail u/\evaluate(tail,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last/\globals u=globals s/\ forall off,off<232 ->off<>16 ->Yl u ev off=Yl s ev off.
Proof.
revert p s t tail n;induction fuel as[|k IH];intros p s t tail n Scan M Fm Ev Site E.
Ltac same_pricing_scan S st last:=injection S as<- <-;exists st,last;split;[assumption|split;[assumption|split;[reflexivity|split;[reflexivity|intros;reflexivity]]]].
- same_pricing_scan Scan s t.
- destruct p;try solve[same_pricing_scan Scan s t].
lazymatch type of Scan with context[scan_message_operands _(DecCall _ _ ?name _ ?q)]=>set(f:=name)in*;set(rest:=q)in*end.
cbn[scan_message_operands]in Scan;destruct(Ytk f)as[cost|]eqn:Price;[|same_pricing_scan Scan s t].
destruct(scan_message_operands k rest)as[q consumed]eqn:Next;injection Scan as<- <-.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Body&End).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site E Args Look Call)as At.
lazymatch type of Body with evaluate(_,?u)=_=>set(mid:=u)in*end.
lazymatch type of Site with reached _ _(DecCall ?key _ _ ?es _)_=>assert(Bind:Yzo s mid key f es)by(exists vs,b,ls,rt,val,z;auto)end.
destruct(Ygdi s mid _ f _ ev cost Price M Fm Ev Bind)as(G&Keep).
destruct(IH rest mid last q consumed Next(YI _ _ _ _ Call M)Fm(eq_trans(f_equal(fun g=>FLOOKUP g(strlit "ev"))G)Ev)At Body)as(u&final&R&Tail&Exit&Gu&Cells).
exists u,final;split;[exact R|split;[exact Tail|split;[rewrite End;exact Exit|split;[exact(eq_trans Gu G)|intros off B D;rewrite Cells,Keep by assumption;reflexivity]]]].
Qed.
End QbeR.
Module QbeS.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panLang.
Import panSem panProps.
Import Parameters.
Import Qre QQ QaK Qam Qap QaB.
Import string.
Import mlstring.
Open Scope N_scope.
Import Ast.
Import asm.
Import QaeJ QU QT Qa1 Qbg QZ Qbr Qc9 QmU Qi9.
Local Opaque evaluate.
Import Q4R Qtb Qag Qcu QaB QaG Qpy QaA.
Theorem Ygdk {F}(s t:state 64 F)ev len delta rv:mapped s ->YH ev ->YF s ev ->Yl s ev 32=panSem.Word len ->Ya s(strlit "expand_by")delta ->evaluate(Ydm,s)=(Some(panSem.Return rv),t) ->Yl t ev 32=panSem.Word(len+delta)%w.
Proof.
intros M Fr Ev L D Run;rewrite expansion_split in Run.
assert(G:eval s(Cmp Equal expand_quantity(panLang.Const(n2w 0)))=Some(ValWord(if bool_decide(delta=n2w 0)then n2w 1 else n2w 0)))by(cbn[expand_quantity eval];rewrite D;reflexivity).
destruct(Y95 s t _(panLang.Return(panLang.Const(n2w 0)))expansion_decls rv eq_refl Run)as(w&Test&Path);rewrite G in Test;injection Test as<-.
destruct(bool_decide(delta=n2w 0))eqn:Z.
- apply bool_decide_spec in Z;subst delta;rewrite(proj1 WORD_ADD_0).
change(evaluate(panLang.Return(panLang.Const(n2w 0)),s)=(Some(panSem.Return rv),t))in Path.
apply Yqg in Path;subst t;exact L.
- change(evaluate(expansion_decls,s)=(Some(panSem.Return rv),t))in Path;unfold expansion_decls in Path.
destruct(returned_decl _ _ _ _ _ _ _ Path)as(v1&u1&R1&B1& ->).
rewrite(Yfl s ev 32 len Ev(Ycr s ev 32 M Fr ltac:(lia)eq_refl)L)in R1;injection R1 as<-.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&R2&B2& ->).
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&R3&B3& ->).
lazymatch type of R3 with eval ?st _=_=>set(cs:=st)in R3 end.
assert(CL:Ya cs(strlit "len")len)by(apply Yat;[discriminate|apply YaS]).
assert(CD:Ya cs(strlit "expand_by")delta)by(apply Yat;[discriminate|apply Yat;[discriminate|exact D]]).
change(eval cs(Y9n "len" "expand_by")=Some v3)in R3;rewrite(Y4R _ _ _ _ _ CL CD)in R3;injection R3 as<-.
lazymatch type of B3 with evaluate(_,?st)=_=>set(entry:=st)in B3 end.
assert(New:Ya entry(strlit "nlen")(len+delta)%w)by apply YaS.
unfold capacity_body,YdFq in B3.
destruct(YaG(If expansion_cond growth_arm panLang.Skip)_ _ _ _ eq_refl B3)as(v&Grow&Tail).
destruct(YaG(YHF clear_address expand_quantity)_ _ _ _ eq_refl Tail)as(z&Clear&End).
destruct(Yc4 _ _ _ _ _ _ End)as(final&Put&Ret);apply Yqg in Ret;subst u3.
assert(NE:Ya z(strlit "nlen")(len+delta)%w).
{ unfold Ya;rewrite(Yl4(strlit "nlen")(YHF clear_address expand_quantity)eq_refl v z None Clear Logic.I),(Yl4(strlit "nlen")(If expansion_cond growth_arm panLang.Skip)eq_refl entry v None Grow Logic.I);exact New. }
pose proof(Yao(strlit "ev")YnL(proj1 active_writer_table) ((If expansion_cond growth_arm panLang.Skip),entry) (proj1 M)eq_refl _ _ Grow)as Ev1.
pose proof(Yao(strlit "ev")YnL(proj1 active_writer_table) (YHF clear_address expand_quantity,v) (eq_trans(evaluate_code_invariant _ _ _ _ Grow)(proj1 M))eq_refl _ _ Clear)as Ev2.
assert(Ez:YF z ev)by(exact(eq_trans Ev2(eq_trans Ev1 Ev))).
exact(proj1(proj2(YbT z final _(Var Local(strlit "nlen"))_(len+delta)%w(YdQ z _ ev 32 Ez)NE Put))).
Qed.
End QbeS.
Module QbeT.
Import Qab Qji.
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
Import QN QT QeQ.
Import Ast.
Import QaY QdH Qa1S.
Import backend_common.
Import Qpy QvR.
Local Opaque Yi evaluate.
Import Qaj Qap Qaea.
Local Opaque YVD.
Import Qa52 Qft QCO QaM.
Import QcA Qbl QJ ProtectedGlobal Qa7.
Import QbeR QK4 Qxa Qi9 QdS QCU Qa5.
Definition Ysz(p:prog 64):=match p with|Seq(panLang.Call _ f _)_=>bool_decide(f=strlit "extend_memory") |_=>false end.
Definition Ygdl:=[strlit "x";strlit "out_start";strlit "out_size"].
Definition Ygdm op:=Y6P(after_access(Yh(Yax op))).
Definition Ygdn op:=match prefix_target Ysz Ygdl(Ygdm op)with|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Lemma Ygdo op:op=244 \/op=250 ->prefix_target Ysz Ygdl(Ygdm op)=Some(Seq(discard "extend_memory"[Y6g])(Ygdn op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem Ygdp {F} op(s t:state 64 F)rv fee delta: (op=244 \/op=250) ->code s=Yi ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(Ygdm op,s)=(Some(panSem.Return rv),t) ->exists caller en closed next last result,reached(Ygdm op)s(Seq(discard "extend_memory"[Y6g])(Ygdn op))caller/\ YCO Ygdl s caller/\reached(Ygdm op)s Ydm en/\ Ya en(strlit "expand_by")delta/\evaluate(Ydm,en)=(Some(panSem.Return result),closed) /\ reached(Ygdm op)s(Ygdn op)next/\Yx next=Yx closed/\ locals next=locals caller/\ evaluate(Ygdn op,next)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\(exists finish,evaluate(before_mark Ysz(Ygdm op),s)=(None,finish) /\Yx finish=Yx en).
Proof.
intros Op C Qu Run.
destruct(Yhh _ _ _ _(Ygdo op Op)_ _ _ _ _(reached_root _ s)Run)as(caller&endc&Path&At&Slots&Site).
destruct(Ykq _ _ _ _ _ Path _ _ Site)as(z&Z&Exit);rewrite Run in Z;injection Z as<-.
destruct(YfS _ _ _ _ _ Path)as(finish&Prefix&Data).
destruct(YrT _ _ _ _ _ _ Site)as(vs&p&ls&rt&result&closed&Args&Look&Body&Rest).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots(strlit "x")ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:QJ.entry_call caller(strlit "extend_memory")[Y6g]p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[Y6g]=Some vs)in Args;unfold Y6g,YdG7 in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Cc:code caller=Yi)by(now rewrite(YlT _ _ _ _ At)).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|exists finish;split;[exact Prefix|exact Data]]]]]].
Qed.
End QbeT.
Module QbeU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbYy QEF QbcH QKv QL7 QbYx QzG QZ QT QdX Qaa Qap Qcf Qbl QbD Qfp QV1 QCM Qbo QtB QQ QjM Qac Q3r Qaq QJ QbK QN Qak Qar QSr Qli QbeT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylt o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Ye0 ev rec a) (Hand:Yfq ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\YZ x).
Local Abbreviation Inv:=(fun x=>Live x/\record_words o x rec).
Theorem Ygdq(e y:state 64 F)f0 r mark: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e -> (mark=sender_site \/mark=Ysz) -> (forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args -> (f=strlit "get_account" ->sender_site site=true) ->YcR(before_mark Yb8(Yh f0))e Inv site f args) ->Inv e ->evaluate(before_mark mark(before_mark Yb8(Yh f0)),e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Kind M Cut Writers.
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")).
refine(YgYN o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ YgSN extra Yns r _ _ M _ _).
- destruct Kind as[->| ->];destruct Cut as[->| ->];vm_compute;reflexivity.
- intros f B;unfold YgSN in B;apply andb_true_iff in B as[B Ne].
unfold YEm,cc_bnd in B;unfold extra;rewrite !orb_true_iff in*.
destruct B as[[[[[H|H]|H]|H]|H]|H];try tauto.
1,2:apply bool_decide_spec in H;subst f;right;left;vm_compute;reflexivity.
+apply bool_decide_spec in H;subst f;discriminate Ne.
- intros q f args Name Call x0 p0 ls0 rt0 rr last R0.
destruct(Yg4 mark _ _ _ _ _ _ _ _(reached_root _ e)R0 Call)as(site&Full&Here).
assert(W:YcR(before_mark Yb8(Yh f0))e Inv site f args).
2:{ exact(W x0 p0 ls0 rt0 rr last Full). }
destruct Name as[Wr|Ext].
+refine(Writers site f args(or_introl Wr)Here _);intros ->;discriminate Wr.
+unfold extra in Ext;apply orb_true_iff in Ext as[A|C].
*apply bool_decide_spec in A;subst f;refine(Writers site _ args(or_intror(or_intror eq_refl))Here _);discriminate.
*apply bool_decide_spec in C;subst f;intros x p ls rt r0 z At(Ix&W)En Body Flow.
split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z At Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YHt(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
intros i I;rewrite<-(W i I);unfold Yl;apply Keep;intros j J Eq.
pose proof(record_low ev rec Gap i I)as Low.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
rewrite Eq,Yq in Low by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);lia.
- intros q Sp No;congruence.
Qed.
End Prefix.
End QbeU.
Module QbeV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa Qbf Qg0 Q7y QCm QMm QL7 QbYx Q3J QBV QZ QT QrZ QdX Qco Qaa Qap QaK Qcf Qbl QaG QbD Qfp Qbo QtB Qql QAB QQ QjM Qf2 Qfx Qac QbeT Qaq QJ QbK Qaj Qbv Qmx QlI QN QJU Qak Qar Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition Ygdr p:=before_mark Ysz(Ydu p).
Definition Ygds:=List.map strlit["warm_address";"calculate_delegation_cost";"ext_code_of"].
Definition Ygdt f:=YJw f||bool_decide(f=strlit "charge_gas") ||bool_decide(f=strlit "extend_memory_cost2") ||bool_decide(f=strlit "stack_pop") ||bool_decide(f=strlit "to_address_masked") ||Ydz Ygds f.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylt o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Ye0 ev rec a) (Hand:Yfq ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Lemma Ygdu(x z:state 64 F)dst val r:YwN[72;184]dst val=true ->YF x ev ->evaluate(panLang.Store dst val,x)=(r,z) ->YaX r ->Yl z ev 32=Yl x ev 32.
Proof.
intros Sq Ev Run Flow.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
pose proof Run as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[v|]eqn:V;try(injection E as<- <-;cbn in Flow;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Flow;contradiction).
injection E as<- _.
destruct(YB8 _ _ _ x ev ptr v Sq Ev A V)as(i&wv&In& -> & ->).
unfold Yl;apply(proj2(proj2(YbT _ _ _ _ _ _ A V Run))).
intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in In;lia.
Qed.
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\YZ x).
Local Abbreviation Inv:=(fun x=>Live x/\Yl x ev 32=Yl o ev 32).
Lemma Ygdv(e y:state 64 F)code r(extra:mlstring->bool):Yjk Yns(effect_function(fun f=>Ygdt f||extra f)5)code=true ->mapped e -> (forall site f args,(Ydz Ygds f=true \/extra f=true) ->YJ site f args ->YcR code e Inv site f args) ->Inv e ->evaluate(code,e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Check M Writers Ie Run Flow.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlR x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YXI o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Yp3;intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact W. }
refine(YCA _ e Inv T0 _(Yqm _ _ Inv T0(fun f=>Ygdt f||extra f)_ M 5)M Yns _ _ Check e r y(reached_root _ _)Ie Run Flow).
- intros site f args B Here x p ls rt r0 z At Full Enter Body Fl.
pose proof Full as(Ix&W).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Ix as(((_&Sx&_) &Px) &Bf&Ga).
pose proof(proj1(proj1 Sx))as Ev.
assert(Step:(f=strlit "stack_pop" \/f=strlit "charge_gas") ->Yl z ev 32=Yl o ev 32).
{ intros[->| ->];rewrite<-W.
- pose proof Enter as(vv&_&Look&_);pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)YHu Look)as ->.
exact(Y8q(set_locals ls(dec_clock x))z ev r0 Mx Fr Ev Body Fl 32(or_intror(or_introl eq_refl))).
- exact(YIR x z(strlit "charge_gas")args p ls rt ev r0 ltac:(vm_compute;reflexivity)Mx Ev Enter Body 32(or_intror(or_introl eq_refl))). }
apply orb_true_iff in B as[B|Ex].
2:{ exact(Writers site f args(or_intror Ex)Here x p ls rt r0 z At Full Enter Body Fl). }
unfold Ygdt in B;repeat rewrite orb_true_iff in B;destruct B as[[[[[Rd|Chg]|Cost]|Pop]|Mask]|Wr].
+assert(Ar:arithmetic_reader 5 f=true).
{ unfold YJw in Rd;apply Ync in Rd;exact(proj1(forallb_forall _ _)launch_readers f Rd). }
exact(reader_invocation _ e Inv f Ar T0 M site args Here x p ls rt r0 z At Full Enter Body Fl).
+apply bool_decide_spec in Chg;split;[split|apply Step;tauto].
*exact(YgRE o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_introl Chg)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YwD _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Cost;subst f.
pose proof Enter as(vs&_&Found&_).
destruct r0 as[[| | | |rv|tag ex|evt]|];try contradiction.
*assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some( [(strlit "s1",Comb[One;One;One;One]);(strlit "n1",Comb[One;One;One;One]);(strlit "s2",Comb[One;One;One;One]);(strlit "n2",Comb[One;One;One;One])], (Yh guestFn_extend_memory_cost2,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as Bq;subst p.
destruct(YTU(set_locals ls(dec_clock x))z ev(load_table(memory x)ev 32)rv(proj1 Mx)Ev(Ybx _ _ _)Body)as(Mf&Gf).
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B0&_).
apply(T0 x z);[unfold Yx;rewrite Mf,Gf;reflexivity|exact D|exact B0|exact Full].
*change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter(proj1 cost2_tags))_ _ Body ex eq_refl).
+apply bool_decide_spec in Pop;split;[split|apply Step;tauto].
*exact(YgRE o bs tx msg fence first ev rec a Fr Gap Clear P Move _ e site f args M(or_intror Pop)Here x p ls rt r0 z At(proj1 Ix)Enter Body Fl).
*exact(proj2(YwD _ e ev rec M Fr site f args ltac:(tauto)Here x p ls rt r0 z At(conj Sx(conj Bf Ga))Enter Body Fl)).
+apply bool_decide_spec in Mask;subst f.
pose proof Enter as(vs&_&Found&_).
assert(Lg:=Found);rewrite(proj1 Mx)in Lg.
destruct r0 as[[| | | |v|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yn9 4(strlit "to_address_masked")ltac:(vm_compute;reflexivity)vs p ls rt Lg(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
assert(Fn:FLOOKUP Yi(strlit "to_address_masked")=Some([(strlit "v",Comb[One;One;One;One])],(Yh guestFn_to_address_masked,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
split.
2:{ rewrite<-W;unfold Yl.
pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(change(dimword 64)with 18446744073709551616;lia)Body)as(_&Mem).
apply Mem;left;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
2:{ pose proof Fr as(Pf&Rf&_);change scratchEnd with 2965299200 in Rf.
assert(Roof:w2n ev+280<=dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
destruct(Yxy(set_locals ls(dec_clock x))z ev v(proj1 Mx)Ev ltac:(lia)Body)as(Gl&Mem).
refine(proj2(rjbL_write x z x ev rec Fr Gap Gl _(conj(conj Sx(fun _ _=>eq_refl))(conj Bf Ga)))).
assert(Off:forall i,i<=280 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros;apply Yq;change(dimword 64)with 18446744073709551616;lia).
intros q[A|[A|(j&J& ->)]];apply Mem;[left;lia|right;lia|left;rewrite Off by(cbn in J;intuition lia);cbn in J;intuition lia]. }
set(en:=set_locals ls(dec_clock x))in*.
destruct(YgMe o bs tx msg fence first ev rec a Fr Gap Clear en z v Mx(watch_frame o x en _ _ _ _ _ _ _ _ eq_refl(proj1(proj1 Ix)))Body)as(Wa&Pln).
exact(conj Wa(Move x z Pln Px)).
+exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z At Full Enter Body Fl).
- intros q Sp x r0 z At(Ix&W0)Body Fl;destruct q;try discriminate Sp.
split.
2:{ rewrite<-W0.
exact(Ygdu x z _ _ r0 Sp(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))Body Fl). }
destruct(setup_store o bs tx msg fence first ev rec a Fr Gap Hand x z _ _ r0 Sp(proj1(proj1 Ix))Body Fl)as(W&Step).
split;[exact(conj W(Move x z Step(proj2(proj1 Ix))))|].
exact(proj2(Yfxg x z x ev rec _ _ r0 Sp Fr Gap(conj(conj(proj1(proj2(proj1(proj1 Ix))))(fun _ _=>eq_refl))(proj2 Ix))Body Fl)).
Qed.
Lemma length_step(e y:state 64 F)f0 r: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->mapped e -> (forall site f args,Ydz Ygds f=true ->YJ site f args ->YcR(Ygdr(Yh f0))e Inv site f args) ->Inv e ->evaluate(Ygdr(Yh f0),e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Kind M Writers.
refine(Ygdv e y _ r(fun _=>false)_ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros site f args[W|E];[exact(Writers site f args W)|discriminate].
Qed.
End Prefix.
End QbeV.
Module QbeW.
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
Import QdS Qa2R QZ QT QU QfQ Qam QaG Qtb QeM Qiv Qxr Qax Qwx Qwf Qaj QN Qa1 Qa52 QaA.
Open Scope N_scope.
Local Opaque evaluate Yi.
  Theorem Ygdw {F}(s t:state 64 F)ev gas fee delta tail rv:code s=Yi ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(YaT7 tail,s)=(Some(panSem.Return rv),t) ->fee<>Ykj/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Budget Q Run;destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Add&Tail&End).
cbn[extra.OPT_MMAP eval YKv]in Args;rewrite Q in Args.
destruct(FLOOKUP(locals s)(strlit "access_cost"))as[[[a]| |]|]in Args;destruct(FLOOKUP(locals s)(strlit "transfer_cost"))as[[[b]| |]|]in Args;try discriminate Args.
change(Some[ValWord(a+(b+n2w 0))%w;ValWord fee]=Some vs)in Args.
set(access:=(a+(b+n2w 0))%w)in*;injection Args as<-.
assert(D:FLOOKUP Yi(strlit "add_sat")=Some([(strlit "a",One);(strlit "b",One)],(Yh guestFn_add_sat,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,D in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Add with evaluate(_,?st)=_=>set(entry:=st)in Add end.
destruct(YaKw entry mid access v eq_refl Add)as(need& -> &_).
pose proof(@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_add_sat)eq_refl entry mid _ C Add)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
assert(Need:Ya u(strlit "need")need)by(unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Tail)as(args&sub&lx&rt&ret&paid&Arg&Lookup&Pay&Rest).
cbn[YKv extra.OPT_MMAP eval]in Arg;rewrite Need in Arg;injection Arg as<-.
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Add)C)).
rewrite Cu,Y73 in Lookup;injection Lookup as<- <- <-.
lazymatch type of Pay with evaluate(_,?st)=_=>set(pay:=st)in Pay end.
destruct(Yae4 _ _ _ Pay)as(e&before&Active&Read&Old).
assert(Eu:YF pay ev)by(unfold YF;rewrite(f_equal snd Data:globals pay=globals s);exact Ev).
unfold YF in Eu;rewrite Eu in Active;injection Active as<-.
unfold Yl in Gas,Old;rewrite(f_equal fst Data:memory pay=memory s),Gas in Old;injection Old as<-.
destruct(YWQ pay paid ev gas need ret Eu eq_refl Read Pay)as(after&Cell&Debit).
assert(NZ:ValWord need<>ValWord Ykj)by(intros Eq;injection Eq as ->;change(w2n after+18446744073709551615=w2n gas)in Debit;lia).
destruct(YdGo entry mid access fee(ValWord need)eq_refl eq_refl Add NZ)as(sum&Eq&Total);injection Eq as<-.
split;[intro Max;subst fee;change(w2n need=w2n access+18446744073709551615)in Total;lia|lia].
Qed.
Definition Ygdx:=If(Cmp Equal(YKv "vz") (panLang.Const(n2w 0))) (Assign Local(strlit "transfer_cost") (panLang.Const(n2w 11300)))panLang.Skip.
Definition Y3S(cc:bool)tail:=Dec(strlit "access_cost")One(panLang.Const(n2w 100)) (Seq Yaob(if cc then DecCall(strlit "vz")One(strlit "u256_is_zero") [YKv "value"] (YaT8 tail)else YaT8 tail)).
Lemma Ygdy {F}(s t:state 64 F)ev gas fee delta tail rv:code s=Yi ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(YaT8 tail,s)=(Some(panSem.Return rv),t) ->fee<>Ykj/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "transfer_cost")(ValWord(n2w 0))s)in*.
destruct(YdO _ _ _ _ _(Qiv.YPp(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Ygdx eq_refl)Run)as(after&Step&Next).
assert(Data:=@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Ygdx eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yl after ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Yl4(strlit "x")Ygdx eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
exact(Ygdw after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.
Lemma Ygdz {F} cc(s t:state 64 F)ev gas fee delta tail rv:code s=Yi ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(Y3S cc tail,s)=(Some(panSem.Return rv),t) ->fee<>Ykj/\w2n fee<=w2n gas.
Proof.
intros C Ev Gas Small X E;destruct(returned_decl _ _ _ _ _ _ _ E)as(init&last& [= <-] &Run& ->).
set(first:=set_var(strlit "access_cost")(ValWord(n2w 100))s)in*.
destruct(YdO _ _ _ _ _(Qiv.YPp(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)Yaob eq_refl)Run)as(after&Step&Next).
assert(Data:=@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad)Yaob eq_refl first after _ C Step).
assert(Ea:YF after ev)by(unfold YF;rewrite(f_equal snd Data:globals after=globals s);exact Ev).
assert(Ga:Yl after ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst Data:memory after=memory s);exact Gas).
assert(Xa:FLOOKUP(locals after)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta])).
{ rewrite(Yl4(strlit "x")Yaob eq_refl first after None Step Logic.I);unfold first;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X. }
assert(Ca:code after=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Step)C)).
destruct cc.
- destruct(Ybd _ _ _ _ _ _ _ _ Next)as(vs&pc&ls&sh&v&mid&fin&Args&L&Body&Tail&End).
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Ca,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_u256_is_zero)eq_refl st mid _ Ca Body)as D end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(u:=st)in Tail end.
refine(Ygdy u fin ev gas fee delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Body)Ca)_ _ Small _ Tail).
+unfold YF;rewrite(f_equal snd D:globals u=globals after);exact Ea.
+unfold Yl;rewrite(f_equal fst D:memory u=memory after);exact Ga.
+unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Xa.
- exact(Ygdy after last ev gas fee delta tail rv Ca Ea Ga Small Xa Next).
Qed.
End QbeW.
Module QbeX.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM QbN Qav QN QT QWx Qbs.
Import words.
Import QbeT Qbl QcA QbST Qcf QY Qa5 Qft QlI Qaj.
Local Opaque evaluate Yi guestAst.
Section Spine.
Variables(mark:prog 64->bool) (allowed:funname->bool).
Fixpoint checked_sequence_spine(p:prog 64):bool:=if mark p then match p with Seq a b=>excludes_site mark allowed a&&excludes_site mark allowed b|_=>false end else match p with Seq a b=>excludes_site mark allowed a&&checked_sequence_spine b|Dec _ _ _ b=>checked_sequence_spine b|DecCall _ _ f _ b=>allowed f&&checked_sequence_spine b|_=>false end.
Hypothesis closed:forallb(YaD mark allowed)(functions guestAst)=true.
Lemma sequence_spine_path {F} p:checked_sequence_spine p=true ->forall(s t:state 64 F)goal,code s=Yi ->reached p s goal t ->mark goal=true ->caller_path mark goal t p s.
Proof.
induction p;intros Q st last goal C Reach Mark;destruct(Ya3 _ _ _ _ Reach)as[(<- & <-)|(q&u&Edge&Tail)];try solve[apply at_mark;exact Mark];pose proof(YfE _ _ _ _ C Edge)as Cu;cbn[checked_sequence_spine]in Q;destruct(mark _)eqn:Off in Q;try discriminate Q.
- inversion Edge;subst;eapply after_dec;[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
- apply andb_true_iff in Q as[L R];inversion Edge;subst;exfalso.
+pose proof(YaR mark allowed closed _ _ _ _ Cu L Tail);congruence.
+pose proof(YaR mark allowed closed _ _ _ _ Cu R Tail);congruence.
- apply andb_true_iff in Q as[L R];inversion Edge;subst.
+pose proof(YaR mark allowed closed _ _ _ _ Cu L Tail);congruence.
+eapply Yxi;[exact Off|eassumption|eapply IHp2;eassumption].
- apply andb_true_iff in Q as[A R];inversion Edge;subst.
+match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>pose proof(YeI mark allowed closed _ _ _ _ _ _ C E A)as No end.
pose proof(YaR mark allowed closed _ _ _ _ Cu No Tail);congruence.
+eapply after_bind;first[exact Off|eassumption|reflexivity|eapply IHp;eassumption].
Qed.
End Spine.
Open Scope N_scope.
Import ListNotations.
Definition expansion_bad:=Eval vm_compute in grow_bad Ysz[]20.
Definition Yge0 f:=negb(Ydz expansion_bad f).
Example expansion_closed:forallb(YaD Ysz Yge0)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example expansion_path_checked op:(op=244 \/op=250) ->checked_sequence_spine Ysz Yge0(Yh(Yax op))=true.
Proof. intros[->| ->];vm_compute;reflexivity. Qed.
Fixpoint expansion_first(p:prog 64):bool:=if YgI p then false else if Ysz p then true else match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_first b|_=>false end.
Lemma Yge1 p:expansion_first p=true ->before_mark Ysz(Ydu p)=before_mark Ysz p.
Proof.
unfold Ydu.
induction p;cbn[expansion_first before_mark YgI Ysz];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn[before_mark Ysz];try(intro H;now rewrite IHp2).
destruct(bool_decide _);[reflexivity|intro H;now rewrite IHp2].
- destruct(bool_decide _);[discriminate|cbn[before_mark Ysz];intro H;now rewrite IHp].
Qed.
Lemma Yge2 {F} op(h site:state 64 F)q: (op=244 \/op=250) ->code h=Yi ->reached(Yh(Yax op))h q site ->Ysz q=true ->exists z,evaluate(before_mark Ysz(Ydu(Yh(Yax op))),h)=(None,z) /\ Yx z=Yx site.
Proof.
intros Op C R Mark.
pose proof(sequence_spine_path _ _ expansion_closed _(expansion_path_checked op Op)h site q C R Mark)as Path.
rewrite Yge1;[exact(YfS _ _ _ _ _ Path)|destruct Op as[->| ->];reflexivity].
Qed.
Lemma Yge3 {F} op(h site paid finish en:state 64 F)q: (op=244 \/op=250) ->code h=Yi ->reached(Yh(Yax op))h(Ygdm op)paid ->reached(Ygdm op)paid q site ->Ysz q=true ->evaluate(before_mark Ysz(Ygdm op),paid)=(None,finish) ->Yx finish=Yx en ->exists z,evaluate(before_mark Ysz(Ydu(Yh(Yax op))),h)=(None,z) /\ Yx z=Yx en.
Proof.
intros Op C R At Mark Run Data.
assert(Check:checked_sequence_spine Ysz Yge0(Ygdm op)=true)by(destruct Op as[->| ->];reflexivity).
pose proof(sequence_spine_path _ _ expansion_closed _ Check paid site q(eq_trans(YlT _ _ _ _ R)C)At Mark)as Path.
destruct(YfS _ _ _ _ _ Path)as(z&Body&Eq).
rewrite Run in Body;injection Body as<-.
destruct(Yge2 op h site q Op C(reached_trans _ _ _ _ _ _ R At)Mark)as(t&E&D).
exists t;exact(conj E(eq_trans D(eq_trans(eq_sym Eq)Data))).
Qed.
End QbeX.
Module QbeY.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbeW QbeX QcA QdS Qji QCU QT QU Qi9 Qbl Qft Qxa QaY QaM QbeT Qaea QJ Qab Qaj Qa5 QN Qa52.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YVD.
Definition Yge4 op:=Y3S(op=?242) (after_access(Yh(Yax op))).
Definition Y9p op:=match prefix_target Ysz Ygdl(Yge4 op)with|Some(Seq _ tail)=>tail|_=>panLang.Skip end.
Lemma Yge5 op:op=241 \/op=242 ->prefix_target Ysz Ygdl(Yge4 op)=Some(Seq(discard "extend_memory"[Y6g])(Y9p op)).
Proof. intros[->| ->];reflexivity. Qed.
Theorem Yge6 {F} op(s t:state 64 F)rv fee delta: (op=241 \/op=242) ->code s=Yi ->FLOOKUP(locals s)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) ->evaluate(Yge4 op,s)=(Some(panSem.Return rv),t) ->exists caller en closed next last result,reached(Yge4 op)s(Seq(discard "extend_memory"[Y6g])(Y9p op))caller/\ YCO Ygdl s caller/\reached(Yge4 op)s Ydm en/\ Ya en(strlit "expand_by")delta/\evaluate(Ydm,en)=(Some(panSem.Return result),closed) /\ reached(Yge4 op)s(Y9p op)next/\Yx next=Yx closed/\ locals next=locals caller/\ evaluate(Y9p op,next)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\Yx caller=Yx en.
Proof.
intros Op C Qu Run.
destruct(Yhh _ _ _ _(Yge5 op Op)_ _ _ _ _(reached_root _ s)Run)as(caller&endc&Path&At&Slots&Site).
destruct(Ykq _ _ _ _ _ Path _ _ Site)as(z&Z&Exit);rewrite Run in Z;injection Z as<-.
destruct(YrT _ _ _ _ _ _ Site)as(vs&p&ls&rt&result&closed&Args&Look&Body&Rest).
pose proof(Yd9R _ _ _ _ _ _ _ _ _ _ _ _ Site Args Look Body)as Normal.
assert(X:FLOOKUP(locals caller)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]))by(rewrite(Slots(strlit "x")ltac:(cbn;auto));exact Qu).
assert(Tick:clock caller<>0)by(intro Z;rewrite evaluate_eqn in Normal;cbn[discard evaluate_body]in Normal;rewrite Args,Look,Z in Normal;discriminate).
assert(Enter:QJ.entry_call caller(strlit "extend_memory")[Y6g]p ls rt)by(exists vs;auto).
change(extra.OPT_MMAP(eval caller)[Y6g]=Some vs)in Args;unfold Y6g,YdG7 in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite X in Args;injection Args as<-.
assert(Cc:code caller=Yi)by(now rewrite(YlT _ _ _ _ At)).
assert(Fn:FLOOKUP Yi(strlit "extend_memory")=Some([(strlit "expand_by",One)],(Ydm,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cc,Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as<- <- <-.
pose proof(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _ At(seq_left_run _ _ _))(called_run _ _ _ _ _ _ _ Enter))as Visit.
eexists caller,_,closed,_,endc,result;split;[exact At|split;[exact Slots|split;[exact Visit|split;[reflexivity|split;[exact Body|]]]]].
split;[exact(reached_child _ _ _ _ _ _ At(seq_right_run _ _ _ _ Normal))|split;[reflexivity|split;[reflexivity|split;[exact Rest|split;[exact Exit|reflexivity]]]]].
Qed.
Lemma Yge7 {F} op(h site:state 64 F)q: (op=241 \/op=242) ->code h=Yi ->reached(Yh(Yax op))h q site ->Ysz q=true ->exists z,evaluate(before_mark Ysz(Yh(Yax op)),h)=(None,z) /\ Yx z=Yx site.
Proof.
intros Op C R Mark.
assert(Check:checked_sequence_spine Ysz Yge0(Yh(Yax op))=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
exact(YfS _ _ _ _ _(sequence_spine_path _ _ expansion_closed _ Check h site q C R Mark)).
Qed.
End QbeY.
Module QbeZ.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import words.
Import Qbf QuM QbeV QKv QbeY QcA QWA QzG QZ QT Qap Qam Qbl QaG Qft QaM Qaq QJ Qa5 QY QN.
Local Opaque evaluate Yi guestAst.
Open Scope N_scope.
Import ListNotations.
Fixpoint Yge8(p:prog 64):bool:=negb(Yb8 p) && (sender_site p||match p with Dec _ _ _ q|DecCall _ _ _ _ q|Seq _ q=>Yge8 q|_=>false end).
Lemma Yge9 {F} target(x:state 64 F)p h:caller_path sender_site target x p h ->Yge8 p=true ->caller_path sender_site(before_mark Yb8 target)x(before_mark Yb8 p)h.
Proof.
intros Path;induction Path.
- intro;destruct target;try discriminate H;apply at_mark;exact H.
- cbn[Yge8];intro A;eapply after_dec;[reflexivity|exact H0|exact H1|apply IHPath;exact A].
- cbn[Yge8];rewrite H;intro A;apply andb_true_iff in A as[B A];apply negb_true_iff in B.
cbn[before_mark];rewrite B;eapply Yxi;[reflexivity|exact H0|apply IHPath;exact A].
- cbn[Yge8];rewrite H;intro A;eapply after_bind;[exact H|exact H0|exact H1|exact H2|exact H3|apply IHPath;exact A].
Qed.
Definition sender_binding op:=match Y9p op with|Dec _ _ _(Seq _ q)=>q|_=>Skip end.
Definition sender_args op:=match sender_binding op with|DecCall _ _ _ args _=>args|_=>[]end.
Definition sender_body op:=match sender_binding op with|DecCall _ _ _ _ q=>q|_=>Skip end.
Definition YgeA:=panLang.Store(YfP(strlit "ev")72)(panLang.Const(n2w 0)).
Lemma YgeB op:(op=241 \/op=242) ->Y9p op=Dec(strlit "reservoir")One(Ybc(strlit "ev")72) (Seq YgeA(sender_binding op)) /\ sender_binding op=DecCall(strlit "sender")One(strlit "get_account")(sender_args op)(sender_body op) /\ arithmetic_read_only(arithmetic_reader 12)(before_mark Yb8(sender_body op))=true/\ checked_binding_spine sender_site YgSL(Yh(Yax op))=true/\ Yge8(Yh(Yax op))=true.
Proof. intros[->| ->];repeat split;vm_compute;reflexivity. Qed.
Lemma YgeC {F} target(u x:state 64 F)args q:caller_path Yb8 target u(DecCall(strlit "sender")One(strlit "get_account")args q)x ->exists b ls rt v z,QJ.entry_call x(strlit "get_account")args b ls rt/\ evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) /\ caller_path Yb8 target u q(set_var(strlit "sender")v(set_locals(locals x)z)).
Proof. intros P;inversion P;subst;[discriminate|do 5 eexists;split;[eassumption|split;eassumption]]. Qed.
Lemma YgeD {F} target(u next:state 64 F)q ev(rec:word 64):YH ev ->w2n rec+104<=w2n ev ->YF next ev ->caller_path Yb8 target u(Dec(strlit "reservoir")One(Ybc(strlit "ev")72)(Seq YgeA q))next ->exists x,reached(Dec(strlit "reservoir")One(Ybc(strlit "ev")72)(Seq YgeA q))next q x/\ caller_path Yb8 target u q x/\Yl x ev 32=Yl next ev 32.
Proof.
intros Fr Gap Ev Path;inversion Path;subst;[discriminate|].
match goal with A:caller_path _ _ _(Seq _ _)_|- _=>inversion A;subst;[discriminate|]end.
lazymatch goal with E:evaluate(YgeA,?st)=(None,?last) |- _=>exists last;split;[eapply reached_child;[eapply reached_child;[apply reached_root|eapply dec_run;eauto]|eapply seq_right_run;exact E]|split;[assumption|]];exact(Ygdu ev rec Fr Gap st last(YfP(strlit "ev")72) (panLang.Const(n2w 0))None eq_refl Ev E Logic.I)end.
Qed.
Definition YgeE {F} op(h:state 64 F)ev:Prop:=forall site x args b ls rt val z,caller_path sender_site site x(YeM op)h ->sender_site site=true ->YJ site(strlit "get_account")args ->QJ.entry_call x(strlit "get_account")args b ls rt ->evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Yl z ev 32=Yl x ev 32.
Lemma YgeF {F} op(h next u:state 64 F)ev(rec:word 64)target: (op=241 \/op=242) ->code h=Yi ->YH ev ->w2n rec+104<=w2n ev ->YgeE op h ev ->reached(Yh(Yax op))h(Y9p op)next ->YF next ev ->caller_path Yb8 target u(Y9p op)next ->Yl u ev 32=Yl next ev 32.
Proof.
intros Op C Fr Gap Keep R Ev Path.
destruct(YgeB op Op)as(Layout&Bind&Pure&Check&First).
rewrite Layout in R,Path.
destruct(YgeD _ _ _ _ _ _ Fr Gap Ev Path)as(x&Site&Tail&Len).
pose proof(reached_trans _ _ _ _ _ _ R Site)as At.
pose proof(binding_spine_path _ _ sender_closed _ Check h x _ C At ltac:(rewrite Bind;reflexivity))as Spine.
pose proof(Yge9 _ _ _ _ Spine First)as Cut.
rewrite Bind in Tail,Cut.
destruct(YgeC _ _ _ _ _ Tail)as(b&ls&rt&val&z&Entry&Run&After).
pose proof(Keep _ x(sender_args op)b ls rt val z Cut eq_refl(conj eq_refl eq_refl)Entry Run)as Same.
destruct(YfS _ _ _ _ _ After)as(y&Eval&Data).
assert(Cz:code z=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Run)(eq_trans(YlT _ _ _ _ At)C)).
pose proof(YdJ _(Yb3 12)_ Pure(set_var(strlit "sender")val(set_locals(locals x)z))y _ Cz Eval)as Back.
rewrite<-Len,<-Same;unfold Yl;now rewrite(f_equal fst(eq_trans(eq_sym Data)Back):memory u=memory z).
Qed.
End QbeZ.
Module Qbea.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbl QzG QbeT.
Open Scope N_scope.
Fixpoint expansion_before_funds(p:prog 64):bool:=if Yb8 p then false else if Ysz p then true else match p with Dec _ _ _ b|Seq _ b|DecCall _ _ _ _ b=>expansion_before_funds b|_=>false end.
Lemma YgeG p:expansion_before_funds p=true ->before_mark Ysz(before_mark Yb8 p)=before_mark Ysz p.
Proof.
induction p;cbn[expansion_before_funds before_mark Yb8 Ysz];try discriminate.
- intro H;now rewrite IHp.
- destruct p1;cbn[before_mark Ysz];try(intro H;now rewrite IHp2).
all:repeat match goal with|- context[if ?b then _ else _] =>destruct b;cbn[before_mark Ysz];try discriminate end;first[reflexivity|intro H;now rewrite IHp2].
- intro H;now rewrite IHp.
Qed.
End Qbea.
Module Qbeb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qoa Q7y QCm QbYy QMm QEF QbcH QL7 QbYx QzG QZ QT QdX Qap Qcf Qbl QbD Qfp QV1 Qbo Qql QAB QQ Qac Q3r Qaq QJ QbK Qaj QN Qak Qar QbeV QSr Qli Qa7 QbeT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Prefix.
Context {F:Type}(o:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation Watch:=(fun x=>Ylt o x bs tx msg fence first ev rec a).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Ye0 ev rec a) (Hand:Yfq ev rec a).
Context(P:state 64 F->Prop)(Move:forall x y,Ypn x y ev ->P x ->P y).
Local Abbreviation Q:=(fun x=>Watch x/\P x).
Local Abbreviation Live:=(fun x=>Q x/\Yad x ev/\YZ x).
Local Abbreviation Inv:=(fun x=>Live x/\Yl x ev 32=Yl o ev 32).
Lemma YgeH(e y:state 64 F)f0 r: (f0=guestFn_op_call \/f0=guestFn_op_callcode) ->mapped e -> (forall site f args,(Ydz Ygds f=true \/f=strlit "is_account_alive") ->YJ site f args ->YcR(before_mark Yb8(Yh f0))e Inv site f args) ->Inv e ->evaluate(before_mark Ysz(before_mark Yb8(Yh f0)),e)=(r,y) ->YaX r ->Inv y.
Proof.
intros Kind M Writers.
assert(T:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z).
{ intros x z E D B(((Reg&Cell) &Px) &Bf&Ga).
assert(H:YlR x z)by(refine(conj(f_equal snd E)(conj D(conj B _)));intros;now rewrite(f_equal fst E:memory z=memory x)).
split;[|exact(proj2(rjbL_data x x z ev rec E(conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Bf Ga))))].
refine(conj(conj(YXI o x z _ _ _ _ _ H Reg)(cellP_data x z ev rec a _ E Cell))(Move x z(conj H _)Px));split;try unfold Yp3;intros;unfold Yl;now rewrite(f_equal fst E:memory z=memory x). }
assert(T0:forall x z,Yx z=Yx x ->memaddrs z=memaddrs x ->be z=be x ->Inv x ->Inv z).
{ intros x z E D B(Base&W);split;[exact(T x z E D B Base)|].
unfold Yl;rewrite(f_equal fst E:memory z=memory x);exact W. }
set(extra:=fun f=>bool_decide(f=strlit "is_account_alive")||bool_decide(f=strlit "charge_state_gas")||bool_decide(f=strlit "u256_is_zero")).
refine(Ygdv o bs tx msg fence first ev rec a Fr Gap Clear Hand P Move e y _ r extra _ M _).
- destruct Kind as[->| ->];vm_compute;reflexivity.
- intros q f args Name Call x p ls rt r0 z At Full En Body Flow.
destruct(Yg4 Ysz _ _ _ _ _ _ _ _(reached_root _ e)At Call)as(site&R&Here).
destruct Name as[Wr|Ext].
+exact(Writers site f args(or_introl Wr)Here x p ls rt r0 z R Full En Body Flow).
+unfold extra in Ext;rewrite !orb_true_iff in Ext;destruct Ext as[[A|C]|Z].
*apply bool_decide_spec in A;exact(Writers site f args(or_intror A)Here x p ls rt r0 z R Full En Body Flow).
*apply bool_decide_spec in C;subst f;destruct Full as(Ix&W);split.
{ exact(setup_state_charge o bs tx msg fence first ev rec a Fr Gap Hand P Move _ e site args M Here x p ls rt r0 z R Ix En Body Flow). }
pose proof(path_mapped _ _ _ _ M R)as Mx.
pose proof(proj1(proj1(proj1(proj2(proj1(proj1 Ix))))))as Ev.
destruct En as(vs&_&Look&_).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)QV1.charge_lookup Look)as ->.
destruct state_charge_writes_checked as(A&K&Fw).
pose proof(YHt(set_locals ls(dec_clock x))z ev _ _ r0(proj1 Mx)Ev A K Fw charge_cw Body)as Keep.
rewrite<-W;unfold Yl;apply Keep;intros j J Eq.
apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in J;intuition lia.
*apply bool_decide_spec in Z;subst f.
exact(reader_invocation _ e Inv(strlit "u256_is_zero")ltac:(vm_compute;reflexivity)T0 M site args Here x p ls rt r0 z R Full En Body Flow).
Qed.
End Prefix.
End Qbeb.
Module Qbec.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QuM QbcG QbdQ QbX9 Q9A Qbca QSr QbdZ QO0 QYw QbdR QXi QEF QWb QHf QbZ2 QbZ3 QSf QL7 QE5 Qas QzG QZ QT Qli Q0X QDc Qb1 Qan Qap Qcf Qbl QaG Qft QbD Qah QaE Qbo Qql QdJ QmL QQ Qba Qf2 Qac Qai Qaq QJ Qab Qaj QY QN QG QCO Qak QbST Qar Qa7 QbeU QbeZ QKv QkC QcA Qbk QbK QjM Qbea QaV Qaa QbeV Qbeb QbeT.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgeI input ctxt s0 k sys lower h pre op r ev rec kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let f0:=Yax op in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx -> (op=241 \/op=242) ->Yj h=Yj s ->evaluate(before_mark Yb8(Yh f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->Tables s ->Yz8 s ev msg bs ->(Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec) /\YgeE op h ev/\ (forall z,evaluate(before_mark Ysz(Yh f0),h)=(None,z) ->YF z ev/\Yl z ev 32=Yl h ev 32).
Proof.
intros D start main f0 Sys Handler U P Time Floor Order Op H Run Flow Before After Buffer Arena Fr Gap Stack Layout Init Safe Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
assert(Kind:f0=guestFn_op_call \/f0=guestFn_op_callcode)by(unfold f0;destruct Op as[->| ->];[now left|now right]).
pose proof(YgbO s bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h op ev rec lower D Sys Handler U P Time Floor Order Op Mh H Arena Init(proj1 Seed)Fr Stack)as Price.
pose proof(fun site args x p ls rt v z=>YgbP input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first D Sys Handler U P Time Floor Order Fr Gap)as Lookup.
assert(Ev:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact(proj1(proj1 Stack))).
pose proof(Ygav s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev rec(ev+n2w 112)%w lower kb D Sys Handler U P Time Floor Order Before After Layout Op Mh Ev H Arena Init Seed Target Fr Gap)as Accounts.
destruct Layout as(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(High32:scratchStart<=w2n(ev+n2w 32)%w).
{ pose proof(proj1 Fr)as Lo;change(scratchStart<=w2n ev)in Lo.
pose proof(proj1(proj2 Fr))as Hi;change scratchEnd with 2965299200 in Hi.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Step:forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args -> (f=strlit "get_account" ->sender_site site=true) ->forall x p ls rt v z,reached(before_mark Yb8(Yh f0))h site x ->Live ev rec a x ->QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(v,z) ->Yah v ->Live ev rec a z/\record_words x z rec/\(f<>strlit "extend_memory" ->Yl z ev 32=Yl x ev 32)).
{ intros site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good.
destruct(classic(f=strlit "extend_memory"))as[->|Ne].
{ destruct(Yg4 Yb8 _ _ _ _ _ _ _ _ Hit Visit Here)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ split;[|tauto];exact(Y8z start x z site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v(proj1 M0)Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
enough(Live ev rec a z/\record_words x z rec/\Yl z ev 32=Yl x ev 32)as(J0&J1&J2)by exact(conj J0(conj J1(fun _=>J2))).
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of" \/f=strlit "get_account" \/f=strlit "is_account_alive").
{ clear - Name Ne;destruct Name as[Name|Name];[apply Ync in Name;cbn in Name|];intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU f=true)by(destruct Fns as[->|[->|[->|[->| ->]]]];vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YJ q(strlit "ext_code_of")args' ->reached(before_mark Yb8(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\record_words y z' rec/\Yl z' ev 32=Yl y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YHd bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct(classic(f=strlit "get_account" \/f=strlit "is_account_alive"))as[Account|Other].
{ destruct(Accounts Cls Cell site f args x p ls rt val z Account Here Visit I0 Enter Body Sender)as(Lz&W&Len).
exact(conj Lz(conj W Len)). }
assert(Small:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of")by tauto.
destruct Small as[->|[->| ->]].
+assert(Key:YGQ(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ refine(YgSB op h x site args Op Mh Visit Here _).
destruct(wmark(YhS op)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(YgS1 x ev ls Fr(proj2(proj2 I0))).
exact(YgSA op h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y8Q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgS7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|exact(conj(YUN x z ev rec(proj1(proj2 Wa))Gap High)(High _ High32))].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YrG s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor0;change(scratchStart<=w2n ev)in Floor0;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(before_mark Yb8(Yh f0))h YjG en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y6b en z val(fun y=>Live ev rec a y/\record_words x y rec/\Yl y ev 32=Yl x ev 32)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E Dom B(Lu&Ru&Len);split;[exact(Data0 u y Fr Gap Cls Before After E Dom B Lu)|].
split;[intros i I|];unfold Yl;rewrite(f_equal fst E:memory y=memory u);[exact(Ru i I)|exact Len].
*intros u y Fresh(Lu&Ru&Len);split.
-- exact(YgYt s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
split;[|exact(eq_trans(Hi _ High32)Len)];exact(YrM x u y rec Ru(YUN u y ev rec(proj1(proj2(proj1(proj1 Lu))))Gap Hi)).
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YjG en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly Kp).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz Kp). }
assert(Writers:forall site f args,(Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive") ->YJ site f args -> (f=strlit "get_account" ->sender_site site=true) ->YcR(before_mark Yb8(Yh f0))h Inv site f args).
{ intros site f args Name Here Sender x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(Step site f args Name Here Sender x p ls rt v z Visit I0 Enter Body Good)as(Lz&W&_).
exact(conj Lz(YrM s x z rec Rx W)). }
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
split.
- exact(YgYO s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\YmS s x ev msg)Move h pre f0 r Kind Mh Writers InitH Run Flow).
- split.
2:{ intros z Exec.
assert(Cut:before_mark Ysz(before_mark Yb8(Yh f0))=before_mark Ysz(Yh f0))by(apply YgeG;destruct Kind as[->| ->];vm_compute;reflexivity).
rewrite<-Cut in Exec.
assert(Init32:Yl h ev 32=Yl s ev 32)by(unfold Yl;now rewrite(f_equal memory H:memory h=memory s)).
rewrite Init32.
unshelve epose proof(YgeH s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\YmS s x ev msg)Move h z f0 None Kind Mh _(conj(proj1 InitH)Init32)Exec Logic.I)as(Iz&Len).
- intros site f args Name Here x p ls rt v y At(I0&Lx)Enter Body Good.
assert(N:f<>strlit "extend_memory" /\f<>strlit "get_account" /\ (Ydz Yh4 f=true \/f=strlit "get_account" \/f=strlit "is_account_alive")).
{ destruct Name as[Name| ->];[apply Ync in Name;cbn in Name;destruct Name as[<-|[<-|[<-|[]]]]|]; (split;[discriminate|split;[discriminate|first[left;reflexivity|right;right;reflexivity]]]). }
destruct N as(Ne&Ng&F).
destruct(Step site f args F Here ltac:(tauto)x p ls rt v y At I0 Enter Body Good)as(Ly&_&L).
exact(conj Ly(eq_trans(L Ne)Lx)).
- exact(conj(proj1(proj1(proj1(proj2(proj1(proj1 Iz))))))Len). }
intros site x args p ls rt val z Path Mark Here Enter Body.
pose proof(cut_path_reaches _ _ _ _ _ Path)as At.
destruct(YfS _ _ _ _ _ Path)as(y&Exec&Eq).
destruct(Ygdq s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\YmS s x ev msg)Move h y f0 None sender_site Kind Mh(or_introl eq_refl)Writers InitH Exec Logic.I)as(Iy&_).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a y x Fr Gap Cls Before After(eq_sym Eq) (eq_trans(proj2 Mx)(eq_sym(proj2(YI _ _ _ _ Exec Mh)))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Iy)as Ix.
exact(proj2(proj2(Accounts Cls Cell site _ args x p ls rt val z(or_introl eq_refl)Here At Ix Enter Body(fun _=>Mark)))).
Qed.
End Loss.
End Qbec.
Module Qbed.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QZ QT QU Q0m QEt QFJ QCM QaC Qe0 QJ Qab Qaj QN QoD Q3c Qtc QfR Qss Qbe7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YgeJ {F} root(start s t:state 64 F)key name tail a b c d:code s=Yi ->reached root start(DecCall key One(strlit "sat_word")[Var Local name]tail)s ->FLOOKUP(locals s)name=Some(YjS a b c d) ->evaluate(DecCall key One(strlit "sat_word")[Var Local name]tail,s)=(None,t) ->exists en last,reached root start tail en/\Yx en=Yx s/\ code en=Yi/\evaluate(tail,en)=(None,last) /\ t=YcX s last key/\locals en=locals s|+ (key,ValWord(YhX a b c d)).
Proof.
intros C At V Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate Run].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|discriminate Run].
destruct(clock s=?0)eqn:Tick;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(p,_))as[[r|]u]eqn:H8;[destruct r|];try discriminate Run.
destruct(_&&_)%bool eqn:Sh;[|discriminate Run];apply Bool.andb_true_iff in Sh as[S T];apply bool_decide_spec in S,T.
destruct(evaluate(tail,_))as[r last]eqn:Rq;injection Run as<- <-.
do 2 eexists;split;[eapply reached_child;[exact At|eapply continuation_run;[exists vs;exact(conj Args(conj L Tick))|exact H8|exact S|exact T]]|].
cbn[extra.OPT_MMAP eval]in Args;rewrite V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YhN)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of H8 with evaluate(_,?st)=_=>pose proof(YdHi st u a b c d _ eq_refl H8)as Result;pose proof(@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_sat_word)ltac:(vm_compute;reflexivity)st u _ C H8)as Data end.
refine(conj Data(conj(eq_trans(evaluate_code_invariant _ _ _ _ H8)C)(conj Rq(conj eq_refl _)))).
cbn[set_var set_locals locals];now rewrite Result.
Qed.
Lemma YgeK {F} pay(s:state 64 F)vs pc ls rt off size: (pay=cc_pay \/pay=Yvi) ->Ya s(strlit "os")off ->Ya s(strlit "osz")size ->extra.OPT_MMAP(eval s)(call_args(dc_q(dc_q(dc_q(dc_q pay)))))=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(pc,(ls,rt)) ->pc=Yh guestFn_generic_call/\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply YdEH;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply YdEH;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdEG in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
injection Look as<- <- <-;split;[reflexivity|exact(conj A B)].
Qed.
Lemma YgeL {F} pay root(start u m:state 64 F)ev a b c d i j k l: (pay=cc_pay \/pay=Yvi) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->FLOOKUP(locals u)(strlit "out_start")=Some(YjS a b c d) ->FLOOKUP(locals u)(strlit "out_size")=Some(YjS i j k l) -> (YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n(theWord(Yl u ev 32))) ->exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFe u en/\Ygd0 en ev.
Proof.
intros Pay C R Run O Z Fits.
assert(Sh:Yfz1 pay)by(destruct Pay as[->| ->];[exact cc_pay_shape|exact call_pay_shape]).
destruct Sh as(E1&E2&E3&E4&E5).
rewrite E1 in R,Run;destruct(Yfz0 _ _ _ _ _ _ _ _ C R Run)as(e1&l1&R1&M1&C1&Run1& -> &Slots1).
rewrite E2 in R1,Run1;destruct(Yfz0 _ _ _ _ _ _ _ _ C1 R1 Run1)as(e2&l2&R2&M2&C2&Run2& -> &Slots2).
assert(S3:dc_q(dc_q pay)=DecCall(strlit "os")One(strlit "sat_word")[Var Local(strlit "out_start")](dc_q(dc_q(dc_q pay))))by(destruct Pay as[->| ->];reflexivity).
assert(S4:dc_q(dc_q(dc_q pay))=DecCall(strlit "osz")One(strlit "sat_word")[Var Local(strlit "out_size")](dc_q(dc_q(dc_q(dc_q pay)))))by(destruct Pay as[->| ->];reflexivity).
rewrite S3 in R2,Run2.
destruct(YgeJ _ _ _ _ _ _ _ a b c d C2 R2 ltac:(rewrite Slots2,Slots1 by discriminate;exact O)Run2)as(e3&l3&R3&M3&C3&Run3& -> &L3).
rewrite S4 in R3,Run3.
destruct(YgeJ _ _ _ _ _ _ _ i j k l C3 R3 ltac:(rewrite L3,FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Z)Run3)as(e4&l4&R4&M4&C4&Run4& -> &L4).
rewrite E5 in R4,Run4.
destruct(YdhJ _ _ _ e4 l4 Run4)as(p&ls&rt&flag&mid&Entry&Body& ->).
pose proof Entry as(vs&Args&Look&_);rewrite C4 in Look.
assert(Os:Ya e4(strlit "os")(YhX a b c d))by(unfold Ya;rewrite L4,L3,!FLOOKUP_UPDATE;reflexivity).
assert(Oz:Ya e4(strlit "osz")(YhX i j k l))by(unfold Ya;rewrite L4,FLOOKUP_UPDATE;reflexivity).
destruct(YgeK pay e4 vs p ls rt _ _ Pay Os Oz Args Look)as(-> &Off&Size).
exists(set_locals ls(dec_clock e4)),flag,mid;split;[exact(reached_child _ _ _ _ _ _ R4(called_run _ _ _ _ _ _ _ Entry))|].
split;[change(Yx e4=Yx u);rewrite M4,M3,M2,M1;reflexivity|split;[exact Body|split;[reflexivity|]]].
split.
2:{ split.
{ pose proof Entry as(vs' &Eval&L&_);rewrite C4 in L.
set(args:=call_args(dc_q(dc_q(dc_q(dc_q pay)))))in*.
assert(A3:List.nth_error args 3=Some YVL \/List.nth_error args 3=Some to_target)by(unfold args;destruct Pay as[->| ->];[right|left];reflexivity).
assert(A4:List.nth_error args 4=Some to_target)by(unfold args;destruct Pay as[->| ->];reflexivity).
destruct(Yfyy _ _ _ _ _ _ A3 A4 Eval L)as(sender&recipient&From&To&LocalTo&Case).
exists sender,recipient;split;[exact From|split;[exact To|]].
unfold Ya in LocalTo;rewrite L4,L3,!FLOOKUP_UPDATE in LocalTo;rewrite Slots2,Slots1 in LocalTo by discriminate.
split;[exact LocalTo|destruct Case as[Eq|Msg];[now left|right]].
intros msg Mm;rewrite M3,M2,M1 in M4.
unfold Yl;rewrite<-(f_equal fst M4:memory e4=memory u).
apply Msg;unfold Ya;rewrite L4,L3,!FLOOKUP_UPDATE;rewrite Slots2,Slots1 by discriminate;exact Mm. }
eexists _,_;refine(conj Off(conj Size _)).
rewrite M3,M2,M1 in M4.
change(YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n(theWord(Yl e4 ev 32))).
unfold Yl;rewrite(f_equal fst M4:memory e4=memory u);exact Fits.
}
rewrite !YfY3 by discriminate.
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Ne];[reflexivity|contradiction Ne;reflexivity].
Qed.
Definition YgeM {F}(u:state 64 F)ev:Prop:=exists a b c d i j k l,FLOOKUP(locals u)(strlit "out_start")=Some(YjS a b c d) /\ FLOOKUP(locals u)(strlit "out_size")=Some(YjS i j k l) /\ (YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n(theWord(Yl u ev 32))).
  Lemma YgeN {F} pay root(start u m:state 64 F)ev: (pay=cc_pay \/pay=Yvi) ->code u=Yi ->reached root start pay u ->evaluate(pay,u)=(None,m) ->exists en flag mid,reached root start(Yh guestFn_generic_call)en/\Yx en=Yx u/\ evaluate(Yh guestFn_generic_call,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFe u en/\ (YgeM u ev ->Ygd0 en ev).
Proof.
intros Pay C R Run;destruct(classic(YgeM u ev))as[(a&b&c&d&i&j&k&l&O&Z&Fits)|Bad].
- destruct(YgeL pay root start u m ev a b c d i j k l Pay C R Run O Z Fits)as(en&flag&mid&A&B&G&D&E&H&Fout).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun _=>Fout))))))).
- destruct(paid_run pay root start u m Pay C R Run)as(en&flag&mid&A&B&G&D&E&H).
exists en,flag,mid;exact(conj A(conj B(conj G(conj D(conj E(conj H(fun X=>False_rect _(Bad X)))))))).
Qed.
End Qbed.
Module Qbee.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbeW Qss QZ QT QakG QacG Qap QaG Qir QbeL QaM QQ QaMt QfR Qax QbeP Qaeb Qaea QaeL QJ Qab Qaj Qtc QN Qer.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YVD.
Definition YgeO cc key tail:=DecCall(strlit "x")(Comb[One;One])(strlit "extend_memory_cost2") [Var Local(strlit "in_start");Var Local(strlit "in_size");Var Local(strlit "out_start");Var Local(strlit "out_size")] (DecCall(strlit "warm")One(strlit "is_warm_address")[Var Local key](Y3S cc tail)).
Theorem YgeP {F} cc(s t:state 64 F)ev gas cur key tail rv:mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(YgeO cc key tail,s)=(Some(panSem.Return rv),t) ->exists a b c d i j k l fee delta(u last:state 64 F),FLOOKUP(locals s)(strlit "out_start")=Some(YjS a b c d) /\FLOOKUP(locals s)(strlit "out_size")=Some(YjS i j k l) /\ reached(YgeO cc key tail)s(Y3S cc tail)u/\ FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y3S cc tail,u)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCO[strlit "out_start";strlit "out_size"]s u/\ Yx u=Yx s/\ w2n fee<=w2n gas/\w2n delta<274877906944/\ (Qaeb.YXp(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n cur+w2n delta).
Proof.
intros M Fr Ev Gas Cap Cur Roof Al E;pose proof(proj1 M)as C.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&value&z&q&Args&L&Body&Tail&End).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z(reached_root(YgeO cc key tail)s)E Args L Body)as AtWarm.
cbn[extra.OPT_MMAP eval]in Args;repeat lazymatch type of Args with context[FLOOKUP(locals s)?k]=>destruct(FLOOKUP(locals s)k)as[?|]eqn:? in Args;[|discriminate Args]end;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "extend_memory_cost2")=Some([(strlit "s1",YhN);(strlit "n1",YhN);(strlit "s2",YhN);(strlit "n2",YhN)],(YcOM,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool eqn:Types in L;[injection L as<- <- <-|discriminate L].
apply Bool.andb_true_iff in Types as[_ Shapes];apply bool_decide_spec in Shapes.
repeat match goal with H:list.LIST_REL _(_::_) (_::_) |- _=>inversion H;clear H;subst end.
match goal with Off:FLOOKUP(locals s)(strlit "out_start")=Some ?v,H:snd(_,YhN)=shape_of ?v|- _=>destruct(YGR v(eq_sym H))as(a&b&c&d& ->)end.
match goal with Size:FLOOKUP(locals s)(strlit "out_size")=Some ?v,H:snd(_,YhN)=shape_of ?v|- _=>destruct(YGR v(eq_sym H))as(i&j&k&l& ->)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
destruct(YdG2 entry z value C Body)as(f&delta& -> &Limit).
pose proof(YddY entry z ev _ M Fr Ev Body)as Data.
lazymatch type of Tail with evaluate(_,?st)=_=>set(m:=st)in Tail end.
assert(X:FLOOKUP(locals m)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold m;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(args&prog&form&sh&w&warm&last&Arg&Look&Call&Region&Back).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ warm AtWarm Tail Arg Look Call)as AtAccess.
assert(Cm:code m=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)).
assert(Warm:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Cm,Warm in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>pose proof(Yd71 st warm _ Cm Call)as Dw end.
lazymatch type of Region with evaluate(_,?st)=_=>set(u:=st)in Region end.
assert(U:Yx u=Yx s)by exact(eq_trans Dw Data).
assert(Qu:FLOOKUP(locals u)(strlit "x")=Some(panSem.RStruct[ValWord f;ValWord delta]))by(unfold u;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact X).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals s);exact Ev).
assert(Gu:Yl u ev 64=panSem.Word gas)by(unfold Yl;rewrite(f_equal fst U:memory u=memory s);exact Gas).
destruct(Ygdz cc u last ev gas f delta tail rv(eq_trans(evaluate_code_invariant _ _ _ _ Call)Cm)Eu Gu Cap Qu Region)as(Fin&Paid).
assert(Slots:YCO[strlit "out_start";strlit "out_size"]s u)by(intros name[<-|[<-|[]]];unfold u,m;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(Capped:(Qaeb.YXp(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424))by(intro B;exact(proj2(Ygde entry z ev cur f delta(w2n gas)M Fr Ev Cur Roof Al Body B ltac:(lia)))).
exists a,b,c,d,i,j,k,l,f,delta,u,last;repeat first[split;[assumption|] |split;[rewrite Back;reflexivity|]].
exact(YgdY entry z ev cur a b c d i j k l f delta M Fr Ev Cur Roof Al eq_refl eq_refl Body Fin).
Qed.
End Qbee.
Module Qbef.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Import QbeW Qbee Qa2R Qss QZ QT Qap QaG Qft Qiv QaM QQ QjM Qax Qly Qac Qaeb Qaea QJ Qab Qaj Qa5 QY Qtc QN QK4 QbeR Qa1 Qa52 Qjf QCO Qer QaA.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import Ast.
Import backend_common.
Local Opaque Yi evaluate.
Local Opaque YVD.
Definition YgeQ:=match YpE 241 with|Dec _ _ _(DecCall _ _ _ _(Seq guard _))=>guard|_=>panLang.Skip end.
Definition YgeR:=match YpE 242 with|Dec _ _ _(Dec _ _ e _)=>e|_=>panLang.Const(n2w 0)end.
Definition paid_quote op:=YgeO(op=?242) (YhS op) (after_access(Yh(Yax op))).
Definition YgeS op:=if(op=?242)then Dec(strlit "to")One YgeR(paid_quote op)else DecCall(strlit "vz")One(strlit "u256_is_zero")[YKv "value"] (Seq YgeQ(paid_quote op)).
Example paid_quote_scan op:op=241 \/op=242 ->scan_message_operands 8(Yh(Yax op))= (Dec(strlit "msg")One(Yhb 112)(YgeS op),7).
Proof. intros[->| ->];reflexivity. Qed.
Lemma YgeT {F} op root(start s t:state 64 F)rv:code s=Yi ->reached root start(YgeS op)s ->evaluate(YgeS op,s)=(Some(panSem.Return rv),t) ->exists u last,reached root start(paid_quote op)u/\ evaluate(paid_quote op,u)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\Yx u=Yx s.
Proof.
intros C At Run;unfold YgeS in At,Run;destruct(op=?242).
- destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&z&Read&Body& ->).
destruct(Qly.YTk _ _ _ Read)as([w] & ->).
exists(set_var(strlit "to")(ValWord w)s),z.
exact(conj(reached_child _ _ _ _ _ _ At(dec_run _ _ _ _ s _ Read eq_refl))(conj Body(conj eq_refl eq_refl))).
- destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Body&Tail&End).
pose proof(YUR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mid At Run Args L Body)as Guard.
assert(Fn:FLOOKUP Yi(strlit "u256_is_zero")=Some([(strlit "a",Comb[One;One;One;One])],(Yh guestFn_u256_is_zero,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>pose proof(@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad)(Yh guestFn_u256_is_zero)eq_refl st mid _ C Body)as D end.
destruct(YdO _ _ _ _ _(Qiv.YPp(fun _=>false)(fun _=>False)ltac:(intros e H;discriminate H)YgeQ eq_refl)Tail)as(u&Step&Next).
exists u,last;refine(conj(reached_child _ _ _ _ _ _ Guard(seq_right_run _ _ _ _ Step))(conj Next(conj _ _))).
+rewrite End;reflexivity.
+exact(eq_trans(@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad)YgeQ eq_refl(set_var(strlit "vz")v(set_locals(locals s)mid))u _(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)Step)D).
Qed.
Theorem YgeU {F} op(s t:state 64 F)ev gas cur rv: (op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->let prog:=Yh(Yax op)in let tail:=after_access prog in exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,reached prog s(paid_quote op)at_quote/\ FLOOKUP(locals at_quote)(strlit "out_start")=Some(YjS a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(YjS i j k l) /\ reached prog s(Y3S(op=?242)tail)at_payment/\ FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y3S(op=?242)tail,at_payment)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCO[strlit "out_start";strlit "out_size"]at_quote at_payment/\ YF at_payment ev/\ Yl at_payment ev 32=panSem.Word cur/\ w2n fee<=w2n gas/\w2n delta<274877906944/\ (Qaeb.YXp(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(Ygdj 8 prog prog s s t ev rv _ 7(paid_quote_scan op Op)M Fr Ev(reached_root _ s)Run)as(v&e&Reach&Body&Eouter&Globals&Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg&z&Read&Exec&DeclEnd).
destruct(Qly.YTk _ _ _ Read)as([w] & ->).
set(msgst:=set_var(strlit "msg")(ValWord w)v)in*.
assert(Entry:reached prog s(YgeS op)msgst)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
destruct(YgeT op prog s msgst z rv(eq_trans(YlT _ _ _ _ Entry)(proj1 M))Entry Exec)as(u&fin&At&QuoteRun&Close&U).
assert(Eu:YF u ev)by(unfold YF;rewrite(f_equal snd U:globals u=globals v),Globals;exact Ev).
assert(Keep:forall i,List.In i[32;64] ->Yl u ev i=Yl s ev i).
{ intros i[<-|[<-|[]]];unfold Yl;rewrite(f_equal fst U:memory u=memory v);apply Cells;lia. }
destruct(YgeP(op=?242)u fin ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al QuoteRun)as(a&b&c&d&i&j&k&l&fee&delta&paid&last&Off&Size&Visit&Quote&Payment&Equote&Slots&Data&Fee&Delta&Capped&Extent).
assert(Lp:Yl paid ev 32=panSem.Word cur)by(unfold Yl;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YF paid ev)by(unfold YF;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yj t=Yj last)by(rewrite Eouter,DeclEnd;exact(eq_trans Close Equote)).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj(reached_trans _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent))))))))))))).
Qed.
End Qbef.
Module Qbeg.
Import Qab.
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
Import QN QT QeQ.
Import Ast.
Import QdH Qa1 Qa1S.
Import backend_common.
Import Qpy QvR.
Local Opaque Yi evaluate.
Import QZ QaG Qap Qjf Qaea Qtc Qss.
Local Opaque YVD.
Import Qa52 Qft QCO QaM.
Import QbeQ QJ ProtectedGlobal QY Qac Qa7.
Import QbeR QK4.
Definition YgeV op:=Dec(strlit "msg")One(Yhb 112) (Ygdf(YhS op)(after_access(Yh(Yax op)))).
Example scanned_to_quote op:op=244 \/op=250 ->scan_message_operands 8(Yh(Yax op))=(YgeV op,6).
Proof. intros[->| ->];reflexivity. Qed.
Theorem YgeW {F} op(s t:state 64 F)ev gas cur rv: (op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yl s ev 64=panSem.Word gas ->w2n gas<=200000000 ->Yl s ev 32=panSem.Word cur ->w2n cur<=scratchEnd ->w2n cur mod 32=0 ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->let prog:=Yh(Yax op)in let tail:=after_access prog in exists(at_quote at_payment last:state 64 F)a b c d i j k l fee delta,reached prog s(Ygdf(YhS op)tail)at_quote/\ FLOOKUP(locals at_quote)(strlit "out_start")=Some(YjS a b c d) /\FLOOKUP(locals at_quote)(strlit "out_size")=Some(YjS i j k l) /\ reached prog s(Y6P tail)at_payment/\ FLOOKUP(locals at_payment)(strlit "x")=Some(panSem.RStruct[ValWord fee;ValWord delta]) /\evaluate(Y6P tail,at_payment)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YCO[strlit "out_start";strlit "out_size"]at_quote at_payment/\ YF at_payment ev/\ Yl at_payment ev 32=panSem.Word cur/\ w2n fee+100<=w2n gas/\w2n delta<274877906944/\ (Qaeb.YXp(w2n cur/32)+w2n gas<=200000000 ->w2n cur+w2n delta<=10215424) /\ (YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n cur+w2n delta).
Proof.
intros Op M Fr Ev Gas Budget Len Roof Al Run prog tail.
destruct(Ygdj 8 prog prog s s t ev rv(YgeV op)6(scanned_to_quote op Op)M Fr Ev(reached_root _ s)Run)as(v&e&Reach&Body&Eouter&Globals&Cells).
destruct(returned_decl _ _ _ _ _ _ _ Body)as(msg&z&Read&Exec&DeclEnd).
destruct(Qly.YTk _ _ _ Read)as([w] & ->).
set(u:=set_var(strlit "msg")(ValWord w)v)in*.
assert(At:reached prog s(Ygdf(YhS op)tail)u)by(exact(reached_child _ _ _ _ _ _ Reach(dec_run _ _ _ _ v _ Read eq_refl))).
assert(Eu:YF u ev)by(unfold YF;change(FLOOKUP(globals v)(strlit "ev")=Some(ValWord ev));now rewrite Globals).
assert(Keep:forall i,List.In i[32;64] ->Yl u ev i=Yl s ev i)by(intros i[<-|[<-|[]]];apply Cells;lia).
destruct(Ygdh u z ev gas cur _ _ rv(path_mapped _ _ _ _ M At)Fr Eu(eq_trans(Keep 64 ltac:(cbn;auto))Gas)Budget(eq_trans(Keep 32 ltac:(cbn;auto))Len)Roof Al Exec)as(a&b&c&d&i&j&k&l&fee&delta&paid&last&Off&Size&Visit&Quote&Payment&Equote&Slots&Data&Fee&Delta&Capped&Extent).
assert(Lp:Yl paid ev 32=panSem.Word cur)by(unfold Yl;rewrite(f_equal fst Data:memory paid=memory u);exact(eq_trans(Keep 32 ltac:(cbn;auto))Len)).
assert(Ep:YF paid ev)by(unfold YF;rewrite(f_equal snd Data:globals paid=globals u);exact Eu).
assert(Exit:Yj t=Yj last)by(rewrite Eouter,DeclEnd;exact Equote).
exists u,paid,last,a,b,c,d,i,j,k,l,fee,delta;exact(conj At(conj Off(conj Size(conj(reached_trans _ _ _ _ _ _ At Visit)(conj Quote(conj Payment(conj Exit(conj Slots(conj Ep(conj Lp(conj Fee(conj Delta(conj Capped Extent))))))))))))).
Qed.
End Qbeg.
Module Qbeh.
Import Base Classical.
Import words alignment.
Import lemmas.
Import finite_map.
Import asm.
Import panLang.
Import panSem panProps.
Open Scope N_scope.
Import Parameters SourceSemantics.
Import string.
Import mlstring.
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import Qpy QvR.
Local Opaque Yi evaluate.
Import Qaj QZ QaG Qap Qaea.
Local Opaque YVD.
Import QCO QaM.
Import Qbl QJ Qcf ProtectedGlobal Qa7.
Import QbeR QK4 QbeT QKr Qbf.
Definition price_prefix op:=before_mark Ysz(Ygdm op).
Definition price_leaf(p:prog 64):=arithmetic_read_only(fun _=>false)p||match p with Store a e=>YwN[184]a e|_=>false end.
Definition length_at {F}(s:state 64 F)ev cur:=YF s ev/\Yl s ev 32=panSem.Word cur.
Lemma YgeX {F}(s t:state 64 F)ev cur:Yx t=Yx s ->length_at s ev cur ->length_at t ev cur.
Proof. unfold length_at,YF,Yl;intros E;rewrite(f_equal fst E:memory t=memory s),(f_equal snd E:globals t=globals s);auto. Qed.
End Qbeh.
Module Qbei.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy Qbef QbeY Qss QZ QT Qag Qi9 Qcu Qap Qbl QaG Qft QbD QQ Qac QbeT Qbeh QJ Qab Qbv QbeS Qa5 QY Qtc QN Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Lemma YgeY {F} op(s t:state 64 F)ev rv: (op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->Yad s ev ->YZ s ->YeD s ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) -> (forall z,evaluate(before_mark Ysz(Yh(Yax op)),s)=(None,z) ->YF z ev/\Yl z ev 32=Yl s ev 32) ->exists next last a b c d i j k l,reached(Yh(Yax op))s(Y9p op)next/\ evaluate(Y9p op,next)=(Some(panSem.Return rv),last) /\ Yj t=Yj last/\YF next ev/\ FLOOKUP(locals next)(strlit "out_start")=Some(YjS a b c d) /\ FLOOKUP(locals next)(strlit "out_size")=Some(YjS i j k l) /\ (YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n(theWord(Yl next ev 32))).
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch.
destruct(Ywc s ev Buf Arena(Range ev Ev))as(Len&Gas&Cap&Al&Roof).
set(cur:=load_table(memory s)ev 32)in*.
set(gas:=load_table(memory s)ev 64)in*.
destruct(YgeU op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(q&paid&endc&a&b&c&d&i&j&k&l&fee&delta&At&Off&Size&Pay&X&Body&OuterExit&Args&Ep&Lp&Fee&Limit&Capped&Fits).
destruct(Yge6 op paid endc rv fee delta Op(eq_trans(YlT _ _ _ _ Pay)(proj1 M))X Body)as(site&en&closed&next&last&result&Site&Slots&Visit&Arg&Expand&After&Data&Loc&Tail&InnerExit&Snapshot).
pose proof(reached_trans _ _ _ _ _ _ Pay Visit)as Reach.
destruct(Yge7 op s site _ Op(proj1 M) (reached_trans _ _ _ _ _ _ Pay Site)eq_refl)as(z&Cut&Before).
pose proof(eq_trans Before Snapshot)as View.
destruct(Watch z Cut)as(A&Cell).
destruct(YgeX z en ev cur(eq_sym View)(conj A(eq_trans Cell Len)))as(Active&L).
assert(Length:Yl next ev 32=panSem.Word(cur+delta)%w).
{ unfold Yl;rewrite(f_equal fst Data:memory next=memory closed).
exact(Ygdk en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active L Arg Expand). }
assert(Enext:YF next ev).
{ unfold YF;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yao _ _(proj1 active_writer_table)(Ydm,en) (eq_trans(YlT _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(YjS a b c d)).
{ rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(YjS i j k l)).
{ rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size. }
pose proof(reached_trans _ _ _ _ _ _ Pay After)as Later.
exists next,last,a,b,c,d,i,j,k,l.
refine(conj Later(conj Tail(conj(eq_trans OuterExit InnerExit)(conj Enext(conj O0(conj Z0 _)))))).
rewrite Length;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End Qbei.
Module Qbej.
Import string.
Import Base Classical.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QJ QaM Qav QN QT QWx.
Import words.
Import QbeT Qbl QbST Qcf Qft.
Local Opaque evaluate Yi guestAst.
Import QbeX QbeY Qbed QzG Qawh QaG Qab.
Import Qbei QQ Qap QbD Qar BBCopy QZ.
Open Scope N_scope.
Import ListNotations.
Definition YgeZ:=Eval vm_compute in grow_bad Yb8[]20.
Definition Ygea f:=negb(Ydz YgeZ f).
Example funds_closed:forallb(YaD Yb8 Ygea)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygeb {F} mark keys p target q(s u:state 64 F):caller_path mark q u p s ->prefix_target mark keys p=Some target ->q=target.
Proof.
intros Path;induction Path.
{ destruct q;cbn[prefix_target];rewrite H;congruence. }
all:cbn[prefix_target];rewrite H.
all:match goal with|-context[if ?c then _ else _]=>destruct c;try discriminate;auto end.
Qed.
Lemma Ygec {F} op(h next last u:state 64 F)target rv: (op=241 \/op=242) ->code h=Yi ->reached(Yh(Yax op))h(Y9p op)next ->evaluate(Y9p op,next)=(Some(panSem.Return rv),last) ->caller_path Yb8 target u(Yh(Yax op))h ->YCO[strlit "out_start";strlit "out_size"]next u/\ caller_path Yb8 target u(Y9p op)next.
Proof.
intros Op C R Run Path.
set(keys:=[strlit "out_start";strlit "out_size"]).
assert(Check:checked_sequence_spine Yb8 Ygea(Yh(Yax op))=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Cut:exists q,prefix_target Yb8[] (Yh(Yax op))=Some q/\ prefix_target Yb8 keys(Y9p op)=Some q)by(destruct Op as[->| ->];eexists;split;reflexivity).
destruct Cut as(q&A&B).
pose proof(Ygeb _ _ _ _ _ _ _ Path A)as ->.
destruct(Yhh _ _ _ _ B _ _ _ _ _ R Run)as(x&z&P&At&Slots&E).
assert(Mark:Yb8 q=true)by(clear - P;induction P;auto).
pose proof(sequence_spine_path _ _ funds_closed _ Check h x q C At Mark)as P0.
rewrite(Y2P _ _ _ _ _ _ Path P0);auto.
Qed.
Lemma Yged {F} op(s t u:state 64 F)ev rv target: (op=241 \/op=242) ->mapped s ->YH ev ->YF s ev ->Yad s ev ->YZ s ->YeD s ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) -> (forall z,evaluate(before_mark Ysz(Yh(Yax op)),s)=(None,z) ->YF z ev/\Yl z ev 32=Yl s ev 32) ->caller_path Yb8 target u(Yh(Yax op))s -> (forall next,reached(Yh(Yax op))s(Y9p op)next ->YF next ev ->caller_path Yb8 target u(Y9p op)next ->Yl u ev 32=Yl next ev 32) ->YgeM u ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run Watch Path After.
destruct(YgeY op s t ev rv Op M Fr Ev Buf Arena Range Run Watch)as(next&last&a&b&c&d&i&j&k&l&Reach&Tail&Exit&Active&Off&Size&Fits).
destruct(Ygec op s next last u target rv Op(proj1 M)Reach Tail Path)as(Slots&At).
exists a,b,c,d,i,j,k,l;rewrite(After next Reach Active At).
rewrite(Slots(strlit "out_start")ltac:(cbn;auto)),(Slots(strlit "out_size")ltac:(cbn;auto));auto.
Qed.
End Qbej.
Module Qbek.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbcG QbdQ QbX9 Q9A Qbca QSr QbdZ QO0 QbdR QEF QWb QHf QbZ2 QbZ3 QSf QL7 Qas QZ QT Qli Qb1 Qap Qcf Qbl QbD QaE Qbo Qql QdJ QmL QQ Qac Qaq QJ Qab Qaj QN QG QCO Qar Qa7 QBv Q6b QbdE QtB QjM QbFW Qfx QBV QbcT QaM QWA QcA QbeC.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition early:=before_mark account_mark(creation_prefix false).
Definition Ygee f:=(YsO f&&negb(Ydz Yh4 f)) ||YfYX f||bool_decide(f=strlit "extend_memory").
Lemma early_checked:Yjk Yns(effect_function Ygee 5)early=true.
Proof. vm_compute;reflexivity. Qed.
Lemma Ygef(start h pre:S)r ev rec:code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->mapped h ->Yj h=Yj s ->evaluate(early,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\record_words s pre rec.
Proof.
intros M0 Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Init Seed.
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q key0 Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q key0 Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
set(Inv:=fun x=>Live ev rec a x/\record_words s x rec).
assert(InitH:Inv h).
{ split.
2:{ intros i _;unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun key0 _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init). }
refine(YgYM s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\YmS s x ev msg)Move h pre _ _(fun _=>false)_ r early_checked _ Mh _ _ InitH Run Flow).
- intros f B;unfold Ygee in B;rewrite !orb_true_iff in B.
destruct B as[[Core|Rd]|Ex].
+left;apply andb_true_iff in Core;exact(proj1 Core).
+right;left;unfold YfYX in Rd;rewrite !orb_true_iff in Rd.
destruct Rd as[[C|C]|C];apply bool_decide_spec in C;subst f;vm_compute;reflexivity.
+apply bool_decide_spec in Ex;subst f;left;reflexivity.
- intros site f args B[W|W]Here x p ls rt v z Visit(I0&Rx)Enter Body Good;[|discriminate W].
assert(Ex:f=strlit "extend_memory").
{ unfold Ygee in B;rewrite W in B;cbn[negb]in B;rewrite andb_false_r,orb_false_l in B.
apply orb_true_iff in B as[R|R];[|now apply bool_decide_spec in R].
unfold YfYX in R;rewrite !orb_true_iff in R.
destruct R as[[C|C]|C];apply bool_decide_spec in C;subst f;discriminate W. }
subst f.
destruct(Yg4 account_mark _ _ _ _ _ _ _ _(reached_root(creation_prefix false)h)Visit Here)as(local&Reach&Call).
{ destruct(Yg4 YjM _ _ _ _ _ _ _ _ Hit Reach Call)as(site' &Root&Hc).
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
destruct I0 as((Wa0&Lx&Tx&Saved) &Bf&Ga);pose proof(conj Wa0 Lx)as J;split.
2:{ apply(YrM s x z rec Rx);exact(Y8z start x z site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good). }
split.
- destruct(Y0O start x z s ev rec bs pl rows n bo arr tx log buf address msg fence first lo a site' args p ls rt v M0 Root Hc Mx Fr Gap Cls Bf Ga Enter Body Good Before After(proj2(proj2 J))(conj(proj1 J)(proj1(proj2 J))))as(Links&Wa&Da).
refine(conj Wa(conj(conj Da Links)_)).
destruct(Y8m _ _ _ _ _ _ _ _ _ _ _ _ start x z ev rec site' args p ls rt v M0 Root Hc Mx Fr Gap(proj1(proj2 Wa0))Bf Ga Enter Body Good Tx)as(Low&High&TableZ).
exact(conj TableZ(YrG s x z ev msg Saved(conj Low High))).
- exact(proj2(YHO start x z x site' ev rec args p ls rt v M0 Root Hc Mx Fr Gap(conj(conj(proj1(proj2(proj1 J)))(fun _ _=>eq_refl))(conj Bf Ga))Enter Body Good)). }
- intros q Sp Off;congruence.
Qed.
Lemma Ygeg(start h x:S)ev rec site args:code start=Yi ->reached QG.entry_call start(Yh guestFn_op_create)h ->mapped h ->Yj h=Yj s ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->reached(creation_prefix false)h site x ->YJ site(strlit "get_account")args ->Yl x ev 112=Yl s ev 112.
Proof.
intros Cs R M E B A Buf Ga Fr Gap Stack Init Seed At Here.
assert(Site:account_mark site=true)by(destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[->_];reflexivity).
pose proof(binding_spine_path account_mark YgYT YQl _(proj1 YgYU)h x site(proj1 M)At Site)as Path.
destruct(YfS _ _ _ _ _ Path)as(t&Run&Same).
pose proof(Ygef start h t None ev rec Cs R M E Run Logic.I B A Buf Ga Fr Gap Stack Init Seed)as((((_&_&_&Slot) &_) &_) &_).
unfold Yl;rewrite<-(f_equal fst Same:memory t=memory x);exact Slot.
Qed.
End Loss.
End Qbek.
Module Qbel.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbdK QEb QbX9 Q9A Qbca QO0 QEF QbcS QSf QE5 Qas QT QU Qli Qan Qap Qah QmG QaE Qf8 Qfp QQ Qba Qac Qai Qaq QJ Qab QY QN QG Qak QZ QbeC QBv Q6b.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygeh input ctxt s0 k sys h ev rec lower kb a:let f0:=guestFn_op_create in evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped h ->Yj h=Yj s ->Ylc bs pl rows n bo arr tx log buf msg fence first s ->Yz8 s ev msg bs ->YH ev ->w2n rec+104<=w2n ev ->Ye0 ev rec a ->forall site args x p ls rt val z,YJ site(strlit "get_account")args ->reached(creation_prefix false)h site x ->Live ev rec a x ->Yl x ev 112=Yl s ev 112 ->QJ.entry_call x(strlit "get_account")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) ->Live ev rec a z/\record_words x z rec/\Yl z ev 32=Yl x ev 32.
Proof.
intros f0 D start main Sys Handler U P Time Floor Order Before After Layout Mh E Tables Loc Fr Gap Clear site args x p ls rt val z Here At LiveX Keep Enter Run.
assert(Key:exists addr,Ya(set_locals ls(dec_clock x))(strlit "addr")addr/\Ycv bs addr).
{ pose proof(proj2(proj1(proj1 LiveX)))as Cell.
refine(YgdK h x ev bs site args p ls rt Mh(proj1(proj1(proj1 Cell)))At Here Enter _ _).
2:{ unfold Yl;rewrite(f_equal memory E:memory h=memory s);exact Keep. }
exact(YgMf s h x ev bs pl rows n bo arr tx log buf msg fence first Fr E Tables Loc(proj2(proj2(proj2(proj1 LiveX))))). }
destruct Key as(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 YjM _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_get_account)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x en Fr Gap Clear Before After eq_refl eq_refl eq_refl LiveX)as Le.
assert(KeyArg:Yet en bs tx target).
{
destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(Yp0 en bs pl rows n bo arr tx log builder msg fence first target(proj1 Ix)Low).
}
split.
+exact(YgSS input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
+exact(Ygao input ctxt s0 k sys en z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo target D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Run).
Qed.
End Loss.
End Qbel.
Module Qbem.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcG QbdQ QbX9 Q9A Qbca QSr QbdZ QO0 QbdR QEF QWb QHf QbZ2 QSf QL7 QE5 Qas QT Qb1 Qan Qap QbD Qah QaE Qbo QmL QQ Qba Qf2 Qac Qai QJ Qab QY QN QG QCO Qar Qa7 QBv Qbek Qbel Qbda Qfp QdX QCm.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygei input ctxt s0 k sys lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yj h=Yj s ->evaluate(QbdE.creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ye0 ev rec watch ->Yfq ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yz8 s ev msg bs ->YgbQ s bs pl rows n bo arr tx log buf address msg fence first lo h early second ev rec watch ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros D start main Sys Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target Fresh.
pose proof(reached_trans _ _ _ _ _ _ Sys Handler)as Hit.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Hit)as Mh.
refine(YgbS s bs pl rows n bo arr tx log buf address msg fence first lo start h pre early second r ev rec watch(proj1 M0)Hit Mh H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Init Seed Fresh _).
intros site f args Name Here x p ls rt v z Visit I0 Enter Body Good.
destruct Name as[-> ->].
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(Ygeg s bs pl rows n bo arr tx log buf address msg fence first lo start h x ev rec site args(proj1 M0)Hit Mh H Before After Buffer Arena Fr Gap Stack Init Seed Visit Here)as Keep.
destruct(Ygeh s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h ev rec lower kb watch D Sys Handler U P Time Floor Order Before After Layout Mh H Seed Target Fr Gap Cls site args x p ls rt val z Here Visit I0 Keep Enter Body)as(Lz&W&_).
exact(conj Lz W).
Qed.
End Loss.
End Qbem.
Module Qben.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbdc Qbdi Qbdh Qbem QBv Qbdb QbX9 Q9A QO0 QEF QbZ2 QSf QE5 Qas QT Qag Qaw Qb1 Qan QaF Qap QbD Qah QaE QbFL QcB Qbo QmL QQ Qba Qac Qai QJ Qab QY QmQ QN QG Qar Qfp QdX QCm.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygej input ctxt s0 k sys d lower h pre early second r ev rec kb watch:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->Yj h=Yj s ->evaluate(QbdE.creation_cut early second,h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->Yad s ev ->YZ s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->Ye0 ev rec watch ->Yfq ev rec watch ->cellP s ev rec watch(memory s watch) ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->Tables s ->Yz8 s ev msg bs ->Live ev rec watch pre/\record_words s pre rec.
Proof.
intros D start main Sys Dispatch Handler U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as At.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Md.
pose proof(path_mapped _ _ _ _ Md Handler)as Mh.
refine(Ygei s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre early second r ev rec kb watch D Sys(reached_trans _ _ _ _ _ _ Dispatch Handler)U P Time Floor Order H Run Flow Before After Buffer Arena Fr Gap Stack Cls Hand Cell Layout Init Seed Target _).
refine(YgbV s bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch(proj1(proj2(proj2 Cls)))Fr Gap Floor Before After start kb Layout h early second Mh _).
refine(YgbY s h bs pl rows n bo arr tx log buf address msg fence first lo ev rec watch second Mh _ Floor Ygbx Ygbz).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start d Yz M0 Base ltac:(vm_compute;reflexivity)At)as Scratch.
destruct(proj1(Bool.andb_true_iff _ _)checked_scratch_keys)as(Cs&Cp).
pose proof(proj2(Yaf _ _ Cs Yz d _ h(proj1 Md)eq_refl Handler))as A.
pose proof(proj2(Yaf _ _ Cp Yz d _ h(proj1 Md)eq_refl Handler))as B.
unfold Yb5;rewrite A,B;exact Scratch.
Qed.
End Loss.
End Qben.
Module Qbeo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import panSem.
Import HostMemory.
Import Parameters.
Import QbcF QbZ QI8 Qbc7 Qbdr Qbe6 Qb2 QZ QfB QbJ QaQ Qbu Qbv QBa.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Section Push.
Context(bs tx msg fence first ev rec:word 64)(tail:list(word 64*word 64)).
Definition Ygek(x:S):Prop:=forall t child next,YaC t child next((ev,rec)::tail) ->YCU x t ev rec ->Ycb x t bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl t msg i=Yl x msg i) ->holds(suspended_output ev next)(memory t) ->Yqz bs tx msg fence first t.
Lemma Ygel(s x:S):Ygek s ->YCU s x ev rec ->Ycb s x bs tx msg fence first -> (forall i,List.In i[32;152;160] ->Yl x msg i=Yl s msg i) ->Ygek x.
Proof.
intros Save Up Pres Msg t child next Ct Up' Pres' Msg' Out.
exact(Save t child next Ct(Ygcx s x t ev rec Up Up') (Yfr s x t _ _ _ _ _ Pres Pres') (fun i I=>eq_trans(Msg' i I)(Msg i I))Out).
Qed.
Lemma Ygem s root stack:YaC s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->YzI s tail ->Ybi s ev msg ->YcG s ev rec ->Ykl s bs tx msg fence first ev ->YEu bs tx msg fence first s ->Ygek s.
Proof.
intros C N Full Links Packet Log(Loc&_&Saved&_)t child next Ct Up Pres Msg Out.
pose proof Up as(Hi&Keep&_&Slots).
destruct(YaK _ _ _ N)as((Fr&Gap&_) &_).
refine(YgcL s t ev rec tail root stack child next bs tx msg fence first C Ct N Full Up Pres Msg _ _ Saved).
- refine(conj _(conj Out(YgcK s t ev rec bs tx msg fence first Up Fr Packet Pres Log))).
unfold Ybi,load_table in Links|- *;unfold Yl in Slots,Msg.
rewrite !Slots by(cbn;tauto);rewrite !Msg by(cbn;tauto);exact Links.
- destruct(Loc ev(proj1 C))as(pm&addr&Ptr&Field&Key&Place).
exists pm,addr;refine(conj(eq_trans(Slots 112 ltac:(cbn;tauto))Ptr)(conj _(conj Key Place))).
destruct Place as[->|High];[exact(eq_trans(Msg 32(or_introl eq_refl))Field)|].
unfold Yl;rewrite Hi by lia;exact Field.
Qed.
End Push.
End Qbeo.
Module Qbep.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlu Qbe9 QbX7 QbcF Qp2 QoZ Q18 QbeJ QmB Qbec QbeH QbX9 Q9A Qbca QbeI QO0 QbeG QbZA Q7X QE5 QbWs Qbe6 QqS QcE Qas QZ QT Qb1 Qan QaF FrameIterationWork Qap QbJ QaG Qah Qzs QaE QoL Qbo QmL QQ Qbu Qac Qai QJ Qab QY QN QG Qaz Qae QdB Qar.
Import Qc5 BBCopy QaM.
Import QEF Qben QBv QbcG QCm Qfp QdX Qa7 Qaa QCi QbZ Qbeo Qbdr.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygen(s h pre:S)second:Prop:=exists ev rec,YH ev/\w2n rec+104<=w2n ev/\ YaE s ev rec/\YaE pre ev rec/\ Yl pre ev 112=Yl s ev 112/\Yfz s pre bs tx msg fence first/\ YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\ YEu bs tx msg fence first pre/\ (QbX7.current_key h pre ev bs/\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\Yqc pre ev rec/\ (exists tail root stack,YaC pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ (exists hp,Yn pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\Ylc bs pl rows n bo arr tx log buf msg fence first pre/\ YCU s pre ev rec/\ (forall i,List.In i[32;152;160] ->Yl pre msg i=Yl s msg i) /\ Ygek bs tx msg fence first ev rec tail s)) /\ YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre/\ (forall prior,evaluate(QbdE.creation_cut true second,h)=(None,prior) ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w prior) /\ (forall post,YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->record_words pre post rec -> (forall i,i=168 \/i=176 ->Yl post ev i=Yl pre ev i) ->YEu bs tx msg fence first post) /\ (forall post z,YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w post ->record_words pre post rec -> (forall i,i=168 \/i=176 ->Yl post ev i=Yl pre ev i) ->YaE z ev rec -> (forall q,w2n rec<=w2n q ->memory z q=memory post q) ->You post z bs tx msg fence first ->YEu bs tx msg fence first z) /\ (forall t,Ygcy pre t bs tx msg fence first ->YEu bs tx msg fence first t).
Definition creation_setup(s:S):Prop:=forall d second h pre r,reached YR s Yz d ->Yj d=Yj s ->reached Yz d(Yh(if second:bool then guestFn_op_create2 else guestFn_op_create))h ->Yj h=Yj s ->evaluate(creation_prefix second,h)=(r,pre) ->YaX r ->Ygen s h pre second.
Lemma Ygeo input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->YEu bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->creation_setup(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs d second h pre r LocalSite Frame LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YZs start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(Yj6 start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(YfT input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):QmL.Ykw(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):Ylc bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Every:forall rec' watch,w2n rec'+104<=w2n ev ->Ye0 ev rec' watch ->Yfq ev rec' watch ->cellP(dec_clock x)ev rec' watch(memory(dec_clock x)watch) ->YfN(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo ev rec' watch pre/\ QEF.record_words(dec_clock x)pre rec').
{ intros rec' watch Gap' Cls Hand Cell.
exact(Ygej(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d lower h pre false second r ev rec' kb watch D Sys Dispatch LocalHit U P Time Sponge Order H Exec Flow Before After Buf Arena Fr Gap' (proj1 Cell)Cls Hand Cell LayoutTick Init Seed Target). }
destruct(YkK(dec_clock x)ev rec 112 Fr Gap(proj1 Xs)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Ye0 ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
pose proof(Every rec _ Gap Cls Hand Cell)as(LivePre&Keep).
pose proof LivePre as(((Pres&Stack&_&Slot) & (Data&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_).
assert(Ok:YFi(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ split;[|exact Data].
intros rec' watch _ Gap' Cls' Hand' Cell';exact(proj1(proj1(proj1(Every rec' watch Gap' Cls' Hand' Cell')))). }
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Ygcw(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YZp(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgXi(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y6o _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y8J pre bs pl rows n bo arr tx log buf address msg fence first lo L(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exact(YgMf(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)). }
split;[exact(YVY _ _ _ _ Up(YRT _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
- exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Ygd7(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1.
refine(conj Hp1(conj _(conj _(conj Hi1(conj(conj IxPre(conj OrderPre Marks)) (conj Up(conj Handles _)))))));[lia|lia|].
exact(Ygem bs tx msg fence first ev rec tail(dec_clock x)root stack(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Yta x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev))Old). }
split;[exact LivePre|].
split.
{ intros prior Run.
exact(proj1(Ygej(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d lower h prior true second None ev rec kb(ev+n2w 112)%w D Sys Dispatch LocalHit U P Time Sponge Order H Run I Before After Buf Arena Fr Gap(proj1 Xs)Cls Hand Cell LayoutTick Init Seed Target)). }
split.
{ intros post(((Reg&St&_&Field) & (_&ap&bp&Link) & (_&_&PostMarks) &MsgPost&HighPost) &_)RecPost Fields.
refine(YgXi(dec_clock x)post ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 St)_(Y6o _ _ _ _ _ _ _ Reg)_ _ Field(fun _=>PostMarks)Old).
- intros q([(i&Small& ->)|Above] &Ne);[|exact(HighPost q Above)].
exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))).
- intros i J;destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YZp pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;exact(eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia))). }
split.
{ intros post z(((Reg&St&_&Field) & (_&ap&bp&Link) & (_&_&PostMarks) &MsgPost&HighPost) &_)RecPost Fields Sz HiZ(KeepZ&MsgZ&MarksZ).
refine(YgXi(dec_clock x)z ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Sz)_(Yfr _ _ _ _ _ _ _ _(Y6o _ _ _ _ _ _ _ Reg)KeepZ)_ _ _(fun _=>MarksZ)Old).
- intros q([(i&Small& ->)|Above] &Ne).
+refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+exact(eq_trans(HiZ q ltac:(lia))(HighPost q Above)).
- intros i J;refine(eq_trans(MsgZ i J)_);destruct J as[<-|J];[exact MsgPost|].
refine(eq_trans(YZp pre post ev msg(proj2(proj2 New)) (proj2(proj2 Link))Fields i ltac:(cbn in J;lia)) (Handles i(or_intror J))).
- intros i J;refine(eq_trans(HiZ _ _) (eq_trans(RecPost i ltac:(lia))(Keep i ltac:(lia)))).
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- refine(eq_trans(HiZ _ _)Field).
rewrite Yq by(pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);lia. }
intro t.
exact(Ygcz(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Yta x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev)) (proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbep.
Module Qbeq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QCm QHf QbZ1 QbZ7 QcA QzG Qji QT QU QaF Qbl Qft QFJ QCM QbFU QRF QaM QQ Qbc Qay QJ Qab Qaj Qgz QN Qao QSe.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygep(f:decl 64) (h t:S)r(ev:word 64) (Fail:S->Prop):Prop:=exists target pre u last,prefix_target Yb8[] (Yh f)=Some target/\ evaluate(before_mark Yb8(Yh f),h)=(None,pre) /\ Yx pre=Yx u/\ caller_path Yb8 target u(Yh f)h/\ reached(Yh f)h target u/\evaluate(target,u)=(r,last) /\ Yj t=Yj last/\ (Fail pre \/ ~Ytp pre t ev).
Lemma Ygeq(h t:S)f r ev(Fail:S->Prop): (f=guestFn_op_call \/f=guestFn_op_callcode) -> (exists v,r=Some(panSem.Return v)) \/ (exists exn,r=Some(Exception(strlit "EvmErr")exn)) ->evaluate(Yh f,h)=(r,t) -> (forall pre,Ytp pre t ev ->Fail pre) -> (exists exn,evaluate(before_mark Yb8(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/Ygep f h t r ev Fail.
Proof.
intros Kind Shape Run Lost.
assert(C:exists target,prefix_target Yb8[] (Yh f)=Some target).
{ destruct Kind as[->| ->];[exists YLX;exact(proj1 Y41)|exists YL0;exact(proj1 cc_cut)]. }
destruct C as(target&Cut).
enough((exists exn,evaluate(before_mark Yb8(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t)) \/exists u last,caller_path Yb8 target u(Yh f)h/\reached(Yh f)h target u/\evaluate(target,u)=(r,last))as[(ex&Early)|(u&last&Path&Site&Bind)].
- left;exists ex;exact(conj Early(Lost t(Y2e t ev))).
- right;destruct(Ykq _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfS _ _ _ _ _ Path)as(pre&Exec&Data).
exists target,pre,u,last;refine(conj Cut(conj Exec(conj Data(conj Path(conj Site(conj Bind(conj Exit _))))))).
destruct(classic(Ytp pre t ev));[left;now apply Lost|now right].
- destruct Shape as[(v& ->)|(ex& ->)].
+destruct(Yhh _ _ _ _ Cut _ _ _ _ _(reached_root _ h)Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
+destruct(YDG _ _ _ Cut _ _ _ _ _ _(reached_root _ h)Run)as[Early|Tail];[left;now exists ex|now right].
Qed.
Lemma Yger(s u y:S)op j ev(Fail:S->Prop): (op=241 \/op=242) ->mapped s ->eval s Yar=Some(ValWord(n2w op)) ->evaluate(Yz,s)=(None,u) ->source_work YA Yz s=Some j ->Yj y=Yj u -> (forall pre,Ytp pre y ev ->Fail pre) -> (forall pre t z v exn,Ytp pre t ev ->mapped t ->Yj z=Yj t ->FLOOKUP(locals z)(strlit "err")=Some exn ->evaluate(Yxl,z)=(None,v) ->Yj y=Yj v ->Fail pre) ->let f:=Yax op in exists h t r,reached Yz s(Yh f)h/\Yj h=Yj s/\ evaluate(Yh f,h)=(r,t) /\ ((exists val,r=Some(panSem.Return val) /\Yj y=Yj t) \/ (exists exn z,r=Some(Exception(strlit "EvmErr")exn) /\Yj z=Yj t/\ FLOOKUP(locals z)(strlit "err")=Some exn/\evaluate(Yxl,z)=(None,u))) /\ ((exists exn,evaluate(before_mark Yb8(Yh f),h)=(Some(Exception(strlit "EvmErr")exn),t) /\Fail t) \/Ygep f h t r ev Fail).
Proof.
intros Op M Fetch Call W End Loss Caught f.
assert(Kind:f=guestFn_op_call \/f=guestFn_op_callcode)by(unfold f;destruct Op as[->| ->];[now left|now right]).
assert(Four:op=241 \/op=242 \/op=244 \/op=250)by tauto.
pose proof(Yjn _ s s u(n2w op)(proj1 M)(reached_root _ _)Fetch Call)as DL.
assert(Hop:Ya(Ya2 s(n2w op))(strlit "op")(n2w op)).
{ unfold Ya,Ya2;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _)as[_|Nq];[reflexivity|contradiction Nq;reflexivity]. }
assert(Cen:code(Ya2 s(n2w op))=Yi)by exact(proj1 M).
destruct(YhL s u _ j(proj1 M)Fetch Call W)as(z&jj&J& [(rv&Run& -> &_)|(exn&hh&Run&Handler&HH&_)]).
- destruct(YfYN _ s _ z op rv Four Cen Hop DL Run)as(h&t&value&AtH&En&HRun&HEnd).
assert(F:Yj y=Yj t)by(rewrite End;exact HEnd).
exists h,t,(Some(panSem.Return value));refine(conj AtH(conj En(conj HRun(conj(or_introl(ex_intro _ value(conj eq_refl F)))_)))).
refine(Ygeq h t f _ ev Fail Kind(or_introl(ex_intro _ value eq_refl))HRun _).
intros pre Tail;apply Loss;intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
destruct(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as(C&Path).
exact(conj(watch_frame o t y _ _ _ _ _ _ _ _ F C)(refund_trans _ _ _ Path(YEd _ _ F))).
- destruct(YfYO _ s _ z op exn Four Cen Hop DL Run)as(h&t&AtH&En&HRun&HEnd).
exists h,t,(Some(Exception(strlit "EvmErr")exn));refine(conj AtH(conj En(conj HRun(conj _ _)))).
+right;exists exn,(set_var(strlit "err")exn(set_locals(locals s)z));exact(conj eq_refl(conj HEnd(conj eq_refl Handler))).
+refine(Ygeq h t f _ ev Fail Kind(or_intror(ex_intro _ exn eq_refl))HRun _).
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite En;exact M).
intros pre Rt;exact(Caught pre t(set_var(strlit "err")exn(set_locals(locals s)z))u exn Rt(YI _ _ _ _ HRun Mh)HEnd eq_refl Handler End).
Qed.
End Qbeq.
Module Qber.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qfa Q7y QCm QMm QHf QbZ1 Qgu QT QpT QU Qap Qbk QGj Q7k Qfp QCw QFJ QCM Qbo QbOP QQ Qfx Qac QaC QaZ QJ Qab Qaj Qmx QN QaA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Definition clear_empty:prog 64:=panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)].
Definition Yges(p:prog 64):=Seq Yfxy(Dec(strlit "empty")One(Var Global(strlit "evm_empty"))(Seq clear_empty p)).
Example funds_reject_shape:YAh=Yges(Seq cr_s1 cr_s2) /\YCZ=Yges(Seq cr_s1(Seq cr_s2 cr_if)).
Proof. split;reflexivity. Qed.
Section Rejection.
Context {F:Type}(h initial:state 64 F)(bs tx msg fence first ev rec a:word 64).
Local Abbreviation W:=(fun x=>Ylt h x bs tx msg fence first ev rec a/\refund_path initial x).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev)(Clear:Ye0 ev rec a) (Away:forall i,List.In i Ykg ->a<>(ev+n2w i)%w).
Lemma Yget(x z:state 64 F):mapped x ->W x ->evaluate(clear_empty,x)=(None,z) ->W z.
Proof.
intros Mx Q Run.
pose proof(proj1(proj2(proj1 Q)))as Sx.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:QaA.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbP _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9C entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(YgRM h initial bs tx msg fence first ev rec a Fr Gap Away x(set_locals(locals x)u)G D B _ Q).
intros addr Free;apply Keep;intros i In;apply Free;cbn[Ykg List.In]in*;tauto.
Qed.
Lemma Ygeu p(s t:state 64 F)r:Yeo(effect_function YcN 1)p=true ->mapped s ->W s ->evaluate(p,s)=(r,t) ->YaX r ->W t.
Proof.
intros C M(Q&Path)Run Flow.
split;[exact(watch_stack p h s t ev rec 1 r bs tx msg fence first a C M Fr Gap Clear Run Flow Q)|].
exact(refund_trans initial s t Path(refund_stack p s t ev rec 1 r C M Fr(proj1(proj1(proj2 Q)))Run Flow)).
Qed.
Lemma Ygev(s t:state 64 F)p: (p=YAh \/p=YCZ) ->mapped s ->W s ->evaluate(p,s)=(None,t) ->W t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=Yges(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold Yges in Run.
destruct(Ya5 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(Ygeu Yfxy s m1 None Ck M Q Push Logic.I)as Q1.
pose proof(YI _ _ _ _ Push M)as M1.
destruct(Yd3 _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya5 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Yget d m2 M1(watch_move h initial bs tx msg fence first ev rec a m1 d eq_refl Q1)Rc)as Q2.
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya5 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgRN h initial bs tx msg fence first ev rec a Fr Gap Away m2 m3 _ _ W1 Q2 St1)as Q3.
refine(watch_move h initial bs tx msg fence first ev rec a u(YcX m1 u(strlit "empty"))eq_refl _).
destruct End as[->| ->].
- rewrite S2 in Rest2;exact(YgRN h initial bs tx msg fence first ev rec a Fr Gap Away m3 u _ _ W2 Q3 Rest2).
- destruct(Ya5 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S2 in St2.
pose proof(YgRN h initial bs tx msg fence first ev rec a Fr Gap Away m3 m4 _ _ W2 Q3 St2)as Q4.
exact(YgRO h initial bs tx msg fence first ev rec a Fr Gap Away m4 u(YI _ _ _ _ St2(YI _ _ _ _ St1 M2))Q4 IfR).
Qed.
Lemma Ygew(s t:state 64 F)p ex: (p=YAh \/p=YCZ) ->mapped s ->W s ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->W t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq Yfxy q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold Yges;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YBJ _(Yn9 16)_ Safe m t ex(proj1(YI _ _ _ _ Push M))Rest).
- exact(Ygeu Yfxy s t _(proj1 cr_checks)M Q Push eq_refl).
Qed.
End Rejection.
Lemma funds_entry {F} p q target(h pre u:state 64 F)ev:mapped h ->evaluate(p,h)=(None,pre) ->Yx pre=Yx u ->reached q h target u ->Ytp pre u ev.
Proof.
intros M Run Eq R o bs tx msg fence first rec a Fr Gap Cls Away(Regions&Cell).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Heap:YlR pre u).
2:{ exact(conj(conj(YXI o pre u _ _ _ _ _ Heap Regions) (cellP_data pre u ev rec a _(eq_sym Eq)Cell))(refund_memory pre u Heap)). }
split;[exact(f_equal snd(eq_sym Eq))|split;[rewrite D,(proj2 M),(proj2 Me);reflexivity|split]].
- rewrite B;exact(reached_byte_order _ _ _ _ R).
- intros b _;rewrite(f_equal fst Eq:memory pre=memory u);reflexivity.
Qed.
Lemma Ygex {F} (pre m last t:state 64 F)ev r:mapped m ->Ytp pre m ev ->Yj t=Yj last -> (last=m \/evaluate(QGj.after_started,m)=(r,last)) ->YaX r ->Ytp pre t ev.
Proof.
intros M Tail Exit End Fl o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
apply(watch_move o pre bs tx msg fence first ev rec a last t Exit).
destruct End as[->|Run];[exact W|].
exact(Ygeu o pre bs tx msg fence first ev rec a Fr Gap Cls _ m last r started_tail_checked M W Run Fl).
Qed.
Lemma Ygey {F} (pre u m:state 64 F)ev p r:mapped u ->Ytp pre u ev ->(p=YAh \/p=YCZ) ->evaluate(p,u)=(r,m) ->(r=None \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->Ytp pre m ev.
Proof.
intros M Tail Kind Run Exit o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(Tail o bs tx msg fence first rec a Fr Gap Cls Away Q)as W.
destruct Exit as[->|(ex& ->)].
- exact(Ygev o pre bs tx msg fence first ev rec a Fr Gap Cls Away u m p Kind M W Run).
- exact(Ygew o pre bs tx msg fence first ev rec a Fr Gap Cls u m p ex Kind M W Run).
Qed.
End Qber.
Module Qbes.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaM Q3c Qbeq Qber QbZ1 QbZ0 QbZ7 QzG QT QmC QU QbQ Qap Qbl QaG QGj QCw QFJ QCM QRF Qbo QQ Qbc Qac QJ Qab Qaj QN Qlk Qar QcL.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Funds.
Context(f:decl 64) (h pre u last t:S) (ev:word 64).
Local Abbreviation body:=(Yh f).
Hypotheses(M:mapped h) (Prefix:evaluate(before_mark Yb8 body,h)=(None,pre)) (Data:Yx pre=Yx u) (Exit:Yj t=Yj last) (Bad:~Ytp pre t ev).
Lemma Ygez en:reached body h Ybn en ->Yx en=Yx u ->YF en ev/\empty_word en.
Proof.
intros R En;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Prefix(eq_trans Data(eq_sym En))R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg&Sx&_) &_).
exfalso;apply N;pose proof(proj1 Sx)as(Ev&_&Empty&_);exact(conj Ev Empty).
Qed.
Definition Ygf0(r:option(result 64)):Prop:=exists en mid value,r=Some(panSem.Return value) /\reached body h Ybn en/\ YF en ev/\Yx en=Yx u/\ evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t=Yj mid/\YFe u en.
Lemma Ygf1 m r pay: (pay=cc_pay \/pay=Yvi) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(None,m) ->evaluate(QGj.after_started,m)=(r,last) ->YaX r ->Ygf0 r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybn en/\Yx en=Yx u/\ evaluate(Ybn,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFe u en).
{ exact(paid_run _ _ _ _ _ Pay(proj1 Mu)Site Run). }
destruct C as(en&flag&mid&Reach&En&Gen&Frame&Started&Addresses).
destruct(Ygez en Reach En)as(A&empty&Empty).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y2x _ _ _ Key Tail)as(value& ->).
pose proof(QGj.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj(eq_trans Exit Frame)Addresses)))))).
- exfalso;apply Bad.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(YgRL en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
refine(Ygex pre m last t ev r(YI _ _ _ _ Run Mu)_ Exit(or_intror Tail)Flow).
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
exact(watch_move o pre bs tx msg fence first ev rec a mid m Frame(YgRP o pre bs tx msg fence first ev rec a Fr Gap Cls Away en mid flag Me(funds_entry _ _ _ h pre en ev M Prefix(eq_trans Data(eq_sym En))Reach o bs tx msg fence first rec a Fr Gap Cls Away Q)Depth)).
Qed.
Lemma Ygf2 pay ex: (pay=cc_pay \/pay=Yvi) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) -> (forall en,reached body h Ybn en ->YZ en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybn en/\Yx en=Yx u/\ evaluate(Ybn,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yj last=Yj mid).
{ destruct Pay as[->| ->];[exact(YfYH _ _ _ _ ex(proj1 Mu)Site Run)|exact(YfYU _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en&mid&R&En&Gen&Frame).
destruct(Ygez en R En)as(A&Empty).
apply Bad;exact(YgRX h pre en mid t f _ ev ex M Prefix(eq_trans Data(eq_sym En))R A Empty(Arena en R)Gen(eq_trans Exit Frame)).
Qed.
Lemma Ygf3 reject pay r: (reject=YAh \/reject=YCZ) ->(pay=cc_pay \/pay=Yvi) ->let test:=If Yy0 reject pay in falls_through test=true ->reached body h(Seq test QGj.after_started)u ->evaluate(Seq test QGj.after_started,u)=(r,last) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) -> (forall en,reached body h Ybn en ->YZ en) ->Ygf0 r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(funds_entry _ _ _ h pre u ev M Prefix Data Site)as Head.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Ygex pre m last t ev r(YI _ _ _ _ Test Mu) (Ygey pre u m ev reject None Mu Head Reject Test(or_introl eq_refl))Exit(or_intror Tail)Fl).
+exact(Ygf1 m r pay Pay Mu Reach Test Tail Fl).
- pose proof(YiM test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Ygex pre last last t ev _(YI _ _ _ _ Test Mu) (Ygey pre u last ev reject _ Mu Head Reject Test(or_intror(ex_intro _ ex eq_refl)))Exit(or_introl eq_refl)Fl).
+exfalso;exact(Ygf2 pay ex Pay Mu Reach Test Arena).
Qed.
End Funds.
Lemma Ygf4 f(h pre u last t en:S)ev:mapped h ->evaluate(before_mark Yb8(Yh f),h)=(None,pre) ->Yx pre=Yx u ->Yx en=Yx u ->reached(Yh f)h Ybn en ->Yj t=Yj last ->~Ytp pre t ev ->exists rec,YH ev/\w2n rec+104<=w2n ev/\child_arena en rec.
Proof.
intros M Run Data En R _ Bad;apply NNPP;intro N;apply Bad.
intros o bs tx msg fence first rec a Fr Gap Cls Away Q.
pose proof(funds_entry _ _ _ h pre en ev M Run(eq_trans Data(eq_sym En))R o bs tx msg fence first rec a Fr Gap Cls Away Q)as((Reg&Sx&_) &_).
exfalso;apply N;exists rec;split;[exact Fr|split;[exact Gap|]].
destruct Sx as((_&_&_&b&sp&c&fp&top&_&_&_&_&_&_&_&T&Fp&Low&Ord&_) & (b1&c1&t1&_&_&T1&Tr&_) &_).
rewrite T in T1;injection T1 as<-;exists fp,top;auto.
Qed.
Theorem Ygf5(f:decl 64) (h t:S)r ev: (f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) -> (forall en,reached(Yh f)h Ybn en ->YZ en) ->Ygep f h t r ev(fun _=>False) ->exists pre u,evaluate(before_mark Yb8(Yh f),h)=(None,pre) /\ (exists target,caller_path Yb8 target u(Yh f)h) /\ Yx pre=Yx u/\Ygf0 f h u t ev r/\ (forall en,reached(Yh f)h Ybn en ->Yx en=Yx u ->exists rec,YH ev/\w2n rec+104<=w2n ev/\child_arena en rec).
Proof.
intros Kind M Flow Ga(target&pre&u&last&Cut&Prefix&Data&Path&At&Run&Exit& [Bad|Bad]);[contradiction|].
exists pre,u;refine(conj Prefix(conj(ex_intro _ target Path)(conj Data(conj _ _)))).
2:{ intros en R E;exact(Ygf4 f h pre u last t en ev M Prefix Data E R Exit Bad). }
destruct Kind as[->| ->].
- destruct Y41 as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Run.
exact(Ygf3 _ h pre u last t ev M Prefix Data Exit Bad YCZ Yvi r(or_intror eq_refl)(or_intror eq_refl)Ft At Run Flow Ga).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Run.
exact(Ygf3 _ h pre u last t ev M Prefix Data Exit Bad YAh cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Run Flow Ga).
Qed.
End Qbes.
Module Qbet.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qber QbcI QT QpT QU Qb1 Qap Q7k QCw QFJ QCM QbOP QQ QaC QaZ Qmx QN QaA.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidReject.
Context(ev rec:word 64).
Hypotheses(Fr:YH ev)(Gap:w2n rec+104<=w2n ev).
Lemma Ygf6(x z:S):mapped x ->YaE x ev rec ->evaluate(clear_empty,x)=(None,z) ->Yuw ev rec x z.
Proof.
intros Mx Sx Run.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
unfold clear_empty in Run.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(NR:QaA.normal_or_return(@None(result 64)))by(cbn;auto).
destruct(YbP _ _ x z None Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y9C entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
refine(YgXo ev rec Fr Gap x(set_locals(locals x)u)G D B _ Sx).
intros addr Free;apply Keep;intros i In;apply Free;cbn[Ykg List.In]in*;tauto.
Qed.
Lemma Ygf7(s t:S)p: (p=YAh \/p=YCZ) ->mapped s ->YaE s ev rec ->evaluate(p,s)=(None,t) ->Yuw ev rec s t.
Proof.
intros Kind M Q Run.
destruct cr_checks as(Ck&_&W1&W2).
destruct(proj2 cr_shape)as(S1&S2).
assert(Parts:exists q,p=Yges(Seq cr_s1 q) /\(q=cr_s2 \/q=Seq cr_s2 cr_if)).
{ destruct Kind as[->| ->];[exists cr_s2;split;[exact(proj1 funds_reject_shape)|now left]|exists(Seq cr_s2 cr_if);split;[exact(proj2 funds_reject_shape)|now right]]. }
destruct Parts as(q& -> &End).
unfold Yges in Run.
destruct(Ya5 _ _ _ _ Run)as(m1&Push&Rest).
pose proof(YgXn ev rec Fr Gap Yfxy s m1 1 None Ck M Q Push Logic.I)as Q1.
pose proof(YI _ _ _ _ Push M)as M1.
destruct(Yd3 _ _ _ _ _ _ Rest)as(v&u&V&Eu& ->).
set(d:=set_var(strlit "empty")v m1)in*.
destruct(Ya5 _ _ _ _ Eu)as(m2&Rc&Stores).
pose proof(Ygf6 d m2 M1(proj1(proj1 Q1))Rc)as Q2.
pose proof(YI _ _ _ _ Rc M1)as M2.
destruct(Ya5 _ _ _ _ Stores)as(m3&St1&Rest2).
rewrite S1 in St1.
pose proof(YgXp ev rec Fr Gap m2 m3 _ _ W1(proj1(proj1 Q2))St1)as Q3.
assert(Final:Yuw ev rec m3 u).
{ destruct End as[->| ->].
- exact(YgXp ev rec Fr Gap m3 u _ _ W2(proj1(proj1 Q3))Rest2).
- destruct(Ya5 _ _ _ _ Rest2)as(m4&St2&IfR).
rewrite S2 in St2.
pose proof(YgXp ev rec Fr Gap m3 m4 _ _ W2(proj1(proj1 Q3))St2)as Q4.
exact(YvR ev rec m3 m4 u Q4(YgXq ev rec Fr Gap m4 u(YI _ _ _ _ St2(YI _ _ _ _ St1 M2))(proj1(proj1 Q4))IfR)). }
exact(YvR ev rec s m1(YcX m1 u(strlit "empty"))Q1(YvR ev rec m1 m2 u Q2(YvR ev rec m2 m3 u Q3 Final))).
Qed.
Lemma Ygf8(s t:S)p ex: (p=YAh \/p=YCZ) ->mapped s ->YaE s ev rec ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")ex),t) ->Yuw ev rec s t.
Proof.
intros Kind M Q Run.
assert(Parts:exists q,p=Seq Yfxy q/\evm_error_free(evm_safe_callee 16)q=true).
{ destruct Kind as[->| ->];[rewrite(proj1 funds_reject_shape)|rewrite(proj2 funds_reject_shape)];unfold Yges;eexists;split;[reflexivity|vm_compute;reflexivity|reflexivity|vm_compute;reflexivity]. }
destruct Parts as(q& -> &Safe).
destruct(seq_split _ _ _ _ _ Run)as[(m&Push&Rest)|(_&Push)].
- exfalso;exact(YBJ _(Yn9 16)_ Safe m t ex(proj1(YI _ _ _ _ Push M))Rest).
- exact(YgXn ev rec Fr Gap Yfxy s t 1 _(proj1 cr_checks)M Q Push eq_refl).
Qed.
End PaidReject.
End Qbet.
Module Qbeu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import SourceSemantics.
Import QbcJ QbcF QbcI QmB Qbet Qb1 QaF Qap QaG QQ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section PaidExit.
Context(start y:S) (bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Hypothesis Post:Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y.
Local Abbreviation L:=(YEu bs tx msg fence first).
Lemma Ygf9(u last z v:S)ev rec ex:mapped last ->YaE u ev rec ->Yuw ev rec u last ->Yj z=Yj last ->FLOOKUP(locals z)(strlit "err")=Some ex ->evaluate(Yxl,z)=(None,v) ->Yj y=Yj v ->L u ->L y.
Proof.
intros M Live A Z Err Catch End.
destruct(YgXu start last y z v ex bs pl rows n bo arr tx log buf address msg fence first lo M Z Err Catch End Post)as(e&r&E&R&B).
pose proof(proj1(proj1(proj1 A)))as(Ev&Cur&_).
unfold YF in E;rewrite Ev in E;injection E as<-.
rewrite Cur in R;injection R as<-.
exact(YgXv start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post(proj1(proj1 Live)) (proj1(proj2(proj1 Live))) (YvR ev rec u last y A B)).
Qed.
End PaidExit.
End Qbeu.
Module Qbev.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaG Qbed Qbe7 QbcI QbcN Q3c Qbet QbZ0 QzG QT QU Qb1 Qap Qbk QGj QCw QFJ QCM QRF Qbo QQ Qbc Qac QJ Qab Qaj QN Qlk Qar QcL.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YgfA(f:decl 64) (h u t:S)ev(r:option(result 64)):Prop:=exists en mid value,r=Some(panSem.Return value) /\reached(Yh f)h Ybn en/\ YF en ev/\Yx en=Yx u/\ evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\Yj t=Yj mid/\ YFe u en/\(YgeM u ev ->Ygd0 en ev).
Section Paid.
Context(f:decl 64) (h u last:S) (ev rec:word 64).
Local Abbreviation body:=(Yh f).
Hypotheses(M:mapped h) (Fr:YH ev) (Gap:w2n rec+104<=w2n ev) (Live:YaE u ev rec) (Bad:~Yuw ev rec u last).
Lemma paid_seed en:reached body h Ybn en ->Yx en=Yx u ->be en=be u ->memaddrs en=memaddrs u ->Yuw ev rec u en.
Proof.
intros R E B D.
refine(YgXo ev rec Fr Gap u en(f_equal snd E)D B _ Live).
intros a _;now rewrite(f_equal fst E:memory en=memory u).
Qed.
Lemma YgfB m r pay: (pay=cc_pay \/pay=Yvi) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(None,m) ->evaluate(QGj.after_started,m)=(r,last) ->YaX r ->YgfA f h u last ev r.
Proof.
intros Pay Mu Site Run Tail Flow.
assert(C:exists en flag mid,reached body h Ybn en/\Yx en=Yx u/\ evaluate(Ybn,en)=(Some(panSem.Return flag),mid) /\Yj m=Yj mid/\ FLOOKUP(locals m)(strlit "started")=Some flag/\YFe u en/\(YgeM u ev ->Ygd0 en ev)).
{ exact(YgeN _ _ _ _ _ ev Pay(proj1 Mu)Site Run). }
destruct C as(en&flag&mid&Reach&En&Gen&Frame&Started&Addresses).
pose proof(path_mapped _ _ _ _ M Reach)as Me.
pose proof(paid_seed en Reach En(eq_trans(reached_byte_order _ _ _ _ Reach)(eq_sym(reached_byte_order _ _ _ _ Site))) (eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(proj1(proj1 Base))as Stack.
pose proof(proj1 Stack)as(A&_& (empty&Empty) &_).
destruct(classic(flag=ValWord(n2w 1)))as[->|Fail].
- assert(Key:Ya m(strlit "started")(n2w 1))by exact Started.
destruct(Y2x _ _ _ Key Tail)as(value& ->).
pose proof(QGj.started_skip _ _ _ Key Tail)as ->.
exists en,mid,value;exact(conj eq_refl(conj Reach(conj A(conj En(conj Gen(conj Frame Addresses)))))).
- exfalso;apply Bad.
pose proof(YgRL en mid ev empty flag(proj1 Me)A Empty Gen Fail)as Depth.
pose proof(YgXr ev rec Fr Gap en mid flag Me Stack Depth)as W.
pose proof(YHl ev rec mid m Frame(proj1(proj1 W)))as Fm.
pose proof(YgXn ev rec Fr Gap _ m last 1 _ started_tail_checked(YI _ _ _ _ Run Mu)(proj1(proj1 Fm))Tail Flow)as Ft.
exact(YvR ev rec u en last Base(YvR ev rec en mid last W(YvR ev rec mid m last Fm Ft))).
Qed.
Lemma YgfC pay ex: (pay=cc_pay \/pay=Yvi) ->mapped u ->reached body h pay u ->evaluate(pay,u)=(Some(Exception(strlit "EvmErr")ex),last) -> (forall en,reached body h Ybn en ->YZ en) ->False.
Proof.
intros Pay Mu Site Run Arena.
assert(C:exists en mid,reached body h Ybn en/\Yx en=Yx u/\ evaluate(Ybn,en)=(Some(Exception(strlit "EvmErr")ex),mid) /\Yj last=Yj mid).
{ destruct Pay as[->| ->];[exact(YfYH _ _ _ _ ex(proj1 Mu)Site Run)|exact(YfYU _ _ _ _ ex(proj1 Mu)Site Run)]. }
destruct C as(en&mid&R&En&Gen&Frame).
pose proof(path_mapped _ _ _ _ M R)as Me.
pose proof(paid_seed en R En(eq_trans(reached_byte_order _ _ _ _ R)(eq_sym(reached_byte_order _ _ _ _ Site))) (eq_trans(proj2 Me)(eq_sym(proj2 Mu))))as Base.
pose proof(YgY6 ev rec Fr Gap en mid ex Me(Arena en R)(proj1(proj1 Base))Gen)as W.
apply Bad;exact(YvR ev rec u en last Base(YvR ev rec en mid last W(YHl ev rec mid last Frame(proj1(proj1 W))))).
Qed.
Lemma YgfD reject pay r: (reject=YAh \/reject=YCZ) ->(pay=cc_pay \/pay=Yvi) ->let test:=If Yy0 reject pay in falls_through test=true ->reached body h(Seq test QGj.after_started)u ->evaluate(Seq test QGj.after_started,u)=(r,last) -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) -> (forall en,reached body h Ybn en ->YZ en) ->YgfA f h u last ev r.
Proof.
intros Reject Pay test FT Site Run Flow Arena.
pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as At.
assert(Fl:YaX r)by(destruct Flow as[(v& ->)|(ex& ->)];[exact Logic.I|reflexivity]).
destruct(seq_split _ _ _ _ _ Run)as[(m&Test&Tail)|(_&Test)].
- unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad.
pose proof(Ygf7 ev rec Fr Gap u m reject Reject Mu Live Test)as W.
exact(YvR ev rec u m last W(YgXn ev rec Fr Gap _ m last 1 _ started_tail_checked(YI _ _ _ _ Test Mu)(proj1(proj1 W))Tail Fl)).
+exact(YgfB m r pay Pay Mu Reach Test Tail Fl).
- pose proof(YiM test FT u last r Test)as Fall.
destruct Flow as[(v& ->)|(ex& ->)];[contradiction Fall|].
unfold test in Test,At;rewrite evaluate_eqn in Test;cbn[evaluate_body]in Test.
destruct(eval u Yy0)as[[[w]| |]|]eqn:G;try discriminate Test.
pose proof(reached_child _ _ _ _ _ _ At(branch_run _ _ _ _ _ G))as Reach.
destruct(negb(bool_decide(w=n2w 0)))in Test,Reach.
+exfalso;apply Bad;exact(Ygf8 ev rec Fr Gap u last reject ex Reject Mu Live Test).
+exfalso;exact(YgfC pay ex Pay Mu Reach Test Arena).
Qed.
End Paid.
End Qbev.
Module Qbew.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCm QbeV QbZ4 QbcG QbX9 Q9A Qbca QO0 QYw QbdR QXi Qbdw QHf QbZ2 QSf QL7 QE5 QbZG Qas QZ QT Qli Q0X QDc QeY Qb1 Qan Qaa Qap Qcf QbD Qah QaE Qbo Qql QdJ QmL QyM QQ Qba Qf2 QeU Qac QbeT Qai Qaq QJ Qab Qaj QlI QY QN QbHO QG QCO Qak QAu QbST Qar Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Lemma length_lookup input ctxt s0 k sys lower h f0 site args x p ls rt v z ev rec bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh f0)h ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->YH ev ->w2n rec+104<=w2n ev ->YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->Yl z ev 32=Yl x ev 32.
Proof.
intros D start main Sys Handler U P Time Sponge Order Fr Gap St Handles Here At Enter Run(target&Addr&Mode).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yg4 YgI _ _ _ _ _ _ _ _ Handler At Here)as(site' &Visit&There).
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Visit))as M.
pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 M)Fd Found)as ->.
assert(Path:reached main sys(Yh guestFn_ext_code_of)en).
{ eapply reached_child;[exact Visit|];destruct site';cbn[YJ]in There;try contradiction;destruct There as[-> ->];econstructor;exact Enter. }
pose proof(proj1(lookup_handles_data x en _ _ _ _ _ _ _ _ _ _ _ _ Handles eq_refl eq_refl eq_refl))as Idx.
destruct(proj1(proj2 St))as(base&cap&top&_&_&Sp&Le&_).
pose proof(YcS x ev rec St)as Low.
unfold Yl;destruct Fr as(_&Roof&_);change(w2n ev+280<=2965299200)in Roof.
assert(Bound:w2n rec<=w2n(ev+n2w 32)%w)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
exact(YfdT input ctxt s0 k sys sys en z target v(ev+n2w 32)%w top lower bs pl rows n bo arr tx log builder msg fence first D Sys(reached_root _ _)Path U P Time Sponge Idx Order Addr Mode Sp(N.le_trans _ _ _ Le Bound) (N.le_trans _ _ _ Low Bound)Run).
Qed.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Data:=(setup_data s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation LiveAt:=(Yx8 s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ctx:=(Ywh s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Links:=(YwM s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Tables:=(Ylc bs pl rows n bo arr tx log buf msg fence first(F:=HostMemory.HostMemory)).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Lemma YgfE start h pre f0 r ev rec kb: (f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->reached QG.entry_call start(Yh f0)h ->Yj h=Yj s ->evaluate(Ygdr(Yh f0),h)=(r,pre) ->YaX r ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped start ->Yad s ev ->YZ s ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Qb1.YaE s ev rec ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ykw s bs pl rows n bo arr tx log builder msg fence first ev ->YgSP s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev ->YgcX bs pl rows n bo arr tx log buf msg fence first h f0 ev -> (forall site args x p ls rt v z,YaE x ev rec ->Yff x bs pl rows n bo arr tx log builder msg fence first ->YJ site(strlit "ext_code_of")args ->reached(Ydu(Yh f0))h site x ->QJ.entry_call x(strlit "ext_code_of")args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(Some(panSem.Return v),z) ->YHd bs tx(set_locals ls(dec_clock x)) ->Yl z ev 32=Yl x ev 32) ->Tables s ->Live ev rec(ev+n2w 112)%w pre/\Yl pre ev 32=Yl s ev 32.
Proof.
intros Kind Hit H Run Flow Before After M0 Buffer Arena M Fr Gap Stack(ws&item&L0&Work&PW&Placed&Loc&Prefix&Gap0&Alive)Init Safe Price Lookup Seed.
assert(Mh:mapped h)by(change(mapped(Yj h));rewrite H;exact M).
assert(Refund:forall x z,refund_path x z ->Data x ->Data z).
{ intros x z Path(R&C);split.
- intros L Input;exact(YJs x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After Path(R L Input)).
- intros w q k Input;exact(YJr x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path(C w q k Input)). }
assert(Move:forall x z,Ypn x z ev ->(Links ev x/\Tables x/\YmS s x ev msg) ->(Links ev z/\Tables z/\YmS s z ev msg)).
{ intros x z(Heap&Slots&High) ((DataX&aa&ak&Linked) &Tx&Saved).
split.
2:{ split.
2:{ exact(YrG s x z ev msg Saved(YTF x z ev _ _ _ _ _ _ _ _ _ _ _ _ Tx(conj Heap(conj Slots High)))). }
destruct Heap as(G&Dom&Byte&Low).
exact(Yze _ _ _ _ _ _ _ _ _ _ _ _ x z Tx ltac:(intros;now rewrite G)Dom Byte Low). }
split;[exact(Refund x z(refund_memory x z Heap)DataX)|].
destruct Heap as(G&Dom&Byte&Low);exists aa,ak.
exact(YAQ x z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Linked ltac:(intros;now rewrite G)Dom Byte Low Slots). }
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
refine(length_step s bs tx msg fence first ev rec a Fr Gap Cls Hand(fun x=>Links ev x/\Tables x/\YmS s x ev msg)Move h pre f0 r Kind Mh _ _ Run Flow).
- intros site f args Name Here x p ls rt v z Visit(I0&Rx)Enter Body Good.
destruct(Yg4 Ysz _ _ _ _ _ _ _ _(reached_root _ _)Visit Here)as(site0&Site0&Here0).
clear Visit Here site;rename site0 into site,Site0 into Visit,Here0 into Here.
assert(Fns:f=strlit "warm_address" \/f=strlit "calculate_delegation_cost" \/f=strlit "ext_code_of").
{ apply Ync in Name;cbn in Name;intuition congruence. }
destruct v as[[| | | |val|tag ex|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Good;subst tag;exfalso.
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Free:YeU f=true)by(destruct Fns as[->|[->| ->]];vm_compute;reflexivity).
exact(YjH(p,set_locals ls(dec_clock x))(proj1 Mx)(YsZ x _ args p ls rt(proj1 Mx)Enter Free)_ _ Body ex eq_refl). }
pose proof(path_mapped _ _ _ _ Mh Visit)as Mx.
assert(Ext:forall q y args' p' ls' rt' val' z',YJ q(strlit "ext_code_of")args' ->reached(Ydu(Yh f0))h q y ->Live ev rec a y ->QJ.entry_call y(strlit "ext_code_of")args' p' ls' rt' ->evaluate(p',set_locals ls'(dec_clock y))=(Some(panSem.Return val'),z') ->Live ev rec a z' /\Yl z' ev 32=Yl y ev 32).
{ intros q y args' p' ls' rt' val' z' Here' Path Iy Enter' Body'.
enough(YHd bs tx(set_locals ls'(dec_clock y)))as Key.
{ split.
- exact(YgcZ s bs pl rows n bo arr tx log buf address msg fence first lo h f0 ev Kind Safe rec a q args' y p' ls' rt' val' z' Fr Gap Cls Here' Path Iy Enter' Body' Key).
- destruct Iy as(((Wa&St&_) &_& (Ix&_) &_) &_).
exact(Lookup q args' y p' ls' rt' val' z' St Ix Here' Path Enter' Body' Key). }
apply NNPP;intro Miss.
assert(Mark:price_leaf q=true).
{ unfold price_leaf;apply orb_true_iff;right;destruct q;cbn[YJ]in Here';try contradiction;destruct Here' as[->_];reflexivity. }
apply(Price q y Path Mark);exists(strlit "ext_code_of"),args',p',ls',rt'.
refine(conj Here'(conj Enter'(conj _(fun _ _=>Miss))));discriminate. }
destruct Fns as[->|[->| ->]].
+assert(Key:YGQ(set_locals ls(dec_clock x))ev).
{ apply NNPP;intro Cold.
assert(Handler:exists opcode,(opcode=244 \/opcode=250) /\Ygd opcode=f0).
{ destruct Kind as[->| ->];[exists 250;split;[now right|reflexivity]|exists 244;split;[now left|reflexivity]]. }
destruct Handler as(opcode&Op&Fn0).
assert(Site:site=delegated_warm/\args=[Var Local(strlit "code_address")]).
{ rewrite<-Fn0 in Visit.
refine(YgS0 opcode h x site args Op Mh Visit Here _).
destruct(wmark(YhS opcode)site)eqn:Mk;[|reflexivity].
exfalso;apply Cold;apply(YgS1 x ev ls Fr(proj2(proj2 I0))).
exact(YgRT opcode h ev rec bs pl rows n bo arr tx log builder msg fence first Op Mh Fr(YMB bs pl rows n bo arr tx log buf msg fence first s h ev rec H Arena Stack Init)site x args p ls rt Visit Here Mk Enter). }
apply(Price site x Visit ltac:(rewrite(proj1 Site);reflexivity)).
exists(strlit "warm_address"),args,p,ls,rt;refine(conj Here(conj Enter(conj(fun _=>Cold)_)));discriminate. }
destruct I0 as((Wa& (Da&Lx) &Tx&Saved) &Bf&Ga).
destruct(Y8Q s bs pl rows n bo arr tx log buf address msg fence first lo x z ev rec a args p ls rt _ Mx Fr Gap Cls Before After(conj(conj Wa(conj Da Lx))(conj Bf Ga))Enter Body Good Key)as((Wz&Dz&Lz) &Bg).
destruct Key as(addr&Arg&_).
destruct(YgS7 x z ev args p ls rt val bs pl rows n bo arr tx log buf msg fence first addr Mx Fr(proj1(proj1(proj1(proj2 Wa))))Lx Lz Tx Enter Body Arg)as(Low&High&TableZ).
split;[|rewrite<-Rx;unfold Yl;apply High;destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia].
refine(conj(conj Wz(conj(conj Dz Lz)_))Bg).
refine(conj TableZ(YrG s x z ev msg Saved(conj Low _))).
intros q Bound;apply High;pose proof(proj1 Fr)as Floor;change(scratchStart<=w2n ev)in Floor;lia.
+pose proof Enter as(vs&_&Found&_).
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YjG,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mx)Fd Found)as ->.
set(en:=set_locals ls(dec_clock x))in*.
assert(Path:reached(Ydu(Yh f0))h YjG en).
{ eapply reached_child;[exact Visit|];destruct site;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];econstructor;exact Enter. }
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a)as Data0.
refine(Y6b en z val(fun y=>Live ev rec a y/\Yl y ev 32=Yl s ev 32)Mx Body _(fun u I=>proj2(proj2(proj1 I)))_ _).
*intros u y E D B(Lu&Ru);split;[exact(Data0 u y Fr Gap Cls Before After E D B Lu)|].
unfold Yl;rewrite(f_equal fst E:memory y=memory u);exact Ru.
*intros u y Fresh(Lu&Ru);split.
-- exact(YgYt s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a u y Fr Gap Cls Before After Fresh Lu).
-- destruct Fresh as(_&_&_&_&Hi).
rewrite<-Ru;unfold Yl;apply Hi;destruct Fr as(Floor&Roof&_);change(w2n ev+280<=2965299200)in Roof;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
*intros b ls0 ty val0 y Ent Run0.
destruct(Ext YjG en[Var Local(strlit "addr")]b ls0 ty val0 y(conj eq_refl eq_refl)Path(Data0 x en Fr Gap Cls Before After eq_refl eq_refl eq_refl I0)Ent Run0)as(Ly&Kp).
exact(conj Ly(eq_trans Kp Rx)).
+destruct(Ext site x args p ls rt val z Here Visit I0 Enter Body)as(Lz&Kp).
exact(conj Lz(eq_trans Kp Rx)).
- split.
2:{ unfold Yl;now rewrite(f_equal memory H:memory h=memory s). }
split.
2:{ exact(proj2(rjbL_data s s h ev rec(f_equal(@Yx _)H) (conj(conj(proj1 Cell)(fun _ _=>eq_refl))(conj Buffer Arena)))). }
split.
+refine(watch_frame s s h _ _ _ _ _ _ _ _ H(conj _ Cell));intros owns Rt;exists owns;auto.
+split.
2:{ split.
2:{ split;[unfold Yl|intros q Bound];now rewrite(f_equal memory H:memory h=memory s). }
refine(Yze _ _ _ _ _ _ _ _ _ _ _ _ s h Seed(fun k _=>_) (f_equal(@memaddrs 64 _)H)(f_equal(@be 64 _)H)_).
- now rewrite(f_equal globals H:globals h=globals s).
- intros;now rewrite(f_equal memory H:memory h=memory s). }
split;[apply(Refund s h(YEd s h H));split;auto|].
exact(YO5 s h _ _ _ _ _ _ _ _ _ _ _ _ _ H Init).
Qed.
End Loss.
End Qbew.
Module Qbex.
Import Qab Qji.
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
Import QN QT QeQ.
Import Ast.
Import QdH Qa1S.
Import backend_common.
Import Qax Qpy QvR.
Local Opaque Yi evaluate.
Import Qaj QaG Qap Qaea Qtc Qss QfR.
Local Opaque YVD.
Import QCO QaM.
Import QcA Qbl QJ Qcf QbI ProtectedGlobal Q9i Qcu Qag Qa7.
Import QbeR QK4 QjM Qa5 QbeT QlI.
Definition YgfF:=[strlit "out_start";strlit "out_size"].
Definition YgfG key name tail:prog 64:=DecCall(strlit key)One(strlit "sat_word")[Var Local(strlit name)]tail.
Definition YgfH op:=YgfG "os" "out_start"(YgfG "osz" "out_size"(Y8U(YpE op))).
Definition YgfI(p:prog 64):=match p with DecCall key _ _ _ _=>bool_decide(key=strlit "os")|_=>false end.
Example after_expansion_converts op:op=244 \/op=250 ->prefix_target YgfI YgfF(Ygdn op)=Some(YgfH op).
Proof. intros[->| ->];reflexivity. Qed.
Import Q9i QcI QjM Qav Qaf QFM.
Definition YgfJ op:=before_mark YgfI(Ygdn op).
Lemma YgfK {F} op(s t:state 64 F)ev: (op=244 \/op=250) ->code s=Yi ->YF s ev ->evaluate(YgfJ op,s)=(None,t) ->YF t ev/\forall addr,addr<>(ev+n2w 72)%w ->memory t addr=memory s addr.
Proof.
intros Op C Ev Run.
assert(Writes:YbRr(YwN[72])(fun _ _=>false)YJw(YgfJ op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(Valid:YqZ(YgfJ op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
assert(G:keeps_key(strlit "ev")YnL(YgfJ op)=true)by(destruct Op as[->| ->];vm_compute;reflexivity).
split;[exact(eq_trans(Yao _ _(proj1 active_writer_table)(YgfJ op,s)C G _ _ Run)Ev)|].
intros addr Away;assert(Foot:YfJ(YgfJ op)s addr).
{ apply(YbRs(YwN[72])(fun _ _=>false)YJw _ _ _ Writes).
- intros p u f args b ls rt At Site Pure En.
pose proof(YeI Y4U YJw setup_reads_only u f args b ls rt(YN _ _ C _ _ At)En Pure)as Clean.
split;intros a e st dst;[intros v Reach|intro Reach];pose proof(YaR Y4U YJw setup_reads_only _(set_locals ls(dec_clock u))_ st(YN _ _ C _ _ At)Clean Reach)as Bad;discriminate Bad.
- intros a e u dst v At Ok D V.
destruct(YB8 _ _ _ _ _ _ _ Ok(eq_trans(proj2(Yaf _ _(proj1 active_writer_table)_ _ _ _ C G At))Ev)D V)as(i&w& [<-|[]] & -> & ->).
split;[exact Away|exact Logic.I].
- intros a e u dst At Bad;discriminate Bad. }
exact(Yh0(YgfJ op)s addr C Foot(_,_) (reached_root _ _)Valid _ _ Run).
Qed.
Lemma YgfL {F} root(start s t:state 64 F)key name tail a b c d rv:code start=Yi ->reached root start(YgfG key name tail)s ->FLOOKUP(locals s)(strlit name)=Some(YjS a b c d) ->evaluate(YgfG key name tail,s)=(Some(panSem.Return rv),t) ->exists u last,reached root start tail u/\Yx u=Yx s/\locals u=locals s|+ (strlit key,ValWord(YhX a b c d)) /\evaluate(tail,u)=(Some(panSem.Return rv),last) /\Yj t=Yj last.
Proof.
intros C At V E;destruct(Yz3 _ _ _ _ _ _ _ _ _ _ At E)as(vs&pc&ls&rt&w&z&last&Args&L&B&Call&K&Rest).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;rewrite V in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "sat_word")=Some([(strlit "v",YhN)],(Yh guestFn_sat_word,One)))by(vm_compute;reflexivity).
pose proof L as LocalLook;unfold lookup_code in L;rewrite(YlT _ _ _ _ At),C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Call with evaluate(_,?en)=_=>pose proof(YdHi en z a b c d _ eq_refl Call)as ->;pose proof(@YgH F(fun _=>false)ltac:(intros f Bad;discriminate Bad) (Yh guestFn_sat_word)ltac:(vm_compute;reflexivity)en z _(eq_trans(YlT _ _ _ _ At)C)Call)as Data end.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs' &pc' &ls' &rt' &w' &z' &last' &A' &L' &B' &R' &Back).
change(extra.OPT_MMAP(eval s)[Var Local(strlit name)]=Some vs')in A';cbn[extra.OPT_MMAP eval]in A';rewrite V in A';injection A' as<-.
rewrite LocalLook in L';injection L' as<- <- <-;rewrite Call in B';injection B' as<- <-;rewrite Rest in R';injection R' as<-.
eexists;exists last;split;[exact K|split;[exact Data|split;[reflexivity|split;[exact Rest|rewrite Back;reflexivity]]]].
Qed.
Theorem YgfM {F} op(s t:state 64 F)a b c d i j k l rv: (op=244 \/op=250) ->code s=Yi ->FLOOKUP(locals s)(strlit "out_start")=Some(YjS a b c d) ->FLOOKUP(locals s)(strlit "out_size")=Some(YjS i j k l) ->evaluate(Ygdn op,s)=(Some(panSem.Return rv),t) ->exists site last,reached(Ygdn op)s(Y8U(YpE op))site/\ Ya site(strlit "os")(YhX a b c d) /\Ya site(strlit "osz")(YhX i j k l) /\ evaluate(Y8U(YpE op),site)=(Some(panSem.Return rv),last) /\Yj t=Yj last/\ (forall ev,YF s ev ->YF site ev/\forall addr,addr<>(ev+n2w 72)%w ->memory site addr=memory s addr).
Proof.
intros Op C Off Size Run.
destruct(Yhh _ _ _ _(after_expansion_converts op Op)_ _ _ _ _(reached_root _ s)Run)as(u&z&Path&At&Keys&E).
destruct(Ykq _ _ _ _ _ Path _ _ E)as(endc&Outer&Ez);rewrite Run in Outer;injection Outer as<-.
destruct(YgfL _ _ u z "os" "out_start" _ a b c d rv C At(eq_trans(Keys(strlit "out_start")ltac:(cbn;auto))Off)E)as(v&z' &Av&Dv&Lv&E' &Ez').
assert(V:FLOOKUP(locals v)(strlit "out_size")=Some(YjS i j k l))by(rewrite Lv,FLOOKUP_UPDATE;exact(eq_trans(Keys(strlit "out_size")ltac:(cbn;auto))Size)).
destruct(YgfL _ _ v z' "osz" "out_size" _ i j k l rv C Av V E')as(site&last&Visit&Ds&Ls&End&Elast).
exists site,last;split;[exact Visit|];split;[unfold Ya;rewrite Ls,FLOOKUP_UPDATE,Lv,FLOOKUP_UPDATE;reflexivity|split;[unfold Ya;rewrite Ls,FLOOKUP_UPDATE;reflexivity|split;[exact End|split;[exact(eq_trans Ez(eq_trans Ez' Elast))|]]]].
intros ev Active;destruct(YfS _ _ _ _ _ Path)as(finish&Prefix&Df).
destruct(YgfK op s finish ev Op C Active Prefix)as(Act&Keep).
pose proof(eq_trans Ds(eq_trans Dv(eq_sym Df)))as Data;split.
- unfold YF;rewrite(f_equal snd Data:globals site=globals finish);exact Act.
- intros addr H;rewrite(f_equal fst Data:memory site=memory finish);exact(Keep addr H).
Qed.
End Qbex.
Module Qbey.
Import Qab.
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
Import QN QT QeQ.
Import Ast.
Import QdH QaZ Qa1S.
Import backend_common.
Import Qpy QvR.
Local Opaque Yi evaluate.
Import Qap Qaea.
Local Opaque YVD.
Import QCO QaM.
Import QJ ProtectedGlobal Qa7.
Import QbeR QK4 QjM QEt QlI.
Lemma YgfN {F} op(s:state 64 F)vs pc ls rt off size: (op=244 \/op=250) ->Ya s(strlit "os")off ->Ya s(strlit "osz")size ->extra.OPT_MMAP(eval s)(fst(Yls(YpE op)))=Some vs ->lookup_code Yi(strlit "generic_call")vs=Some(pc,(ls,rt)) ->pc=Yh guestFn_generic_call/\ FLOOKUP ls(strlit "out_start")=Some(ValWord off) /\FLOOKUP ls(strlit "out_size")=Some(ValWord size).
Proof.
intros Op O Z Args Look.
assert(A:List.nth_error vs 10=Some(ValWord off))by(eapply YdEH;[exact Args|destruct Op as[->| ->];reflexivity|exact O]).
assert(B:List.nth_error vs 11=Some(ValWord size))by(eapply YdEH;[exact Args|destruct Op as[->| ->];reflexivity|exact Z]).
unfold lookup_code in Look;rewrite generic_formals_lookup in Look;destruct(_&&_)%bool eqn:Check;[|discriminate].
apply Bool.andb_true_iff in Check as(_&Types);apply bool_decide_spec in Types;unfold YdEG in Types.
repeat match goal with H:list.LIST_REL _(_::_)_|- _=>inversion H;clear H;subst end.
match goal with H:list.LIST_REL _[]_|- _=>inversion H;clear H;subst end.
injection Look as<- <- <-;split;[reflexivity|exact(conj A B)].
Qed.
End Qbey.
Module Qbez.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import words.
Import panProps.
Import Qav QaH QG.
Import asm.
Import QbX QiB QaM QaX.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qav QaH QG.
Import asm.
Import QbX QiB QaM QbN Qav QaX Qbs.
Import QKL QAQ Qlk Qft.
Definition YgfO(p:prog 64):bool:=match p with|Dec k _(Var Global g) (Seq(panLang.Call _ f _) (Dec m _ _ _)) =>bool_decide(k=strlit "empty") &&bool_decide(g=strlit "evm_empty") &&bool_decide(f=strlit "set_retdata") &&bool_decide(m=strlit "msg") |_=>false end.
Definition YgfP f:=negb(existsb(fun g=>bool_decide(f=g))(sys_bad++map strlit["generic_create";"op_create";"op_create2";"generic_call";"op_call";"op_callcode";"op_delegatecall";"op_dispatch";"op_staticcall";
"process_create_message";"process_message";"process_message_call";"process_transaction";"run_frames"])).
Fixpoint unique_generic(p:prog 64):bool:=negb(YgfO p) &&match p with|Seq a b=>excludes_site YgfO YgfP a&&unique_generic b|Dec _ _ _ b=>unique_generic b|DecCall _ _ f _ b=>if bool_decide(f=strlit "generic_call")then excludes_site YgfO YgfP b else YgfP f&&unique_generic b|_=>false end.
Example generic_checks:forallb(YaD YgfO YgfP)(functions guestAst)=true/\ (match Ybn with Dec _ _ _ b=>excludes_site YgfO YgfP b|_=>false end)=true/\ unique_generic(Yh guestFn_op_staticcall)=true/\ unique_generic(Yh guestFn_op_delegatecall)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque Yi guestAst evaluate.
Lemma YgfQ {F} p(s t:state 64 F):code s=Yi ->excludes_site YgfO YgfP p=true ->reached p s Ybn t ->False.
Proof.
intros C X R;pose proof(YaR _ _(proj1 generic_checks)_ _ _ _ C X R)as Bad;discriminate Bad.
Qed.
Lemma YgfR {F}(s t:state 64 F):code s=Yi ->reached Ybn s Ybn t ->s=t.
Proof.
intros C R;destruct(Ya3 _ _ _ _ R)as[(_&E)|(p&u&Step&More)];[exact E|].
rewrite begin_generic_shape in Step;inversion Step;subst;exfalso.
exact(YgfQ _ _ _(YfE _ _ _ _ C Step) (proj1(proj2 generic_checks))More).
Qed.
Local Opaque Ybn.
Lemma YgfS {F} p(s t:state 64 F):YgfO p=false ->reached p s Ybn t ->exists q u,child_run p s q u/\reached q u Ybn t.
Proof.
assert(M:YgfO Ybn=true)by(rewrite begin_generic_shape;reflexivity).
intros B R;destruct(Ya3 _ _ _ _ R)as[(-> &_)|E];[congruence|exact E].
Qed.
Lemma YgfT {F} k sh args b(s t:state 64 F):code s=Yi ->excludes_site YgfO YgfP b=true ->reached(DecCall k sh(strlit "generic_call")args b)s Ybn t ->exists ls rt,QJ.entry_call s(strlit "generic_call")args Ybn ls rt/\t=set_locals ls(dec_clock s).
Proof.
intros C X R;destruct(YgfS(DecCall k sh(strlit "generic_call")args b)_ _ eq_refl R)as(q&u&Step&More).
pose proof(YfE _ _ _ _ C Step)as Cu.
inversion Step;subst.
- match goal with E:QJ.entry_call _ _ _ ?body _ _|- _=>assert(Eq:body=Ybn)by(destruct E as(vs&_&L&_);rewrite C in L;exact(Yap8 _ _ _ _ L));subst body end.
do 2 eexists;split;[eassumption|symmetry;exact(YgfR _ _ Cu More)].
- exfalso;exact(YgfQ _ _ _ Cu X More).
Qed.
Lemma YgfU {F} k sh f args b(s t:state 64 F):code s=Yi ->YgfP f=true ->reached(DecCall k sh f args b)s Ybn t ->exists body ls rt v z,QJ.entry_call s f args body ls rt/\ evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return v),z) /\ reached b(set_var k v(set_locals(locals s)z))Ybn t.
Proof.
intros C Fok R;destruct(YgfS(DecCall k sh f args b)_ _ eq_refl R)as(q&u&Step&More).
pose proof(YfE _ _ _ _ C Step)as Cu.
inversion Step;subst.
- exfalso;eapply YgfQ;[exact Cu| |exact More].
eapply YeI;[exact(proj1 generic_checks)|exact C|eassumption|exact Fok].
- do 5 eexists;split;[eassumption|split;[eassumption|exact More]].
Qed.
Theorem YgfV {F} p:forall(s a b:state 64 F),code s=Yi ->unique_generic p=true ->reached p s Ybn a ->reached p s Ybn b ->a=b.
Proof.
induction p;intros s0 x y C Check R S;cbn[unique_generic]in Check;apply andb_true_iff in Check as[Off H];try discriminate H;apply negb_true_iff in Off.
- destruct(YgfS _ _ _ Off R)as(q&u&Step&More).
destruct(YgfS _ _ _ Off S)as(q' &u' &Step' &More').
pose proof(YfE _ _ _ _ C Step)as Cu.
inversion Step;subst;inversion Step';subst.
eapply IHp;[exact Cu|exact H|exact More|].
match goal with E:eval _ _=Some _,E':eval _ _=Some _|- _=>rewrite E in E';injection E' as<-;exact More' end.
- apply andb_true_iff in H as[X T].
assert(Next:forall z,reached(Seq p1 p2)s0 Ybn z ->exists u,evaluate(p1,s0)=(None,u) /\reached p2 u Ybn z).
{ intros z Z;destruct(YgfS _ _ _ Off Z)as(q&u&Step&More);inversion Step;subst.
- exfalso;exact(YgfQ _ _ _ C X More).
- eexists;split;[eassumption|exact More]. }
destruct(Next _ R)as(u&E&M);destruct(Next _ S)as(w&E' &M').
rewrite E in E';injection E' as<-;exact(IHp2 u x y(eq_trans(evaluate_code_invariant _ _ _ _ E)C)T M M').
- match type of H with context[bool_decide(?fn=strlit "generic_call")]=>destruct(bool_decide(fn=strlit "generic_call"))eqn:B end.
+apply bool_decide_spec in B;subst.
destruct(YgfT _ _ _ _ _ _ C H R)as(ls&rt&E& ->).
destruct(YgfT _ _ _ _ _ _ C H S)as(ls' &rt' &E' & ->).
destruct(YedX _ _ _ _ _ _ _ _ _ E E')as(_& <- &_);reflexivity.
+apply andb_true_iff in H as[X T].
destruct(YgfU _ _ _ _ _ _ _ C X R)as(d&ls1&rt1&v1&z&E&A&M).
destruct(YgfU _ _ _ _ _ _ _ C X S)as(d' &ls2&rt2&v2&z' &E' &A' &M').
destruct(YedX _ _ _ _ _ _ _ _ _ E E')as(<- & <- &_).
rewrite A in A';injection A' as<- <-.
eapply IHp;[|exact T|exact M|exact M'];exact(eq_trans(evaluate_code_invariant _ _ _ _ A)C).
Qed.
Corollary YgfW {F} op(s x y:state 64 F):op=244 \/op=250 ->code s=Yi ->reached(Yh(Yax op))s Ybn x ->reached(Yh(Yax op))s Ybn y ->x=y.
Proof.
intros O C;apply(YgfV(Yh(Yax op))s x y);[exact C|].
destruct generic_checks as(_&_&S&D);destruct O as[->| ->];[exact D|exact S].
Qed.
End Qbez.
Module Qbf0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import BBCopy QbeX QbeV Qbe7 Qss QZ QT Qag Qbex Qi9 Qcu Qap QaG Qft Qbey QbD QaM QQ QjM Qac QbeT Qbeh Qbez QJ Qbv QlI QbeS Qbeg Qa5 QY Qtc QN Qlk Qar Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import lemmas.
Lemma YgfX {F} op(s t entry:state 64 F)ev rv: (op=244 \/op=250) ->mapped s ->YH ev ->YF s ev ->Yad s ev ->YZ s ->YeD s ->evaluate(Yh(Yax op),s)=(Some(panSem.Return rv),t) ->reached(Yh(Yax op))s Ybn entry -> (forall z,evaluate(Ygdr(Yh(Yax op)),s)=(None,z) ->YF z ev/\Yl z ev 32=Yl s ev 32) ->Ygd0 entry ev.
Proof.
intros Op M Fr Ev Buf Arena Range Run R Watch.
destruct(Ywc s ev Buf Arena(Range ev Ev))as(Len&Gas&Cap&Al&Roof).
set(cur:=load_table(memory s)ev 32)in*.
set(gas:=load_table(memory s)ev 64)in*.
destruct(YgeW op s t ev gas cur rv Op M Fr Ev Gas Cap Len Roof Al Run)as(q&paid&endc&a&b&c&d&i&j&k&l&fee&delta&At&Off&Size&Pay&X&Body&OuterExit&Args&Ep&Lp&Fee&Limit&Capped&Fits).
destruct(Ygdp op paid endc rv fee delta Op(eq_trans(YlT _ _ _ _ Pay)(proj1 M))X Body)as(site&en&closed&next&last&result&Site&Slots&Visit&Arg&Expand&After&Data&Loc&Tail&InnerExit&finish&Prefix&Snapshot).
pose proof(reached_trans _ _ _ _ _ _ Pay Visit)as Reach.
destruct(Yge3 op s site paid finish en _ Op(proj1 M)Pay Site eq_refl Prefix Snapshot)as(z&Cut&View).
destruct(Watch z Cut)as(A&Cell).
destruct(YgeX z en ev cur(eq_sym View)(conj A(eq_trans Cell Len)))as(Active&L).
assert(Length:Yl next ev 32=panSem.Word(cur+delta)%w).
{ unfold Yl;rewrite(f_equal fst Data:memory next=memory closed).
exact(Ygdk en closed ev cur delta result(path_mapped _ _ _ _ M Reach)Fr Active L Arg Expand). }
assert(Enext:YF next ev).
{ unfold YF;rewrite(f_equal snd Data:globals next=globals closed).
apply(eq_trans(Yao _ _(proj1 active_writer_table)(Ydm,en) (eq_trans(YlT _ _ _ _ Reach)(proj1 M))ltac:(vm_compute;reflexivity)_ _ Expand)Active). }
assert(O0:FLOOKUP(locals next)(strlit "out_start")=Some(YjS a b c d)).
{ rewrite Loc,(Slots(strlit "out_start")ltac:(cbn;auto)),(Args(strlit "out_start")ltac:(cbn;auto));exact Off. }
assert(Z0:FLOOKUP(locals next)(strlit "out_size")=Some(YjS i j k l)).
{ rewrite Loc,(Slots(strlit "out_size")ltac:(cbn;auto)),(Args(strlit "out_size")ltac:(cbn;auto));exact Size. }
pose proof(reached_trans _ _ _ _ _ _ Pay After)as Later.
clear Site Args Visit Body;rename site into oldsite.
destruct(YgfM op next last a b c d i j k l rv Op(eq_trans(YlT _ _ _ _ Later)(proj1 M))O0 Z0 Tail)as(site&fin&Visit&O&Z&E&Middle&Frame).
pose proof(reached_trans _ _ _ _ _ _ Later Visit)as Site.
assert(Actual:Y8U(YpE op)=DecCall(strlit "started")One(strlit "generic_call")(fst(Yls(YpE op)))(snd(Yls(YpE op))))by(destruct Op as[->| ->];reflexivity).
rewrite Actual in Site,E.
destruct(Yz3 _ _ _ _ _ _ _ _ _ _ Site E)as(vs&pc&ls&rt&started&final&z1&Args&Look&Entry&Body&_&TailRun).
pose proof Look as LocalLook.
rewrite(YlT _ _ _ _ Site),(proj1 M)in Look.
destruct(YgfN op site vs pc ls rt _ _ Op O Z Args Look)as(-> &Foff&Fsize).
pose proof(YgfW op s _ entry Op(proj1 M)Entry R)as Back.
rewrite<-Back.
eexists _,_;refine(conj Foff(conj Fsize _)).
destruct(Frame ev Enext)as(Act&Keep).
assert(Same:Yl site ev 32=panSem.Word(cur+delta)%w).
{ unfold Yl;rewrite Keep;[exact Length|intro Eq;apply Qa7.YdI in Eq;[discriminate|change(32<18446744073709551616);lia|change(72<18446744073709551616);lia]]. }
change(YhX i j k l=n2w 0 \/w2n(YhX a b c d)+w2n(YhX i j k l)<=w2n(theWord(Yl site ev 32))).
rewrite Same;cbn[theWord];unfold word_add;rewrite w2n_n2w,N.mod_small by(change(w2n cur<=2965299200)in Roof;change(dimword 64)with 18446744073709551616;lia);exact Fits.
Qed.
End Qbf0.
Module Qbf1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlu QbdW QbcG QmB QbZJ QbdY QbZA QSf QE5 QbWs QcE Qas QZ QT Qb1 Qan QaF FrameIterationWork Qap QaG Qft Qah Qzs QaE QoL Qbo QQ Qbu Qac Qai QJ Qab QlI QY QN QG Qaz Qar Qa7.
Import QWb QmL Qbdx Qbdw Q9A QbcF Q7X QdB QbJ Qvj Q18 Qbe6 Qbdr QoZ Qp2.
Import QbeV Qbew Qbf0 Qbe7 Qbe9 QbeA Qlk QbD BBCopy Qae.
Import QO0.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition YgfY(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yj d=Yj s -> (op=244 \/op=250) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj s ->evaluate(Ydu(Yh(Yax op)),h)=(r,pre) ->YaX r ->exists ev rec,YH ev/\w2n rec+104<=w2n ev/\ YaE s ev rec/\YaE pre ev rec/\ Yl pre ev 112=Yl s ev 112/\Yfz s pre bs tx msg fence first/\ YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\ YEu bs tx msg fence first pre/\ Yqc pre ev rec/\ (exists tail root stack,YaC pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ (exists hp,Yn pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\Ylc bs pl rows n bo arr tx log buf msg fence first pre) /\ (forall en t,reached(Yh(Yax op))h Ybn en ->Yqc en ev rec ->YgdB en t ev rec tail root stack ->YgdE en t ev rec tail) /\ (forall en t rv,YeD h ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->reached(Yh(Yax op))h Ybn en ->Ygd0 en ev)) /\ (forall t,Ygcy pre t bs tx msg fence first ->YEu bs tx msg fence first t).
Lemma YgfZ input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->YEu bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first ->YgfY(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YZs start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(Yj6 start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(YfT input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Ok:YFi(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgbM input ctxt s0 k sys(dec_clock x)d op lower bs pl rows n bo arr tx log buf address msg fence first lo D Sys Dispatch U P Time Sponge Order Arena Joint0).
apply(YgbJ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys d op lower kb D Sys Dispatch U P Time Sponge KeyGap After Order LayoutTick).
apply(YgSJ(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op Mx Before After).
refine(YgS3(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start d op ev root stack rec tail l kb Before After M Buf Arena Mx Frame Nest Xs LayoutTick(ex_intro _ aa(ex_intro _ ak Linked))h(Yax op)pre r _ eq_refl(reached_trans _ _ _ _ _ _ Site LocalHit)LocalHit H Exec Flow Missing).
destruct Op as[->| ->];[right|left];reflexivity. }
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YQO(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):QmL.Ykw(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(YgcY(dec_clock x)bs pl rows n bo arr tx log buf msg fence first input ctxt s0 k sys h(Yax op)ev rec lower D Sys Hit U P Time Sponge Order Kind H Arena Fr(proj1 Xs)Init Ix)as Pricing.
pose proof(fun site args st p ls rt v z=>YgYw input ctxt s0 k sys lower h(Yax op)site args st p ls rt v z ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Sys Hit U P Time Sponge Order Gap)as Lookup.
destruct(Ygca(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre(Yax op)r ev rec kb Kind(reached_trans _ _ _ _ _ _ Sys Hit)H Exec Flow Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing Lookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))as((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Ygcw(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YZp(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgXi(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y6o _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split;[exact(YVY _ _ _ _ Up(YRT _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
- exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Ygd7(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|split].
+destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia.
+split.
*intros en t R Log Entry.
exact(YgdF input ctxt s0 k en t ev rec tail root stack D(reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Hit R))Fr Gap Log Entry).
*intros en t rv Range Body R.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
assert(Ah:YF h ev)by(change(YF(Yj h)ev);now rewrite H).
assert(Bh:Yad h ev)by(change(Yad(Yj h)ev);now rewrite H).
assert(Gh:YZ h)by(change(YZ(Yj h));now rewrite H).
refine(YgfX op h t en ev rv Op(path_mapped _ _ _ _ M Origin)Fr Ah Bh Gh Range Body R _).
intros z Cut.
pose proof(fun site args st p ls rt v z0=>length_lookup input ctxt s0 k sys lower h(Yax op)site args st p ls rt v z0 ev rec bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first D Sys Hit U P Time Sponge Order Fr Gap)as LenLookup.
destruct(YgfE(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h z(Yax op)None ev rec kb Kind Origin H Cut Logic.I Before After M Buf Arena Mx Fr Gap(proj1 Xs)LayoutTick Init Safe Pricing LenLookup(conj Ix(conj TxOrder(proj1(proj2 Old)))))as(LiveZ&LenZ).
split;[exact(proj1(proj1(proj1(proj2(proj1(proj1 LiveZ))))))|].
unfold Yl;rewrite(f_equal memory H:memory h=memory(dec_clock x));exact LenZ. }
intro t.
exact(Ygcz(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Yta x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev)) (proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbf1.
Module Qbf2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbe9 QT Qav Qce QbH QQ Qe3 Qac Qfd QaS Qcw Qae Qad.
Open Scope N_scope.
Local Opaque evaluate.
Example start_heap_checks:check_marks[] (Yh guestFn_frame_start)=true/\ Yg8(Yh guestFn_frame_start)=true/\ excludes_site Ynb Yno(Yh guestFn_frame_start)=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygfa(s t:S)ev rec tail root stack hp stop:mapped s ->Yn s hp ->w2n hp<=w2n Yy ->Yn t stop ->YgdB s t ev rec tail root stack ->w2n hp<=w2n stop.
Proof.
intros M H High End(entry&last&child&cr&cm&out&At&Run&Back&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Keys&_).
assert(Start:YaJ(w2n hp)(globals entry)).
{ exists hp;split;[exact(eq_trans(Keys _(or_introl eq_refl))H)|lia]. }
destruct start_heap_checks as(A&B&C).
destruct(Yie _ entry last _ out(proj1(path_mapped _ _ _ _ M At))A B C Start Run)as(top&Ptr&Bound).
unfold Yn in End;rewrite(f_equal snd Back:globals t=globals last),Ptr in End.
injection End as<-;lia.
Qed.
End Qbf2.
Module Qbf3.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QCi QbXe QbZ QqS Qaym Qaa Qlb QUO QeR QeU Qau QaT Qae QdB Qa0 Qad.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma Ygfb(s:S) (bs tx msg hp:word 64):w2n bs+80<=w2n tx ->w2n tx+72<=w2n msg ->w2n msg+176<=w2n hp ->Yb7 s tx ->forall p,record_word s tx msg p ->w2n bs<=w2n p.
Proof.
intros BT TM Top Fields p[->|(spec&Kind& [->|(h&r&b&n&H&Slot&Row&Seg&Cell)])].
- rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- destruct Kind as[->| ->];cbn[record_offset];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- assert(I:List.In spec tx_rows)by(destruct Kind as[->| ->];cbn;tauto).
pose proof(Fields spec _ I Slot)as Low.
destruct Row as((_&_&_&_&_&_&_&_& (pos&next&live&slots&Lay&_)) &_).
pose proof(YeNZ _ _ _ _ _ _ _ _ _ b n Lay Seg)as(L&_).
unfold YD in Cell;lia.
Qed.
Lemma Ygfc(s t:S)bs pl rows n bo arr tx log builder msg fence first hp stop:Yff s bs pl rows n bo arr tx log builder msg fence first ->Yb7 s tx ->YgC s tx ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->You s t bs tx msg fence first.
Proof.
intros Ix Fields Marks H P Al Span BG TG D B Keep.
destruct(YCH s bs pl rows n bo arr tx log builder msg fence first Ix)as(h&old&fresh&warm&L&_).
pose proof L as(Ptr&_&_&BT&TF&FM&Top&FH&_).
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
split.
- refine(Y3x s t _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L P Al Span BG TG D B _).
intros a A;exact(Keep a(YKF s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A) (YuH s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)).
- split.
+intros i I;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+refine(proj2(YgNS s t tx msg hp stop H P(proj1 Span)D B _)Marks).
intros a W;exact(Keep a(Ygfb s bs tx msg hp BT ltac:(lia)ltac:(lia)Fields a W) (YgNR s tx msg hp H ltac:(lia)ltac:(lia)a W)).
Qed.
End Qbf3.
Module Qbf4.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QCi Qbe9 Qbf2 Qbf3 QqS QZ QT Qap QaG QQ QeU Qac Qad5 QiX QJ Qaj QN Qlk Qae QdB.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygfd(en t:S) (bs:word 64):Prop:=exists entry last child cm cr out a hp,reached Ybn en(Yh guestFn_frame_start)entry/\ evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),last) /\ Yx t=Yx last/\YF entry child/\ FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\ YH child/\scratchStart<=w2n cr/\w2n cr+104<=w2n child/\ Yl entry child 112=panSem.Word cm/\YiP entry cm/\ ~Yd8u entry cm/\Yn entry hp/\w2n hp<=scratchStart/\ w2n bs<=w2n a/\w2n a+8<=w2n hp/\memory last a<>memory entry a/\ FLOOKUP(globals entry)(strlit "bs")=Some(ValWord bs).
Lemma Ygfe(pre en t:S)bs pl rows n bo arr tx log builder msg fence first ev rec tail root stack:mapped en ->Yx pre=Yx en ->memaddrs t=memaddrs pre ->be t=be pre ->Yff pre bs pl rows n bo arr tx log builder msg fence first ->Yb7 pre tx ->YgC pre tx ->Yff t bs pl rows n bo arr tx log builder msg fence first ->YgdB en t ev rec tail root stack ->~You pre t bs tx msg fence first ->Ygfd en t bs.
Proof.
intros M E D B Ix Fields Marks End Entry Bad.
pose proof(proj1(proj1 Ix))as(hp&_&_&_&H&_&Hi&_&_&_&_&_&Bs&Ts&_).
pose proof(proj1(proj1 End))as(stop&_&_&_&P&Al&Max&_&_&_&_&_&Bs' &Ts' &_).
assert(He:Yn en hp)by(unfold Yn;rewrite<-(f_equal snd E:globals pre=globals en);exact H).
pose proof(Ygfa en t ev rec tail root stack hp stop M He Hi P Entry)as Le.
destruct Entry as(entry&last&child&cr&cm&out&At&Run&Back&Ev&Cur&Fr&Lo&Gap&Above&Size&Ptr&Q&_&_&_&_&_&_&_&_&_&_&Keys&Low).
change(w2n hp<=scratchStart)in Hi.
assert(Change:exists a,w2n bs<=w2n a/\w2n a+8<=w2n hp/\memory last a<>memory entry a).
{ apply NNPP;intro No;apply Bad.
refine(Ygfc pre t bs pl rows n bo arr tx log builder msg fence first hp stop Ix Fields Marks H P Al(conj Le Max) (eq_trans Bs'(eq_sym Bs)) (eq_trans Ts'(eq_sym Ts))D B _).
intros a A Hole;rewrite(f_equal fst Back:memory t=memory last),(f_equal fst E:memory pre=memory en),<-(Low a ltac:(lia)).
apply NNPP;intro N;apply No;exists a;auto. }
destruct Change as(a&A&Hole&Diff).
exists entry,last,child,cm,cr,out,a,hp.
refine(conj At(conj Run(conj Back(conj Ev(conj Cur(conj Fr(conj Lo(conj Gap(conj Ptr(conj Q _)))))))))).
split.
- intros(_&addr&Slot&Miss);apply Diff.
pose proof(Yd8v entry last child cm addr out(path_mapped _ _ _ _ M At)Ev Ptr Q Slot Miss Run)as Eq.
now rewrite(f_equal fst Eq:memory last=memory entry).
- refine(conj(eq_trans(Keys _(or_introl eq_refl))He)(conj Hi(conj A(conj Hole(conj Diff _))))).
rewrite(Keys _(or_intror(or_introl eq_refl))),<-(f_equal snd E:globals pre=globals en).
exact Bs.
Qed.
End Qbf4.
Module Qbf5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import QCi Qbe9 Qbf2 Qbf3 QZ QT Qap QQ Qac QJ QN Qlk Qbf4 QbHI QbGK QbP QG Qah QY Qbv Qft Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygff input ctxt s0 k op h en t bs:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0) (Yh(Yax op))h -> (op=244 \/op=250) ->reached(Yh(Yax op))h Ybn en -> ~Ygfd en t bs.
Proof.
intros D Site Op Path(entry&last&child&cm&cr&out&a&hp&At&Run&_&Active&Cur&Fr&Lo&Gap&Ptr&Q&_&Hp&Hi&Above&Below&Diff&Name).
pose proof(reached_trans _ _ _ _ _ _ Path At)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Ye8 input ctxt s0 k _ _ _(strlit "evm_empty")D Root(or_introl eq_refl))as Empty.
assert(Kind:Yax op=guestFn_op_staticcall \/Yax op=guestFn_op_delegatecall)by(destruct Op as[->| ->];[right|left];reflexivity).
pose proof(YfdN input ctxt s0 k(Yax op)h entry child bs hp a D Site Kind Reach Active Fr Name Hp Hi Above Below)as Keep.
apply Diff.
assert(Link:load_table(memory entry)child 112=cm).
{ unfold load_table;unfold Yl in Ptr;rewrite Ptr;reflexivity. }
refine(Yfad entry last child cr out a(path_mapped _ _ _ _ M Root)Empty Active Cur Fr Gap _ _ Keep Run).
2:{ now rewrite Link. }
destruct Fr as(Base&Fit&_);change(w2n child+280<=2965299200)in Fit.
split.
- intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro Eq;subst a;rewrite Yq in Below by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
End Qbf5.
Module Qbf6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbbl QT FrameIterationWork Qft QQ Qbc QJ Qab QN.
Import Qbe9 Qhb QbJ QZ Qac Qbdv Q18 Qb1 Qar QY Qbe6 Qbf1 QbcP QbcF QbcO QlI Qlk Qq8 Qbo Qaj QbcK QaG.
Import QCi QbeA Qeb Qbe7 BBCopy QjX.
Import Qbf4 QTa QeU Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Definition switch_gap bs tx msg fence first(y:S)op(h t:S) (r:option(result 64)):Prop:=let body:=Yh(Yax op)in YEu bs tx msg fence first h/\~YEu bs tx msg fence first t/\ ((op=244 \/op=250) ->exists value pre en mid,r=Some(panSem.Return value) /\ evaluate(Ydu body,h)=(None,pre) /\Yx pre=Yx en/\ reached body h Ybn en/\Ymc en/\ evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yj y=Yj mid/\YgY7 bs tx msg fence first en/\ ~YEu bs tx msg fence first mid/\~Ygcy pre mid bs tx msg fence first/\ exists ev rec tail root stack pm,Yl en ev 112=panSem.Word pm/\YgXx en ev pm/\ YaE en ev rec/\YaC pre ev rec tail/\ YgdB en mid ev rec tail root stack/\ YgdE en mid ev rec tail/\Ygd0 en ev/\ ~You pre mid bs tx msg fence first/\Yl3 mid/\Ygfd en mid bs).
Lemma Ygfg(origin s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->YlF origin ->Yj s=Yj origin ->Yff y bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->(forall en,reached YR s Ybn en ->YZ en) ->YgfY bs pl rows n bo arr tx log buf address msg fence first lo s ->YzT s y(YgYE bs tx msg fence first y) ->YzT s y(switch_gap bs tx msg fence first y).
Proof.
intros M Meter Tick Post Arenas Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Bad&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Old(conj Bad _));intro Op.
assert(Ready:forall pre result,evaluate(Ydu(Yh(Yax(w2n b))),h)=(result,pre) ->YaX result ->YgY7 bs tx msg fence first pre).
{ intros pre result Body Flow.
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Body Flow)as(ev&rec&Fr&Sep&_&Stack&_&_&_&New&_).
exact(conj New(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Sep Stack))))). }
destruct(Gap Op)as[(v&Ret&pre&en&mid&flag&Pre&Data&R&Call&Recipient&Args&Loss)| (exn&_& [(Early&Fail)|(pre&en&mid&Pre&_&_&_&_&_&Fail)])].
- destruct Loss as[Fail|(-> &Eq&Good&Lost)];[exact(False_rect _(Fail(Ready _ _ Pre Logic.I)))|].
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Pre Logic.I)as(ev&rec&Fr&Sep&Stack0&Stack&Slot&_&_&Prior&Log& (tail&root&stack&Chain&Nest& (hp&Hp&Tx&Msg&Hi&IxPre&OrderPre&Marks) &Start&Room) &Recover).
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path R))as Here.
pose proof(YeG pre en ev rec(eq_sym Data)Stack)as St.
assert(L:Yqc en ev rec).
{ unfold Yqc,Yl;rewrite<-(f_equal fst Data:memory pre=memory en);exact Log. }
pose proof(YgcW en mid ev rec(proj1(path_mapped _ _ _ _ M Here)) (Arenas en Here)Fr Sep St L Args Call)as Push.
assert(C:YaC en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (Yhj pre en ev rec _(eq_sym(f_equal fst Data)) (proj2(proj2 Chain))))). }
pose proof(YgdC en mid ev rec tail root stack C Nest(path_mapped _ _ _ _ M Here) (Arenas en Here)Fr Sep St L Push)as Entry.
exists v,pre,en,mid;refine(conj Ret(conj Pre(conj Data(conj R(conj Args(conj Call(conj Eq(conj Good(conj Lost(conj(fun Sw=>Lost(Recover mid Sw))_)))))))))).
assert(Ev:YF h ev).
{ change(YF(Yj h)ev);rewrite E;exact(proj1(proj1 Stack0)). }
destruct(Recipient ev Fr Ev)as(pm&Ptr&To).
assert(Pm:Yl en ev 112=panSem.Word pm).
{ unfold Yl in Slot,Ptr|- *;rewrite<-(f_equal fst Data:memory pre=memory en),Slot.
rewrite(f_equal memory E:memory h=memory s)in Ptr;exact Ptr. }
pose proof(Start en mid R L Entry)as Active.
pose proof(Room en t v(proj1(Ysc origin h Meter(eq_trans E Tick))) (eq_trans Run(f_equal(fun a=>(a,t))Ret))R)as Fits.
exists ev,rec,tail,root,stack,pm.
refine(conj Pm(conj To(conj St(conj Chain(conj Entry(conj Active(conj Fits _))))))).
assert(BadHeap:~You pre mid bs tx msg fence first).
{ intro Heap;apply Lost;apply Recover.
exact(YgdH pre en mid ev rec tail pm bs tx msg fence first Data Chain Fr Sep(proj1(proj1 Good)ev(proj1(proj1 St)))Pm To Active Fits Heap). }
split;[exact BadHeap|].
destruct(evaluate_invariants _ _ _ _ Pre)as(D0&_&B0&_).
destruct(evaluate_invariants _ _ _ _ Call)as(D1&_&B1&_).
assert(D:memaddrs mid=memaddrs pre).
{ rewrite D1,D0,(proj2(path_mapped _ _ _ _ M Here));symmetry;exact(proj2(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))). }
assert(B:be mid=be pre).
{ rewrite B1,B0;exact(Qbk.reached_byte_order _ _ _ _ R). }
split.
+exact(YgdI pre en mid ev rec tail root stack bs tx msg fence first hp(path_mapped _ _ _ _ M Here)Data D B Hp Tx Msg Hi Marks Entry BadHeap).
+exact(Ygfe pre en mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev rec tail root stack(path_mapped _ _ _ _ M Here)Data D B IxPre OrderPre Marks(YNW y mid _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Eq)Post)Entry BadHeap).
- exfalso;exact(Fail(Ready _ _ Early eq_refl)).
- exfalso;exact(Fail(Ready _ _ Pre Logic.I)).
Qed.
Import Qbf5 QG.
Definition remaining_launch bs tx msg fence first y op h t r:= (op=240 \/op=245 \/op=241 \/op=242) /\YgYE bs tx msg fence first y op h t r.
Lemma Ygfh input ctxt s0 k(s y:S)bs tx msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->reached QG.entry_call(set_clock k s0)YR s ->YzT s y(switch_gap bs tx msg fence first y) ->YzT s y(remaining_launch bs tx msg fence first y).
Proof.
intros D Iter(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Old&Bad&Gap) &End).
assert(NotQuiet:~(w2n b=244 \/w2n b=250)).
{ intro Q.
destruct(Gap Q)as(v&pre&en&mid&_&_&_&R&_&_&_&_&_&_&ev&rec&tail&root&stack&pm&_&_&_&_&_&_&_&_&_&Change).
exact(Ygff input ctxt s0 k(w2n b)h en mid bs D(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Site Path))Q R Change). }
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
split;[clear - Kind NotQuiet;lia|].
refine(conj Old(conj Bad _));intro Q;exact(False_rect _(NotQuiet Q)).
Qed.
End Qbf6.
Module Qbf7.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbeq Qbes QbcJ QbcF QbcI QmB Qbeu Qbev QbcO QzG QT QaF Qbk Qbl QFJ QCM QRF QaM QQ Qbc Qac QJ Qab Qaj QN Qlk Qar.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Section Gap.
Context(bs tx msg fence first:word 64).
Local Abbreviation L:=(YEu bs tx msg fence first).
Local Abbreviation Ready:=(YgY7 bs tx msg fence first).
Definition Ygfi(f:decl 64) (h t:S) (r:option(result 64)):Prop:=let body:=Yh f in let prefix:=before_mark Yb8 body in(exists ex,evaluate(prefix,h)=(Some(Exception(strlit "EvmErr")ex),t) /\~L t) \/ (exists pre,evaluate(prefix,h)=(None,pre) /\ (~Ready pre \/exists u target ev,caller_path Yb8 target u body h/\ Yx pre=Yx u/\Ready u/\YgfA f h u t ev r)).
Lemma Ygfj(start h t y:S)f r pl rows n bo arr log buf address lo: (f=guestFn_op_call \/f=guestFn_op_callcode) ->mapped h ->evaluate(Yh f,h)=(r,t) -> ((exists val,r=Some(panSem.Return val) /\Yj y=Yj t) \/ (exists ex z v,r=Some(Exception(strlit "EvmErr")ex) /\Yj z=Yj t/\ FLOOKUP(locals z)(strlit "err")=Some ex/\evaluate(Yxl,z)=(None,v) /\Yj y=Yj v)) ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached(Yh f)h Ybn en ->YZ en) -> ~L t ->~L y ->Ygfi f h t r.
Proof.
intros Kind M Run End Post Arena Lost Bad.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
destruct(Ygeq h t f r bs(fun _=>True)Kind Flow Run(fun _ _=>Logic.I))as[(ex&Early&_)|(target&pre&u&last&Cut&Exec&Data&Path&At&Bind&Exit&_)].
{ left;exists ex;auto. }
right;exists pre;split;[exact Exec|].
destruct(classic(Ready pre))as[Ok|No];[right|now left].
pose proof(evaluate_invariants _ _ _ _ Exec)as(D&_&B&_).
pose proof(path_mapped _ _ _ _ M At)as Mu.
pose proof(YgY8 bs tx msg fence first pre u Data(eq_trans(proj2 Mu)(eq_trans(eq_sym(proj2 M))(eq_sym D))) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym B))Ok)as New.
destruct New as(Old&ev&rec&Fr&Gap&Stack).
exists u,target,ev;refine(conj Path(conj Data(conj(conj Old(ex_intro _ ev(ex_intro _ rec(conj Fr(conj Gap Stack)))))_))).
assert(No:~Yuw ev rec u last).
{ intro W;apply Bad.
destruct End as[(v&_&Eq)|(ex&z&v&_&Z&Err&Catch&Fin)].
- exact(YgXv start u y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Post(proj1(proj1 Stack))(proj1(proj2(proj1 Stack))) (YvR ev rec u last y W(YHl ev rec last y(eq_trans Eq Exit)(proj1(proj1 W))))Old).
- exact(Ygf9 start y bs pl rows n bo arr tx log buf address msg fence first lo Post u last z v ev rec ex(YI _ _ _ _ Bind Mu)Stack W(eq_trans Z Exit)Err Catch Fin Old). }
enough(YgfA f h u last ev r)as(en&mid&val&Eq&Reach&A&G&Gen&E&Addr).
{ exists en,mid,val;exact(conj Eq(conj Reach(conj A(conj G(conj Gen(conj(eq_trans Exit E)Addr)))))). }
destruct Kind as[->| ->].
- destruct Y41 as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,call_tail_shape in At,Bind.
exact(YgfD _ h u last ev rec M Fr Gap Stack No YCZ Yvi r(or_intror eq_refl)(or_intror eq_refl)Ft At Bind Flow Arena).
- destruct cc_cut as(C&Sh&Ft);rewrite C in Cut;injection Cut as<-.
rewrite Sh,cc_tail_shape in At,Bind.
exact(YgfD _ h u last ev rec M Fr Gap Stack No YAh cc_pay r(or_introl eq_refl)(or_introl eq_refl)Ft At Bind Flow Arena).
Qed.
End Gap.
Import Qbf6 QbcP Qft FrameIterationWork QY.
Definition Ygfk bs tx msg fence first y op h t r:=remaining_launch bs tx msg fence first y op h t r/\ ((op=241 \/op=242) ->Ygfi bs tx msg fence first(Yax op)h t r).
Lemma Ygfl(start s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:mapped s ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo y -> (forall en,reached YR s Ybn en ->YZ en) -> ~YEu bs tx msg fence first y ->YzT s y(remaining_launch bs tx msg fence first y) ->YzT s y(Ygfk bs tx msg fence first y).
Proof.
intros M Post Arena Bad(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run&Gap&End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Gap _)End))))))))).
intro Op.
pose proof(reached_trans _ _ _ _ _ _ Site Path)as At.
refine(Ygfj bs tx msg fence first start h t y(Yax(w2n b))r pl rows n bo arr log buf address lo _(path_mapped _ _ _ _ M At)Run End Post(fun en R=>Arena en(reached_trans _ _ _ _ _ _ At R)) (proj1(proj2(proj2 Gap)))Bad).
destruct Op as[->| ->];[now left|now right].
Qed.
End Qbf7.
Module Qbf8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qlu Qbe9 QbX7 QbcF Qp2 QoZ Q18 QbeJ QmB Qbec QbeH QbX9 Q9A Qbca QbeI QO0 QbeG QbZA Q7X QE5 QbWs Qbe6 QqS QcE Qas QzG QZ QT Qb1 Qan QaF FrameIterationWork Qap QbJ Qbl QaG Qft Qah Qzs QaE QoL Qbo QmL QQ Qbu Qac Qai QJ Qab QY QN QG Qaz Qae QdB Qar.
Import Qc5 QbeZ Qbej Qbed BBCopy QaM QbD.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Ygfm(s:S):Prop:=forall d op h pre r,reached YR s Yz d ->Yj d=Yj s -> (op=241 \/op=242) ->reached Yz d(Yh(Yax op))h ->Yj h=Yj s ->evaluate(before_mark Yb8(Yh(Yax op)),h)=(r,pre) ->YaX r ->exists ev rec,YH ev/\w2n rec+104<=w2n ev/\ YaE s ev rec/\YaE pre ev rec/\ Yl pre ev 112=Yl s ev 112/\Yfz s pre bs tx msg fence first/\ YFi s pre ev bs pl rows n bo arr tx log buf address msg fence first lo/\ YEu bs tx msg fence first pre/\ (YgMT h pre ev/\Ybu pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\ FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) /\sourceBase<=w2n bs) /\Yqc pre ev rec/\ (exists tail root stack,YaC pre ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ (exists hp,Yn pre hp/\w2n tx+72<=w2n hp/\w2n msg+176<=w2n hp/\w2n hp<=scratchStart/\Ylc bs pl rows n bo arr tx log buf msg fence first pre)) /\ (forall target u t rv,caller_path Yb8 target u(Yh(Yax op))h ->evaluate(Yh(Yax op),h)=(Some(panSem.Return rv),t) ->YgeM u ev) /\ (forall t,Ygcy pre t bs tx msg fence first ->YEu bs tx msg fence first t).
Lemma Ygfn input ctxt s0 k sys lower x kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start main sys ->reached main sys YR(dec_clock x) ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->w2n(YE bs)+64<=w2n log ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->YZ x ->storage_layout start x bs pl rows n bo arr tx log buf address msg fence first lo kb ->Ygn start bs pl rows n bo arr tx log buf address msg fence first lo x ->Yb4 start x ->YfD bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first(dec_clock x) ->Yb7 x tx ->YEu bs tx msg fence first(dec_clock x) ->log_ready x bs tx msg fence first -> (forall h,Yj h=Yj x ->YeD h) ->Ygfm(dec_clock x).
Proof.
intros D start main U P Sys SysIter Time Sponge KeyGap Before After Arena Cx Sep0(e0&bankrec&t0&b0&st0&Bank&_&_&_&_&Buf&_)Joint TxOrder Old Logs Range d op h pre r LocalSite Frame Op LocalHit H Exec Flow.
pose proof(reached_trans _ _ _ _ _ _ SysIter LocalSite)as Dispatch.
pose proof(reached_trans _ _ _ _ _ _ Sys Dispatch)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys SysIter))as Mx.
pose proof(YZs start bs pl rows n bo arr tx log buf address msg fence first lo x Sep0)as Sep.
destruct Sep as((((ev&rec&tail&root&stack&Live&Nest&Spill&_) &X) &CR) &Owned&_).
pose proof(proj1 Live)as(Ev&Cur&_).
destruct(X ev rec tail(conj Ev(conj Cur Spill)))as((l&Xs) &_).
destruct(YaK _ _ _ Nest)as((Fr&Gap&_) &_).
assert(LayoutTick:storage_layout start(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo kb)by exact(Yj6 start x(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Before After eq_refl Cx).
pose proof Joint as Joint0.
pose proof(proj1(proj1 Bank))as Ev0.
assert(e0=ev)by(change(YF x ev)in Ev;unfold YF in Ev,Ev0;rewrite Ev in Ev0;now injection Ev0).
subst e0.
destruct Joint as(Ix& (child&rec0&aa&ak&Fr' &Lo&Sep' & (E' &R' &_) &Linked) &_).
assert(child=ev)by(unfold YF in E',Ev;rewrite Ev in E';now injection E').
subst child.
pose proof(proj1 Linked)as(hp&_&_&_&Hp&_&Hi&BT&TF&FM&MF&FH&Bs&Ts&_).
assert(Bsd:FLOOKUP(globals d)(strlit "bs")=Some(ValWord bs))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Bs).
assert(Tsd:FLOOKUP(globals d)(strlit "ts")=Some(ValWord tx))by(rewrite(f_equal globals Frame:globals d=globals(dec_clock x));exact Ts).
pose proof(YfT input ctxt s0 k _ bs tx D Site Bsd Tsd BT ltac:(lia))as Order.
assert(Kind:Yax op=guestFn_op_call \/Yax op=guestFn_op_callcode)by(destruct Op as[->| ->];[left|right];reflexivity).
pose proof(reached_trans _ _ _ _ _ _ Dispatch LocalHit)as Hit.
pose proof(YQO(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge KeyGap After Order LayoutTick)as Safe.
pose proof(ex_intro _ aa(ex_intro _ ak Linked):QmL.Ykw(dec_clock x)bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ev)as Init.
pose proof(reached_trans _ _ _ _ _ _ Sys Hit)as Origin.
pose proof(path_mapped _ _ _ _ M Origin)as Mh.
assert(Eh:YF h ev)by(change(YF(Yj h)ev);rewrite H;exact Ev).
pose proof(conj Ix(conj TxOrder(proj1(proj2 Old))):Ylc bs pl rows n bo arr tx log buf msg fence first(dec_clock x))as Seed.
pose proof(proj1 Old ev Ev)as Target.
assert(Ok:YFi(dec_clock x)pre ev bs pl rows n bo arr tx log buf address msg fence first lo).
{ apply NNPP;intro Missing.
apply(YgdW(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgdV(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op Mh Eh H Arena Init Seed Target).
apply(YgdT(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h(Yax op)ev lower kb D Sys Hit U P Time Sponge Order Before After LayoutTick).
apply(YgdR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys h op ev lower D Sys Hit U P Time Sponge Order Op Mh H Arena Init Ix).
apply(YgYv(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo h op ev Op H Arena Init Mh Before After Safe).
refine(YgSR(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo start h pre _ r ev root stack rec tail l kb Kind Origin H Exec Flow Before After M Buf Arena Mx Nest Xs LayoutTick Init Safe Seed _).
intros(_&_&GoodPre);exact(Missing GoodPre). }
destruct(YgeI(dec_clock x)bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower h pre op r ev rec kb D Sys Hit U P Time Sponge Order Op H Exec Flow Before After Buf Arena Fr Gap(proj1 Xs)LayoutTick Init Safe Seed Target)as(((((Pres&Stack&_&Slot) & (_&a&b&New) & (IxPre&OrderPre&Marks) &Msg&High) &_) &Keep) &Sender&Watch).
exists ev,rec;refine(conj Fr(conj Gap(conj(proj1 Xs)(conj Stack(conj Slot(conj Pres(conj Ok _))))))).
pose proof(Ygcw(dec_clock x)pre ev rec tail root stack l hp bs pl rows n bo arr tx log buf address msg fence first lo Nest Xs Hp Hi Ok High Keep Slot)as Up.
assert(Handles:forall i,List.In i[32;152;160] ->Yl pre msg i=Yl(dec_clock x)msg i).
{ intros i[<-|I];[exact Msg|].
refine(YZp(dec_clock x)pre ev msg(proj2(proj2 Linked)) (proj2(proj2 New))_ i ltac:(cbn in I;lia)).
intros j J;exact(proj2(proj2(proj2 Up))j ltac:(cbn;lia)). }
split.
- refine(YgXi(dec_clock x)pre ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj1 Stack)_(Y6o _ _ _ _ _ _ _ Pres)Handles(fun i I=>Keep i ltac:(lia))Slot(fun _=>Marks)Old).
intros q([(i&Small& ->)|Above] &Ne);[|exact(High q Above)].
apply Keep;lia.
- split.
{ destruct LayoutTick as(ws&item&L&_&_&_&_&_&_&Rows).
destruct(Y8J pre bs pl rows n bo arr tx log buf address msg fence first lo L(proj1(proj2 Ok)L Rows) (proj1 IxPre)OrderPre Marks)as(Tables&Journal).
assert(BaseLow:sourceBase<=w2n bs)by(change(2701132496<=w2n bs)in Sponge;unfold sourceBase;lia).
split;[|exact(conj Tables(conj Journal BaseLow))].
exists bs,pl,rows,n,bo,arr,tx,log,(BuilderKeyBuffer buf),msg,fence,first.
exact(conj Tables(conj Journal(YgMf(dec_clock x)h pre ev bs pl rows n bo arr tx log buf msg fence first Fr H Seed Target(conj Msg High)))). }
split;[exact(YVY _ _ _ _ Up(YRT _ _ _(proj1(proj1(proj2 Xs)))))|].
split.
{ exists tail,root,stack;split.
- exact(conj(proj1(proj1 Stack))(conj(proj1(proj2(proj1 Stack))) (Ygd7(dec_clock x)pre ev rec tail root stack(conj Ev(conj Cur Spill))Nest Up))).
- split;[exact Nest|].
destruct(proj1 New)as(hp1&_&_&_&Hp1&_&Hi1&_&AA&BB&CC&DD&_).
change(w2n hp1<=scratchStart)in Hi1;exists hp1;refine(conj Hp1(conj _(conj _(conj Hi1(conj IxPre(conj OrderPre Marks))))));lia. }
split.
{ intros target u t rv Path Run.
refine(Yged op h t u ev rv target Op Mh Fr Eh _ _(Range h H)Run Watch Path _).
- change(Yad(Yj h)ev);rewrite H;exact Buf.
- change(YZ(Yj h));rewrite H;exact Arena.
- intros next;exact(YgeF op h next u ev rec target Op(proj1 Mh)Fr Gap Sender). }
intro t.
exact(Ygcz(dec_clock x)pre t ev rec tail root stack bs tx msg fence first(conj Ev(conj Cur Spill))Nest(proj1(proj2(proj1(proj2 Xs)))) (proj2(proj2 Linked)) (proj1(proj1(proj2 Xs))) (Yta x(dec_clock x)_ _ _ _ _ _ eq_refl(Logs ev Ev)) (proj1 Stack)Up Pres Handles Old).
Qed.
End Setup.
End Qbf8.
Module Qbf9.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qbe9 Qbdv QbX5 Q18 QGJ QZ QT Qb1 Qap QbJ QaG QQ Qbu Qhb Qai QjF QdI QJ QaU Qab Qaj QY QN Qc5 QG Qlk Qar.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygfo(pre en mid:S)ev rec tail root stack:mapped en ->YZ en ->Yx en=Yx pre ->YH ev ->w2n rec+104<=w2n ev ->YaE pre ev rec ->YaC pre ev rec tail ->nested_frames root stack((ev,rec)::tail) ->Yqc pre ev rec ->YgMN en ->evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) ->Ygd9 false en mid ev rec tail root stack.
Proof.
intros M Arena Data Fr Sep Stack Chain Nest Log Rows Gen.
pose proof(YeG pre en ev rec Data Stack)as St.
assert(L:Yqc en ev rec).
{ unfold Yqc,Yl;rewrite(f_equal fst Data:memory en=memory pre);exact Log. }
assert(C:YaC en ev rec tail).
{ exact(conj(proj1(proj1 St))(conj(proj1(proj2(proj1 St))) (Yhj pre en ev rec _(f_equal fst Data) (proj2(proj2 Chain))))). }
exact(YgdA false en mid ev rec tail root stack C Nest M Arena Fr Sep St L(YgcV false en mid ev rec(proj1 M)Arena Fr Sep St L Logic.I Gen)Rows).
Qed.
Lemma Ygfp input ctxt s0 k lower(entry en:S)cr child msg:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start(Yh guestFn_frame_start)entry ->lower<=clock(snd(evaluate(Yh guestFn_frame_start,entry))) ->YF entry child ->YH child ->Yl entry child 112=panSem.Word msg ->scratchStart<=w2n cr ->Ygd8 false entry child cr msg ->reached(Yh guestFn_frame_start)entry prologue en ->Yj en=Yj entry ->forall a,w2n cr<=w2n a ->YxS en a.
Proof.
intros D start U P At Time Ev Fr Ptr Lo(Rows&Order&_)R F a High.
destruct(evaluate(prologue,en))as[r last]eqn:Body.
pose proof(YaP _ _ _ _ R)as End;rewrite Body in End;cbn[snd]in End.
refine(Yfz7 input ctxt s0 k lower en r last child msg D U P(reached_trans _ _ _ _ _ _ At R)Body ltac:(lia)_ Fr _ _ a ltac:(lia)_).
- change(YF(Yj en)child);now rewrite F.
- change(Yl(Yj en)child 112=panSem.Word msg);now rewrite F.
- destruct Rows as(bs&pl&rows&n&bo&arr&tx&log&builder&anchor&fence&first&sender&recipient&Tables&Journal&From&To&A&B).
exists bs,pl,rows,n,bo,arr,tx,log,builder,anchor,fence,first,sender,recipient.
split.
+exact(Yd0 entry en _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)F) (f_equal memaddrs F)(f_equal be F)Tables).
+unfold Yl;rewrite(f_equal globals F:globals en=globals entry),(f_equal memory F:memory en=memory entry);auto.
- rewrite(f_equal globals F:globals en=globals entry).
destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
Qed.
End Qbf9.
Module QbfA.
Import Qaq.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbBM Qil QjF QdI QG Qaf QJ SiteTracker Qj9 Qag QY Qr8 QT QN Qap.
Open Scope N_scope.
Local Abbreviation emitter:=(Yh guestFn_emit_transfer_log).
Import QbBk QbBK Q0S QaG Qaa QcK QzX QdF Qna QvO QiK Qag.
Import lemmas.
Theorem Ygfq input ctxt s0 k p q x args b ls rt ev floor addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in code start=Yi ->reached QG.entry_call start prologue p ->YF p ev ->YH ev ->scratchStart<=w2n floor ->scratchStart<=w2n addr ->(w2n addr<=w2n floor \/w2n ev<=w2n addr) -> (forall site caller actual,reached prologue p site caller ->YJ site(strlit "emit_transfer_log")actual ->Yhy caller ev floor) ->reached prologue p q x ->YJ q(strlit "emit_transfer_log")args ->entry_call x(strlit "emit_transfer_log")args b ls rt ->YpO addr x b ls.
Proof.
intros D start C Root Ev Fr Low Scratch Above Live At Here Enter.
pose proof(YN _ _ C _ _ Root)as Cp.
refine(YfBv input ctxt s0 k prologue p q x args b ls rt addr D Root At Here(YN _ _ Cp _ _ At)Enter Scratch _).
intros site u xs bd als art Visit Called Cu Entry r t Run Flow.
destruct(YcD u t _ _ _ _ _ r Cu ProofBatch0084.Qna.append_quiet Entry Run Flow)as(value& ->).
destruct(YfBT p u site xs Cp Visit Called)as(pr&caller&actual&locs&sh&Before&_&Call&E&Inner).
set(en:=set_locals locs(dec_clock caller))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Before Call E)as To.
assert(Fresh:Yhy en ev floor)by exact(Live pr caller actual Before Call).
destruct(YfEL input ctxt s0 k en u site xs ev floor D C(reached_trans _ _ _ _ _ _ Root To)Fr Fresh Low Inner Called)as(l&data&Old&Gap&Span&Field&Data&Count&Cap).
destruct(ProofBatch0084.Qna.YfRu p u site xs Cp Visit Called)as[expr ->].
pose proof(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)Visit))as Key.
destruct(YdG u _ _ _ _ _ _ _ _ 0%nat _ _ Cu Entry ProofBatch0082.QbBk.decl eq_refl eq_refl)as(w& -> &Read&Owner).
change(FLOOKUP(globals u)(strlit "ev")=Some(ValWord w))in Read;rewrite Key,Ev in Read;injection Read as<-.
destruct(YdG u _ _ _ _ _ _ _ _ 1%nat _ _ Cu Entry ProofBatch0082.QbBk.decl eq_refl eq_refl)as(log&_&_&Log).
apply(YcNi(set_locals als(dec_clock u))t ev log l data(n2w 0)(n2w 4)value Cu Owner Log Field Data Count Cap ltac:(vm_compute;reflexivity)Run addr).
- intro Bad;apply(f_equal w2n)in Bad;rewrite Yq in Bad by(pose proof(w2n_lt ev);lia);lia.
- rewrite word_mul_n2w,(proj1 WORD_ADD_0);intro Bad;subst addr;lia.
Qed.
Import Qab QbF.
Import QaV Qil SiteTracker.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Q6Y Q3h Q0S QAP QdI QiK Qap Qaa QG Qaf QJ Qaq QY QjF QaG QN QT.
  Theorem paid_prologue_band input ctxt s0 k p z outcome child floor a lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->Yhy p child floor ->scratchStart<=w2n floor ->w2n floor<w2n child ->scratchStart<=w2n a -> (w2n a<=w2n floor \/w2n child<=w2n a) ->evaluate(prologue,p) = (outcome,z) ->Yah outcome ->lower<=clock z -> (forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "move_ether")args ->QJ.entry_call x(strlit "move_ether")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yah r ->lower<=clock y ->forall w, (w=a \/w2n floor<w2n w) ->memory y w=memory x w) -> (forall site x args b ls rt r y,reached prologue p site x ->YJ site(strlit "run_precompile")args ->QJ.entry_call x(strlit "run_precompile")args b ls rt ->evaluate(b,set_locals ls(dec_clock x)) = (r,y) ->Yah r ->lower<=clock y ->memory y a=memory x a) ->memory z a=memory p a.
Proof.
intros D start Root Active Record Fresh Low Before Scr High Run Flow Clock Move Precompile.
assert(Code:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(AtEmitter:forall site x args,reached prologue p site x ->YJ site(strlit "emit_transfer_log")args ->Yhy x child floor).
{ intros site x args At Call.
apply(YuF p x child floor Record Fresh).
intros w Later.
refine(YZn input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Call)).
- rewrite Run;exact Clock.
- intros. eapply Move;try eassumption;now right. }
apply(YfEn p z a lower outcome(YN _ _ Code _ _ Root)Run Flow Clock).
intros site f args x b ls rt r y Writer Call At Entry Eval Good Time.
unfold YIC,YbNL in Writer.
cbn[existsb]in Writer.
repeat rewrite orb_true_iff in Writer.
destruct Writer as[W| [W| [W|W]]];try discriminate W;apply bool_decide_spec in W;subst f.
- exact(Move site x args b ls rt r y At Call Entry Eval Good Time a(or_introl eq_refl)).
- exact(Ygfq input ctxt s0 k p site x args b ls rt child floor a D Code Root Active Record Low Scr High AtEmitter At Call Entry r y Eval Good).
- exact(Precompile site x args b ls rt r y At Call Entry Eval Good Time).
Qed.
End QbfA.
Module QbfB.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qbe9 Q18 QbX1 Qbdr Qbe6 QZ QT Qea Qvj Qhh Qaa Qap QaG Qah QaQ QbP QbFQ QQ Qac QJ Qab QY QN QG QbGE Qk1 Qih Qlk Qa7 Qbf9 QbfA Qil Qai QdI QjF QbC7 Qj9 Qag Qca Qf5 QbCE QlX Qaf QaV QbF QbeA.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma Ygfr input ctxt s0 k lower(s t:S)child cr msg out:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->reached QG.entry_call(set_clock k s0)(Yh guestFn_frame_start)s ->YF s child ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord cr) ->YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->Yl s child 112=panSem.Word msg ->Ygd8 false s child cr msg ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return out),t) ->YF t child/\FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\ (forall a,YPS child cr a ->memory t a=memory s a) /\ (forall i,i=72 \/i=80 ->Yl t cr i=Yl s cr i) /\ Yl t child 112=Yl s child 112.
Proof.
intros D U P Time R Ev Cur Fr Lo Gap Ptr Q Run.
assert(Top:mapped(set_clock k s0)).
{ split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ Top R)as M.
pose proof(Ye8 input ctxt s0 k _ _ s(strlit "evm_empty")D R(or_introl eq_refl))as Em.
assert(Room:w2n child+280<=dimword 64).
{ destruct Fr as(_&Hi&_);change(w2n child+280<=2965299200)in Hi;change(dimword 64)with 18446744073709551616;lia. }
assert(Protect:forall a,w2n cr<=w2n a ->(w2n a<=w2n cr+103 \/w2n child<=w2n a) ->YfGj child a ->forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->memory z a=memory en a).
{ intros a Low Band Obs en z r Rp Frame Body Flow.
pose proof(Ya7 _ _ _ _ _ _ _ _ Rp Run Body)as T.
assert(Site:=reached_trans _ _ _ _ _ _ R Rp).
assert(Ce:code en=Yi)by exact(YN _ _(proj1 M)_ _ Rp).
assert(Even:YF en child)by(change(YF(Yj en)child);now rewrite Frame).
assert(Floor:w2n(cr+n2w 103)%w=w2n cr+103)by(rewrite Yq by lia;reflexivity).
assert(Above:scratchStart<=w2n a)by lia.
refine(paid_prologue_band input ctxt s0 k en z r child(cr+n2w 103)%w a lower D Site Even Fr _ ltac:(lia)ltac:(lia)Above ltac:(lia)Body Flow ltac:(lia)_ _).
- change(Yhy(Yj en)child(cr+n2w 103)%w);rewrite Frame;exact(proj2(proj2 Q)).
- intros site x args b ls rt o y At Call Entry Eval Good _ w Later.
exact(Ygfp input ctxt s0 k lower s en cr child msg D U P R ltac:(rewrite Run;exact Time)Ev Fr Ptr Lo Q Rp Frame w ltac:(destruct Later as[->|H];lia)site x args b ls rt At Call Entry o y Eval Good).
- intros site y args b ls rt o v AtY Call Entry Eval Good _.
assert(Ay:FLOOKUP(globals y)(strlit "ev")=Some(ValWord child)).
{ rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Ce(proj1 prologue_keeps_active)AtY));exact Even. }
assert(Cy:code y=Yi)by exact(YN _ _ Ce _ _ AtY).
assert(Target:b=Yia)by(rewrite(Qca.entry_body y _ _ _ _ _ Cy Entry);reflexivity).
subst b.
exact(YfGz input ctxt s0 k site y args ls rt child a o v D(QY.reached_trans _ _ _ _ _ _ Site AtY)Call Entry Ay Fr Above Obs(Y5R a Above)Eval Good). }
assert(Watch:forall a,YPS child cr a ->FLOOKUP(globals t)(strlit "cur_cont")=Some(ValWord cr) /\memory t a=memory s a).
{ intros a A.
assert(B:w2n cr<=w2n a/\ (w2n a<=w2n cr+103 \/w2n child<=w2n a)).
{ destruct(proj1 A)as[(i&I& ->)|Hi];[rewrite Yq by lia|];lia. }
refine(Y4x s t child cr a out M Em Ev Cur Fr Gap _(Protect a(proj1 B)(proj2 B)(or_introl(or_introl(YdzQ child cr a Gap(proj1 A)))))Run).
split;[|exact(proj2 A)];intros i I.
apply YWr;[exact(YdzQ child cr a Gap(proj1 A))|exact Room|cbn[List.In]in I;intuition lia]. }
split;[exact(YfaS s t child out M Ev Run)|].
split;[|split;[exact(fun a A=>proj2(Watch a A))|]].
2: { split.
- intros j J.
refine(proj2(Y4x s t child cr(cr+n2w j)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply(f_equal(@w2n 64))in Eq;cbn in I;rewrite !Yq in Eq by lia;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
left;left;left;rewrite Yq by lia;lia.
- refine(proj2(Y4x s t child cr(child+n2w 112)%w out M Em Ev Cur Fr Gap _ _ Run)).
+split.
*intros i I Eq;apply YdI in Eq;change(dimword 64)with 18446744073709551616 in*;cbn in I;lia.
*intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
+apply Protect;[rewrite Yq by lia;lia|rewrite Yq by lia;lia|].
right;exists 112;auto. }
refine(proj1(Watch(cr+n2w 8)%w _)).
split;[left;exists 8;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by lia;lia.
Qed.
Theorem Ygfs input ctxt s0 k lower(s t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->YC QG.entry_call(set_clock k s0)lower ->YB QG.entry_call(set_clock k s0)lower ->lower<=clock t ->evaluate(Ybn,s)=(Some(panSem.Return(ValWord(n2w 1))),t) ->reached QG.entry_call(set_clock k s0)Ybn s ->YH ev ->w2n rec+104<=w2n ev ->Yqc s ev rec ->Ygd9 false s t ev rec tail root stack ->YgdE s t ev rec tail.
Proof.
intros D U P Time Gen R Fr0 Sep Log(entry&final&child&cr&msg&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&Above&Size&Ptr&Q&Args&_&_&_&_&Tag&Chain&Nest&Up&Output&_).
pose proof(Ya7 _ _ _ _ _ _ _ _ At Gen Run)as Tf.
destruct(Ygfr input ctxt s0 k lower entry final child cr msg out D U P ltac:(lia) (reached_trans _ _ _ _ _ _ R At)Ev Cur Fr Lo Gap Ptr Q Run)as(E&C&Keep&Extra&Msg).
pose proof(f_equal fst End:memory t=memory final)as Mem.
pose proof(f_equal snd End:globals t=globals final)as G.
assert(Same:forall a,YPS child cr a ->memory t a=memory entry a)by(intros a A;rewrite Mem;exact(Keep a A)).
assert(High:forall a,w2n child+280<=w2n a ->memory t a=memory entry a).
{ intros a H;apply Same;split;[now right|].
intro Eq;subst a;rewrite Yq in H by(pose proof(w2n_lt child);lia);lia. }
exists child,cr,msg.
split.
- split;[now rewrite G|split;[now rewrite G|]].
exact(YqU entry t child cr _ _(proj2(proj2 Chain)) (proj1(Yra _ _ _ _ _ Nest))Same).
- split.
+refine(eq_trans(Same(cr+n2w 16)%w _)Tag).
split;[left;exists 16;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+split.
*refine(Ygcx s entry t ev rec Up _).
apply(YgcN entry t ev rec rec Fr0 Sep(N.le_refl _) (YVY _ _ _ _ Up Log)).
intros a H _;apply High;lia.
*split;[unfold Yl;rewrite Mem;exact(eq_trans Msg Ptr)|].
split.
2:{ refine(conj Above(conj Size _));intro Fits.
refine(holds_local _ _ _ _(Output Fits)).
intros a[(i&I& ->)|(i&I& ->)].
- apply High;pose proof(w2n_lt ev);destruct Fr0 as(_&Roof&_).
change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;cbn in I;lia);lia.
- destruct I as[<-|I].
+apply Same;split;[left;exists 48;split;[lia|reflexivity]|].
intro Eq;apply(f_equal(@w2n 64))in Eq;rewrite !Yq in Eq by(pose proof(w2n_lt child);lia);lia.
+rewrite Mem;apply Extra;cbn in I;lia. }
intros a b A B;unfold Yl;rewrite !High by(rewrite Yq by(pose proof(w2n_lt rec);lia);lia).
exact(Args a b A B).
Qed.
End QbfB.
Module QbfC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX5 QbX7 QbX6 QbcP QbcF Q3c Qbf7 Qbf8 QbcO Qbf6 Qbe6 QzG QT Qbl QaG Qft QaM QQ Qbc Qac QJ Qab Qaj QY QN Qlk.
Import Q18 QbfB Qbf9 QbeA Qbe9 Qai Qar FrameIterationWork QG QaU QbJ QZ.
Import Qbed Qbe7.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition Ygft bs tx msg fence first y op(h t:S)r:Prop:=let body:=Yh(Yax op)in remaining_launch bs tx msg fence first y op h t r/\ ((op=241 \/op=242) ->exists pre u target ev en mid value,evaluate(before_mark Yb8 body,h)=(None,pre) /\ caller_path Yb8 target u body h/\Yx pre=Yx u/\ YgY7 bs tx msg fence first u/\r=Some(panSem.Return value) /\ reached body h Ybn en/\YF en ev/\Yx en=Yx u/\ evaluate(Ybn,en)=(Some(panSem.Return(ValWord(n2w 1))),mid) /\ Yj t=Yj mid/\Yj y=Yj mid/\ YFe u en/\(YgeM u ev ->Ygd0 en ev) /\YgMN en/\ (exists rec tail root stack,YaC pre ev rec tail/\ Ygd9 false en mid ev rec tail root stack/\YgdE en mid ev rec tail) /\ ~Ygcy pre mid bs tx msg fence first).
Lemma Ygfu input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YR s ->lower<=clock(snd(evaluate(YR,s))) -> (forall en,reached YR s Ybn en ->YZ en) ->mapped s ->Ygfm bs pl rows n bo arr tx log buf address msg fence first lo s ->YzT s y(Ygfk bs tx msg fence first y) ->YzT s y(Ygft bs tx msg fence first y).
Proof.
intros D start U P Iter Time Arenas M Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Rest&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj Rest _)End))))))))).
intro Op.
destruct(Gap Op)as[(ex&Early&Bad)|(pre&Exec&Cases)].
{ destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Early eq_refl)as(ev&rec&_&_&_&_&_&_&_&Now&_);exact(False_rect _(Bad Now)). }
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)as(ev&rec&Fr&Sep&Old&Stack&_&_&_&Now& (Input&_) &Log& (tail&root&stack&Chain&Nest&_) &_&Recover).
destruct Cases as[NotReady|(u&target&e&Origin&Data&Ready&en&mid&value&Ret&Reach&Act&Eq&Gen&Out&Addresses&Output)].
{ exfalso;apply NotReady;split;[exact Now|exists ev,rec;auto]. }
assert(Y:Yj y=Yj mid).
{ destruct End as[(v&_&F)|(ex&z&v&Err&_)];[exact(eq_trans F Out)|congruence]. }
exists pre,u,target,e,en,mid,value.
refine(conj Exec(conj Origin(conj Data(conj Ready(conj Ret(conj Reach(conj Act(conj Eq(conj Gen(conj Out(conj Y(conj Addresses(conj Output _))))))))))))).
assert(Rows:YgMN en).
{ refine(YgMS _ _ _ _ _ _ Exec Reach Data(eq_trans Eq(eq_sym Data))Addresses _).
refine(YgMV h pre u ev(Yax(w2n b))target _(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Site Path))Fr _ Origin Input).
+destruct Op as[->| ->];[now left|now right].
+change(YF(Yj h)ev);rewrite E;exact(proj1(proj1 Old)). }
split;[exact Rows|split].
- assert(Same:Yx en=Yx pre)by exact(eq_trans Eq(eq_sym Data)).
assert(A:YF en ev).
{ unfold YF;rewrite(f_equal snd Same:globals en=globals pre);exact(proj1(proj1 Stack)). }
unfold YF in Act,A;rewrite A in Act;injection Act as<-.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Reach))as R.
pose proof(Ygfo pre en mid ev rec tail root stack(path_mapped _ _ _ _ M R) (Arenas en R)Same Fr Sep Stack Chain Nest Log Rows Gen)as Opened.
exists rec,tail,root,stack;refine(conj Chain(conj Opened _)).
pose proof(YaP _ _ _ _ R)as Bound;rewrite Gen in Bound;cbn[snd]in Bound.
refine(Ygfs input ctxt s0 k lower en mid ev rec tail root stack D U P ltac:(lia)Gen(reached_trans _ _ _ _ _ _ Iter R)Fr Sep _ Opened).
unfold Yqc,Yl;rewrite(f_equal fst Same:memory en=memory pre);exact Log.
- intro Sw;apply(proj1(proj2(proj2 Rest))).
exact(YgXg bs tx msg fence first mid t Out(Recover mid Sw)).
Qed.
End QbfC.
Module QbfD.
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
Import alignment.
Import SourceSemantics Parameters.
Import Qoa QbeA Qbe9 QbcF Qbe7 QbX9 QEF Qbdr Qbe6 QZ Qaa Qap QbJ Qaj QN QCi QbX5 QO0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma Ygfv(pre en t:S)ev rec tail bs pl rows n bo arr tx log buf msg fence first:Yx pre=Yx en ->YaC pre ev rec tail ->Ylc bs pl rows n bo arr tx log buf msg fence first pre ->YgMN en ->YgdE en t ev rec tail ->Ygd0 en ev ->You pre t bs tx msg fence first ->Ygcy pre t bs tx msg fence first.
Proof.
intros Data Chain Tables(bs' &pl' &rows' &n' &bo' &arr' &tx' &log' &builder&anchor&fence' &first' &sender&recipient&Index&Journal&From&To&_&Key) (child&cr&cm&Now&Tag&Up&Slot&Args&Low&High&Out)Fits(Pres&Msg&Marks).
destruct(proj1(proj1(proj1 Tables)))as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&_).
destruct(proj1 Index)as(hp' &old' &fresh' &warm' &_&_&_&_&_&_&_&_&Other&_).
rewrite(f_equal snd Data:globals pre=globals en),Other in Bs;injection Bs as ->.
exists ev,rec,tail,child,cr.
refine(conj Chain(conj Now(conj _(conj Pres(conj Msg(conj Marks(conj(Out Fits)(conj _ _)))))))).
- unfold YCU,Yp3,record_words,Yl.
rewrite(f_equal fst Data:memory pre=memory en);exact Up.
- exists cm,recipient;refine(conj Slot(conj(proj2(Args sender recipient From To))(conj Key(or_intror _)))).
rewrite Yq by(pose proof(w2n_lt rec);lia);lia.
- rewrite Tag;discriminate.
Qed.
End QbfD.
Module QbfE.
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
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbX5 QIw QeA QZ QT Qag Qaa Qtt Qa6 QmG QQ QJ Qaj QpW Qnc QN Qc5 Qlk Qae Qby Qa0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
  Lemma Ygfw(pre en entry:S)cm bs pl rows n bo arr tx log builder msg fence first:mapped en ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybn en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YgMN en ->Ybu pre bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->You pre entry bs tx msg fence first/\ Ybu entry bs pl rows n bo arr tx log builder msg fence first/\ FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) /\ exists sender recipient,Yl entry cm 16=panSem.Word sender/\Yl entry cm 32=panSem.Word recipient/\ Ycv bs sender/\Ycv bs recipient.
Proof.
intros M E D B Reach Keys Low Args(bs' &pl' &rows' &n' &bo' &arr' &tx' &log' &builder' &anchor&fence' &first' &sender&recipient&Index&_&From&To&A&C) (R&Ix&Fld&Links)J.
pose proof R as(hp&old&fresh&warm&Ptr&Al&Lim&_&_&_&Size&High&Bs&_).
destruct(proj1 Index)as(hp' &old' &fresh' &warm' &_&_&_&_&_&_&_&_&Other&_).
rewrite<-(f_equal snd E:globals en=globals pre),Other in Bs;injection Bs as ->.
change(w2n hp<=scratchStart)in Lim.
assert(K:forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals pre)key).
{ intros key I;rewrite(Keys _ I);now rewrite(f_equal snd E:globals en=globals pre). }
assert(L:forall a,w2n a+8<=scratchStart ->memory entry a=memory pre a).
{ intros a H;rewrite(Low a ltac:(lia));now rewrite(f_equal fst E:memory en=memory pre). }
assert(Frame:table_heap_frame pre entry hp hp).
{ constructor.
- exact Ptr.
- unfold Yn;rewrite(K _(or_introl eq_refl));exact Ptr.
- exact Al.
- exact(conj(N.le_refl _)Lim).
- exact(K _(or_intror(or_introl eq_refl))).
- exact(K _(or_intror(or_intror(or_introl eq_refl)))).
- exact D.
- exact B.
- intros;apply L;lia. }
pose proof(Yq1 pre entry _ _ _ _ _ _ _ _ _ _ _ _ hp hp R Ix Fld Links Frame)as Tables.
split.
- split;[intros owns Rt;exact(Yji pre entry _ _ _ _ _ _ Rt D B K L)|split].
+intros i I;apply L;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Tables as(_&_&_&Post);split;apply Post;cbn[Qa0.tx_rows List.In];tauto.
- split;[exact Tables|split].
+assert(Q:keeps_key(strlit "journal")YdE Ybn=true)by(vm_compute;reflexivity).
rewrite(proj2(Yaf _ _(proj2(proj1 journal_globals_fixed))_ _ _ _(proj1 M)Q Reach)), (f_equal snd E:globals en=globals pre);exact J.
+destruct(Args sender recipient From To)as(Snd&Rec).
exists sender,recipient;auto.
Qed.
End QbfE.
Module QbfF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics.
Import QBo Qdp QCi QbZm QbZb QGJ QDl QfK QeA QZ QT Qag Qaw QcK Qaa Qap Qbk QaW QaG Qah Qa6 QmG QaE QvZ Qcd Qbd QaV QQ QbF Qba Qac Qai Qbr Qdf QdF QdI QyB Qaf Qaq Qsi QJ QY QN Qau Qc5 QG Qaz Qbz Qa0.
Open Scope N_scope.
Local Abbreviation move:= (Yh guestFn_move_ether).
Import Parameters.
Local Opaque evaluate Yi guestAst.
Import extra.
  Theorem Ygfx input ctxt s0 k lower en r fin ev msg bs pl rows n bo arr tx log builder anchor fence first sender recipient:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start prologue en ->evaluate(prologue,en)=(r,fin) ->lower<=clock fin ->YF en ev ->YH ev ->Yl en ev 112=panSem.Word msg ->Ybu en bs pl rows n bo arr tx log builder anchor fence first ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->Yl en msg 16=panSem.Word sender ->Yl en msg 32=panSem.Word recipient ->Ycv bs sender ->Ycv bs recipient ->forall site s args body ls rt,reached prologue en site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ybu t bs pl rows n bo arr tx log builder anchor fence first/\ You en t bs tx anchor fence first.
Proof.
intros D start U P Pro Whole Cut Ev Fr Msg Live Journal From To SR RR.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Good).
destruct(Yfu _ _ _ Closed _ _ _ _(proj1 M)Good Qdp.prologue_requires_initialization Pro)as(q&st&Q&Init&Path).
pose proof(Yc7 Yeg _ _ _ _(proj1 M)Init Q)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(YN _ _(proj1 M)_ _ Init)as C.
pose proof(proj1 Live)as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(YyF input ctxt s0 k st prologue en bs tx D Init Path B T Positive)as(j&AfterKey&BeforeTx&J).
destruct journal_globals_fixed as((JStable&JK) & (CapStable&CK)).
rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path)),J in Journal;injection Journal as<-.
destruct(initialized_block_key_address input ctxt s0 k st D Init)as(block&BG&Key).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ C(proj2 block_pointer_after_init)Path)),BG in B;injection B as<-.
destruct initialized_tail_checked as(_&_&_&_&Stable&Keeps&_).
destruct(YDq input ctxt s0 k st D Init)as(buf&_&block' &table&B' &_&Sponge&_).
rewrite BG in B';injection B' as<-.
destruct(Yyj start st M(Yaa _ _ _ D)Init)as(buf' &log' &stop& (_&JJ&Cap&_) &_).
assert(Above:w2n block+80<=w2n(YE block))by(apply Yk3;lia).
assert(Order:Yaj block tx)by(split;lia).
assert(Buf:FLOOKUP(globals en)sk_key=Some(ValWord(YE block)))by(rewrite(proj2(Yaf _ _ Keeps _ _ _ _ C Stable Path));exact Key).
assert(Before:w2n block+80<=w2n j)by lia.
assert(Log:FLOOKUP(globals en)(strlit "journal")=Some(ValWord j))by(rewrite(proj2(Yaf _ _ JK _ _ _ _ C JStable Path));exact J).
assert(Cap0:FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite(proj2(Yaf _ _ CK _ _ _ _ C CapStable Path));exact Cap).
intros site s args body ls rt Visit Here Enter outcome t Run Flow.
pose proof(path_mapped _ _ _ _ M Pro)as Me;pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
destruct(ProofBatch0090.QGJ.loaded_transfer_domains en s site args body ls rt ev msg Me Ev Fr Msg Visit Here Enter)as[Ds Dr].
destruct(YXB en s site args body ls rt ev msg sender recipient Me Visit Here Ev(Ycr en ev 112 Me Fr ltac:(lia)eq_refl)Msg Ds From Dr To Enter)as(-> &Same&Sender&Recipient).
destruct(YcD s t(strlit "move_ether")args move ls rt outcome(proj1 Ms)ltac:(vm_compute;reflexivity)Enter Run Flow)as[v ->].
set(m:=set_locals ls(dec_clock s))in*.
pose proof(Ybz _ _ _ _ _ _ _ _ _ Visit Here Enter)as Move.
pose proof(reached_trans _ _ _ _ _ _ Pro Move)as At.
assert(Dom:memaddrs m=memaddrs en)by(change(memaddrs s=memaddrs en);now rewrite(proj2 Ms),(proj2 Me)).
pose proof(Yd0 en m block pl rows n bo arr tx j builder anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit)Live)as Initial.
assert(G:globals m=globals en)by exact(f_equal snd Same).
assert(Time:lower<=clock t)by exact(N.le_trans _ _ _ Cut(Ya7 _ _ _ _ _ _ _ _ Move Whole Run)).
destruct(YgTR input ctxt s0 k m t v lower block pl rows n bo arr tx j builder anchor fence first sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0))as(Tables&Cov).
split;[exact Tables|].
split.
- intros owns R.
pose proof(Yrx en m block tx anchor fence first Same Dom(reached_byte_order _ _ _ _ Visit))as Pre.
exact(proj1(proj2(YAB en m t block tx anchor fence first Pre Cov)owns R)).
- split.
+intros i I.
assert(Cell:YD anchor 176(anchor+n2w i)%w).
{ unfold YD;rewrite Yq by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia. }
unfold Yl;rewrite<-(f_equal fst Same:memory m=memory en).
exact(proj2(YgT5 input ctxt s0 k m t v lower _ block pl rows n bo arr tx j builder anchor fence first sender recipient D At Initial U P Run Time Sponge Sender Recipient SR RR Order ltac:(rewrite G;exact Buf)Before BeforeTx ltac:(rewrite G;exact Log)ltac:(rewrite G;exact Cap0)Cell)).
+destruct Tables as(_&_&_&Fields).
split;apply Fields;cbn[Qa0.tx_rows List.In];tauto.
Qed.
End QbfF.
Module QDs.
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
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbX5 QIw QZ QT QQ QJ Qaj QpW QN Qc5 Qlk Qby Qa0 Qac Qah Qas QbfE QbfF QbZ Qap QaV Qai QdI Qab Qaq QY QG QaG.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Definition Yzd(x:S):Prop:=Tables x/\Heap x.
Lemma YR5(x y:S):Yj y=Yj x ->Yzd x ->Yzd y.
Proof.
intros E(Tx&R&K&Links).
pose proof(Yd0 x y _ _ _ _ _ _ _ _ _ _ _ _(f_equal(@Yx _)E)(f_equal memaddrs E)(f_equal be E)Tx)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(Ya0 x y _ _ _ _ _ E owns(R owns Init)).
- split.
+intros i I;unfold Yl;rewrite(f_equal memory E:memory y=memory x);exact(K i I).
+destruct Ty as(_&_&_&Fields);split;apply Fields;cbn[Qa0.tx_rows List.In];tauto.
Qed.
Lemma Ygfy input ctxt s0 k lower(en entry p:S)child cm:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn en ->Yx en=Yx pre ->memaddrs entry=memaddrs pre ->be entry=be pre ->reached Ybn en(Yh guestFn_frame_start)entry -> (forall key,List.In key Yzh ->FLOOKUP(globals entry)key=FLOOKUP(globals en)key) -> (forall a,w2n a<scratchStart ->memory entry a=memory en a) ->transfer_arguments en entry cm ->YgMN en ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YF entry child ->YH child ->Yl entry child 112=panSem.Word cm ->reached(Yh guestFn_frame_start)entry prologue p ->Yj p=Yj entry ->lower<=clock(snd(evaluate(prologue,p))) ->Yzd p/\ forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Yzd t.
Proof.
intros D start U P Root Data Dom Byte At Keys Low Args Rows T J Ev Fr Ptr Pro E Time.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
destruct(Ygfw pre en entry cm _ _ _ _ _ _ _ _ _ _ _ _(path_mapped _ _ _ _ M Root)Data Dom Byte At Keys Low Args Rows T J)as(H&Te&Je&sender&recipient&From&To&A&C).
pose proof(YR5 entry p E(conj Te H))as Seed.
split;[exact Seed|].
destruct Seed as(Tp&R&K&Links).
pose proof(reached_trans _ _ _ _ _ _ Root(reached_trans _ _ _ _ _ _ At Pro))as Visit.
destruct(evaluate(prologue,p))as[r last]eqn:Whole;cbn[snd]in Time.
intros site s args body ls rt Reach Here Enter outcome t Run Good.
assert(Cells:forall q i,Yl p q i=Yl entry q i)by(intros;unfold Yl;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
destruct(Ygfx input ctxt s0 k lower p r last child cm bs pl rows n bo arr tx log builder msg fence first sender recipient D U P Visit Whole Time ltac:(unfold YF;rewrite G;exact Ev)Fr(eq_trans(Cells _ _)Ptr)Tp ltac:(rewrite G;exact Je) (eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To)A C site s args body ls rt Reach Here Enter outcome t Run Good)as(Tt&Rt&Kt&Lt).
split;[exact Tt|split;[intros owns Init;exact(Rt owns(R owns Init))|]].
split;[intros i I;exact(eq_trans(Kt i I)(K i I))|exact Lt].
Qed.
End Prologue.
End QDs.
Module QbfG.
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
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbX5 QT Qtt QQ QJ QN Qc5 Qae Qa0 Qac Qas QbfE Qap Qab QG QaG QDs QbXb QbXd Qil Qa4 Qx7 Qby Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygfz(x y:S)hp stop:Ready x ->table_heap_frame x y hp stop ->Ready y.
Proof.
intros((R&Ix&Fld&Links) &Own&K&_)Frame.
pose proof(Yq1 x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop R Ix Fld Links Frame)as Ty.
split;[exact Ty|split].
- intros owns Init;exact(YuI x y _ _ _ _ _ _ _ _(Own owns Init)Frame).
- split.
+intros i I;rewrite<-(K i I).
destruct R as(h&_&_&_&Ptr&_&_&_&_&_&Size&High&_).
destruct Frame as[H _ _ _ _ _ _ _ W].
unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
apply W;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
+destruct Ty as(_&_&_&Fields);split;apply Fields;cbn[Qa0.tx_rows List.In];tauto.
Qed.
Lemma Ygg0 input ctxt s0 k(x y:S)child floor rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in mapped start ->reached QG.entry_call start(Yh guestFn_emit_transfer_log)x ->YH child ->YF x child ->scratchStart<=w2n floor ->Yhy x child floor ->Ready x ->evaluate(Yh guestFn_emit_transfer_log,x)=(Some(panSem.Return rv),y) ->Ready y.
Proof.
intros D start M Reach Fr Ev Lo Fresh Init Run.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
pose proof(path_mapped _ _ _ _ M Reach)as Mx.
destruct(YgNP x y _ hp rv(or_introl eq_refl)Mx Ptr Al Lim Run)as(top&Stop&Align&Span).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Ygfz x y hp top Init _).
constructor;first[assumption|idtac].
- exact(YbU _ _(YbM(strlit "bs")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- exact(YbU _ _(YbM(strlit "ts")10) (Yh guestFn_emit_transfer_log)ltac:(vm_compute;reflexivity)x y _(proj1 Mx)Run).
- intros a Low.
refine(Y1s input ctxt s0 k x y child hp rv a D M Reach Fr Ev Ptr Lim Low _ Run).
destruct Fresh as(l&data&L&Fit&Hi&Slot&Data&Count&Cap).
exists l,data,0,4;refine(conj Slot(conj(conj Data(conj Count Cap))_)).
change(w2n hp<=scratchStart)in Lim.
pose proof(proj1(proj2 Fr))as Roof;change scratchEnd with 2965299200 in Roof.
assert(Off:w2n(child+n2w 88)%w=w2n child+88)by(apply Yq;change(dimword 64)with 18446744073709551616;lia).
split;[lia|split;[lia|split;[lia|split;[lia|split;[lia|]]]]].
intros q Q V.
assert(Range:w2n data<=w2n q<w2n child).
{ destruct V as[(i&I& ->)|Band];[rewrite Yq by(pose proof(w2n_lt child);cbn in I;lia);cbn in I;lia|lia]. }
destruct Q as[->| ->];lia.
Qed.
End Prologue.
End QbfG.
Module QbfH.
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
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbX5 QT Qag QQ QJ QN Qc5 Qae Qas QbfE Qap QaV QdI Qab QaG QDs Qil Qby Qaa QdX Qh6 Qk1 QfP QbB4 QA9 QbfG QbP QgH Qcu QbQ Qad.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygg1(x y:S)ev rec:Ready x ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev ->memaddrs y=memaddrs x ->be y=be x -> (forall k,List.In k Yd8w ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) -> (forall a,Yfq ev rec a ->memory y a=memory x a) ->Ready y.
Proof.
intros R Fr Lo Gap Dom Byte Keys Keep.
pose proof(proj1(proj1 R))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
refine(Ygfz pre bs pl rows n bo arr tx log builder msg fence first x y hp hp R _).
constructor;first[assumption|idtac].
- unfold Yn;rewrite Keys by(cbn;tauto);exact Ptr.
- exact(conj(N.le_refl _)Lim).
- apply Keys;cbn;tauto.
- apply Keys;cbn;tauto.
- intros a Bound;apply Keep;destruct Fr as(_&Top&_);change(w2n ev+280<=2965299200)in Top.
change(w2n Yy)with scratchStart in Lim;split.
+intros i I Eq;assert(i<=192)by(destruct I as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];lia).
subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
+intro Eq;subst a;rewrite Yq in Bound by(change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ygg2(s t:S)ev rec ret:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->scratchStart<=w2n rec ->w2n rec+104<=w2n ev -> (forall en z r,reached(Yh guestFn_frame_start)s prologue en ->Yj en=Yj s ->evaluate(prologue,en)=(r,z) ->Yah r ->Ready z) ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Ready t.
Proof.
intros M Empty Ev Cur Fr Lo Gap Keep Run.
destruct(YW9 _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Site&Path&Tail&End).
assert(Men:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Bind:forall r,evaluate(prologue,en)=(r,z) ->FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) /\ FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec)).
{ intros r B;split.
- transitivity(FLOOKUP(globals en)(strlit "ev"));[exact(Yao _ _(proj1 active_writer_table)(prologue,en)C(proj1 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Ev.
- transitivity(FLOOKUP(globals en)(strlit "cur_cont"));[exact(Yao _ _(proj2 active_writer_table)(prologue,en)C(proj2 prologue_keeps_active_pair)r z B)|].
rewrite(f_equal globals Entry:globals en=globals s);exact Cur. }
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\Ready before).
{ destruct Path as[(v&B&_&S0)|(v&handler&B&Err&S0&Ch&Catch)].
- split;[rewrite(f_equal globals S0:globals before=globals z);exact(proj2(Bind _ B))|].
exact(YR5 pre bs pl rows n bo arr tx log builder msg fence first z before S0(Keep en z _ Site Entry B Logic.I)).
- destruct(Yiv handler before v Ch Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact S0.
assert(Mst:mapped st)by(change(mapped(Yj st));rewrite Hst;exact(YI _ _ _ _ B Men)).
assert(Em:empty_word st).
{ change(empty_word(Yj st));rewrite Hst;change(YiN z(strlit "evm_empty")).
refine(Yuv _ en z _ _ _ B);change(empty_word(Yj en));rewrite Entry;exact Empty. }
destruct(Bind _ B)as(Ez&Cz).
assert(Gs:=f_equal globals Hst:globals st=globals z).
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord ev))by(now rewrite Gs).
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by(now rewrite Gs).
destruct(exception_table_frame st u ev rec err rv Mst Em V R Fr Gap Loc Hand)as(Keys&Safe).
destruct(YNU st u ev rec rv(proj1 Mst)V R Hand)as(_&Cu&_).
split;[rewrite(f_equal globals Res:globals before=globals u);exact Cu|].
apply(YR5 pre bs pl rows n bo arr tx log builder msg fence first u before Res).
destruct(evaluate_invariants _ _ _ _ Hand)as(D&_&Byte&_).
exact(Ygg1 st u ev rec(YR5 pre bs pl rows n bo arr tx log builder msg fence first z st Hst(Keep en z _ Site Entry B eq_refl))Fr Lo Gap D Byte Keys Safe). }
destruct Pre as(R&Prev).
apply(YR5 pre bs pl rows n bo arr tx log builder msg fence first last t End).
destruct(evaluate_invariants _ _ _ _ Tail)as(D&_&Byte&_).
destruct(YLE _ _ _ _ R Tail)as(G&W).
refine(Ygg1 before last ev rec Prev Fr Lo Gap D Byte _ _).
- intros;now rewrite G.
- intros a Away;destruct W as[->|(_&Safe)];[reflexivity|exact(Safe a(proj2 Away))].
Qed.
End Prologue.
End QbfH.
Module QbfI.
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
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbX5 QT Qag QQ QJ Qaj QN Qc5 Qae Qac Qah Qas QbfE Qap QaV QdI Qab Qaq QY QG QaG QDs Qil Qby QbfG Qgu QAP QbCI QjF Q0S Qj9 QiK Qaf QcK QdF Qca QbK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygg3:Yeo YIC prologue=true.
Proof. vm_compute;reflexivity. Qed.
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygg4(x y:S):Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->Ready x ->Ready y.
Proof.
intros E D B Init.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&_).
assert(G:globals y=globals x)by exact(f_equal snd E).
refine(Ygfz pre bs pl rows n bo arr tx log builder msg fence first x y hp hp Init _).
constructor;first[assumption|unfold Yn;rewrite G;exact Ptr|exact(conj(N.le_refl _)Lim)|now rewrite G|intros;now rewrite(f_equal fst E:memory y=memory x)].
Qed.
Lemma Ygg5 input ctxt s0 k(p z:S)child floor lower r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->scratchStart<=w2n floor ->Yhy p child floor -> (forall w,w2n floor<w2n w ->YxS p w) ->Ready p ->evaluate(prologue,p)=(r,z) ->Yah r ->lower<=clock z -> (forall site s args body ls rt,reached prologue p site s ->YJ site(strlit "move_ether")args ->QJ.entry_call s(strlit "move_ether")args body ls rt ->forall outcome t,evaluate(body,set_locals ls(dec_clock s))=(outcome,t) ->Yah outcome ->Ready t) -> (forall site args,YJ site(strlit "run_precompile")args ->YcR prologue p Ready site(strlit "run_precompile")args) ->Ready z.
Proof.
intros D start Root Ev Fr Lo Fresh Protect Init Run Flow Time Move Precompile.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Mp.
pose proof Ygg3 as Check.
refine(YvW prologue p Ready Ygg4 YIC _ Mp _ Check p r z(reached_root _ _)Init Run _).
2:{ destruct r;[exact Flow|contradiction]. }
intros site f args Name Here.
destruct(Y5T f Name)as[->|[->| ->]].
- intros x b ls rt v y At _ Enter Body Good;exact(Move site x args b ls rt At Here Enter v y Body Good).
- exact(Precompile site args Here).
- intros x b ls rt v y At Prev Enter Body Good.
assert(F:Yhy x child floor).
{ apply(YuF p x child floor Fr Fresh).
intros w Later.
refine(YZn input ctxt s0 k p x site w lower D Root _ _ At(ex_intro _ args Here)).
- rewrite Run;exact Time.
- intros q u a bd ls0 rt0 rr t R Call Entry E Fl _;exact(Protect w Later q u a bd ls0 rt0 R Call Entry rr t E Fl). }
pose proof(YN _ _(proj1 Mp)_ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _(proj1 Mp)(proj1 prologue_keeps_active)At));exact Ev. }
destruct(YcD x y(strlit "emit_transfer_log")args b ls rt v C ltac:(vm_compute;reflexivity)Enter Body Good)as(rv& ->).
assert(B:b=Yh guestFn_emit_transfer_log)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
exact(Ygg0 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k(set_locals ls(dec_clock x))y child floor rv D M(reached_trans _ _ _ _ _ _ Root Visit)Fr A Lo F(YR5 pre bs pl rows n bo arr tx log builder msg fence first x(set_locals ls(dec_clock x))eq_refl Prev)Body).
Qed.
End Prologue.
End QbfI.
Module QbfJ.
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
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbX5 QT QJ QN Qc5 Qae Qa0 Qas QbfE QbZ Qap Qab QDs Qil Qby Qaa Qad Qbm Qakx QeR Qlb QaT Qkg QdB QbE.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygg6(x y:S)hp stop:Ready x ->Yn x hp ->Yn y stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals y)(strlit "bs")=FLOOKUP(globals x)(strlit "bs") ->FLOOKUP(globals y)(strlit "ts")=FLOOKUP(globals x)(strlit "ts") ->memaddrs y=memaddrs x ->be y=be x -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory y a=memory x a) ->Ready y.
Proof.
intros(((h&old&fresh&warm&L) &Ix&Fld&Links) &Own&K&_)H P Al Span BG TG D B Keep.
pose proof L as(Ptr&_&_&BT&TF&FM&Top&FH&_&_&_&Tx&_).
unfold Yn in H,Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(C:forall a,Yi1 bs tx msg((old++fresh)++warm)a ->memory y a=memory x a).
{ intros a A;exact(Keep a(YKF x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A) (YuH x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L a A)). }
assert(Cold:forall a,Yi1 bs tx msg(old++fresh)a ->memory y a=memory x a).
{ intros a A;apply C;exact(Ydeq bs tx msg old fresh warm a A). }
pose proof(Ydeo x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm)as Field.
assert(Fit:forall spec,List.In spec tx_rows ->record_offset spec+8<=72).
{ intros spec I;cbn[tx_rows List.In]in I;repeat destruct I as[<-|I];try contradiction;cbn;lia. }
assert(Post:forall spec,List.In spec tx_rows ->Ygp y tx spec).
{ intros spec I.
destruct(Links spec I)as(q&row&Q&Slot&Row).
unfold Yn in Q;rewrite H in Q;injection Q as<-.
destruct(Ybv x tx _ _ spec Tx I)as(_&item&_&_& ((Dom&_) &_)).
destruct(Field false spec row L I(Fit spec I)(conj Dom Slot)Row(proj1 Span)D B Cold)as((_&Slt) &R).
exists stop,row;auto. }
split.
- split.
+exists stop,old,fresh,warm;exact(Ysg x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C).
+split.
*destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Field false(Build_record_table 8 20 24 32)a L(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra(proj1 Span)D B Cold)as(As&Ar).
destruct(Field true _ b L Bin ltac:(change(72+8<=80);lia)Sb Rb(proj1 Span)D B Cold)as(Bs&Br).
split;[exists stop,a;exact(conj P(conj As(conj Ar Wa)))|exists stop,b;exact(conj P(conj Bs(conj Br Wb)))].
*split;[|exact Post].
apply(Yic x y tx Fld);intros spec I;pose proof(Fit spec I).
apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- split.
+intros owns R;exact(Y3x x y _ _ _ _ _ _ _ _ _ _ _ _ hp stop old fresh warm L P Al Span BG TG D B C owns(Own owns R)).
+split;[|split;apply Post;cbn[tx_rows List.In];tauto].
intros i I;rewrite<-(K i I);apply Keep;rewrite Yq by(pose proof(w2n_lt hp);cbn in I;lia);cbn in I;lia.
Qed.
End Prologue.
End QbfJ.
Module QbfK.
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
Import alignment.
Import SourceSemantics Parameters.
Import QT QN QG QJ Qap.
Open Scope N_scope.
Import QaG Qab QY.
Import QbGL Q8K QaQ Qf5 Qta QaV Qaq Qf9 QMO Qaf Qae Qca.
Import QbGP Qan Qk2 QMH QbGT QNz.
Local Opaque evaluate.
Import Qv3 Qag QbGU.
Import QbGY Qbd QnI QaW QbGZ QbGd QZE QcI QbGg QbGh QbI QbGm QbGn QbGt QbGw QwS QbH0 QNd QbH7 QbBx QbHE QJ0 QbHG QbHF QbGa QbHA.
Import QbHI Qdp QdI Qsi.
  Theorem Ygg7 input ctxt s0 k s head child bs hp a r t:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue s ->reached prologue s Yia head ->YF head child ->YH child ->FLOOKUP(globals head)(strlit "bs")=Some(ValWord bs) ->Yn head hp ->w2n hp<=scratchStart ->w2n bs<=w2n a ->w2n a+8<=w2n hp ->evaluate(Yia,head)=(r,t) ->Yah r ->memory t a=memory head a.
Proof.
intros D start Site Reach ActiveHead Fr Name Ptr High Above Bound Run Flow.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct ProofBatch0085.QbGZ.quiet_after_init as(_&_&_&_&K).
destruct ProofBatch0087.Qsi.journal_entry_checks as(_&_&_&Closed&Init).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Qdp.prologue_requires_initialization Site)as(q&st&Q&InitAt&Path).
pose proof(Yc7 Yeg _ _ _ _ C InitAt Q)as Member.
rewrite unique_initialized_tail in Member;destruct Member as[<-|[]].
destruct(Yfb8 input ctxt s0 k st D InitAt)as(base&Bs&Front&Rooms).
pose proof(YN _ _ C _ _ InitAt)as Cs.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as ToHead.
pose proof(reached_trans _ _ _ _ _ _ Site Reach)as Root.
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Name.
rewrite Bs in Name;injection Name as<-.
assert(HeadRooms:YJe head(w2n a)).
{ refine(Yfaw _ _ _ head _ _ Cs K ToHead Rooms _);lia. }
pose proof(YN _ _ C _ _ Root)as Code.
refine(YfEs head t r(Yjx a(memory head a))Code _ Run Flow _);[|reflexivity].
intros p entry name actual bd als art _ At Called Family Enter addr Eq.
change(addr=a)in Eq;subst addr.
pose proof(Yfae head entry p name actual Code At Called Family)as Origin;subst entry.
pose proof(Qca.entry_body head name actual bd als art Code Enter)as ->.
assert(Alias:Qca.bodyof name=Qf9.bodyof name)by(unfold Qca.bodyof,Qf9.bodyof;reflexivity).
rewrite Alias in Enter|- *.
set(handler:=set_locals als(dec_clock head)).
assert(Floor:forall z y sh xs tail,reached(Qf9.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail)z ->exists hp',Yn z hp' /\ w2n hp<=w2n hp'<=scratchStart).
{ intros z y sh xs tail Visit.
refine(YeP6 handler z name(w2n hp)y sh xs tail Family Code _ Visit).
exists hp;exact(conj Ptr(conj(N.le_refl _)High)). }
assert(Below:w2n a<w2n child)by(destruct Fr as(L&_);lia).
assert(HR:YJe handler(w2n a))by exact HeadRooms.
assert(Caller:reached QG.entry_call start p head)by exact(reached_trans _ _ _ _ _ _ Root At).
pose proof ActiveHead as A.
assert(Mark:YO3 p=true).
{ destruct p;cbn[YJ]in Called;try contradiction;destruct Called as[->_];exact Family. }
destruct(YeP4 input ctxt s0 k p head D Caller Mark)as(M&_&Gsha).
destruct(decide(name=strlit "pre_sha256"))as[->|Different].
{ assert(B:Qf9.bodyof(strlit "pre_sha256")=Yh guestFn_pre_sha256)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfaj head actual als art child _(w2n hp)M Gsha Enter A Fr Below ltac:(lia)_ Floor).
all:lia. }
destruct(decide(name=strlit "pre_ripemd160"))as[->|OtherName].
{ assert(Actual:reached QG.entry_call start(Yia)head).
{ exact(reached_trans _ _ _ _ _ _ Site Reach). }
destruct(YeS4 input ctxt s0 k _ head D Actual)as(h&x&pad&RG).
destruct(Yfax head _ h x pad HeadRooms RG)as(H&X&Ppad).
assert(Ge:YGg head h x pad)by exact RG.
assert(B:Qf9.bodyof(strlit "pre_ripemd160")=Yh guestFn_pre_ripemd160)by(vm_compute;reflexivity).
rewrite B in Enter,Floor|- *.
refine(Yfau head actual als art child _(w2n hp)h x pad Code Ge Enter A Fr Below H X Ppad _ Floor).
lia. }
destruct(decide(name=strlit "pre_blake2f"))as[->|NoBlake].
{ assert(Full:YfJ(Qf9.bodyof b2R)handler a).
{ refine(YfbU head actual als art child a Code Enter A Fr Below ltac:(lia)HR _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yh0 _ handler _ Code Full(Qf9.bodyof b2R,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval). }
destruct(Yfbb name Family NoBlake OtherName Different)as[ClosedCase|Remaining].
2: {
assert(FrontA:w2n YG<=w2n a)by lia.
destruct(YePE input ctxt s0 k st _ head D InitAt ToHead)as(ws&digitBase&Ws&Bs' &Fit).
rewrite(proj2(Yaf _ _(proj1 block_pointer_after_init)_ _ _ _ Cs(proj2 block_pointer_after_init)ToHead))in Bs'.
rewrite Bs in Bs';injection Bs' as<-.
assert(W:FLOOKUP(globals head)(strlit "u256_ws")=Some(ValWord ws))by exact Ws.
assert(Alloc:forall y sh xs tail' z,reached(Qf9.bodyof name)handler(DecCall y sh(strlit "alloc")xs tail')z ->exists ptr,Yn z ptr/\w2n a+8<=w2n ptr<=scratchStart).
{ intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
destruct(ProofBatch0086.QbHI.remaining_cases name Remaining)as[->|[InBn|[->|[->|[->| ->]]]]].
- exact(Yfbo Yfbs kzg_in head actual als art child a(proj1 kzg_check)Yfbt M Gsha FrontA Enter A Fr Below Alloc).
- pose proof(YfcC head name actual als art child a InBn(proj1 M)Enter A Fr Below Alloc)as Full.
intros res final Eval _;exact(Yh0 _ handler _ Code Full(Qf9.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
- exact(YfcO head actual als art child a ws M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- destruct(YeP8 input ctxt s0 k p head D Caller Mark)as(_&Layout).
exact(Yfca head actual als art child a ws Layout FrontA M W ltac:(lia)ltac:(lia)Enter A Fr Below Alloc).
- refine(Yfcs head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros sub z VisitZ;apply(YfFh input ctxt s0 k p head D Caller Mark sub z).
exact(reached_trans _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root p head) (call_child p head _ actual _ als art Called Enter))VisitZ).
- destruct(YfdK input ctxt s0 k st D InitAt)as(headerBase&Bs' &hdr&Header&Limit).
rewrite Bs in Bs';injection Bs' as<-.
assert(MemberH:List.In(header_key,96)statT)by(right;right;left;reflexivity).
unfold root_keeps in K;rewrite forallb_forall in K.
assert(Hh:FLOOKUP(globals head)header_key=Some(ValWord hdr)).
{ rewrite(proj2(Yaf _ _(YIS _ _ MemberH)_ _ _ _ Cs(K _ MemberH)ToHead));exact Header. }
refine(YfdE head actual als art child a(proj1 M)Enter A Fr Below Alloc _).
intros key span v[Eq|[]]V;injection Eq as<- <-.
change(FLOOKUP(globals handler)header_key=Some(ValWord v))in V.
assert(HG:globals handler=globals head)by reflexivity;rewrite HG in V.
rewrite Hh in V;injection V as<-;unfold Yl1;lia. }
assert(Full:YfJ(Qf9.bodyof name)handler a).
{ refine(YfbZ head name actual als art child a ClosedCase Family Code Enter A Fr Below _).
intros y sh xs tail' z VisitZ;destruct(Floor z y sh xs tail' VisitZ)as(ptr&Look&Range);exists ptr;split;[exact Look|lia]. }
intros res final Eval _;exact(Yh0 _ handler _ Code Full(Qf9.bodyof name,handler) (reached_root _ _)(checked_callee head _ _ _ _ _(proj1 M)Enter)res final Eval).
Qed.
End QbfK.
Module QbfL.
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
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbX5 QT Qag QQ QJ QN Qc5 Qah Qas QbfE Qap QdI Qab Qaq QY QG QaG QDs Qil Qby QbfG QjF Qj9 QiK Qaf QcK Qca QbK QbfJ QbfK QXv Qf5 Qci Qce Qaw QhB Qdf Qy0.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygg8 input ctxt s0 k(p:S)child:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start prologue p ->YF p child ->YH child ->sourceBase<=w2n bs ->forall site args,YJ site(strlit "run_precompile")args ->YcR prologue p Ready site(strlit "run_precompile")args.
Proof.
intros D start Root Ev Fr Low site args Here x b ls rt r y At Init Enter Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(YN _ _(proj1 M)_ _ Root)as Cp.
pose proof(YN _ _ Cp _ _ At)as C.
assert(A:YF x child).
{ unfold YF;rewrite(proj2(Yaf _ _(proj1 closed_active_frame)_ _ _ _ Cp(proj1 prologue_keeps_active)At));exact Ev. }
assert(B:b=Yia)by(rewrite(Qca.entry_body x _ _ _ _ _ C Enter);reflexivity).
subst b.
pose proof(Ybz _ _ _ _ _ _ _ _ _ At Here Enter)as Visit.
set(en:=set_locals ls(dec_clock x))in*.
pose proof(reached_trans _ _ _ _ _ _ Root Visit)as Hit.
pose proof(proj1(proj1 Init))as(hp&old&fresh&warm&Ptr&Al&Lim&BT&TF&FM&Top&FH&Bs&_).
destruct(Y1W x y(strlit "run_precompile")args Yia ls rt r(w2n hp)C(or_intror(or_introl eq_refl))Enter(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Lim)))Run Flow)as(stop&End&Span).
assert(Range:YgZ en)by(exists hp;split;[exact Ptr|split;[lia|auto]]).
pose proof(Yaa _ _ _ D)as Base.
assert(Pure:Yg8 Yia=true)by(vm_compute;reflexivity).
destruct(YxZ QG.entry_call start 0(proj1 M)Base(Yxd start M Base) (Yia,en)Hit Pure _ _ Run(Y3f r Flow)(N.le_0_l _)Range)as(other&Ptr' &_&_&Align).
rewrite End in Ptr';injection Ptr' as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(Ygg6 pre bs pl rows n bo arr tx log builder msg fence first x y hp stop Init Ptr End Align Span _ _ Dom Byte _).
- exact(Yao _ _(proj1 block_pointer_after_init)(Yia,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- exact(Yao _ _(proj1 message_transaction_pointer)(Yia,en)C ltac:(vm_compute;reflexivity)_ _ Run).
- intros a Above Below.
exact(Ygg7 input ctxt s0 k p en child bs hp a r y D Root Visit A Fr Bs Ptr Lim Above Below Run Flow).
Qed.
End Prologue.
End QbfL.
Module QbfM.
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
Import alignment.
Import SourceSemantics Parameters.
Import QCi QbX5 QT QQ QJ Qaj QN Qc5 Qlk Qac Qah Qas QbfE Qap Qai Qab QY QG Qbk QaG QDs Qil Qby Qaa QbfG QbP QbfH QbfI QbfL Qbe9 Qbf9 QaU QiK.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:builder_region)(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>You pre x bs tx msg fence first).
Local Abbreviation Ready:=(Yzd pre bs pl rows n bo arr tx log builder msg fence first).
Lemma Ygg9 input ctxt s0 k lower(en t:S)ev rec tail root stack:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start Ybn en ->Yx en=Yx pre ->memaddrs en=memaddrs pre ->be en=be pre ->lower<=clock(snd(evaluate(Ybn,en))) ->sourceBase<=w2n bs ->Tables pre ->FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->YgMN en ->Ygd9 false en t ev rec tail root stack ->memaddrs t=memaddrs en ->be t=be en ->Ready t.
Proof.
intros D start U P Root Data Dom Byte Time Low T J Rows(entry&final&child&cr&cm&out&At&Run&End&Ev&Cur&Fr&Lo&Gap&_&_&Ptr&Mode&Args&_&_&_&_&_&_&_&_&_&Keys&Older)Dt Bt.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof(path_mapped _ _ _ _ Me At)as Mi.
pose proof(reached_trans _ _ _ _ _ _ Root At)as R.
pose proof(Ye8 input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
assert(Di:memaddrs entry=memaddrs en)by(now rewrite(proj2 Mi),(proj2 Me)).
pose proof(reached_byte_order _ _ _ _ At)as Bi.
destruct(evaluate_invariants _ _ _ _ Run)as(Df&_&Bf&_).
apply(Ygg4 pre bs pl rows n bo arr tx log builder msg fence first final t End(eq_trans Dt(eq_sym(eq_trans Df Di)))(eq_trans Bt(eq_sym(eq_trans Bf Bi)))).
refine(Ygg2 pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(YaP _ _ _ _ At))as TimeE.
pose proof(N.le_trans _ _ _ TimeE(YaP _ _ _ _ Pro))as TimeP.
destruct(Ygfy pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower en entry p child cm D U P Root Data(eq_trans Di Dom) (eq_trans Bi Byte)At Keys Older Args Rows T J Ev Fr Ptr Pro E TimeP)as(Seed&Move).
assert(A:YF p child)by(change(YF(Yj p)child);now rewrite E).
pose proof(reached_trans _ _ _ _ _ _ R Pro)as Visit.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
rewrite Body in TimeP;cbn[snd]in TimeP.
refine(Ygg5 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p z child(cr+n2w 103)%w lower r D Visit A Fr ltac:(lia)_ _ Seed Body Flow TimeP Move(Ygg8 pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit A Fr Low)).
- change(Yhy(Yj p)child(cr+n2w 103)%w);rewrite E;exact(proj2(proj2 Mode)).
- intros w High.
exact(Ygfp input ctxt s0 k lower entry p cr child cm D U P R TimeE Ev Fr Ptr Lo Mode Pro E w ltac:(lia)).
Qed.
End Prologue.
End QbfM.
Module QbfN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX5 QbX7 QbX6 QbcP QbcF Qbf7 Qbf8 QbcO Qbf6 Qbe6 QT QaG QaM QQ Qbc Qac QJ Qab QY QN.
Import Q18 QbfB Qbf9 QbeA Qbe9 Qai FrameIterationWork QG QaU.
Import QbfC QbfD QCi QO0 QbfM Qas Qah Qbk.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Definition YggA bs tx msg fence first y op(h t:S)r:Prop:= (op=240 \/op=245) /\YgYE bs tx msg fence first y op h t r.
Lemma YggB input ctxt s0 k lower(s y:S)bs pl rows n bo arr tx log buf address msg fence first lo:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YR s ->lower<=clock(snd(evaluate(YR,s))) ->Ygfm bs pl rows n bo arr tx log buf address msg fence first lo s ->YzT s y(Ygft bs tx msg fence first y) ->YzT s y(YggA bs tx msg fence first y).
Proof.
intros D start U P Iter Time Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Rest&Gap) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj(conj _(proj2 Rest))End))))))))).
destruct(proj1 Rest)as[Create|[Create|Op]];[now left|now right|exfalso].
destruct(Gap Op)as(pre&u&target&ev&en&mid&value&Exec&Origin&Data&Ready&Ret&Reach&Act&Eq&Gen&Out&Y&Addresses&Output&Rows&Switch&Bad).
destruct Switch as(rec&tail&root&stack&Chain&Entry&Active).
destruct(Setup _ _ _ _ _ Site eq_refl Op Path E Exec Logic.I)as(e&c&_&_&_&Stack&_&_&_&_& (_&Indexed&Journal&Low) &_& (l&a&j&_&_&hp&_&_&_&_&Tables) &Bound&_).
assert(Same:e=ev).
{ assert(A:YF pre e)by exact(proj1(proj1 Stack)).
unfold YF in A;rewrite(proj1 Chain)in A;now injection A. }
subst e;rewrite Ret in Run.
pose proof(reached_trans _ _ _ _ _ _ Site(reached_trans _ _ _ _ _ _ Path Reach))as R.
pose proof(evaluate_invariants _ _ _ _ Exec)as(Dp&_&Bp&_).
pose proof(evaluate_invariants _ _ _ _ Gen)as(Dt&_&Bt&_).
assert(De:memaddrs en=memaddrs pre).
{ rewrite Dp.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qah.YQ _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Iter(reached_trans _ _ _ _ _ _ Site Path)))as Mh.
now rewrite(proj2(path_mapped _ _ _ _ Mh Reach)),(proj2 Mh). }
assert(Be:be en=be pre)by(rewrite Bp;exact(reached_byte_order _ _ _ _ Reach)).
pose proof(proj2(Ygg9 pre bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first input ctxt s0 k lower en mid ev rec tail root stack D U P(reached_trans _ _ _ _ _ _ Iter R) (eq_trans Eq(eq_sym Data))De Be(N.le_trans _ _ _ Time(YaP _ _ _ _ R))Low Indexed Journal Rows Entry Dt Bt))as Heap.
apply Bad.
exact(Ygfv pre en mid ev rec tail bs pl rows n bo arr tx log buf msg fence first(eq_trans Data(eq_sym Eq))Chain Tables Rows Active(Output(Bound target u t value Origin Run))Heap).
Qed.
End QbfN.
Module QbfO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX5 QbX7 QbX6 QbcP QbcF Qbf7 Qbf8 QbcO Qbf6 Qbe6 QT QaM QQ Qbc Qac QJ Qab QN.
Import Q18 QbfB Qbf9 QbeA Qbe9 FrameIterationWork.
Import QbfC QbfD QCi QO0 QbfM Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbfN QXZ.
Definition YggC bs tx msg fence first op(h t:S)r:Prop:=YEu bs tx msg fence first h/\~YEu bs tx msg fence first t/\ ((op=240/\creation_trace h t false r) \/ (op=245/\creation_trace h t true r)).
Lemma YggD(s y:S)bs tx msg fence first:mapped s ->YzT s y(YggA bs tx msg fence first y) ->YzT s y(YggC bs tx msg fence first).
Proof.
intros M(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Op&Good&Bad&_) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
assert(Flow:(exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)).
{ destruct End as[(v&Eq&_)|(ex&z&q&Eq&_)];[left;now exists v|right;now exists ex]. }
refine(conj Good(conj Bad _)).
destruct Op as[Op|Op];rewrite Op in Run.
- left;exact(conj Op(YRt h t false r Mh Flow Run)).
- right;exact(conj Op(YRt h t true r Mh Flow Run)).
Qed.
End QbfO.
Module QbfP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QbX5 QbX7 QbX6 QbcP QbcF Qbf7 Qbf8 QbcO Qbf6 Qbe6 QT QaM Qbc QJ Qab Qaj QN.
Import Q18 QbfB Qbf9 QbeA Qbe9 FrameIterationWork QG.
Import QbfC QbfD QCi QO0 QbfM Qas.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import ListNotations.
Import QbfN QXZ.
Import Qbep QbfO QBv Q6b QbS Qkq QaM QaF FrameIterationWork.
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Definition YggE(s h t:S)second r:Prop:=exists pre u ls rt mid,evaluate(creation_prefix second,h)=(None,pre) /\Yx pre=Yx u/\ caller_path YjM(YEp second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt/\ reached(creation_body second)h Yby(set_locals ls(dec_clock u)) /\ Y47 u(set_locals ls(dec_clock u))mid t r/\ Ygen bs pl rows n bo arr tx log buf address msg fence first lo s h pre second.
Definition YggF(s:S)op(h t:S)r:Prop:=YEu bs tx msg fence first h/\~YEu bs tx msg fence first t/\ ((op=240/\YggE s h t false r) \/ (op=245/\YggE s h t true r)).
Lemma YggG(s y:S):creation_setup bs pl rows n bo arr tx log buf address msg fence first lo s ->YzT s y(YggC bs tx msg fence first) ->YzT s y(YggF s).
Proof.
intros Setup(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
assert(Step:forall second,reached Yz(Ybp(YaZ s)pc)(creation_body second)h ->creation_trace h t second r ->YggE s h t second r).
{ intros second Hit[(ex&Early)|(pre&u&ls&rt&mid&Exec&Data&Origin&Enter&Root&Outcome)].
- destruct(Setup _ second _ _ _ Site eq_refl Hit E Early eq_refl)as(ev&rec&_&_&_&_&_&_&_&Ok&_).
contradiction.
- exists pre,u,ls,rt,mid.
exact(conj Exec(conj Data(conj Origin(conj Enter(conj Root(conj Outcome(Setup _ second _ _ _ Site eq_refl Hit E Exec Logic.I))))))). }
destruct Cases as[(Op&Trace)|(Op&Trace)];rewrite Op in Path.
- left;exact(conj Op(Step false Path Trace)).
- right;exact(conj Op(Step true Path Trace)).
Qed.
End Loss.
End QbfP.
Module QbfQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QWa QbcU QBv QXZ Qbep QbfP QbcP QbcF QLV Qkq QbQ QaG Q6b QaM QQ Qbc Qac QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Loss.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation Ready:=(Ygen bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YEu bs tx msg fence first).
Definition YggH(s h t:S)second r:Prop:=exists pre u ls rt mid o,let en:=set_locals ls(dec_clock u)in evaluate(creation_prefix second,h)=(None,pre) /\Yj pre=Yj en/\ caller_path YjM(YEp second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt/\ reached(creation_body second)h Yby en/\Y47 u en mid t r/\ Ready s h pre second/\evaluate(Yby,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ev,YF pre ev ->YgYe en mid ev bs o).
Lemma YggI(s h t:S)second r:mapped h ->~Launch t ->YggE bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->YggH s h t second r.
Proof.
intros M Bad(pre&u&ls&rt&mid&Exec&_&Path&Entry&Site&Out&Setup).
set(en:=set_locals ls(dec_clock u))in*.
destruct(YBE _ _ _ _ _ Path)as(z&E&Eq).
change(evaluate(creation_prefix second,h)=(None,z))in E;rewrite Exec in E;injection E as<-.
change(Yj pre=Yj en)in Eq.
pose proof Setup as(ev&rec&Fr&_&_& ((Ev&_&Emp&_) &_) &_&_&_&Good&_&_& (tail&root&stack&_&_&hp&_&_&Room&Cap&_) &_).
pose proof(path_mapped _ _ _ _ M Site)as Me.
pose proof(YgXg bs tx msg fence first pre en(eq_sym Eq)Good)as Le.
assert(A:YF en ev)by(unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Ev).
assert(B:empty_word en)by(unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals en);exact Emp).
enough(exists o,evaluate(Yby,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ (forall ex,o=Some(Exception(strlit "EvmErr")ex) ->Yj t=Yj mid))as(o&Body&Flow&Throw).
{ destruct(YgYZ en mid o Me Flow Body)as[(Back&ex&Fail)|Run].
- exfalso;apply Bad;exact(YgXg _ _ _ _ _ en t(eq_trans(Throw ex Fail)Back)Le).
- exists pre,u,ls,rt,mid,o.
refine(conj Exec(conj Eq(conj Path(conj Entry(conj Site(conj Out(conj Setup(conj Body(conj Flow _))))))))).
intros other Act;assert(other=ev)by(unfold YF in Act,Ev;rewrite Ev in Act;now injection Act).
subst other;exact(YgYf en mid ev msg bs o Me Fr A B(proj1 Le ev A)ltac:(lia)Flow Run). }
destruct Out as[(ex& -> &Body&Back)|(v&w&Body&_)].
- exists(Some(Exception(strlit "EvmErr")ex));split;[exact Body|split;[right;now exists ex|auto]].
- exists(Some(panSem.Return v));split;[exact Body|split;[left;now exists v|intros;discriminate]].
Qed.
Definition YggJ(s:S)op(h t:S)r:Prop:=Launch h/\~Launch t/\ ((op=240/\YggH s h t false r) \/ (op=245/\YggH s h t true r)).
Lemma YggK(s y:S):mapped s ->YzT s y(YggF bs pl rows n bo arr tx log buf address msg fence first lo s) ->YzT s y(YggJ s).
Proof.
intros M(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Site)Path)as Mh.
destruct Cases as[(Op&Trace)|(Op&Trace)].
- left;exact(conj Op(YggI s h t false r Mh Bad Trace)).
- right;exact(conj Op(YggI s h t true r Mh Bad Trace)).
Qed.
End Loss.
End QbfQ.
Module QbfR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qbt QWa QT QU Qkq Qav Qcf QaN QaM Qbc QJ QN QhI QbST.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Fixpoint preserves_to(mark:prog 64->bool)k p:bool:=if mark p then true else match p with|Dec name _ _ q|DecCall name _ _ _ q=>negb(bool_decide(k=name)) &&preserves_to mark k q|Seq a b=>framed k a&&preserves_to mark k b|_=>false end.
Lemma path_local mark target(t:S)p s k:caller_path mark target t p s ->preserves_to mark k p=true ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Proof.
intros Path;induction Path as[Hit|name sh e q st v Off V Sh Path IH|a q st mid Off Step Path IH|name sh f args q st pc ls rt v mid Off Enter Call Sv St Path IH];[reflexivity|..];cbn[preserves_to];rewrite Off;intros Test;apply Bool.andb_true_iff in Test as(First&Rest);rewrite(IH Rest).
- exact(unshadowed[k]name st st v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
- exact(Ybg k a First st mid None Step Logic.I).
- exact(unshadowed[k]name st mid v ltac:(cbn[List.existsb];apply Bool.negb_true_iff in First;rewrite First;reflexivity)k(or_introl eq_refl)).
Qed.
Definition YggL:=Eval vm_compute in grow_bad gc_m2[]20.
Definition YggM f:=negb(Ydz YggL f).
Lemma YggN:forallb(YaD gc_m2 YggM)(functions guestAst)=true/\ checked_spine gc_m2 YggM after_sender=true/\gc_m2 gc_t2=true/\ preserves_to gc_m2(strlit "sender_address")after_sender=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem YggO(x z t:S)ls rt val addr:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in code post=Yi ->reached after_sender post gc_t2 t ->Ya t(strlit "sender_address")addr.
Proof.
intros C(vs&Args&Look&_)Key post Cp To.
destruct YggN as(Closed&Spine&Mark&Prefix).
pose proof(YX0 _ _ Closed _ Spine post t _ Cp To Mark)as Path.
pose proof(path_local _ _ _ _ _ _ Path Prefix)as Keep.
unfold Ya;rewrite Keep;unfold post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
rewrite C in Look.
destruct(Yed _ _ _ _ _ _ _ _ Fn Look)as(m& -> &L&_).
unfold Ya in Key;cbn[set_locals locals]in Key;rewrite L in Key;injection Key as ->.
cbn[sender_args extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "sender_address"))eqn:W in Args;[injection Args as ->;exact W|discriminate Args].
Qed.
End QbfR.
Module QyV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QFf QWa QFY QT QU Qkq QaG QCw QQ Qf2 Qbc QJ Qab Qbj QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import ListNotations.
Definition YJj:prog 64:=panLang.Call(Some(None,None))(strlit "increment_nonce")sender_args.
Definition nonce_tail(hit:bool):=if hit then match gc_col with Seq _ q=>q|_=>panLang.Skip end else match YcK with Dec _ _ _(Seq _(Seq _ q))=>q|_=>panLang.Skip end.
Definition YHT(hit:bool):=Seq YJj(nonce_tail hit).
Lemma YggP(s t:S):evaluate(gc_col,s)<>(None,t).
Proof.
intro E.
change(evaluate(YHT true,s)=(None,t))in E.
do 4(lazymatch type of E with evaluate(?p,?u)=_=>let a:=fresh in let b:=fresh in destruct(seq_split _ _ _ _ _ E)as[(a&_&b)|(Bad&_)];[clear E;rename b into E|contradiction]end).
lazymatch type of E with evaluate(_,?u)=_=>change(evaluate(panLang.Return(panLang.Const(n2w 0)),u)=(None,t))in E end.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
Qed.
Lemma YggQ(s t:S)r: ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(gc_t2,s)=(r,t) -> (reached gc_t2 s(YHT true)s/\evaluate(YHT true,s)=(r,t)) \/ (reached gc_t2 s YcK s/\evaluate(YcK,s)=(r,t)).
Proof.
intros F E;rewrite(proj2 gc_cut2)in E|-*.
destruct(seq_split _ _ _ _ _ E)as[(m&Guard&Tail)|(_&Guard)].
- pose proof(reached_child _ _ _ _ _ _(reached_root(Seq(If gc_c2 gc_col panLang.Skip)YcK)s)(seq_right_run _ _ _ _ Guard))as R.
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]in Guard;try discriminate Guard.
destruct(negb _)in Guard;[exact(False_rect _(YggP s m Guard))|].
rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;injection Guard as<-.
right;exact(conj R Tail).
- rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard.
destruct(eval s gc_c2)as[[[w]| |]|]eqn:C in Guard;try solve[destruct F as[(v& ->)|(v& ->)];discriminate Guard].
destruct(negb _)eqn:B in Guard;[|rewrite evaluate_eqn in Guard;cbn[evaluate_body]in Guard;destruct F as[(v& ->)|(v& ->)];discriminate Guard].
left;split;[|exact Guard].
pose proof(branch_run gc_c2 gc_col panLang.Skip s w C)as Step;rewrite B in Step.
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root(Seq(If gc_c2 gc_col panLang.Skip)YcK)s)(seq_left_run _ _ _))Step).
Qed.
Lemma nonce_route(s t:S)ev r:mapped s ->YF s ev -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(gc_t2,s)=(r,t) ->exists hit u last,reached gc_t2 s(YHT hit)u/\gas_step s u ev/\YYV s u/\ evaluate(YHT hit,u)=(r,last) /\Yj t=Yj last.
Proof.
intros M A F E.
destruct(YggQ _ _ _ F E)as[(Site&Done)|(Site&Run)].
{ exists true,s,t;refine(conj Site(conj _(conj _(conj Done eq_refl))));repeat split;intros;reflexivity. }
set(slot:=match YcK with Dec _ _ e _=>e|_=>panLang.Const(n2w 0)end).
set(store:=match YcK with Dec _ _ _(Seq p _)=>p|_=>panLang.Skip end).
change(evaluate(Dec(strlit "reservoir")One slot(Seq store(YHT false)),s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s slot)as[v|]eqn:V in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
destruct(bool_decide _)eqn:H in Run;[|destruct F as[(v0& ->)|(v0& ->)];discriminate Run].
lazymatch type of Run with context[evaluate(_,?st)]=>set(x:=st)in Run end.
destruct(evaluate(Seq store(YHT false),x))as[o last]eqn:Body in Run;injection Run as -> <-.
assert(X:reached gc_t2 s(Seq store(YHT false))x).
{ eapply reached_child;[exact Site|apply dec_run;[exact V|exact(proj1(bool_decide_spec _)H)]]. }
assert(G:YgZV ev store)by(apply YgZY;vm_compute;reflexivity).
assert(L:YYV s x).
{ intros k I;unfold x;cbn[set_locals locals];rewrite FLOOKUP_UPDATE;destruct I as[->| ->];reflexivity. }
destruct(seq_split _ _ _ _ _ Body)as[(u&Write&Tail)|(Bad&Write)].
- destruct(G x u None M A(or_introl eq_refl)Write)as(Step&Loc).
exists false,u,last;refine(conj(reached_child _ _ _ _ _ _ X(seq_right_run _ _ _ _ Write))(conj Step(conj _(conj Tail eq_refl)))).
intros k I;exact(eq_trans(Loc eq_refl k I)(L k I)).
- assert(Store:forall dst val,evaluate(panLang.Store dst val,x)<>(r,last)).
{ intros dst val W;rewrite evaluate_eqn in W;cbn[evaluate_body]in W.
destruct(eval x dst)as[[[ptr]| |]|],(eval x val)as[w|];try(destruct F as[(v0& ->)|(v0& ->)];discriminate W).
destruct(mem_stores _ _ _ _)in W;destruct F as[(v0& ->)|(v0& ->)];discriminate W. }
exfalso;unfold store in Write;exact(Store _ _ Write).
Qed.
Lemma YggR(u last:S)hit addr o:mapped u ->Ya u(strlit "sender_address")addr -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->evaluate(YHT hit,u)=(o,last) ->exists en fin rv after,reached(YHT hit)u(Yh guestFn_increment_nonce)en/\ Yj en=Yj u/\Ya en(strlit "addr")addr/\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yj after=Yj fin/\locals after=locals u/\ reached(YHT hit)u(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,last).
Proof.
intros Mu Key Flow Run;unfold YHT in Run.
destruct(seq_split _ _ _ _ _ Run)as[(after&Call&Tail)|(_&Bad)].
2:{ exfalso;pose proof Bad as B.
unfold YJj in B;rewrite evaluate_eqn in B;cbn[evaluate_body]in B.
destruct Flow as[(v& ->)|(ex& ->)].
- destruct(extra.OPT_MMAP _ _)in B;try discriminate B;destruct(lookup_code _ _ _)as[[p[ls0 sh]]|]in B;try discriminate B.
destruct(clock u=?0)in B;try discriminate B;rewrite fix_clock_evaluate in B.
destruct(evaluate(p,_))as[[res|]z]in B;[destruct res|];try discriminate B.
destruct(negb _)in B;discriminate B.
- exact(YjH(YJj,u)(proj1 Mu)ltac:(vm_compute;reflexivity)_ _ Bad ex eq_refl). }
destruct(Ydh u after None _ _ Call)as(pc&l&sh&rv&fin& (vs&Args&Lookup&Tick) &Body&Out&Loc).
assert(Enter:QJ.entry_call u(strlit "increment_nonce")sender_args pc l sh)by(exists vs;auto).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite Key in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(proj1 Mu),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Body with evaluate(_,?x)=_=>exists x,fin,rv,after end.
refine(conj _(conj eq_refl(conj eq_refl(conj Body(conj Out(conj Loc(conj _ Tail))))))).
- eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|eapply called_run;exact Enter].
- eapply reached_child;[apply reached_root|apply seq_right_run;exact Call].
Qed.
End QyV.
Module QbfS.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import alignment.
Import QbfR QbdC Qbcq QFf QWa QyV Q9A QEF Qas QZ QT QU Qap QmG QaE QQ Qac QJ Qab QY QaR QN.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YggS(post last:S)ev rec ca o:Prop:=exists hit en fin rv after stop addr,reached after_sender post(Yh guestFn_increment_nonce)en/\ Ya en(strlit "addr")addr/\Ycv bs addr/\ Live ev rec(ev+n2w 112)%w en/\ (forall q,w2n rec<=w2n q<w2n ev ->memory en q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl en ev i=Yl post ev i) /\ (exists owns,Y7 en bs tx msg fence first owns/\owns ca 24) /\ evaluate(Yh guestFn_increment_nonce,en)=(Some(panSem.Return rv),fin) /\ Yj after=Yj fin/\Ya after(strlit "contract_address")ca/\ Ya after(strlit "sender_address")addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YggT(x z last:S)ls rt val addr ev rec ca o:code x=Yi ->QJ.entry_call x(strlit "get_account")sender_args(Yh guestFn_get_account)ls rt ->Ya(set_locals ls(dec_clock x))(strlit "addr")addr ->Ycv bs addr ->let post:=set_var(strlit "sender")val(set_locals(locals x)z)in mapped post ->YH ev ->w2n rec+104<=w2n ev ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) ->YgaR s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->YggS post last ev rec ca o.
Proof.
intros C Ent A Key post M Fr Gap Before After F(p&v&final&At&CA&Val&L&Rec&Fields& (owns&R&Own) &Run&End).
pose proof(YggO x z p ls rt val addr C Ent A(proj1 M)At)as Sender.
pose proof(path_mapped _ _ _ _ M At)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
destruct(nonce_route p final ev o Mp(proj1(proj1 St))F Run)as(hit&u&stop&To&Step&Loc&Arm&Exit).
assert(K:Ya u(strlit "sender_address")addr)by(unfold Ya;rewrite Loc by(right;reflexivity);exact Sender).
destruct(YggR u stop hit addr o(path_mapped _ _ _ _ Mp To)K F Arm)as(en&fin&rv&after&Site&Init&Arg&Body&Out&Names&Next&Tail).
assert(G:gas_step p en ev).
{ destruct Step as(G&D&B&W).
refine(conj(eq_trans(f_equal(@globals 64 HostMemory.HostMemory)Init)G) (conj(eq_trans(f_equal(@memaddrs 64 HostMemory.HostMemory)Init)D) (conj(eq_trans(f_equal(@be 64 HostMemory.HostMemory)Init)B)_))).
intros q I;exact(eq_trans(f_equal(fun st:S=>memory st q)Init)(W q I)). }
destruct(YgZR s bs pl rows n bo arr tx log buf address msg fence first lo ev rec p en Fr Gap Before After G L)as(Le&_&Hold).
destruct(YUd p p en ev rec Fr Gap(fun _ _=>eq_refl)G)as(Re&Fe).
pose proof(reached_trans _ _ _ _ _ _ At To)as Here.
exists hit,en,fin,rv,after,stop,addr.
split;[exact(reached_trans _ _ _ _ _ _ Here Site)|].
refine(conj Arg(conj Key(conj Le(conj _(conj _(conj(ex_intro _ owns(conj(Hold owns R)Own)) (conj Body(conj Out(conj _(conj _(conj(reached_trans _ _ _ _ _ _ Here Next)(conj Tail(eq_trans End Exit))))))))))))).
- intros i I;exact(eq_trans(Re i I)(Rec i I)).
- intros i I;exact(eq_trans(Fe i I)(Fields i I)).
- unfold Ya;rewrite Names,Loc by(left;reflexivity);exact CA.
- unfold Ya;rewrite Names;exact K.
Qed.
End Loss.
End QbfS.
Module QbfT.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QCi QbZl QbZZ Q9A QE5 QqS Qas QT QDz QU QaF Qaa Qyf QmG QaE QQ Qba QJ QN Qau Qc5 QG Qa0.
Import Qap Qb1 Qkc QFc Qa4 ProtectedGlobal.
Open Scope N_scope.
Import SourceSemantics Parameters.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Example commit_keys:forallb(fun key=>call_global_check key(preserves_key key 14) (Yh guestFn_modify_state_commit))frame_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem nonce_commit input ctxt s0 k d kb ev rec(u t:S)v addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_modify_state_commit)u ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->mapped u ->Ya u(strlit "addr")addr ->Ycv bs addr ->Live ev rec(ev+n2w 112)%w u ->evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ YaE t ev rec/\ You u t bs tx msg fence first/\ (forall q,scratchStart<=w2n q ->memory t q=memory u q).
Proof.
intros D start Site Path Order Before After(ws&item&L&_&_&_&_&_&_&Seed)Fr Gap M Arg Key(((_&Stack&_) & ((Rows&_) &_) & ((Ix&_) &Fields&Links) &_) &_)Run.
pose proof(Rows L Seed)as At.
destruct(Y8J u bs pl rows n bo arr tx log buf address msg fence first lo L At Ix Fields Links)as((RM&Index&Floor&All) &J).
destruct At as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&_&Cap&_).
pose proof RM as(h&old&fresh&warm&Ptr&_&Limit&Positive&Tx&Fence&Fits&Bound&B&T&_).
destruct(Ykt input ctxt s0 k d _ u D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
assert(Range:Ynu tx addr).
{ destruct Key as[Low|Hi];[left;lia|now right]. }
destruct(YgT2 u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Range Run)as(New&NewIndexes&NewFloor&NewLinks&High&Message).
pose proof(YgTP u t bs pl rows n bo arr tx log builder msg fence first v addr M RM Index Floor All Order K Before After J Cap Arg Range Run)as Cov.
refine(conj(conj New(conj NewIndexes(conj NewFloor NewLinks))) (conj _(conj _ High))).
{ refine(YKu u t ev rec Fr Gap _ _ Stack).
- intros key I;pose proof commit_keys as Check;rewrite forallb_forall in Check.
exact(YbU key _(YbM key 14)_(Check key I)u t _(proj1 M)Run).
- destruct(Yft u ev rec Stack)as(sp&_&Low&Cap').
intros q BoundQ;apply High;lia. }
split.
- intros owns R;exact(proj1(proj2 Cov owns R)).
- split.
+intros i I;apply Message;unfold YD;rewrite Yq by(pose proof(w2n_lt h);cbn in I;lia);cbn in I;lia.
+split;apply NewLinks;cbn[Qa0.tx_rows List.In];tauto.
Qed.
End Loss.
End QbfT.
Module QbfU.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaB QT QU QaM QaWh QQ Qac QeL Qab QJ Qbj Qae Qby Qak QaA QcI Qad QN QajP.
Import Parameters.
Import QTg QaN.
Open Scope N_scope.
Local Abbreviation nonce_body:=(Yh guestFn_increment_nonce).
Local Abbreviation getter:=(Yh guestFn_get_account).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Local Definition nonce_copy:prog 64:=panLang.Call(Some(Some(Local,strlit "a"),None)) (strlit "acct_copy")[Var Local(strlit "a")].
Local Definition nonce_destination:exp 64:=Op asm.Add[Var Local(strlit "a");Const(n2w 0)].
Local Definition nonce_value:exp 64:=Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)].
Local Definition nonce_store:prog 64:=Store nonce_destination nonce_value.
Local Definition nonce_commit_args:list(exp 64):=[Var Local(strlit "addr");Var Local(strlit "a")].
Local Definition nonce_commit:prog 64:=panLang.Call(Some(None,None))(strlit "modify_state_commit")nonce_commit_args.
Local Definition nonce_finish:prog 64:=Seq nonce_commit(panLang.Return(Const(n2w 0))).
Definition nonce_copy_tail:prog 64:=Seq nonce_copy(Seq nonce_store nonce_finish).
Local Example YbF2:nonce_body=DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]nonce_copy_tail.
Proof. reflexivity. Qed.
Local Example nonce_callee_bindings:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(getter,One)) /\ FLOOKUP Yi(strlit "modify_state_commit")=Some([(strlit "addr",One);(strlit "a",One)],(commit,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma nonce_store_keeps_older_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YB5 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Below].
apply(YEB a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;subst a;lia|exact Logic.I].
- exact Write.
Qed.
Local Lemma nonce_store_keeps_other_words {F}(s t:state 64 F)base:Ya s(strlit "a")base ->evaluate(nonce_store,s)=(None,t) ->globals t=globals s/\forall a,a<>base ->memory t a=memory s a.
Proof.
intros Ptr Run.
assert(Destination:eval s nonce_destination=Some(ValWord base)).
{ unfold nonce_destination;cbn[eval extra.OPT_MMAP];rewrite Ptr;cbn;repeat rewrite(proj1 WORD_ADD_0);reflexivity. }
unfold nonce_store in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite Destination in Run.
destruct(eval s nonce_value)as[v|]eqn:Value in Run;[|discriminate Run].
change(eval s(Op asm.Add[panLang.Load One nonce_destination;Const(n2w 1)])=Some v)in Value.
destruct(YB5 _ _ _ _ Value)as(x&y&_&_& ->).
change(match mem_stores base[Word(x+y)%w](memaddrs s)(memory s)with|Some m=>((None:option(result 64)),set_memory m s) |None=>(Some panSem.Error,s)end=(None,t))in Run.
destruct(mem_stores base[Word(x+y)%w](memaddrs s)(memory s))as[m|]eqn:Write in Run;[|discriminate Run].
injection Run as<-;split;[reflexivity|intros a Ne].
apply(YEB a base[Word(x+y)%w](memaddrs s)(memory s)m).
- split;[intro Equal;congruence|exact Logic.I].
- exact Write.
Qed.
Local Opaque evaluate Yi.
Theorem YggU {F}(s t:state 64 F)ret addr:mapped s ->Ya s(strlit "addr")addr -> (forall en loaded value,reached nonce_body s getter en ->Yj en=Yj s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->exists en loaded value u last v hp next,reached nonce_body s getter en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(getter,en)=(Some(panSem.Return value),loaded) /\ reached nonce_body s commit u/\Ya u(strlit "addr")addr/\fresh_output loaded u hp next/\table_heap_frame loaded u hp next/\ evaluate(commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros Map Addr Position Run.
rewrite YbF2 in Run.
destruct(YTq _ _ _ _ _ nonce_body s s t ret ltac:(rewrite<-YbF2;apply reached_root)Run)as(vs&body&ls&rt&value&loaded&finish&Args&Lookup&ReadAt&ReadRun&AtCopy&Tail& ->).
pose proof(Yal s _ _ _ _ _ _ _ _(proj1 Map)(proj1 nonce_callee_bindings)Lookup)as ->.
lazymatch type of Tail with evaluate(_,?pre)=_=>set(before:=pre)in*end.
assert(Arg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls(dec_clock s))(strlit "addr")key).
{ intros key LocalKey;rewrite(proj1 Map)in Lookup;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in LocalKey;rewrite LocalKey in Args;injection Args as<-.
destruct(Qbt.Yed _ _ _ _ _ _ _ _(proj1 nonce_callee_bindings)Lookup)as(w&E&Name&_).
injection E as<-;exact Name. }
destruct(Position _ _ _ ReadAt eq_refl(Arg addr Addr)ReadRun)as(hp&Heap&Align&Cap).
destruct(YaG nonce_copy(Seq nonce_store nonce_finish)before finish ret eq_refl Tail)as(copied&Copy&Suffix).
destruct(YdbW before copied(strlit "a")hp(path_mapped _ _ _ _ Map AtCopy)Heap Align Cap Copy)as(Ptr&Fit&NamesCopy&Frame&HighCopy).
destruct(YaG nonce_store nonce_finish copied finish ret eq_refl Suffix)as(updated&Store&Rest).
pose proof(reached_child _ _ _ _ _ _ AtCopy(seq_right_run _ _ _ _ Copy))as AtStore.
pose proof(reached_child _ _ _ _ _ _ AtStore(seq_right_run _ _ _ _ Store))as AtFinish.
destruct(YaG nonce_commit(panLang.Return(Const(n2w 0)))updated finish ret eq_refl Rest)as(saved&CommitRun&End).
apply Yqg in End;subst finish.
destruct(Ydh updated saved None(strlit "modify_state_commit")nonce_commit_args CommitRun)as(pc&ls' &rt' &v&last&Entry&Body&Exit&Bind).
pose proof Entry as(vs' &Args' &Lookup' &Tick').
pose proof(path_mapped _ _ _ _ Map AtFinish)as Mc.
pose proof(Yal updated _ _ _ _ _ _ _ _(proj1 Mc)(proj2 nonce_callee_bindings)Lookup')as ->.
assert(AtCommit:reached nonce_body s commit(set_locals ls'(dec_clock updated))).
{ eapply reached_child;[eapply reached_child;[exact AtFinish|apply seq_left_run]|eapply called_run;exact Entry]. }
assert(CommitArg:forall key,Ya s(strlit "addr")key ->Ya(set_locals ls'(dec_clock updated))(strlit "addr")key).
{ intros key LocalKey.
assert(Address:Ya updated(strlit "addr")key).
{ unfold Ya;rewrite(Ybg _ nonce_store eq_refl _ _ _ Store Logic.I), (Ybg(strlit "addr")nonce_copy eq_refl _ _ _ Copy Logic.I).
unfold before;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact LocalKey. }
assert(Account:Ya updated(strlit "a")hp).
{ unfold Ya;rewrite(Ybg _ nonce_store eq_refl _ _ _ Store Logic.I);exact Ptr. }
cbn[nonce_commit_args extra.OPT_MMAP eval]in Args';rewrite Address,Account in Args';injection Args' as<-.
unfold lookup_code in Lookup';rewrite(proj1 Mc),(proj2 nonce_callee_bindings)in Lookup'.
destruct(_&&_)%bool in Lookup';[|discriminate Lookup'];injection Lookup' as<- <-;reflexivity. }
destruct Frame as[OldPtr Next Al Span Block Tx Domain Byte Older].
destruct(nonce_store_keeps_older_words copied updated hp Ptr Store)as(Names&Stable).
pose proof(nonce_store_keeps_other_words copied updated hp Ptr Store)as(_&Other).
assert(High:forall a,scratchStart<=w2n a ->memory updated a=memory before a).
{ intros a Sa.
assert(HLm:w2n Yy=2952790016)by(vm_compute;reflexivity).
change scratchStart with 2952790016 in Sa.
rewrite(Other a);[exact(HighCopy a ltac:(change scratchStart with 2952790016;exact Sa))|].
intros E;subst a;destruct Span as(_&Sp2);lia. }
destruct(evaluate_invariants _ _ _ _ Store)as(D&_&B&_).
exists(set_locals ls(dec_clock s)),loaded,value,(set_locals ls'(dec_clock updated)),last,v,hp,(Yac hp(n2w 56)).
refine(conj ReadAt(conj eq_refl(conj(Arg addr Addr)(conj ReadRun(conj AtCommit(conj(CommitArg addr Addr)(conj _(conj _(conj Body _))))))))).
- constructor;cbn[set_locals dec_clock globals memory].
+exact OldPtr.
+change(Yn updated(Yac hp(n2w 56)));unfold Yn;rewrite Names;exact Next.
+exact Al.
+exact Span.
+intros key Ne;change(FLOOKUP(globals updated)key=FLOOKUP(globals before)key);rewrite Names,NamesCopy,FLOOKUP_UPDATE;destruct(decide(key=strlit "heap_ptr"));[contradiction|try reflexivity];destruct(decide(strlit "heap_ptr"=key));congruence.
+exact(eq_trans D Domain).
+exact(eq_trans B Byte).
+intros a _ Below;change(memory updated a=memory before a);rewrite Stable by exact Below;exact(Older a Below).
+exact High.
- change(table_heap_frame loaded(set_locals ls'(dec_clock updated))hp(Yac hp(n2w 56))).
constructor.
+exact OldPtr.
+change(Yn updated(Yac hp(n2w 56)));unfold Yn;rewrite Names;exact Next.
+exact Al.
+exact Span.
+change(FLOOKUP(globals updated)(strlit "bs")=FLOOKUP(globals before)(strlit "bs"));rewrite Names;exact Block.
+change(FLOOKUP(globals updated)(strlit "ts")=FLOOKUP(globals before)(strlit "ts"));rewrite Names;exact Tx.
+exact(eq_trans D Domain).
+exact(eq_trans B Byte).
+intros a Below;change(memory updated a=memory before a);rewrite Stable by exact Below;exact(Older a Below).
- change(Yj saved=Yj last);exact Exit.
Qed.
Theorem YggV {F}(s t:state 64 F)ret addr:mapped s ->Ya s(strlit "addr")addr -> (forall en loaded value,reached nonce_body s getter en ->Yj en=Yj s ->Ya en(strlit "addr")addr ->evaluate(getter,en)=(Some(panSem.Return value),loaded) ->exists hp,Yn loaded hp/\aligned 3 hp/\w2n hp<=w2n Yy) ->evaluate(nonce_body,s)=(Some(panSem.Return ret),t) ->exists en loaded value u last v hp next,reached nonce_body s getter en/\Yj en=Yj s/\Ya en(strlit "addr")addr/\ evaluate(getter,en)=(Some(panSem.Return value),loaded) /\ reached nonce_body s commit u/\Ya u(strlit "addr")addr/\fresh_output loaded u hp next/\ evaluate(commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros M A R Run.
destruct(YggU s t ret addr M A R Run)as(en&loaded&value&u&last&v&hp&next&Path&E&Arg&Read&Visit&Key&Fresh&_&Body&End).
exists en,loaded,value,u,last,v,hp,next.
exact(conj Path(conj E(conj Arg(conj Read(conj Visit(conj Key(conj Fresh(conj Body End)))))))).
Qed.
End QbfU.
Module QbfV.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjr Qlu QCm QTg Qbcu QbcG QbfU QEb Q9A Qbca QE5 Qas QT QU Qb1 Qan Qap QmG QaE Qf8 QQ Qba QYW Qai QJ QaU Qab Qaj QY QaR QN Qkc QG Qa7.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem nonce_read input ctxt s0 k sys lower kb ev rec(x t:S)rv addr ca:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in let a:=(ev+n2w 112)%w in let nonce:=Yh guestFn_increment_nonce in reached QG.entry_call start main sys ->reached main sys nonce x ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->mapped x ->Ya x(strlit "addr")addr ->Ycv bs addr ->Live ev rec a x ->(exists owns,Y7 x bs tx msg fence first owns/\owns ca 24) ->evaluate(nonce,x)=(Some(panSem.Return rv),t) ->exists u last v,reached nonce x(Yh guestFn_modify_state_commit)u/\Ya u(strlit "addr")addr/\ Live ev rec a u/\(exists owns,Y7 u bs tx msg fence first owns/\owns ca 24) /\ (forall q,w2n rec<=w2n q ->memory u q=memory x q) /\ evaluate(Yh guestFn_modify_state_commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros D start main a nonce Sys Site U P Time Floor Order Before After Layout Fr Gap Stack M Arg Mode L(owns&R&Own)Run.
destruct(YkK s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Clear:Ye0 ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro Eq;apply Qa7.YdI in Eq;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Read:forall g z val,reached nonce x(Yh guestFn_get_account)g ->Yj g=Yj x ->Ya g(strlit "addr")addr ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Live ev rec a z/\Yfz g z bs tx msg fence first/\ forall q,w2n rec<=w2n q ->memory z q=memory g q).
{ intros g z val Visit E Addr Get.
pose proof(Yl9 s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a x g Fr Gap Clear Before After(f_equal(@Yx _)E) (f_equal(@memaddrs 64 _)E) (f_equal(@be 64 _)E)L)as Le.
assert(KeyArg:Yet g bs tx addr).
{ destruct Mode as[Low|Hi];[|now left].
destruct Le as((_&_& (Ix&_) &_) &_).
exact(Yp0 g bs pl rows n bo arr tx log builder msg fence first addr(proj1 Ix)Low). }
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Path.
split.
- exact(YgSS input ctxt s0 k sys g z val lower s ev rec a kb bs pl rows n bo arr tx log buf address msg fence first lo addr D Sys Path U P Time Floor Before After Fr Gap Clear Layout Order Addr KeyArg Le Get).
- pose proof(YaP _ _ _ _ Path)as End;rewrite Get in End;cbn[snd]in End.
destruct Le as(((Reg&St&_) &_& (Ix&_) &_) &_).
pose proof(proj1 Ix)as(RM&Code&Reads).
destruct(Ygo g bs tx addr Reads KeyArg)as(Kp&Kb).
exact(YgMW input ctxt s0 k g z val lower ev rec bs pl rows n bo arr tx log builder msg fence first D(reached_trans _ _ _ _ _ _ Sys Path)U P Get ltac:(lia)St RM Floor addr Kp Kb Addr). }
unshelve epose proof(YggV x t rv addr M Arg _ Run)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Addr&Get&At&Key&Out&Edit&End).
{ intros g z val Visit E Addr Get.
pose proof(proj1(Read g z val Visit E Addr Get))as((_&_& ((Iy&_) &_) &_) &_).
destruct(proj1 Iy)as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Addr Get)as(Mid&Preserve&High).
destruct(YgZo s bs pl rows n bo arr tx log buf address msg fence first lo ev rec a Lev Fr Gap Floor Before After start kb Layout z u hp top Out Mid)as(Keep&Finish).
destruct(Preserve owns(YhE x g bs tx msg fence first owns E R))as(more&Rz&Ext).
exists u,last,v.
refine(conj At(conj Key(conj Finish(conj(ex_intro _ more(conj(Keep more Rz)(Ext ca 24 Own))) (conj _(conj Edit End)))))).
destruct(Yft s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(fresh_high _ _ _ _ Out q ltac:(lia)),(High q Bound).
exact(f_equal(fun st:S=>memory st q)E).
Qed.
End Loss.
End QbfV.
Module QbfW.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaB QbcI QyV QEF QsU Qb1 Qaa Qap QaO QaK Qcf Qam QbEF QtB QQ Qf2 Qka QvD QN QbEK.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Example collision_shape:nonce_tail true=Seq(Ywf 184 "create_gas")(Seq YqQ YLr).
Proof. reflexivity. Qed.
Local Example credit_safe:evm_free YeU YqQ=true.
Proof. vm_compute;reflexivity. Qed.
Lemma YggW(s t:S)ev rec:YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->evaluate(Ywf 184 "create_gas",s)=(None,t) ->Yuw ev rec s t.
Proof.
intros Fr Gap Q Run.
pose proof(proj1(proj1 Q))as Ev.
pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj2(Ybr _ _ _ _ Run))as Gl.
pose proof Run as E;unfold Ywf in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s _)as[[[ptr]| |]|]eqn:A;try discriminate E.
destruct(eval s(Op asm.Add[Ybc(strlit "ev")184;Var Local(strlit "create_gas")]))as[v|]eqn:V;try discriminate E.
destruct(mem_stores _ _ _ _)eqn:St in E;try discriminate E.
destruct(YB8[184] (YfP(strlit "ev")184) (Op asm.Add[Ybc(strlit "ev")184;Var Local(strlit "create_gas")])s ev ptr v eq_refl Ev A V)as(i&scalar& [<-|[]] & -> & ->).
pose proof(proj2(proj2(YbT _ _ _ _ _ _ A V Run)))as Keep.
pose proof Fr as(Pf&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(Off:forall i,i<=232 ->w2n(ev+n2w i)%w=w2n ev+i)by(intros i I;apply Yq;change(dimword 64)with 18446744073709551616;lia).
assert(Ro:forall i,i<=96 ->w2n(rec+n2w i)%w=w2n rec+i)by(intros i I;apply Yq;pose proof(w2n_lt ev);lia).
assert(R:record_words s t rec).
{ intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite Ro,Off in Eq by lia;lia. }
refine(conj(conj _ _) (conj _(conj _(conj D(conj B(conj _ _)))))).
- refine(YfXB s t ev rec Fr Gap _ _ _ Q).
+intros;rewrite Gl;reflexivity.
+intros i I;apply Keep;intro Eq;apply(f_equal w2n)in Eq;cbn in I;rewrite !Off in Eq by lia;lia.
+intros i I;exact(R i ltac:(lia)).
- intros a([(i&I& ->)|Hi] &_);[exact(R i ltac:(lia))|].
apply Keep;intro Eq;subst a;rewrite Off in Hi by lia;lia.
- apply Keep;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia.
- intros i I;exact(R i ltac:(lia)).
- now rewrite Gl.
- intros a H;apply Keep;apply Yrv;[exact Fr|lia|lia].
Qed.
Theorem YggX(s t:S)ev rec r:mapped s ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec -> ((exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex)) ->evaluate(nonce_tail true,s)=(r,t) ->Yuw ev rec s t.
Proof.
intros M Fr Gap St Flow Run;rewrite collision_shape in Run.
assert(Split:exists u v,evaluate(Ywf 184 "create_gas",s)=(None,u) /\ evaluate(YqQ,u)=(None,v) /\evaluate(YLr,v)=(r,t)).
{ destruct Flow as[(v& ->)|(ex& ->)].
- destruct(YaG(Ywf 184 "create_gas")_ _ _ _ eq_refl Run)as(u&A&Rest).
destruct(YaG YqQ _ _ _ _ eq_refl Rest)as(w&B&C);exists u,w;auto.
- destruct(YH2(Ywf 184 "create_gas")_ s t ex(proj1 M)eq_refl Run)as(u&A&Rest).
destruct(YH2 _ _ u t ex(proj1(YI _ _ _ _ A M))credit_safe Rest)as(w&B&C);exists u,w;auto. }
destruct Split as(u&v&A&B&C).
pose proof(YI _ _ _ _ A M)as Mu.
pose proof(YggW s u ev rec Fr Gap St A)as X.
pose proof(YgXq ev rec Fr Gap u v Mu(proj1(proj1 X))B)as Y.
refine(YvR ev rec s u t X(YvR ev rec u v t Y _)).
refine(YgXn ev rec Fr Gap YLr v t 2 r reject_push_effect(YI _ _ _ _ B Mu) (proj1(proj1 Y))C _).
destruct Flow as[(val& ->)|(ex& ->)];[exact I|reflexivity].
Qed.
End QbfW.
Module QbfX.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QI5 QCi QWa QyV QbfT QbfS QbfV Q9A QEF QbZ QE5 Qas QZ QT QU Qb1 Qan QaF Qaa Qap QmG QaE QQ Qba Qac Qai QJ Qab Qaj QY QaR QN Qkc Qc5 QG QbcF QbcI QbfW.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition YggY(post last:S)ev rec ca o(hit:bool):Prop:=exists u after stop addr,Live ev rec(ev+n2w 112)%w u/\(forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory post q) /\ (forall i,(i=168 \/i=176) \/i=88 \/i=216 ->Yl u ev i=Yl post ev i) /\ (exists owns,Y7 after bs tx msg fence first owns/\owns ca 24) /\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ YaE after ev rec/\ (forall q,w2n rec<=w2n q ->memory after q=memory u q) /\ You u after bs tx msg fence first/\ Ya after(strlit "contract_address")ca/\Ya after(strlit "sender_address")addr/\ Ycv bs addr/\ reached after_sender post(nonce_tail hit)after/\evaluate(nonce_tail hit,after)=(o,stop) /\ Yj last=Yj stop.
Theorem YggZ input ctxt s0 k sys lower kb ev rec(post last d:S)ca o:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys Yz d ->reached Yz d after_sender post ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped post ->YH ev ->w2n rec+104<=w2n ev ->YaE s ev rec ->YggS s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o ->exists hit,YggY post last ev rec ca o hit.
Proof.
intros D start main Sys Dispatch Body U P Time Floor Order Before After Layout Mp Fr Gap Stack(hit&en&fin&rv&after&stop&addr&Site&Arg&Key&L&Rec&Fields&R&Run&Out&CA&Sender&Next&Tail&End).
pose proof(path_mapped _ _ _ _ Mp Site)as M.
pose proof(reached_trans _ _ _ _ _ _ Body Site)as Path.
destruct(nonce_read s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec en fin rv addr ca D Sys(reached_trans _ _ _ _ _ _ Dispatch Path)U P Time Floor Order Before After Layout Fr Gap Stack M Arg Key L R Run)as(u&t&v&At&A&Lu& (owns&Ru&Own) &Hi&Edit&Finish).
destruct(nonce_commit s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb ev rec u t v addr D(reached_trans _ _ _ _ _ _ Sys Dispatch) (reached_trans _ _ _ _ _ _ Path At)Order Before After Layout Fr Gap(path_mapped _ _ _ _ M At)A Key Lu Edit)as(Tables&St& (Keep&Msg&Marks) &High).
pose proof(eq_trans Out Finish)as E.
pose proof(f_equal(@Yx _)E:Yx after=Yx t)as Data.
pose proof(Yfr u t after bs tx msg fence first Keep(Ya0 t after _ _ _ _ _ E))as Pres.
exists hit,u,after,stop,addr.
split;[exact Lu|];split.
- intros i I;exact(eq_trans(Hi i(proj1 I)) (Rec i I)).
- split.
+intros i I;refine(eq_trans(Hi _ _) (Fields i I)).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia.
+split;[exists owns;exact(conj(Pres owns Ru)Own)|].
split;[exact(Yd0 t after _ _ _ _ _ _ _ _ _ _ _ _ Data(f_equal memaddrs E)(f_equal be E)Tables)|].
split;[exact(YeG t after ev rec Data St)|].
split.
*destruct(Yft s ev rec Stack)as(sp&_&Low&Cap).
intros q Bound;rewrite(f_equal memory E:memory after=memory t);apply High;lia.
*split.
-- refine(conj Pres(conj _(proj2(YgX t after tx msg E)Marks))).
intros i I;exact(eq_trans(f_equal(fun st:S=>Yl st msg i)E)(Msg i I)).
-- exact(conj CA(conj Sender(conj Key(conj Next(conj Tail End))))).
Qed.
Lemma noncollision(post last:S)ev rec ca o:mapped post ->YH ev ->w2n rec+104<=w2n ev -> ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) -> (forall u z,Live ev rec(ev+n2w 112)%w u ->record_words post u rec -> (forall i,i=168 \/i=176 ->Yl u ev i=Yl post ev i) ->YaE z ev rec -> (forall q,w2n rec<=w2n q ->memory z q=memory u q) ->You u z bs tx msg fence first ->YEu bs tx msg fence first z) -> (forall z,YaE z ev rec ->YEu bs tx msg fence first z ->Yuw ev rec z last ->False) -> (exists hit,YggY post last ev rec ca o hit) ->YggY post last ev rec ca o false.
Proof.
intros M Fr Gap Flow Resume Bad([] &Case);[|exact Case].
destruct Case as(u&after&stop&addr&Lu&Rec&Handles&_&_&St&Hi&Heap&_&_&_&Next&Run&End).
exfalso;apply(Bad after St(Resume u after Lu ltac:(intros i I;apply Rec;rewrite Yq by(pose proof(w2n_lt ev);lia);lia) (fun i I=>Handles i(or_introl I))St Hi Heap)).
pose proof(YggX after stop ev rec o(path_mapped _ _ _ _ M Next)Fr Gap St Flow Run)as R.
exact(YvR ev rec after stop last R(YHl ev rec stop last End(proj1(proj1 R)))).
Qed.
End Loss.
End QbfX.
Module QbfY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbX9 Q9A Qbca QO0 QEF QbcS QKv QSf QE5 Qas QT QU Qan Qaa Qap QaG Qah QaE Qfp QQ Qba Qac Qai QJ Qab QY QN QG Qad QZ QbeC QBv Q6b QbeD QbcX QWa QbcG Qb1 Qa7 Qkq QSr.
Import QbeF QbfQ QbcU QbcT QXZ QbcP QbcF Qbep QbWs FrameIterationWork QaF QbS QaM.
Import QbdG QbdE Qwr Qae.
Import alignment.
Import QbdH QbcY Qbeu QbcI QmB QbcJ Qbo Qbdo QbFL QcB Qaw Qae9 Qbv QSI Qbcp Qbcq Qbcy QbdC Qbdm QbfS QbfX Qbdq QbQ.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Ready:=(Ygen bs pl rows n bo arr tx log buf address msg fence first lo).
Local Abbreviation Launch:=(YEu bs tx msg fence first).
Definition Ygga(h t:S)second r:Prop:=exists pre u ls rt mid o ev rec x ls' z val last,let en:=set_locals ls(dec_clock u)in let post:=set_var(strlit "sender")val(set_locals(locals x)z)in evaluate(creation_prefix second,h)=(None,pre) /\Yj pre=Yj en/\ caller_path YjM(YEp second)u(creation_body second)h/\ QJ.entry_call u(strlit "generic_create")(creation_args second)Yby ls rt/\ reached(creation_body second)h Yby en/\Y47 u en mid t r/\ Ready s h pre second/\evaluate(Yby,en)=(o,mid) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YF pre ev/\YH ev/\w2n rec+104<=w2n ev/\YaE pre ev rec/\ caller_path account_mark QbcU.sender_site x Yby en/\ reached Yby en(Yh guestFn_get_account)(set_locals ls'(dec_clock x)) /\ evaluate(Yh guestFn_get_account,set_locals ls'(dec_clock x))=(Some(panSem.Return val),z) /\ reached Yby en after_sender post/\evaluate(after_sender,post)=(o,last) /\Yj mid=Yj last/\ (Live ev rec(ev+n2w 112)%w post/\(forall q,w2n rec<=w2n q<w2n ev ->memory post q=memory pre q) /\Launch post/\YgYm post last o/\ (forall i,(i=168 \/i=176) \/i=88 ->Yl post ev i=Yl pre ev i) /\Yl post ev 216=panSem.Word(n2w 0)) /\ (exists prior ca,evaluate(creation_cut true second,h)=(None,prior) /\ Live ev rec(ev+n2w 112)%w prior/\Yn prior ca/\aligned 3 ca/\ w2n ca+24<=w2n(Yac ca(n2w 24)) /\w2n(Yac ca(n2w 24))<=w2n Yy/\ Ya post(strlit "contract_address")ca/\YK6 en x ev/\ Yn pre(Yac ca(n2w 24)) /\YyJ post(load_table(memory post)ev 168)ca/\ YggY s bs pl rows n bo arr tx log buf address msg fence first lo post last ev rec ca o false).
Definition Yggb op(h t:S)r:Prop:=Launch h/\~Launch t/\ ((op=240/\Ygga h t false r) \/ (op=245/\Ygga h t true r)).
Definition Yggc:Prop:=forall y base,Ygn base bs pl rows n bo arr tx log buf address msg fence first lo y ->~Launch y ->YzT s y(YggJ bs pl rows n bo arr tx log buf address msg fence first lo s) ->YzT s y Yggb.
Theorem Yggd input ctxt s0 k sys lower kb:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys YR s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yggc.
Proof.
intros D start main Sys Iter U P Time Floor Order Before After Layout y base Head Lost(pc&b&h&t&r&Pc&Fetch&Price&Kind&Site&Path&E&Run& (Good&Bad&Cases) &End).
exists pc,b,h,t,r.
refine(conj Pc(conj Fetch(conj Price(conj Kind(conj Site(conj Path(conj E(conj Run(conj _ End))))))))).
refine(conj Good(conj Bad _)).
pose proof(reached_trans _ _ _ _ _ _(reached_trans _ _ _ _ _ _ Iter Site)Path)as Hit.
assert(Step:forall second,reached Yz(Ybp(YaZ s)pc)(creation_body second)h ->reached main sys(creation_body second)h ->YggH bs pl rows n bo arr tx log buf address msg fence first lo s h t second r ->Ygga h t second r).
{ intros second Via Handler(pre&u&ls&rt&mid&o&Exec&Eq&Origin&Entry&At&Out&Setup&Body&Flow&Get).
pose proof Setup as(ev&rec&Fr&Gap&Stack&PreStack&_&_&_&_&_&_&_&LivePre&Early&Resume&Commit&_).
pose proof(proj1(proj1 PreStack))as Act.
destruct(Get ev Act)as(x&ls' &rt' &z&val&last&addr&Caller&Xsite&Clear&Xentry&Visit&A&Key&Read&Post&Tail&Exit).
exists pre,u,ls,rt,mid,o,ev,rec,x,ls',z,val,last.
split;[exact Exec|];split;[exact Eq|];split;[exact Origin|];split;[exact Entry|];split;[exact At|].
split;[exact Out|];split;[exact Setup|];split;[exact Body|];split;[exact Flow|].
split;[exact Act|];split;[exact Fr|];split;[exact Gap|];split;[exact PreStack|].
split;[exact Caller|];split;[exact Visit|];split;[exact Read|];split;[exact Post|];split;[exact Tail|];split;[exact Exit|].
destruct(YgdP s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec pre _ x ls' z val addr D Sys(reached_trans _ _ _ _ _ _ Handler At)U P Time Floor Order Before After Layout Fr Gap Stack Eq LivePre Clear Visit A Key Read)as(L&Record&Fields&Zero&Preserve&Transfer).
assert(Rpre:forall i,i<=96 ->Yl(set_var(strlit "sender")val(set_locals(locals x)z))rec i=Yl pre rec i).
{ intros i I;apply Record;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
pose proof(Resume _ L Rpre(fun i I=>Fields i(or_introl I)))as Go.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0(reached_trans _ _ _ _ _ _ Sys Handler))as Mh.
pose proof(path_mapped _ _ _ _ Mh At)as Me.
pose proof(path_mapped _ _ _ _ Me Post)as Mp.
pose proof(proj1(proj2(proj1(proj1 L))))as St.
assert(NoRefund:forall a,YaE a ev rec ->Launch a ->Yuw ev rec a last ->False).
{ intros a StA GoA Reject.
exfalso;apply Lost.
assert(Fl:YaX r)by(destruct End as[(v& -> &_)|(ex&w&q& -> &_)];[exact I|reflexivity]).
pose proof(Ygag _ _ _ _ _ _ ev rec r Me Fr Gap Fl Out Exit Reject)as Back.
destruct End as[(v&_&Fin)|(ex&w&q&_&Frame&Err&Catch&Fin)].
- exact(YgXv base _ y ev rec bs pl rows n bo arr tx log buf address msg fence first lo Head(proj1(proj1 StA)) (proj1(proj2(proj1 StA))) (YvR ev rec _ t y Back(YHl ev rec t y Fin(proj1(proj1 Back))))GoA).
- exact(Ygf9 base y bs pl rows n bo arr tx log buf address msg fence first lo Head _ t w q ev rec ex(YI _ _ _ _ Run Mh)StA Back Frame Err Catch Fin GoA). }
destruct(Ygaf _ _ ev rec o Mp Fr Gap St Flow Tail)as[Reject|Warm].
{ exfalso;exact(NoRefund _ St Go Reject). }
assert(Cap:Yl x ev 216=panSem.Word(n2w 0)).
{ refine(YgcJ _ _ _(proj1 Me)_ _ Caller).
- unfold YF;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact Act.
- unfold empty_word;rewrite<-(f_equal globals Eq:globals pre=globals(set_locals ls(dec_clock u)));exact(proj1(proj2(proj2(proj1 PreStack)))). }
refine(conj(conj L(conj Record(conj Go(conj Warm(conj Fields(eq_trans Zero Cap))))))_).
destruct(Ygae h u x z second ls rt val Mh Origin Entry Caller)as(prior&ca&Cut&Hp&Room&Limit&LocalKey).
pose proof(Early prior Cut)as BeforeAlloc.
destruct(proj2(proj2 BeforeAlloc))as(q&fp&sp& (Q&_) &_&Bound&_&_&_&Align&_).
pose proof(Ydo prior ca q Hp Q)as Equal;subst q.
exists prior,ca;refine(conj Cut(conj BeforeAlloc(conj Hp(conj Align(conj(Room Bound)(conj Limit(conj LocalKey(conj Clear _)))))))).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yaa _ _ _ D);reflexivity. }
pose proof(YG8 start _ Yz M0 Base ltac:(vm_compute;reflexivity) (reached_trans _ _ _ _ _ _ Sys(reached_trans _ _ _ _ _ _ Iter Site)))as Scratch.
pose proof(proj1(proj1(proj2(proj2(proj1 BeforeAlloc)))))as PriorHandle.
destruct BeforeAlloc as((_& (_&aa&ak&Link) & ((_&Handle&_) &_) &_) &_).
assert(ScratchH:Yb5 h YcZ YcY YG).
{ unfold Yb5;rewrite(f_equal globals E:globals h=globals s);exact Scratch. }
pose proof(proj1(proj1(proj2(proj2(proj1 LivePre)))))as PreHandle.
destruct(YgcD h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first Mh ScratchH Origin Cut Exec Hp(Room Bound)Floor PriorHandle PreHandle)as(owns&R&Own).
destruct(Preserve owns R)as(more&Rp&Ext).
destruct(YgcH h u prior pre ca second bs pl rows n bo arr tx log builder msg fence first ev aa ak Mh ScratchH Origin Cut Exec Hp(Room Bound)Fr Floor Link Handle)as(Allocated&Safe).
refine(conj Allocated(conj(Transfer ca Safe)_)).
pose proof(YgZP s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow(YgZ1 s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Stack Before After LocalKey(Transfer ca Safe)L Flow(ex_intro _ more(conj Rp(Ext ca 24 Own)))Warm))as Alive.
destruct(YgZf s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Before After Flow Alive)as[(v&Lv&Rec&Handles&Reject)|Done].
2:{ refine(noncollision s bs pl rows n bo arr tx log buf address msg fence first lo _ last ev rec ca o Mp Fr Gap Flow _ NoRefund _).
{ intros a endstate La Ra Ha;refine(Commit a endstate La _ _).
- intros i I;exact(eq_trans(Ra i I)(Rpre i I)).
- intros i I;exact(eq_trans(Ha i I)(Fields i(or_introl I))). }
refine(YggZ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb ev rec _ last _ ca o D Sys(reached_trans _ _ _ _ _ _ Iter Site) (reached_trans _ _ _ _ _ _ Via(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack _).
refine(YggT s bs pl rows n bo arr tx log buf address msg fence first lo x z last ls' rt' val addr ev rec ca o(proj1(path_mapped _ _ _ _ Me Xsite))Xentry A Key Mp Fr Gap Before After Flow _).
refine(YgaS s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Before After Layout Mp Fr Gap Stack Align _).
exact(YgZu s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k sys lower kb _ last ev rec ca o D Sys(reached_trans _ _ _ _ _ _ Handler(reached_trans _ _ _ _ _ _ At Post))U P Time Floor Order Before After Layout Mp Fr Gap Stack Align Flow Done). }
exfalso;refine(NoRefund v(proj1(proj2(proj1(proj1 Lv)))) (Resume v Lv _ _)Reject).
- intros i I;refine(eq_trans _(Rpre i I));apply Rec;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
- intros i I;exact(eq_trans(Handles i(or_introl I))(Fields i(or_introl I))). }
destruct Cases as[(Op&Trace)|(Op&Trace)];rewrite Op in Hit,Path.
- left;exact(conj Op(Step false Path Hit Trace)).
- right;exact(conj Op(Step true Path Hit Trace)).
Qed.
End Loss.
End QbfY.
Module Qyi.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QyV QU QVx QwB QQ Qf2 Qbc Qac QJ Qab QY QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition YrA(r:option(result 64)):Prop:= (exists v,r=Some(panSem.Return v)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex).
Lemma Ygge(x y:S)k sh f args q r:code x=Yi ->YeU f=true ->YrA r ->evaluate(DecCall k sh f args q,x)=(r,y) ->exists b ls rt z val last,QJ.entry_call x f args b ls rt/\ evaluate(b,set_locals ls(dec_clock x))=(Some(panSem.Return val),z) /\ shape_of val=sh/\shape_of val=rt/\ evaluate(q,set_var k val(set_locals(locals x)z))=(r,last) /\ Yj y=Yj last.
Proof.
intros C Free[(v& ->)|(ex& ->)]Bind.
- exact(QVx.dcall_ret _ _ _ _ _ _ _ _ Bind).
- destruct(QVx.YfYd _ _ _ _ _ _ _ _ _ Bind)as(b&ls&rt&z&Entry& [(Bad&_)|(val&last&Run&Shape&Ty&Tail&End)]).
+exfalso;exact(YjH(b,set_locals ls(dec_clock x))C(YsZ x _ args b ls rt C Entry Free)_ _ Bad ex eq_refl).
+exists b,ls,rt,z,val,last;auto 8.
Qed.
Definition Yggf:list(exp 64):=[Var Local(strlit "sender_address");panLang.Const(n2w 0);Var Local(strlit "contract_address");Var Local(strlit "create_gas");Var Local(strlit "reservoir");Var Local(strlit "endowment");Var Local(strlit "empty");panLang.Const(n2w 0);panLang.Const(n2w 0);Var Local(strlit "call_data");Var Local(strlit "msize");panLang.Const(n2w 1);panLang.Const(n2w 0);panLang.Const(n2w 0)].
Definition YYG:=Seq YhP(panLang.Return(panLang.Const(n2w 1))).
Definition Y46:=DecCall(strlit "cm")One(strlit "child_message")Yggf YYG.
Definition Yggg:=DecCall(strlit "child_mem_mark")One(strlit "frame_mem_mark")[]Y46.
Example creation_tail_shape:nonce_tail false=DecCall(strlit "child_mark")One(strlit "scratch_mark")[]Yggg.
Proof. reflexivity. Qed.
Lemma Yggh(s t:S)k f g q r:code s=Yi ->YeU f=true ->FLOOKUP Yi f=Some([],(panLang.Return(Var Global g),One)) ->YrA r ->evaluate(DecCall k One f[]q,s)=(r,t) ->exists v u last,reached(DecCall k One f[]q)s q u/\ FLOOKUP(globals s)g=Some v/\u=set_var k v(set_locals(locals s)(set_locals FEMPTY(dec_clock s))) /\ evaluate(q,u)=(r,last) /\Yj t=Yj last.
Proof.
intros C Free Fn Flow Bind.
destruct(Ygge s t _ _ _ _ _ _ C Free Flow Bind)as(b&ls&rt&z&v&last&Entry&Run&Shape&Ty&Tail&End).
exists v,(set_var k v(set_locals(locals s)z)),last;split.
- exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ s _ _ _ _ _ Entry Run Shape Ty)).
- destruct Entry as(vs&Args&Look&_);injection Args as<-.
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run.
destruct(FLOOKUP _ _)eqn:E in Run;try discriminate Run.
destruct(_<=?_)in Run;[injection Run as<- <-|discriminate Run];split;[exact E|auto].
Qed.
Theorem Yggi(s t:S)sp fp ca sender r:mapped s ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord fp) ->Ya s(strlit "contract_address")ca ->Ya s(strlit "sender_address")sender ->YrA r ->evaluate(nonce_tail false,s)=(r,t) ->exists x z,reached(nonce_tail false)s Y46 x/\Yj x=Yj s/\ Ya x(strlit "contract_address")ca/\Ya x(strlit "sender_address")sender/\ Ya x(strlit "child_mark")sp/\Ya x(strlit "child_mem_mark")fp/\ evaluate(Y46,x)=(r,z) /\Yj t=Yj z.
Proof.
intros M Sp Fp Ca Sender Flow Run.
rewrite creation_tail_shape in Run|-*.
destruct(Yggh s t(strlit "child_mark") (strlit "scratch_mark") (strlit "scratch_ptr")_ _(proj1 M)ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Run)as(a&u&last&At&Read& -> &Body&End).
rewrite Sp in Read;injection Read as<-.
destruct(Yggh _ last(strlit "child_mem_mark") (strlit "frame_mem_mark") (strlit "frame_mem_ptr")_ _(proj1(path_mapped _ _ _ _ M At))ltac:(vm_compute;reflexivity)ltac:(vm_compute;reflexivity)Flow Body)as(b&x&z&Next&Get& -> &Tail&Exit).
change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some b)in Get;rewrite Fp in Get;injection Get as<-.
eexists;exists z;split;[exact(reached_trans _ _ _ _ _ _ At Next)|].
split;[reflexivity|];split;[|split;[|split;[|split;[|exact(conj Tail(eq_trans End Exit))]]]].
all:unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;try reflexivity;assumption.
Qed.
End Qyi.
Module QbfZ.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qyi Qma QT QU Ql4 QJ Qab QN QJz QbEK QaA QcL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition Yggj:=match Yf5 with If _ p _=>p|_=>panLang.Skip end.
Definition YWX:=match Yh guestFn_start_child with Dec _ _ _(Seq _ q)=>q|_=>panLang.Skip end.
Lemma Yggk(s t:S)m r:code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->YrA r ->evaluate(Yh guestFn_start_child,s)=(r,t) ->let u:=set_var(strlit "csnap")(ValWord(n2w 0))s in exists z last,reached(Yh guestFn_start_child)s Yggj u/\ Ya u(strlit "cm")m/\evaluate(Yggj,u)=(None,z) /\ reached(Yh guestFn_start_child)s YWX z/\ evaluate(YWX,z)=(r,last) /\Yj t=Yj last.
Proof.
intros C Cm Kind Flow Run u.
assert(Body:exists last,evaluate(Seq Yf5 YWX,u)=(r,last) /\Yj t=Yj last).
{ rewrite start_child_exn_shape in Run.
destruct Flow as[(v& ->)|(v& ->)].
- destruct(Yd6l false _ _ _ _ _ _ v Run)as(x&last& [= <-] &B& ->);exists last;split;[exact B|reflexivity].
- destruct(Yd6l true _ _ _ _ _ _ v Run)as(x&last& [= <-] &B& ->);exists last;split;[exact B|reflexivity]. }
destruct Body as(last&B&End).
assert(Both:exists z,evaluate(Yf5,u)=(None,z) /\evaluate(YWX,z)=(r,last)).
{ destruct Flow as[(v& ->)|(v& ->)].
- exact(YdO Yf5 _ u last v(fun a b x Bad=>YiM Yf5 eq_refl a b _ Bad)B).
- exact(YH2 Yf5 _ u last v C ltac:(vm_compute;reflexivity)B). }
destruct Both as(z&Prefix&Rest).
assert(Site:reached(Yh guestFn_start_child)s(Seq Yf5 YWX)u).
{ rewrite start_child_exn_shape;eapply reached_child;[apply reached_root|apply dec_run;reflexivity]. }
assert(K:Ya u(strlit "kind")(n2w 2)).
{ unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Kind. }
exists z,last;split.
- eapply reached_child;[eapply reached_child;[exact Site|apply seq_left_run]|].
unfold Yf5;cbn[Yh guestFn_start_child body].
lazymatch goal with|-child_run(If ?g ?a ?b)_ _ _=>exact(branch_run g a b u(n2w 1)ltac:(cbn[eval];rewrite K;reflexivity))end.
- split;[unfold u,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm|].
split.
+rewrite evaluate_eqn in Prefix;cbn[Yf5 Yh guestFn_start_child body evaluate_body eval]in Prefix.
rewrite K in Prefix;exact Prefix.
+exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Prefix))(conj Rest End)).
Qed.
End QbfZ.
Module Qbfa.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfZ Qma Qhw QT QU QaN Qt7 QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Y7k {F}(s z:state 64 F):Prop:= (exists w,Ya z(strlit "csnap")w) /\ forall key,key=strlit "cm" \/key=strlit "kind" \/List.In key YfL ->FLOOKUP(locals z)key=FLOOKUP(locals s)key.
Lemma Yggl {F}(s z:state 64 F):Ya s(strlit "kind")(n2w 2) ->evaluate(Yggj,set_var(strlit "csnap")(ValWord(n2w 0))s)=(None,z) ->Y7k s z.
Proof.
intros K E.
set(s0:=set_var(strlit "csnap")(ValWord(n2w 0))s)in*.
assert(K0:Ya s0(strlit "kind")(n2w 2)).
{ unfold Ya,s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K. }
assert(Prefix:evaluate(Yf5,s0)=(None,z)).
{ rewrite evaluate_eqn;cbn[Yf5 Yh guestFn_start_child body evaluate_body eval].
rewrite K0;exact E. }
split.
{ pose proof(YbG1(strlit "csnap")Yf5 eq_refl s0 z None Prefix Logic.I)as Shape.
unfold YLC,s0 in Shape;cbn[set_var set_locals locals]in Shape;rewrite FLOOKUP_UPDATE in Shape.
change(option_map(@shape_of 64)(FLOOKUP(locals z)(strlit "csnap"))=Some One)in Shape.
destruct(FLOOKUP(locals z)(strlit "csnap"))as[[[w]|fs|ty fs]|]eqn:W;try discriminate Shape;exists w;exact W. }
intros key J.
destruct J as[->|[->|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];match goal with|-context[FLOOKUP(locals z)?key]=>rewrite(Ybg key Yf5 eq_refl _ _ _ Prefix Logic.I)end;unfold s0;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Qbfa.
Module Qbfb.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbfa Qyi QbfZ Qma QZ Qhw QU QAH Qam Qf2 QMG QzN QJ Qab QN QJz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Lemma Yggm {F} g eid x(u t:state 64 F)r:evaluate(If g(Raise eid x)panLang.Skip,u)=(r,t) ->Yj t=Yj u.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;try(rewrite evaluate_eqn;cbn[evaluate_body]);repeat match goal with|-context[match ?y with _=>_ end]=>destruct y end;intros E;injection E as _<-;reflexivity.
Qed.
Lemma Yggn {F}(en z last:state 64 F)m o:code z=Yi ->Y7k en z ->Ya en(strlit "cm")m ->YrA o ->evaluate(YWX,z)=(o,last) -> (exists x,o=Some(Exception(strlit "EvmErr")x) /\Yj last=Yj z) \/ (exists v depth,o=Some(panSem.Return v) /\Yl z m 128=panSem.Word depth/\w2n depth<=1024/\ reached YWX z YeQ z/\evaluate(YeQ,z)=(o,last)).
Proof.
intros C(_&Keep)Cm Flow Run.
assert(Shape:YWX=Seq(If YdIe(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip) (Seq panLang.Skip(Seq YdIf YnP)))by reflexivity.
rewrite Shape in Run|-*.
destruct Flow as[(v& ->)|(x& ->)].
- right.
assert(M:Ya z(strlit "cm")m)by(unfold Ya;rewrite Keep by auto;exact Cm).
pose proof(YcRl(If YdIe(Raise evm_tag(panLang.Const(n2w 7)))panLang.Skip)_ _ _ _ eq_refl Run)as Pass.
destruct(YPm _ _ _ _ _ _ _ Run)as(G&Tail).
destruct(Yae6 _ _ _ M G)as(depth&Cell&Low).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
exists v,depth;refine(conj eq_refl(conj Cell(conj Low(conj _ Tail)))).
eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Pass)]|].
apply(seq_right_run panLang.Skip);rewrite evaluate_eqn;reflexivity.
- left;exists x;split;[reflexivity|].
destruct(QJz.YMz _ _ _ _ _ Run)as[(r&_&G)|(u&G&Tail)].
+exact(Yggm _ _ _ _ _ _ G).
+exfalso.
assert(Cu:code u=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ G);exact C).
rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite fix_clock_evaluate,(evaluate_eqn panLang.Skip)in Tail.
destruct(QJz.YMz _ _ _ _ _ Tail)as[(r&Eq&Open)|(w&Op&Af)].
*injection Eq as<-.
exact(YjH(YdIf,u)Cu ltac:(vm_compute;reflexivity)_ _ Open x eq_refl).
*assert(Cw:code w=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Op);exact Cu).
exact(YdAc w last x Cw Af).
Qed.
End Qbfb.
Module QHY.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QT Qa4 QFc QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Definition Y2W {F}(x y:state 64 F):Prop:=forall k,List.In k frame_keys ->FLOOKUP(globals y)k=FLOOKUP(globals x)k.
Lemma Yggo {F}(x y:state 64 F)f v:code x=Yi -> (f=guestFn_destroy_storage \/f=guestFn_mark_account_created \/f=guestFn_modify_state_commit) ->evaluate(Yh f,x)=(Some(panSem.Return v),y) ->Y2W x y.
Proof.
intros C Kind Run key In.
assert(A:forallb(fun k=>call_global_check k(preserves_key k 14)(Yh f))frame_keys=true).
{ destruct Kind as[->|[->| ->]];vm_compute;reflexivity. }
rewrite forallb_forall in A.
exact(YbU key _(YbM key 14)_(A key In)x y _ C Run).
Qed.
End QHY.
Module Qbfc.
Import Base.
Import words alignment.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaD QZ QlN QT QU Qaa QaL QQ Qhl Qec QYv Qs2 Qbh QaJ QbMh Qb3n QN Qau Qc5 Qat QaT Qae QdB Qkg Qa0 Qfu QcU Qad.
Open Scope N_scope.
Local Opaque evaluate Yi.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yggp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec r key value ret:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word(Yo r) ->YaT s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YLv hp r key ->mapped s ->Ya s(strlit "t")(Yo r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\(forall off,off+8<=72 ->Yl t tx off=Yl s tx off) /\ (forall peer,List.In peer tx_rows -> (peer=spec \/Ygp s tx peer) ->Ygp t tx peer) /\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory t a=memory s a.
Proof.
intros R Layout Member Slot Linked Ptr Align Limit Key Map T K V Run.
destruct(Yf1N s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec r hp key value ret Layout Member Slot Linked Ptr Align Limit Key Map T K V Run)as(stop&target&Stop&Span&_&Address&Size&New&Tables&Keep).
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split;[exact Tables|split;[exact RecordCell|split;[|exact Keep]]].
intros peer InPeer Own.
pose proof(transaction_field_fits peer InPeer)as Offset.
destruct(classic(peer=spec))as[->|Different].
- exists stop,target;split;[exact Stop|split;[now rewrite RecordCell,Address|exact New]].
- destruct Own as[Impossible|(cap&other&Heap&Other&Row)];[contradiction|].
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
exists stop,other;split;[exact Stop|split;[now rewrite RecordCell|]].
apply(YrR t hp stop other(proj1 Span)).
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
apply(Yfc s t hp other Row Domain Byte).
assert(Apart:Yau(YV other)r).
{ exact(YenD s bs pl rows n bo arr tx log builder msg fence first hp spec peer r other Layout Ptr Member InPeer(not_eq_sym Different)Slot(proj1 Linked)Other(proj1 Row)). }
intros b len a Seg Cell.
destruct(proj1 Row)as(Base&Width&Wide&Contents).
destruct(YcE s hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ylk s t hp r key value ret(proj1 Linked)Ptr Limit Map T K V Run b len a Low Len Top((proj1(YfV _ _))Apart b len Seg)Cell).
Qed.
Theorem Yggq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yak s bs pl rows n bo arr tx log builder msg fence first ->List.In spec(owner_rows owner) ->Yl s(owner_record owner bs tx msg)(record_offset spec)=Word(Yo selected) ->YaT s hp selected ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YLv hp selected key ->Yb0 s bs tx -> (forall base off row,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yo row) ->YaT s hp row ->Yau owns row ->Yau(YV row)selected) ->mapped s ->Ya s(strlit "t")(Yo selected) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yak t bs pl rows n bo arr tx log builder msg fence first/\Yb0 t bs tx.
Proof.
intros owns R Member Field Selected Heap Al Limit Key Indexes Apart Map Tab K V Run.
destruct(Yf1N s t bs pl rows n bo arr tx log builder msg fence first owner spec selected hp key value ret R Member Field Selected Heap Al Limit Key Map Tab K V Run)as(stop&target&Next&Span&_&Addr&Width&Done&Tables&Keep).
split;[exact Tables|].
pose proof R as(h&past&fresh&warm&Ptr&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Heap in Ptr;injection Ptr as<-.
pose proof(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
refine(YdaM s t bs pl rows n bo arr tx log builder msg fence first hp stop R Indexes Heap Next(proj1 Span)Domain Byte _ _ _).
- unfold Yl;apply(Keep tx 72);[unfold owns;left;right;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;apply(Keep bs 80);[unfold owns;left;left;left;auto|].
unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros base off row Which Slot Ready Own b len cell Seg Cell.
destruct(proj1 Ready)as(B&W&Wide&Contents).
destruct(YcE s hp _ _ _ _ Contents B Wide b len Seg)as(Low&Len&Top).
exact(Ylk s t hp selected key value ret(proj1 Selected)Heap Limit Map Tab K V Run b len cell Low Len Top((proj1(YfV _ _))(Apart base off row Which Slot Ready Own)b len Seg)Cell).
Qed.
Theorem Yggr {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in R s ->List.In spec tx_rows ->record_offset spec<>8 ->Yl s tx(record_offset spec)=Word(Yo row) ->YaT s hp row ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YLv hp row key ->mapped s ->Ya s(strlit "t")(Yo row) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->R t/\forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory t a=memory s a.
Proof.
intros R(Tables&Indexes&Floor&Links)Member Other Slot Row Ptr Align Limit Safe Map T K V Run.
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yan s base off(Yo q) ->YaT s hp q ->Yau(YS bs pl rows n bo arr tx log builder fence first)q ->Yau(YV q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YftA s bs pl rows n bo arr tx log builder msg fence first hp spec row Tables Ptr Member Other Slot(proj1 Row)base off q Which ReadSlot ReadRow). }
destruct(Yggq s t bs pl rows n bo arr tx log builder msg fence first transaction_fields spec row hp key value ret Tables Member Slot Row Ptr Align Limit Safe Indexes Keep Map T K V Run)as(Ready&Reads).
destruct(Yggp s t bs pl rows n bo arr tx log builder msg fence first hp spec row key value ret Tables Member Slot Row Ptr Align Limit Safe Map T K V Run)as(_&Fields&Linked&Frame).
split;[|exact Frame].
split;[exact Ready|split;[exact Reads|split]].
- apply(Yic s t tx Floor);intros peer In;exact(Fields _(transaction_field_fits peer In)).
- intros peer In;exact(Linked peer In(or_intror(Links peer In))).
Qed.
End Qbfc.
Module Qbfd.
Import Base.
Import words alignment.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaD QfZ Q1f QbZ Qbfc QZn QZ QT QJX QJs QU QaE QaL QQ Qhl QP9 Qac QbO QJ Qec QgY Qab Qaj QcF QkM QlH Q2l QaJ QWB QbMh Qau Qat QaT Qae QdB Qkg Qa0 QcU.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition account_row:=Build_record_table 16 20 24 32.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yggs {F}(en s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R s ->Yb0 s bs tx ->Yb7 s tx -> (forall spec,List.In spec tx_rows ->Ygp s tx spec) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->reached commit en jset s ->Ya en(strlit "addr")ca ->Yci s bs tx msg fence first ca ->evaluate(jset,s)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec) /\ Ycb s t bs tx msg fence first/\ forall a,YD msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Tables Reads Floor Links Before After Log Cap Visit Addr NewKey Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Limit&BsTx&TxFence&Fence&Msg&First&Block&Ts&_).
destruct(Yzr en s tx(proj1 Map)Visit Ts)as(tab&key&value&_&Field&T&K&V).
destruct(YEM jset s s t hp log tab key value ret(path_mapped _ _ _ _ Map Visit)Ptr Limit ltac:(pose proof(w2n_lt hp);lia)Log Cap T K V(reached_root _ _)Run)as(z&last&rv&stop&count&At&Eval&End&_&Tab&Key&Value&Align&Span&_&Names&Domain&Byte&Write).
assert(Stop:Yn z stop)by(unfold Yn;rewrite Names,!FLOOKUP_UPDATE;reflexivity).
assert(Layout:R z/\Yb0 z bs tx).
{ apply(YftP s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Reads Ptr Stop Align Span Before After);try assumption.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
assert(Own:YS bs pl rows n bo arr tx log builder fence first log YP).
{ left;left;unfold YbE;right;right;right;left;right;split;reflexivity. }
destruct(YV2 s z bs pl rows n bo arr tx log builder msg fence first hp stop log YP Tables Ptr Stop(proj1 Span)Own After Domain Byte(fun addr Low Away=>Write addr(or_introl Low)ltac:(lia)))as(Cells&RowFrame).
assert(Slot:Yl z tx 16=Word tab)by(rewrite Cells by(lia);exact Field).
assert(Member:List.In account_row tx_rows)by(right;left;reflexivity).
destruct(YAZ z bs pl rows n bo arr tx log builder msg fence first account_row tab(proj1 Layout)Member Slot)as(h&row&Hp&Hi&Address&RowBinding&Ready&Apart).
unfold Yn in Stop,Hp;rewrite Stop in Hp;injection Hp as<-;subst tab.
pose proof(Yzb en s ca(proj1 Map)Addr Visit)as Exact.
change(FLOOKUP(locals s)(strlit "key")=Some(ValWord ca))in Exact.
assert(EqKey:key=ca)by(unfold Ya in K;rewrite Exact in K;now injection K).
subst key.
assert(Pass:Ycb s z bs tx msg fence first).
{ intros X RX;refine(proj1(YgTH s z bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span Before After _ _ Domain Byte _ X RX)).
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- rewrite Names,!FLOOKUP_UPDATE;reflexivity.
- intros addr Low Away;exact(Write addr(or_introl Low)Away). }
pose proof(YgUf z bs tx msg fence first ca account_row stop row(Yca s z _ _ _ _ _ _ Pass NewKey)Member eq_refl Slot Stop Ready)as Query.
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ Map Visit)At)as MapZ.
assert(Row:YaT z stop row).
{ destruct(RowFrame account_row Member(Links account_row Member))as(h&current&H&Current&Linked).
change(Yl z tx 16=Word(Yo current))in Current.
rewrite Slot in Current;injection Current as Address.
assert(Eq:current=row)by(exact(Yba z h stop current row(proj1 Linked)Ready(eq_sym Address))).
subst current;exact(conj Ready(proj2 Linked)). }
assert(Keep:forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yan z base off(Yo q) ->YaT z stop q ->Yau(YS bs pl rows n bo arr tx log builder fence first)q ->Yau(YV q)row).
{ intros base off q Which ReadSlot ReadRow _.
exact(YftA z bs pl rows n bo arr tx log builder msg fence first stop account_row row(proj1 Layout)Stop Member ltac:(discriminate)Slot Ready base off q Which ReadSlot ReadRow). }
destruct(Yggq z last bs pl rows n bo arr tx log builder msg fence first transaction_fields account_row row stop ca value rv(proj1 Layout)Member Slot Row Stop Align Hi Query(proj2 Layout)Keep MapZ Tab Key Value Eval)as(TablesLast&ReadsLast).
destruct(Yggp z last bs pl rows n bo arr tx log builder msg fence first stop account_row row ca value rv(proj1 Layout)Member Slot Row Stop Align Hi Query MapZ Tab Key Value Eval)as(_&CellsLast&LinkedLast&Message).
split;[exact(Ycu last t bs pl rows n bo arr tx log builder msg fence first End TablesLast)|].
split;[exact(Yek last t bs tx End ReadsLast)|split;[|split;[|split]]].
- apply(Yic s t tx Floor);intros spec MemberSpec.
change(Yl(Yj t)tx(record_offset spec)=Yl s tx(record_offset spec)).
rewrite End;change(Yl last tx(record_offset spec)=Yl s tx(record_offset spec)).
now rewrite CellsLast,Cells by(exact(transaction_field_fits spec MemberSpec)).
- intros spec MemberSpec.
exact(YBQ last t tx spec(f_equal(@Yx F)End) (f_equal(@memaddrs 64 F)End)(f_equal(@be 64 F)End) (LinkedLast spec MemberSpec(or_intror(RowFrame spec MemberSpec(Links spec MemberSpec))))).
- intros X RX.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 z bs tx msg fence first base X(proj1 Layout) (Pass X RX))as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf1P z(Yo row)ca)by(exists stop,row;exact(conj Stop(conj eq_refl(conj Row Query)))).
destruct(Yf1S z last bs tx msg fence first account_row(Yo row)ca value rv O BsR TxR MsgR MapZ Group Member Q Slot Tab Key Value Eval)as(Post&_).
exact(Ya0 last t _ _ _ _ _ End X(Yen last bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
- intros a Cell.
assert(OwnMsg:YS bs pl rows n bo arr tx log builder fence first fence(w2n first-w2n fence))by(right;split;reflexivity).
assert(Within:YD fence(w2n first-w2n fence)a)by(unfold YD in*;lia).
change(memory(Yj t)a=memory s a);rewrite End.
change(memory last a=memory s a);rewrite(Message _ _ _ OwnMsg Within).
unfold YD in Cell;apply Write;[left;lia|lia].
Qed.
End Qbfd.
Module Qbfe.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qbf QbZi QfZ Qbfd QbZ QDl QT QbLy QU QaE QQ Qba Qac QEa Qec Qab Qaj Qfc QbMs QbMr QaJ QN Qau Qaz Qbz QaT QdB Qkg Qa0 QFq.
Open Scope N_scope.
Local Abbreviation commit:= (Yh guestFn_modify_state_commit).
Local Abbreviation clear_storage:= (Yh guestFn_destroy_storage).
Local Abbreviation jset:= (Yh guestFn_jset).
Local Definition commit_writer f:=bool_decide(f=strlit "jset")||bool_decide(f=strlit "destroy_storage").
Local Example commit_writer_decls:FLOOKUP Yi(strlit "jset")=Some( [(strlit "t",One);(strlit "key",One);(strlit "value",One)],(jset,One)) /\ FLOOKUP Yi(strlit "destroy_storage")=Some([(strlit "addr",One)],(clear_storage,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader.
Theorem Yggt {F}(en t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret ca:let R:=fun st=>Yak st bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en ->Yb0 en bs tx ->Yb7 en tx -> (forall spec,List.In spec tx_rows ->Ygp en tx spec) ->Yaj bs tx ->FLOOKUP(globals en)sk_key=Some(ValWord(YE bs)) ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals en)(strlit "journal_cap")=Some(ValWord(n2w YbQ)) ->Ya en(strlit "addr")ca ->Yci en bs tx msg fence first ca ->evaluate(commit,en)=(Some(panSem.Return ret),t) ->R t/\Yb0 t bs tx/\Yb7 t tx/\ (forall spec,List.In spec tx_rows ->Ygp t tx spec) /\ Ycb en t bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,YD msg 176 a ->memory t a=memory en a).
Proof.
intros R Map Ready Reads Floor Links Order Key Before After Log Cap Addr CK Run.
pose proof(proj1 Map)as Code.
set(P:=fun st=>R st/\Yb0 st bs tx/\Yb7 st tx/\ (forall spec,List.In spec tx_rows ->Ygp st tx spec) /\ Ycb en st bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory st a=memory en a) /\ (forall a,YD msg 176 a ->memory st a=memory en a)).
assert(Same:forall u v,Yx v=Yx u ->memaddrs v=memaddrs u ->be v=be u ->P u ->P v).
{ intros u v Data Dom Byte(Tables&Indexes&Ordered&Linked&Pass&Scratch&Message);split.
- exact(YxO u v bs pl rows n bo arr tx log builder msg fence first Data Dom Byte Tables).
- split.
+exact(YEI u v bs tx Indexes(f_equal snd Data)Dom Byte(f_equal fst Data)).
+split.
*apply(Yic u v tx Ordered);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*split.
{ intros spec Member;exact(YBQ u v tx spec Data Dom Byte(Linked spec Member)). }
split.
{ intros X H;exact(proj1(proj2(Yrx u v bs tx msg fence first Data Dom Byte)X(Pass X H))). }
split.
{ intros a High;rewrite(f_equal fst Data:memory v=memory u);exact(Scratch a High). }
intros a Cell;rewrite(f_equal fst Data:memory v=memory u);exact(Message a Cell). }
assert(Writers:Yyp commit en P commit_writer).
{ intros f vs body ls rt Check Lookup u v value Visit Eval Inv.
destruct(Same(Yj u)u eq_refl eq_refl eq_refl Inv)as(Tables&Indexes&Ordered&Linked&Pass&Scratch&Message).
pose proof(Ym2 en u commit body(or_introl eq_refl)Code Visit)as Bind.
assert(J:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log))by(rewrite Bind;[exact Log|cbn[transfer_table_bindings List.map List.In];tauto]).
assert(C:FLOOKUP(globals u)(strlit "journal_cap")=Some(ValWord(n2w YbQ)))by(rewrite Bind;[exact Cap|cbn[transfer_table_bindings List.map List.In];tauto]).
unfold commit_writer in Check;apply orb_true_iff in Check as[Write|Destroy].
- apply bool_decide_spec in Write;subst f;unfold lookup_code in Lookup;rewrite(proj1 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
destruct(Yggs en u v bs pl rows n bo arr tx log builder msg fence first value ca Map Tables Indexes Ordered Linked Before After J C Visit Addr(Yca en u _ _ _ _ _ _ Pass CK)Eval)as(New&NewIndexes&NewOrder&NewLinks&Own&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(Own X(Pass X H)). }
split.
{ intros a High.
rewrite(Yfr5 en u v bs pl rows n bo arr tx log builder msg fence first value a Map Tables Before After J C Visit Eval High);exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell).
- apply bool_decide_spec in Destroy;subst f;unfold lookup_code in Lookup;rewrite(proj2 commit_writer_decls)in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(K:FLOOKUP(globals u)sk_key=Some(ValWord(YE bs)))by(rewrite Bind;[exact Key|cbn[sk_key transfer_table_bindings List.map List.In];tauto]).
destruct(Y4e u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)as(New&NewIndexes&NewOrder&NewLinks&Keep&KeepMessage).
apply(Same v(Yj v)eq_refl eq_refl eq_refl).
split;[exact New|split;[exact NewIndexes|split;[exact NewOrder|split;[exact NewLinks|]]]].
split.
{ intros X H;exact(proj1(proj2(YgTM u v bs pl rows n bo arr tx log builder msg fence first value(path_mapped _ _ _ _ Map Visit)Tables Indexes Ordered Linked Order K Before After J C Eval)X(Pass X H))). }
split.
{ intros a High;rewrite Keep by exact High;exact(Scratch a High). }
intros a Cell;rewrite(KeepMessage a Cell);exact(Message a Cell). }
exact(Y0H en t ret P Code Same Writers Run(conj Ready(conj Reads(conj Floor(conj Links(conj(fun _ H=>H)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))))))).
Qed.
End Qbfe.
Module Qbff.
Import Base.
Import words.
Import list.
Import string.
Import mlstring.
Import panSem panProps pan_commonProps.
Import Ast.
Import QeO QaD Qbfc Qbm QZ QlN QT QU Qrz Qaa Qgo QbMw QaL QQ Qhl QgY Qab Qaj QcF QYv Qs2 Qbh QaJ Qau Qc5 Qat QaT Qae QdB QbE Qkg Q4W Qa0 Qfu QcU.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition account_reads:=Build_record_table 8 20 24 32.
Local Example read_row:List.In account_reads tx_rows.
Proof. left;reflexivity. Qed.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Yggu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr -> (forall hp row,Yn s hp ->Yan s tx 8(Yo row) ->YaT s hp row ->Yaw row=20 ->YLv hp row addr) ->evaluate(Yep 8 "addr",s)=(None,t) ->R t/\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr KeyRange Run.
pose proof Ready as(Tables& (Read&Block) &Floor&Links).
destruct Read as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&_&_&_&_&_&_&Ts&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(Ymj s t 8 "addr" tx(Yo row)addr(proj1 Map)Ts Slot Addr Run)as(en&fin&ret&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
destruct(Yd0 s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yl en tx(record_offset account_reads)=Word(Yo row)).
{ change(Yl(Yj en)tx 8=Word(Yo row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
pose proof(KeyRange hp row Ptr Slot Linked Width)as Safe.
destruct(Yggp en fin bs pl rows n bo arr tx log builder msg fence first hp account_reads row addr(n2w 1)ret TablesE read_row Field(YiZ s en hp row Entry Linked)PtrE Align Hi Safe Me T K V Body)as(New&Cells&Kept&Regions).
assert(Layout:Yak t bs pl rows n bo arr tx log builder msg fence first)by(exact(Ycu fin t bs pl rows n bo arr tx log builder msg fence first Exit New)).
assert(LinksT:forall spec,List.In spec tx_rows ->Ygp t tx spec).
{ intros spec Member;exact(YBQ fin t tx spec(f_equal(@Yx F)Exit) (f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit) (Kept spec Member(or_intror(LinksE spec Member)))). }
split.
- split;[exact Layout|split;[split|split]].
+exact(Yfts t bs pl rows n bo arr tx log builder msg fence first Layout(LinksT _ read_row)).
+exact(Ydar s t bs pl rows n bo arr tx log builder msg fence first account_reads "addr" addr Tables Block read_row Map Addr Run).
+apply(Yic en t tx OrderE);intros spec Member.
change(Yl(Yj t)tx(record_offset spec)=Yl en tx(record_offset spec)).
rewrite Exit;exact(Cells _(field_fit spec Member)).
+exact LinksT.
- intros b len a Own Cell.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Regions b len a Own Cell).
Qed.
Local Lemma block_read_apart_from_transaction {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp item spec peer:Yak s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yl s bs 72=Word(Yo item) ->Ybl s hp item ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word(Yo peer) ->Ybl s hp peer ->Yau(YV peer)item.
Proof.
intros(h&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&Block&Tx&_&Group&Unique&_)Hp Fld BlockItem Member Slot TxItem.
unfold Yn in Ptr,Hp;rewrite Hp in Ptr;injection Ptr as<-.
assert(MemberBlock:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybv s bs _ old YaL Block MemberBlock)as(pre&selected&post&Old& ((_&Cell) &_)).
destruct(Ybv s tx _ fresh spec Tx Member)as(earlier&kept&later&Fresh& ((_&Other) &_)).
assert(Selected:List.In selected old)by(rewrite Old;apply in_elt).
assert(Kept:List.In kept fresh)by(rewrite Fresh;apply in_elt).
assert(InSel:List.In selected((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;exact Selected).
assert(InKept:List.In kept((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;exact Kept).
change(Yl s bs 72=Word(Yo selected))in Cell.
assert(First:selected=item).
{ apply(Yba s hp hp selected item(proj1(proj1 Group selected InSel))BlockItem);congruence. }
assert(Second:kept=peer).
{ apply(Yba s hp hp kept peer(proj1(proj1 Group kept InKept))TxItem);congruence. }
subst selected kept.
apply(proj2 Group item peer InSel InKept);intro Equal.
rewrite !map_app in Unique;apply NoDup_app_remove_r in Unique.
exact(NoDup_app_disj(map Yo old)(map Yo fresh)Unique(Yo item) (in_map Yo old item Selected)ltac:(rewrite Equal;exact(in_map Yo fresh peer Kept))).
Qed.
Theorem Yggv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr -> (forall hp row,Yn s hp ->Yan s bs 72(Yo row) ->YaT s hp row ->Yaw row=20 ->YLv hp row addr) ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\ forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Supported Run.
pose proof Ready as(Tables& (_&Block) &Floor&Links).
destruct Block as(hp&row&Ptr&Slot&Linked&Width).
pose proof Tables as(cap&old&fresh&warm&Heap&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
destruct(Yp7 s t bs(Yo row)ret(proj1 Map)Bs Slot Run)as(en&fin&value&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
destruct(Yd0 s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as(TablesE&IndexesE&OrderE&LinksE).
assert(Field:Yl en bs 72=Word(Yo row)).
{ change(Yl(Yj en)bs 72=Word(Yo row));rewrite Entry;exact(proj2 Slot). }
assert(PtrE:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(RowE:YaT en hp row)by(exact(YiZ s en hp row Entry Linked)).
assert(MemberBlock:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
pose proof(Supported hp row Ptr Slot Linked Width)as Safe.
destruct(Yf1N en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaL row hp addr(n2w 1)value TablesE MemberBlock Field RowE PtrE Align Hi Safe Me T K V Body)as(stop&target&Next&Span&_&Address&Size&New&TablesF&Keep).
destruct(evaluate_invariants _ _ _ _ Body)as(Domain&_&Byte&_).
assert(Cells:forall off,off+8<=72 ->Yl fin tx off=Yl en tx off).
{ intros off Fit;unfold Yl;apply(Keep tx 72).
- left;right;split;reflexivity.
- unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(LinksF:forall spec,List.In spec tx_rows ->Ygp fin tx spec).
{ intros spec Member;destruct(LinksE spec Member)as(h&peer&H&Peer&Row).
unfold Yn in PtrE,H;rewrite PtrE in H;injection H as<-.
exists stop,peer;split;[exact Next|split;[rewrite Cells by(exact(field_fit spec Member));exact Peer|]].
apply(YrR fin hp stop peer(proj1 Span)).
apply(Yfc en fin hp peer Row Domain Byte).
assert(Apart:Yau(YV peer)row).
{ exact(block_read_apart_from_transaction en bs pl rows n bo arr tx log builder msg fence first hp row spec peer TablesE PtrE Field(proj1 RowE)Member Peer(proj1 Row)). }
intros b len a Seg Cell;destruct(proj1 Row)as(Base&W&Wide&Contents).
destruct(YcE en hp _ _ _ _ Contents Base Wide b len Seg)as(Low&Len&Top).
exact(Ylk en fin hp row addr(n2w 1)value(proj1 RowE)PtrE Hi Me T K V Body b len a Low Len Top((proj1(YfV _ _))Apart b len Seg)Cell). }
assert(BlockF:YcB fin bs).
{ exists stop,target;split;[exact Next|split;[split|exact(conj New(eq_trans Size Width))]].
- rewrite Domain;change(memaddrs(Yj en)(bs+n2w 72)%w);rewrite Entry;exact(proj1 Slot).
- rewrite Address;unfold Yl;rewrite(Keep bs 80).
+exact Field.
+left;left;left;split;reflexivity.
+unfold YD;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- exact(Yd0 fin t bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit) (conj TablesF(conj(conj(Yfts fin bs pl rows n bo arr tx log builder msg fence first TablesF(LinksF(Build_record_table 8 20 24 32)(or_introl eq_refl)))BlockF) (conj(Yic en fin tx OrderE(fun spec Member=>Cells _(field_fit spec Member)))LinksF)))).
- intros b len a Own Cell.
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Keep b len a Own Cell).
Qed.
End Qbff.
Module Qbfg.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaD Qbcd Qbff QT QU Qan Qah QS3 QaL QQ QbF Qac Qai QJ Qaj QcF QYv Qnu QY QQ6 Qau Qc5 Qat QG Qae QcU.
Open Scope N_scope.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Lemma Yggw {F}(s:state 64 F)base off bytes key hp row:Yfp s base off bytes key ->Yn s hp ->Yan s base off(Yo row) ->YaT s hp row ->Yaw row=bytes ->YLv hp row key.
Proof.
intros(h&other&H&A&T&_&Q)P B R _.
unfold Yn in H,P;rewrite P in H;injection H as<-.
assert(Same:row=other)by(apply(Yba s hp hp row other(proj1 R)(proj1 T));pose proof(proj2 A);pose proof(proj2 B);congruence).
now subst row.
Qed.
Theorem Yggx input ctxt initial k s t ret lower bs pl rows n bo arr tx log builder msg fence first addr:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call start optional s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock t ->R s ->w2n YG<=w2n bs ->Ya s(strlit "addr")addr ->Yfp s tx 8 20 addr ->Yfp s bs 72 20 addr ->evaluate(optional,s)=(Some(panSem.Return ret),t) ->R t/\forall a,YD msg 176 a ->memory t a=memory s a.
Proof.
intros D start R At Releases Saved Low Live Sponge Key TxKey BlockKey Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(path_mapped _ _ _ _ Map At)as Ms.
set(P:=fun x=>R x/\forall a,YD msg 176 a ->memory x a=memory s a).
assert(Step:forall x y,P x ->R y -> (forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YD b len a ->memory y a=memory x a) ->P y).
{ intros x y(Ready&Old)New Keep;split;[exact New|].
intros a Cell;rewrite<-Old by exact Cell.
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&_).
apply(Keep fence(w2n first-w2n fence));[right;split;reflexivity|unfold YD in*;lia]. }
refine(proj2(Y8D bs pl rows n bo arr tx log builder msg fence first optional s Ms P _ _ _ _ s t addr ret(reached_root _ _)(proj1 Live)TxKey BlockKey Key Run(conj Live(fun _ _=>eq_refl)))).
- intros x y _ Eq(L&Start);split.
+exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)L).
+intros a In;rewrite(f_equal memory Eq:memory y=memory x);now apply Start.
- intros x y key _ _ M Q A Mark I.
destruct(Yggu x y bs pl rows n bo arr tx log builder msg fence first key M(proj1 I)A(fun hp row=>Yggw x tx 8 20 key hp row Q)Mark)as(New&Frame).
exact(Step x y I New Frame).
- intros x y key val _ _ M Q A Mark I.
destruct(Yggv x y bs pl rows n bo arr tx log builder msg fence first key val M(proj1 I)A(fun hp row=>Yggw x bs 72 20 key hp row Q)Mark)as(New&Frame).
exact(Step x y I New Frame).
- intros u v value Witness _ Read(Ready&Old).
pose proof(reached_trans _ _ _ _ _ _ At Witness)as Visit.
destruct(indexed_witness_nibble_order input ctxt initial k u D Visit)as(other&nib&B&Nib&Before).
pose proof(proj1 Ready)as(h&older&new&hot&H&A&Limit&BsBefore&TxFence&Fence&Msg&First&Block&_).
rewrite Block in B;injection B as<-.
destruct(Ydbv input ctxt initial k u v lower bs pl rows n bo arr tx log builder msg fence first nib value D Visit Releases Saved(N.le_trans _ _ _ Low(Ya7 _ _ _ _ _ _ _ _ Witness Run Read))Ready Sponge Nib Before Read)as(New&Keep).
split;[exact(proj1 New)|split;[exact New|intros a In;rewrite Keep by exact In;now apply Old]].
Qed.
End Qbfg.
Module QQ0.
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
Import Qjr QfZ Qbfg QD8 QbZ Q00 QT QU Qan Qtt QbF Qai QJ Qaj QY QN Qau Qc5 QG Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YZU input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let getter:=Yh guestFn_get_account in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot getter s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->Tables s ->Ya s(strlit "addr")ca ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(getter,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->Tables t/\Ycb s t bs tx msg fence first/\ forall a,YD msg 176 a ->memory t a=memory s a.
Proof.
intros D boot getter Tables Site U P I Addr Key Floor Call Time.
set(R:=fun u:S=>Tables u/\Ycb s u bs tx msg fence first/\ forall a,YD msg 176 a ->memory u a=memory s a).
refine(YMw input ctxt initial k getter s s t ret R D Site(reached_root _ _)(conj I(conj(fun _ V=>V)(fun _ _=>eq_refl)))_ _ _ _ Call).
- intros u w Frame(L&Own&Msg).
split;[exact(Yd0 u w bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Frame)(f_equal memaddrs Frame)(f_equal be Frame)L)|].
split;[intros X H;exact(Ya0 u w _ _ _ _ _ Frame X(Own X H))|].
intros q In;rewrite(f_equal memory Frame:memory w=memory u);exact(Msg q In).
- intros u(((hp&_&_&_&Ptr&Align&Hi&BsFit&TxFit&Fence&Msg&First&_) &_) &_).
exists hp;split;[exact Ptr|split;[exact Align|lia]].
- intros u w hp next((Live&Indexes&Ord&Links) &Own&Msg)F.
split;[exact(Yq1 u w bs pl rows n bo arr tx log builder msg fence first hp next Live Indexes Ord Links F)|].
split;[intros X H;exact(proj1(Yv4 u w bs tx msg fence first hp next F X(Own X H)))|].
intros a In;rewrite<-Msg by exact In.
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Fits&Top&_).
destruct F as[Before _ _ _ _ _ _ _ Keep].
unfold Yn in Ptr,Before;rewrite Before in Ptr;injection Ptr as<-.
apply Keep;unfold YD in In;lia.
- intros en last rv At Fr Ad(L&Own&Msg)Opt.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Opt)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Visit.
destruct(YlJ en bs tx msg fence first ca(Yca s en _ _ _ _ _ _ Own Key) (proj1(proj2 L)))as(Tx&Bl).
destruct(Yggx input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first ca D Visit U P ltac:(lia)L Floor(Ad ca Addr)Tx Bl Opt)as(New&Words).
split;[exact New|split].
+intros X H;exact(YgZG input ctxt initial k en last rv lower bs pl rows n bo arr tx log builder msg fence first D Visit U P Opt ltac:(lia)Floor ca Tx Bl(Ad ca Addr)(proj1 L)X(Own X H)).
+intros a In;rewrite Words by exact In;exact(Msg a In).
Qed.
End QQ0.
Module Qbfh.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import SourceSemantics.
Import HostMemory.
Import asm.
Import extra.
Import Qjr Qbt Qbch QT QU QbF Qda Qai Qaf QRS QJ QgY Qic Qnu QY QaJ QN Qu2 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Theorem Yggy input ctxt s0 k s t ret addr sp lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_get_account)s ->Yak s bs pl rows n bo arr tx log builder msg fence first ->forall key,Yfp s tx 8 20 key ->Ya s(strlit "addr")key ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->w2n sp<=w2n addr ->scratchStart<=w2n addr ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->memory t addr=memory s addr.
Proof.
intros D start Root R key Kp Ka Sp Cap Floor U P Run Low.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YN _ _ C _ _ Root)as Cs.
destruct(Yd8B input ctxt s0 k s t ret D Root Run)as(args&ls&result&z&A&L&Get&HighK).
pose proof Run as Run1;rewrite YxI in Run1.
assert(R0:reached(Yh guestFn_get_account)s(DecCall(strlit "a")One(strlit "get_account_optional")[loc "addr"] (Seq(If YrW Yg7 panLang.Skip)(panLang.Return(loc "a"))))s)by(rewrite<-YxI;exact(reached_root _ _)).
destruct(YMU _ _ _ _ _ _ _ _ _ _ R0 Run1)as(vs&b&ls1&rt&v&mid&last&A1&L1&Visit&Get1&_&_&_).
rewrite A in A1;injection A1 as<-.
rewrite Cs,L in L1;injection L1 as Eb Els _;subst b ls1.
assert(Same:(Some(panSem.Return v),mid)=(Some(panSem.Return result),z))by(rewrite<-Get1,<-Get;reflexivity).
injection Same as<- <-.
set(en:=set_locals ls(dec_clock s))in*.
pose proof(Ya7 _ _ _ _ _ _ _ _ Visit Run Get)as Tz.
pose proof L as L0;destruct(Yed _ _ _ _ _ _ _ _ optional_decl_k L0)as(m0& -> &Lm&_).
assert(Em:m0=key).
{ cbn[extra.OPT_MMAP eval]in A;unfold Ya in Ka;change(FLOOKUP(locals s)(strlit "addr"))with(eval s(loc "addr"))in Ka;rewrite Ka in A;injection A as E;exact(eq_sym E). }
subst m0.
pose proof(YoZ s en tx 8 20 key eq_refl Kp)as Phase.
assert(Key:Ya en(strlit "addr")key)by(unfold Ya,en;cbn[set_locals locals];exact Lm).
assert(Ren:Yak en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycu s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl R).
pose proof(QY.reached_trans _ _ _ _ _ _ Root Visit)as Ven.
rewrite(HighK addr Floor).
exact(YgZD input ctxt s0 k en mid key v addr sp lower bs pl rows n bo arr tx log builder msg fence first D Ven Ren Phase Key Sp Cap Floor U P Get ltac:(lia)).
Qed.
End Qbfh.
Module Qbfi.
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
Import QfZ QQ0 QD8 QbZ QT QU Qan Qtt QQ QbF QbFB Qai QJ Qab Qaj QY QN Qau Qc5 QG Qbfh QTg QbfU QP6 Qac QFc Qby Qwr.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).
Local Abbreviation commit:=(Yh guestFn_modify_state_commit).
Theorem Yggz input ctxt initial k(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let boot:=set_clock k initial in let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in reached QG.entry_call boot nonce s ->YC QG.entry_call boot lower ->YB QG.entry_call boot lower ->mapped s ->Tables s ->Ya s(strlit "addr")ca ->Yci s bs tx msg fence first ca ->w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->exists u last v,reached nonce s commit u/\Ya u(strlit "addr")ca/\ Tables u/\Yci u bs tx msg fence first ca/\Ycb s u bs tx msg fence first/\ (forall a,YD msg 176 a ->memory u a=memory s a) /\ (forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) -> (forall k,List.In k frame_keys ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\ forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory u a=memory s a) /\ evaluate(commit,u)=(Some(panSem.Return v),last) /\Yj t=Yj last.
Proof.
intros D boot Tables Site U P M I Addr Key Floor Call Time.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->Yj g=Yj s ->Ya g(strlit "addr")ca ->evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->Tables z/\Ycb s z bs tx msg fence first/\ (forall a,YD msg 176 a ->memory z a=memory s a) /\ forall sp,FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) -> (forall k,List.In k frame_keys ->FLOOKUP(globals z)k=FLOOKUP(globals s)k) /\ forall a,scratchStart<=w2n a ->w2n sp<=w2n a ->memory z a=memory s a).
{ intros g z val At E Arg Get.
pose proof(Yd0 s g bs pl rows n bo arr tx log builder msg fence first(f_equal Yx E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya0 s g bs tx msg fence first E)as Pass.
pose proof(Yca s g _ _ _ _ _ _ Pass Key)as K.
pose proof(Ya7 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(QY.reached_trans _ _ _ _ _ _ Site At)as Root.
destruct(YZU input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val D Root U P L Arg K Floor Get ltac:(lia))as(New&Keep&Words).
split;[exact New|split;[intros X H;exact(Keep X(Pass X H))|split]].
- intros a In;rewrite Words by exact In;now rewrite(f_equal memory E:memory g=memory s).
- intros sp Sp.
assert(G:FLOOKUP(globals g)(strlit "scratch_ptr")=Some(ValWord sp))by(now rewrite(f_equal globals E:globals g=globals s)).
pose proof(path_mapped _ _ _ _ M At)as Mg.
split.
+intros key In;rewrite<-(f_equal globals E:globals g=globals s).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];try solve[apply(Yua g z _(proj1 Mg)Get);auto].
rewrite G;exact(YK9 g z sp val Mg G Get).
+intros a H Fit;rewrite<-(f_equal memory E:memory g=memory s).
exact(Yggy input ctxt initial k g z val a sp lower bs pl rows n bo arr tx log builder msg fence first D Root(proj1 L)ca(proj1(YlJ g bs tx msg fence first ca K(proj1(proj2 L))))Arg G Fit H U P Get ltac:(lia)). }
unshelve epose proof(YggU s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Own&Msg&Scratch).
pose proof(Yq1 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Pass:Ycb s u bs tx msg fence first)by(intros X H;exact(proj1(Yv4 z u bs tx msg fence first hp top Frame X(Own X H)))).
exists u,last,v.
refine(conj At(conj A(conj New(conj(Yca s u _ _ _ _ _ _ Pass Key) (conj Pass(conj _(conj _(conj Body End)))))))).
- intros a In;rewrite<-Msg by exact In.
destruct Live as(h&_&_&_&Ptr&_&_&_&_&_&Fits&Top&_).
pose proof(Ydo z hp h(fresh_old _ _ _ _ Fresh)Ptr)as Eq;subst h.
apply(table_older_words _ _ _ _ Frame);unfold YD in In;lia.
- intros sp Sp;destruct(Scratch sp Sp)as(Names&High);split.
+intros key In;rewrite<-Names by exact In;apply(fresh_globals _ _ _ _ Fresh).
destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];discriminate.
+intros a H Fit;rewrite(fresh_high _ _ _ _ Fresh a H);exact(High a H Fit).
Qed.
End Qbfi.
Module Qvv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbZi QfZ QE5 QDl QeA Qas QT Qag QaF QaW Qlh Qyf QaE Qbd QQ Qba Qaf QJ Qab QbMr QY QN Qau Qc5 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Lemma dispatch_journal input ctxt s0 k d p u key:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d p u ->Y90 key ->FLOOKUP(globals u)key=FLOOKUP(globals d)key.
Proof.
intros D start Site Later(Stable&Checks).
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct dispatch_after_init_checked as(Closed&Init&Bad).
destruct(Yfu _ _ _ Closed _ _ _ _ C Init Bad Site)as(q&st&K&Visit&From).
pose proof(Yc7 Yeg _ _ _ _ C Visit K)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(reached_trans _ _ _ _ _ _ From Later)as Full;pose proof(YN _ _ C _ _ Visit)as Cs.
rewrite(proj2(Yaf _ _ Checks _ _ _ _ Cs Stable Full)).
symmetry;exact(proj2(Yaf _ _ Checks _ _ _ _ Cs Stable From)).
Qed.
Theorem Ygh0 input ctxt s0 k d s en t bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let builder:=BuilderKeyBuffer buf in reached QG.entry_call start Yz d ->reached Yz d(Yh guestFn_destroy_storage)en ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->mapped en ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->Yci en bs tx msg fence first ca ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->evaluate(Yh guestFn_destroy_storage,en)=(Some(panSem.Return ret),t) ->Ybu t bs pl rows n bo arr tx log builder msg fence first/\ Yci t bs tx msg fence first ca/\YKT en t bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory t a=memory en a) /\ (forall a,YD msg 176 a ->memory t a=memory en a).
Proof.
intros D start builder Site Path Eq(ws&item&L&_&_&_&_&_&_&Seed)M(R&Ix&Order&Links)Key SK Before After Run.
destruct Seed as(prior& (rn&_&_& (hp&outer&registry&_&_&_&Dir&_) &_) &_).
destruct Dir as(_&_&_&_&_&_&J&Cap&_).
pose proof R as(h&old&fresh&warm&_&_&_&_&_&_&_&_&B&_).
destruct(Ykt input ctxt s0 k d _ en D Site Path)as(base&BG&K).
rewrite B in BG;injection BG as<-.
pose proof(f_equal globals Eq:globals d=globals s)as G.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj1 journal_globals_fixed))in J.
rewrite<-G, <-(dispatch_journal input ctxt s0 k d _ en _ D Site Path(proj2 journal_globals_fixed))in Cap.
pose proof(YgTM en t bs pl rows n bo arr tx log builder msg fence first ret M R Ix Order Links SK K Before After J Cap Run)as Step.
destruct(Y4e en t bs pl rows n bo arr tx log builder msg fence first ret M R Ix Order Links SK K Before After J Cap Run)as(T&I&F&A&High&Msg).
refine(conj(conj T(conj I(conj F A)))(conj _(conj Step(conj High Msg)))).
exact(Yca en t bs tx msg fence first ca(fun owns H=>proj1(proj2 Step owns H))Key).
Qed.
End Qvv.
Module Qbfj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyi QT QU Qbc QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Import QXZ QGj Qkq.
Definition Ygh1(t:S)r(stop:S) (o:option(result 64)):Prop:=forall(fin:S) (child:option(result 64)),Yj stop=Yj fin -> ((o=Some(panSem.Return(ValWord(n2w 1))) /\exists v,child=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\child=o) ->Yj t=Yj fin/\ ((exists v w,child=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,child=Some(Exception(strlit "EvmErr")ex) /\r=child).
Lemma Ygh2(s t:S)r:Ya s(strlit "started")(n2w 1) ->evaluate(QGj.after_started,s)=(r,t) ->Yj t=Yj s/\exists v,r=Some(panSem.Return v).
Proof.
intros H E;rewrite evaluate_eqn in E;cbn[QGj.after_started evaluate_body]in E.
rewrite ?fix_clock_evaluate in E.
rewrite(evaluate_eqn(If _ _ _))in E;cbn[evaluate_body eval]in E.
unfold Ya in H;rewrite H in E;cbn in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as<- <-;split;[reflexivity|eexists;reflexivity].
Qed.
Lemma Ygh3(t u en mid stop:S)r o:Y47 u en mid t r ->evaluate(Yby,en)=(o,mid) ->Yj mid=Yj stop ->Ygh1 t r stop o.
Proof.
intros Outcome Run Eq fin child End Flow.
destruct Outcome as[(ex&R&G&F)|(v&w&G&Tail&F)];rewrite Run in G;injection G as E.
- rewrite R in E;subst o;split;[exact(eq_trans F(eq_trans Eq End))|].
destruct Flow as[(Bad&_)|(x&X&C)];[discriminate|right;exists x;now rewrite C,R].
- subst o;destruct Flow as[(A&x&X)|(ex&Bad&_)];[|discriminate].
injection A as ->.
destruct(Ygh2(set_var(strlit "started")(ValWord(n2w 1))(set_locals(locals u)mid))_ _ ltac:(unfold Ya,set_var;cbn;try rewrite FLOOKUP_UPDATE;reflexivity)Tail)as(H&y&Y).
split;[refine(eq_trans F(eq_trans H _));exact(eq_trans Eq End)|left;exists x,y;auto].
Qed.
End Qbfj.
Module Qbfk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QCi Q18 Q9A QbZ Q7X Qbeo Qbdr QZ Qaa Qap QN.
Open Scope N_scope.
Import ListNotations.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate Yi guestAst.
Section Setup.
Context(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma Ygh4(s pre u a:S)ev rec tail:YH ev ->w2n rec+104<=w2n ev ->Yqc pre ev rec ->YCU s pre ev rec -> (forall i,List.In i[32;152;160] ->Yl pre msg i=Yl s msg i) ->Ygek bs tx msg fence first ev rec tail s ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w pre ->YfN s bs pl rows n bo arr tx log buf address msg fence first lo ev rec(ev+n2w 112)%w u -> (forall q,w2n rec<=w2n q<w2n ev ->memory u q=memory pre q) -> (forall i,i=168 \/i=176 \/i=88 ->Yl u ev i=Yl pre ev i) -> (forall q,w2n rec<=w2n q ->memory a q=memory u q) ->You u a bs tx msg fence first ->Ygek bs tx msg fence first ev rec tail a.
Proof.
intros Fr Gap Between Up Handles Save((_& (_&ap&bp&Lp) &_&_&_) &_) (((Reg&_&_&Field) & (_&au&bu&Lu) &_&Msg&High) &_)Band Slots After(Keep&Words&_).
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
assert(Ev:forall i,i<=176 ->Yl a ev i=Yl u ev i).
{ intros i I;apply After;rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
refine(Ygel bs tx msg fence first ev rec tail s a Save _(Yfr _ _ _ _ _ _ _ _(Y6o _ _ _ _ _ _ _ Reg)Keep)_).
- destruct Up as(_&Records&Logs&Old).
split;[intros q B;exact(eq_trans(After q ltac:(lia))(High q B))|].
assert(Inside:forall q,w2n rec<=w2n q<w2n ev ->memory a q=memory pre q).
{ intros q I;exact(eq_trans(After q(proj1 I))(Band q I)). }
split.
+intros i I;refine(eq_trans _(Records i I));apply Inside.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
+split.
*intros l L i I;refine(eq_trans _(Logs l L i I)).
destruct(Between l(eq_trans(Old 88(or_introl eq_refl))L))as(B&T).
apply Inside;rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
*intros i I;rewrite Ev by(cbn in I;lia).
destruct I as[<-|[<-|I]].
-- rewrite Slots by lia;apply Old;now left.
-- exact Field.
-- rewrite Slots by(cbn in I;lia);apply Old;right;right;exact I.
- intros i I;refine(eq_trans(Words i I)_).
destruct I as[<-|I];[exact Msg|].
refine(eq_trans(YZp pre u ev msg(proj2(proj2 Lp)) (proj2(proj2 Lu)) (fun j J=>Slots j ltac:(lia))i ltac:(cbn in I;lia)) (Handles i(or_intror I))).
Qed.
End Setup.
End Qbfk.
Module Qbfl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfY QXZ QfZ QyV Q9A Qas QU Qb1 Qap QmG QJ Qnu QY QN Qc5 Qbfj QbcF Q18 QZ Qhh Qaa QbJ QaG Qbu Qih QCi QbZ Qbeo Qbfk.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Definition Ygh5(a:S)ev rec:Prop:= (forall y,YaE y ev rec -> (forall q,w2n rec<=w2n q ->memory y q=memory a q) ->You a y bs tx msg fence first ->YEu bs tx msg fence first y) /\ YEu bs tx msg fence first a/\Yqc a ev rec/\ Yl a ev 216=panSem.Word(n2w 0) /\ exists tail root stack,YaC a ev rec tail/\nested_frames root stack((ev,rec)::tail) /\ Ygek bs tx msg fence first ev rec tail a.
  Theorem Ygh6 h t second r:Ygga s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after stop o ev rec ca sender,Ygh1 t r stop o/\ reached(creation_body second)h(nonce_tail false)after/\ evaluate(nonce_tail false,after)=(o,stop) /\ ((exists v,o=Some(panSem.Return v)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex)) /\ YH ev/\w2n rec+104<=w2n ev/\YaE after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Ya after(strlit "sender_address")sender/\Ycv bs sender/\ Ya after(strlit "contract_address")ca/\Yci after bs tx msg fence first ca/\ ~Ycv bs ca/\ (Yfp after tx 8 20 ca/\Yfp after bs 72 20 ca) /\ Ygh5 after ev rec.
Proof.
intros(pre&u&ls&rt&mid&o&ev&rec&x&ls' &z&val&last&_&_&_&_&At&Out&Setup&Generic&Flow&_&Fr&Gap&Pre&_&_&_&Post&_&Back& (LivePost&Rec&_&_&Log&Zero) &prior&ca&_&LiveP&Hp&Al&_&_&_&_&_&_&entry&after&stop&sender&LiveU&Record&Fields&R&Tables&Stack&High&Heap&CA&Sender&Key&Next&Run&Final).
pose proof LiveP as((_&_& (((RM&_) &_) &_) &_) &_).
pose proof(YgUd prior after bs tx msg fence first ca pl rows n bo arr log builder RM Hp Al R)as Owner.
exists after,stop,o,ev,rec,ca,sender.
split;[exact(Ygh3 _ _ _ _ _ _ _ Out Generic(eq_trans Back Final))|].
split;[exact(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Post Next))|].
split;[exact Run|];split;[exact Flow|];split;[exact Fr|];split;[exact Gap|];split;[exact Stack|].
split;[exact Tables|];split;[exact Sender|];split;[exact Key|];split;[exact CA|];split;[exact Owner|].
split;[exact(YgUe after bs tx msg fence first ca Owner)|].
split;[exact(YlJ after bs tx msg fence first ca Owner(proj1(proj2 Tables)))|].
destruct Setup as(p&c&_&_&_&Old&_&_&_&_&_&Between& (tail&root&stack& (_&_&Chain) &Nest&hp&_&_&_&_&_&Up&Handles&Save) &LivePre&_&_&Commit&_).
pose proof(proj1 Pre)as(E&C&_);pose proof(proj1 Old)as(E' &C' &_).
unfold YF in E,E';rewrite E in E';injection E' as<-;rewrite C in C';injection C' as<-.
assert(Band:forall q,w2n rec<=w2n q<w2n ev ->memory entry q=memory pre q).
{ intros i I;exact(eq_trans(Record i I)(Rec i I)). }
assert(Keep:forall i,i<=96 ->Yl entry rec i=Yl pre rec i).
{ intros i I;apply Band;rewrite Yq by(pose proof(w2n_lt ev);lia);lia. }
assert(Resume:=Commit entry).
assert(Fixed:forall i,i=168 \/i=176 ->Yl entry ev i=Yl pre ev i).
{ intros i I;exact(eq_trans(Fields i(or_introl I))(Log i(or_introl I))). }
split.
{ intros y Sy Hy(Ky&My&Links).
destruct Heap as(Ka&Ma&_).
refine(Resume y LiveU Keep Fixed Sy(fun q B=>eq_trans(Hy q B)(High q B))_).
exact(conj(Yfr _ _ _ _ _ _ _ _ Ka Ky) (conj(fun i I=>eq_trans(My i I)(Ma i I))Links)). }
split.
- exact(Resume after LiveU Keep Fixed Stack High Heap).
- assert(Hi:forall i,i<=216 ->Yl after ev i=Yl entry ev i).
{ intros i Small;apply High;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split.
+intros l L;rewrite Hi,Fields,(Log 88(or_intror eq_refl))in L by lia;exact(Between l L).
+split;[rewrite Hi,Fields by lia;exact Zero|].
exists tail,root,stack;split.
2:{ split;[exact Nest|].
refine(Ygh4 bs pl rows n bo arr tx log buf address msg fence first lo s pre entry after ev rec tail Fr Gap Between Up Handles Save LivePre LiveU Band _ High Heap).
intros i I;exact(eq_trans(Fields i ltac:(lia))(Log i ltac:(lia))). }
pose proof(proj1 Stack)as(Act&Cur&_);refine(conj Act(conj Cur _)).
refine(YqU pre after ev rec _ _ Chain(proj1(Yra _ _ _ _ _ Nest))_).
intros q([(i&Small& ->)|Above] &_).
*rewrite High;[apply Keep;lia|rewrite Yq by(pose proof(w2n_lt ev);lia);lia].
*rewrite High by lia.
destruct LivePre as((_&_&_&_&Hpre) &_).
destruct LiveU as((_&_&_&_&Hu) &_).
exact(eq_trans(Hu q Above)(eq_sym(Hpre q Above))).
Qed.
End Loss.
End Qbfl.
Module QIU.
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
Import QR0 Qyi Qvh Qlt Qqz QZ QT QU QQ Qax Qbc QJ Qab QN Qos.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Lemma Ygh7(x:S)vs ls rt sender ca:extra.OPT_MMAP(eval x)Yggf=Some vs ->lookup_code Yi(strlit "child_message")vs=Some(Yh guestFn_child_message,(ls,rt)) ->Ya x(strlit "sender_address")sender ->Ya x(strlit "contract_address")ca ->Ya(set_locals ls(dec_clock x))(strlit "caller")sender/\ Ya(set_locals ls(dec_clock x))(strlit "current_target")ca.
Proof.
intros Args Look Caller To.
cbn[Yggf extra.OPT_MMAP eval]in Args.
rewrite Caller,To in Args.
repeat match type of Args with context[FLOOKUP ?loc ?k]=>destruct(FLOOKUP loc k)in Args;[|cbn in Args;discriminate Args]end.
injection Args as<-;unfold lookup_code in Look;rewrite child_message_lookup in Look;destruct(_&&_)%bool in Look;[injection Look as<- _|discriminate Look].
split;reflexivity.
Qed.
Theorem Ygh8(x z:S)ev sp fp ca sender r:mapped x ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals x)(strlit "scratch_ptr")=Some(ValWord sp) ->FLOOKUP(globals x)(strlit "frame_mem_ptr")=Some(ValWord fp) ->w2n fp<=w2n sp ->w2n sp<=w2n ev ->w2n ev+280<=dimword 64 ->Ya x(strlit "contract_address")ca ->Ya x(strlit "sender_address")sender ->Ya x(strlit "child_mark")sp ->Ya x(strlit "child_mem_mark")fp ->YrA r ->evaluate(Y46,x)=(r,z) ->exists m site last,reached Y46 x YYG site/\ Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\ Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\ memaddrs x m/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\ globals site=globals x|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 16=panSem.Word sender/\Yl site m 32=panSem.Word ca/\ Yl site m 152=Yl x ev 168/\Yl site m 160=Yl x ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory x a) /\ evaluate(YYG,site)=(r,last) /\Yj z=Yj last.
Proof.
intros M E Sp Fp Ord Parent Roof Ca Sender Mark MemMark Flow Run.
destruct(Ygge x z _ _(strlit "child_message")Yggf YYG r(proj1 M)ltac:(vm_compute;reflexivity)Flow Run)as(b&ls&rt&t&val&last&Entry&Body&Shape&Ty&Tail&End).
pose proof Entry as(vs&Args&Fn&_);rewrite(proj1 M)in Fn.
destruct(YI3(dec_clock x)vs b ls rt Fn)as(-> &gas&bank&Typed).
destruct(Ygh7 x vs ls rt sender ca Args Fn Sender Ca)as(Caller&To).
set(en:=set_locals ls(dec_clock x))in*.
destruct(Yd3x en t ev fp sp gas bank val(proj1 M)E Sp Fp Ord Parent Roof Typed Body)as(m& -> &Valid&Low&High&A&B).
destruct(YgMD en t fp sp gas bank sender ca(ValWord m) (proj1 M)Sp Fp Ord Typed Caller To Body)as(m' & [= <-] &From&Dest).
destruct(YPx en t fp sp(ValWord m) (proj1 M)Sp Fp Ord Body)as(m' & [= <-] &_&_&Globals).
destruct(YTT en t fp sp gas bank(ValWord m) (proj1 M)Sp Fp Ord Typed Body)as(region&Above&Limit&Outside).
exists m,(set_var(strlit "cm")(ValWord m)(set_locals(locals x)t)),last.
split;[exact(reached_child _ _ _ _ _ _(reached_root _ _)(continuation_run _ _ _ _ _ x _ _ _ _ _ Entry Body Shape Ty))|].
split;[|split;[|split;[|split]]].
1-4:unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;try reflexivity;assumption.
refine(conj Valid(conj Low(conj High(conj Globals(conj From(conj Dest(conj A(conj B(conj _(conj Tail End)))))))))).
intros a H;apply Outside;unfold Yym;lia.
Qed.
End QIU.
Module Qbfm.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfY QXZ QfZ QyV Q9A Qas QU Qb1 Qap QmG QJ Qnu QY QN Qc5 Qbb Qbfl Qyi QIU Qnc Qbk QQ Qab QZ QT Qac Qbfj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem Ygh9 h t second r:mapped h ->Ygga s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m site last o,Ygh1 t r last o/\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after YYG site/\ YrA o/\evaluate(YYG,site)=(o,last) /\ Ya site(strlit "cm")m/\Ya site(strlit "contract_address")ca/\ Ya site(strlit "child_mark")sp/\Ya site(strlit "child_mem_mark")fp/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals site=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl site m 16=panSem.Word sender/\Yl site m 32=panSem.Word ca/\ Yl site m 152=Yl after ev 168/\Yl site m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory site a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaE after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Ycv bs sender/\Yci site bs tx msg fence first ca/\ ~Ycv bs ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ Ygh5 bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(Ygh6 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r Loss)as(a&stop&o&ev&rec&ca&sender&Return&Path&Run&Flow&Fr&Gap&Stack&Tables&Sender&Key&Ca&New&NotLow&_&Family).
pose proof(path_mapped _ _ _ _ M Path)as Ma.
pose proof Stack as((Ev&_&_&base&ht&cap&fp&sp&_&_&_&_&_&_&_&Sp&Fp&Low&Ord&Parent) &_).
destruct(Yggi a stop sp fp ca sender o Ma Sp Fp Ca Sender Flow Run)as(x&z&At&Eq&Cx&Sx&Mark&Mem&Body&End).
pose proof(path_mapped _ _ _ _ Ma At)as Mx.
pose proof(f_equal globals Eq:globals x=globals a)as G.
pose proof(f_equal memory Eq:memory x=memory a)as W.
pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
destruct(Ygh8 x z ev sp fp ca sender o Mx ltac:(rewrite G;exact Ev)ltac:(rewrite G;exact Sp)ltac:(rewrite G;exact Fp)Ord Parent ltac:(change(dimword 64)with 18446744073709551616;lia)Cx Sx Mark Mem Flow Body)as(m&site&last&Visit&Cm&Cs&Ms&Fs&_&Bound&Room&Gl&From&To&A&B&Outside&Tail&Exit).
pose proof(reached_trans _ _ _ _ _ _ At Visit)as Next.
rewrite G in Gl;unfold Yl in A,B;rewrite W in A,B,Outside.
exists a,ev,rec,ca,sender,sp,fp,m,site,last,o.
split;[intros f child Link;exact(Return f child(eq_trans End(eq_trans Exit Link)))|].
refine(conj Path(conj Next(conj Flow(conj Tail(conj Cm(conj Cs(conj Ms(conj Fs _)))))))).
refine(conj Low(conj Bound(conj Room(conj Parent(conj Gl(conj From(conj To(conj A(conj B _))))))))).
refine(conj Outside(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj NotLow(conj Sp(conj Fp Family)))))))))).
refine(Yca a site bs tx msg fence first ca _ New).
intros owns R.
refine(Yji a site bs tx msg fence first owns R(YbH _ _ _ _ Next) (reached_byte_order _ _ _ _ Next)_ _).
- intros k In;rewrite Gl,FLOOKUP_UPDATE;destruct In as[<-|[<-|[<-|[<-|[<-|[]]]]]];reflexivity.
- intros q Small;apply Outside;left;lia.
Qed.
End Loss.
End Qbfm.
Module Qbfn.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qyi Qhw QT QU Qbc QxP QJ Qab QN.
Open Scope N_scope.
Local Opaque evaluate Yi dispatcher guestAst.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Import extra.
Definition create_args:list(exp 64):=[Var Local(strlit "cm");panLang.Const(n2w 2);Var Local(strlit "child_mark");Var Local(strlit "child_mem_mark");Var Local(strlit "new_account_charged");panLang.Const(n2w 0);panLang.Const(n2w 0);Var Local(strlit "contract_address")].
Local Example create_call:YYG=Seq(panLang.Call(Some(None,None))(strlit "start_child")create_args)(panLang.Return(panLang.Const(n2w 1))).
Proof. reflexivity. Qed.
Theorem YghA(s t:S)m sp fp ca r:code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "child_mark")sp ->Ya s(strlit "child_mem_mark")fp ->Ya s(strlit "contract_address")ca ->YrA r ->evaluate(YYG,s)=(r,t) ->exists en fin o,reached YYG s(Yh guestFn_start_child)en/\ Yj en=Yj s/\Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "child_mark")sp/\Ya en(strlit "child_mem_mark")fp/\ Ya en(strlit "out_start")(n2w 0) /\Ya en(strlit "out_size")(n2w 0) /\ Ya en(strlit "contract_address")ca/\Yiz en YfL/\ evaluate(Yh guestFn_start_child,en)=(o,fin) /\Yj t=Yj fin/\ ((r=Some(panSem.Return(ValWord(n2w 1))) /\exists rv,o=Some(panSem.Return rv)) \/exists ex,r=Some(Exception(strlit "EvmErr")ex) /\o=r).
Proof.
intros C Cm Sp Fp Ca Flow E.
rewrite create_call in E|-*.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(panLang.Call _ _ _))in E.
cbn[evaluate_body]in E.
assert(Good:forall e,r=Some e ->(exists v,e=panSem.Return v) \/exists ex,e=Exception(strlit "EvmErr")ex).
{ intros e Eq;destruct Flow as[(v&H)|(ex&H)];rewrite Eq in H;injection H as ->;eauto. }
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(lookup_code _ _ _)as[[p[ls rt]]|]eqn:L;[|injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate].
destruct(clock s=?0)eqn:Tick;[injection E as H _;destruct(Good _(eq_sym H))as[[? Bad]|[? Bad]];discriminate|].
apply N.eqb_neq in Tick.
assert(Entry:QJ.entry_call s(strlit "start_child")create_args p ls rt)by(exists vs;auto).
rewrite fix_clock_evaluate in E.
destruct(evaluate(p,set_locals ls(dec_clock s)))as[o z]eqn:Body.
pose proof(Yb6m s vs p ls rt C L)as Keys.
cbn[create_args extra.OPT_MMAP eval]in A;rewrite Cm,Sp,Fp,Ca in A.
destruct(FLOOKUP(locals s)(strlit "new_account_charged"))eqn:Charged in A;[|discriminate A].
injection A as<-.
unfold lookup_code in L;rewrite C,Yb6l in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
eexists;exists z,o;split.
{ eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|apply(called_run _ _ _ _ _ _ _ Entry)]. }
do 8(split;[reflexivity|]).
split;[exact Keys|split;[exact Body|]].
destruct Flow as[(value& ->)|(ex& ->)].
- destruct o as[res|];[destruct res|];try discriminate E.
destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
injection E as<- <-;split;[reflexivity|left;split;[reflexivity|eauto]].
- destruct o as[res|];[destruct res|];try discriminate E.
+destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;discriminate E.
+injection E as -> -> <-;split;[reflexivity|right;exists ex;auto].
Qed.
End Qbfn.
Module Qbfo.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfY QXZ QfZ QyV Q9A Qas QU Qb1 Qap QmG QJ QY QN Qc5 Qbfl Qyi QIU QbZ QQ Qab QZ QT Qac Qbfm Qbfn Qhw Qbfj.
Open Scope N_scope.
Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Section Loss.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Live:=(YfN s bs pl rows n bo arr tx log buf address msg fence first lo).
Theorem YghB h t second r:mapped h ->Ygga s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists after ev rec ca sender sp fp m en fin o,Yj t=Yj fin/\ ((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after(Yh guestFn_start_child)en/\ YrA o/\evaluate(Yh guestFn_start_child,en)=(o,fin) /\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\ Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\ Ya en(strlit "out_size")(n2w 0) /\Yiz en YfL/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl en m 16=panSem.Word sender/\Yl en m 32=panSem.Word ca/\ Yl en m 152=Yl after ev 168/\Yl en m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaE after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Ycv bs sender/\Yci en bs tx msg fence first ca/\ ~Ycv bs ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ Ygh5 bs tx msg fence first after ev rec.
Proof.
intros M Loss.
destruct(Ygh9 s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)as(a&ev&rec&ca&sender&sp&fp&m&site&last&v&Return&Path&Next&Flow&Tail&Cm&Ca&Ms&Fs&Low&Bound&Room&Parent&G&From&To&A&B&Outside&Fr&Gap&Stack&Tables&Key&New&Bad&Ptr).
pose proof(path_mapped _ _ _ _(path_mapped _ _ _ _ M Path)Next)as Msite.
destruct(YghA site last m sp fp ca v(proj1 Msite)Cm Ms Fs Ca Flow Tail)as(en&fin&o&At&Eq&Msg&Kind&Mark&Mem&Start&Size&Contract&Scalar&Run&End&Result).
exists a,ev,rec,ca,sender,sp,fp,m,en,fin,o.
destruct(Return fin o End Result)as(Back&Exit).
split;[exact Back|split;[exact Exit|]].
split;[exact Path|split;[exact(reached_trans _ _ _ _ _ _ Next At)|]].
split;[destruct Result as[(_&V)|(ex& -> & ->)];[now left|right;now exists ex]|].
refine(conj Run(conj Msg(conj Kind(conj Contract(conj Mark(conj Mem(conj Start(conj Size(conj Scalar _))))))))).
refine(conj Low(conj Bound(conj Room(conj Parent _)))).
pose proof(f_equal(@memory 64 _)Eq:memory en=memory site)as W.
unfold Yl;rewrite W,(f_equal globals Eq:globals en=globals site).
refine(conj G(conj From(conj To(conj A(conj B(conj Outside _)))))).
refine(conj Fr(conj Gap(conj Stack(conj Tables(conj Key(conj _(conj Bad Ptr))))))).
exact(Yca site en bs tx msg fence first ca(Ya0 site en _ _ _ _ _ Eq)New).
Qed.
End Loss.
End Qbfo.
Module QGM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QaD Qbm Qaku Qbk QP9 QJ Qbh QN Qc5 Qdu QaT Qae QdB Qbb Qa0.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters.
Import ListNotations.
Lemma YghC {F}(x t:state 64 F)root site bs pl rows n bo arr tx log builder msg fence first(m fp sp:word 64):reached root x site t ->Ybu x bs pl rows n bo arr tx log builder msg fence first ->globals t=globals x|+ (strlit "scratch_ptr",ValWord m) ->scratchStart<=w2n fp -> (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory t a=memory x a) ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Path(R&Ix&Order&Links)Gl Low Outside.
pose proof(YbH _ _ _ _ Path)as Dom.
pose proof(Qbk.reached_byte_order _ _ _ _ Path)as Byte.
assert(Keys:forall k,List.In k Ynv ->FLOOKUP(globals t)k=FLOOKUP(globals x)k).
{ intros k K;rewrite Gl,FLOOKUP_UPDATE;destruct K as[<-|[<-|[<-|[]]]];reflexivity. }
pose proof R as(hp&_&_&_&H&Al&Hi&BT&_).
assert(P:Yn t hp)by(unfold Yn;rewrite Keys by(cbn;auto);exact H).
assert(Keep:forall a,w2n a+8<=w2n hp ->memory t a=memory x a).
{ intros;apply Outside;left;change(w2n hp<=scratchStart)in Hi;lia. }
split.
- apply(YXQ x t bs pl rows n bo arr tx log builder msg fence first hp hp R H P Al(conj(N.le_refl _)Hi));try assumption;apply Keys;cbn;auto.
- split.
+destruct Ix as((ha&a&Ha&Sa&Ra&Wa) &hb&b&Hb&Sb&Rb&Wb).
unfold Yn in Ha,Hb;rewrite H in Ha,Hb;injection Ha as<-;injection Hb as<-.
assert(Bin:List.In YaL(block_rows++[YaL]))by(apply in_or_app;right;left;reflexivity).
destruct(Ydeh x t bs pl rows n bo arr tx log builder msg fence first hp hp false(Build_record_table 8 20 24 32)a R H(or_introl eq_refl)ltac:(change(8+8<=72);lia)Sa Ra(N.le_refl _)Dom Byte(fun a L _=>Keep a L))as(As&Ar).
destruct(Ydeh x t bs pl rows n bo arr tx log builder msg fence first hp hp true _ b R H Bin ltac:(change(72+8<=80);lia)Sb Rb(N.le_refl _)Dom Byte(fun a L _=>Keep a L))as(Bs&Br).
split;[exists hp,a;exact(conj P(conj As(conj Ar Wa)))|exists hp,b;exact(conj P(conj Bs(conj Br Wb)))].
+assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(YV2 x t bs pl rows n bo arr tx log builder msg fence first hp hp bs 80 R H P(N.le_refl _)Own BT Dom Byte(fun a Lo _=>Keep a Lo))as(Cells&Transfer).
split.
*apply(Yic x t tx Order);intros spec Member;apply Cells.
cbn[tx_rows List.In]in Member;destruct Member as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
*intros spec Member;exact(Transfer spec Member(Links spec Member)).
Qed.
End QGM.
Module Qbfp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QvD QAJ Qmt QDD QZ Qap QaG Qaq Qes QQ Qae QN QT QJ Qac Qab.
Import QSN Q4s Qtl.
Import Qv5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YghD {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yhs e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(YfsY e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yhs ds parent)by(apply(YfsZ e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yl ds parent 144=panSem.Word rd)by(unfold Yl;rewrite Mem;exact R144).
assert(R216d:Yl ds parent 216=panSem.Word cp)by(unfold Yl;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfSW ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
split;[exact(YKC _ _ _ K Evds)|split;unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIR;auto 20)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfSX ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
split;[exact(YKC _ _ _ K Evds)|split;unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIR;auto 20)),Mem;reflexivity]].
Qed.
Theorem YghE {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcH sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16/\Yl mid parent 232=Yl e parent 232) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg6a e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room& (hp&Hp&Hpl) &Hmid&Hcap).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yhs x parent)by(apply(YfsZ mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:Yss x parent prev)by exact(YfSg mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg6h sn mid None Csn F4);change(FLOOKUP(globals(Yj sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn x hp)by(unfold Yn;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfSc x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
split;[exact(YKC _ _ _ K Evx)|split;unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIR;auto 20)),Memx;exact Hcap]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydt _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mx)as Ma.
destruct(Yg6e a y parent ew(proj1 Ma)(YKC _ _ _ Ka Evx)Fr(YfSV _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg6d y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfS9 x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfSF _ _ _ _(YfSD _ _ _ Pa)Wy a0 H0). }
assert(K:YPM x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfSU _ _ _ Ka Ky k I). }
split;[exact(YKC _ _ _ K Evx)|split;unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIR;auto 20)),Memx;exact Hcap]].
Qed.
Theorem YghF {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yhs e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcH sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16/\Yl mid parent 232=Yl e parent 232) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(YghD e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;exact(YghE e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Qbfp.
Module QA6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QJ QT Qap ProtectedGlobal QcK Qk2 SiteTracker QZ.
Import panSem.
Import Qk2 Qdx QpI.
Import QSu QRp QT QZ ProtectedGlobal Qas Qae Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM QcK Q2V QJ.
Import SiteTracker QtL QjO QDq.
Import lemmas.
Import QT Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import QZ Qes.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QT QZ Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qae Q2V QRp QcK.
Import extra.
Import Qvj.
Import QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QAJ QZ Qap Qes Qae QT QJ Qab.
Import Qtl Qk2 Qlc.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qes Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO QAJ ProtectedGlobal.
Import QaQ Qtl QRk QhD.
Import Qef.
Import Q7l Qae QbRy Qbp QaP QaH Qbu Qa2 QPP QQh Qow Quj QbX Qap QCu.
Import QtL Qkz QVW QjO QF7 Qadj.
Import FrameIterationWork Qa3 QZ Qab Qcs QeG QJ QT.
Import QaX.
Import ffi.
Import QT QJ Qqb QaMp QAJ Qap Qa2 QZ QjO QCJ Qcs QzL Qtd Qbfp QZN.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma YghG(fin:state 64 HostMemory.HostMemory)child rec parent prev:YGz fin child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16/\Yl mid parent 232=Yl fin parent 232) ->Yg8V fin.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Cr.
exact(Yg8c fin parent sp cap H1 H7 H19 H20 H21 H22(fun q u args L C=>YghF fin u q args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L C)).
Qed.
End QA6.
Module Qbfq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import asm.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QvD QAJ Qmt QDD QZ Qap QaG Qaq Qes QQ Qae QN QT QJ Qac Qab.
Import QSN Q4s Qtl.
Import Qv5.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
  Theorem YghH {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yhs e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) \/YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232/\Yl u parent 8=Yl e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here.
destruct(YfsY e u q args Site Here)as[Creation|(ds&Pds&Mem&EvF&Keys&Prefix)];[left;exact Creation|right].
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ Pds))as Ms.
pose proof(EvF rec parent Cur Word)as Evds.
assert(Kf:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals ds)k=FLOOKUP(globals e)k)by exact Keys.
assert(Pds':Yhs ds parent)by(apply(YfsZ e ds parent Mem);[apply Kf|apply Kf|exact Placed];intro X;vm_compute in X;discriminate X).
assert(R144d:Yl ds parent 144=panSem.Word rd)by(unfold Yl;rewrite Mem;exact R144).
assert(R216d:Yl ds parent 216=panSem.Word cp)by(unfold Yl;rewrite Mem;exact R216).
assert(Empd:FLOOKUP(globals ds)(strlit "evm_empty")=Some(ValWord ew))by(rewrite Kf;[exact Emp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&Ea&Ex)].
- assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
assert(Hpd:Yn ds hp)by(unfold Yn;rewrite Kf;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct(YfSW ds a c u parent prev rd cp hp ew Ms Evds Fr R144d R216d Old Hpd Hpl Low Gap Empd Ea(Roll ds a Pds Mem Ea)Acc Ex)as(W&K).
split;[exact(YKC _ _ _ K Evds)|split;[|split];unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIR;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdIR;left;reflexivity)),Mem;reflexivity]].
- destruct(Merge ds a Pds Mem Ea)as(Pa&hp' &Hp' &Hpl').
destruct(YfSX ds a u parent prev rd cp hp' ew Ms Evds Fr R144d R216d Old Low Gap Empd Ea Pa Hp' Hpl' Ex)as(W&K).
split;[exact(YKC _ _ _ K Evds)|split;[|split];unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Mem;reflexivity|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIR;auto 20)),Mem;reflexivity|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdIR;left;reflexivity)),Mem;reflexivity]].
Qed.
Theorem YghI {F}(e u:state 64 F)q args(rec parent prev ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcH sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16/\Yl mid parent 232=Yl e parent 232/\Yl mid parent 8=Yl e parent 8) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args -> (exists ds w,lreach(Yh guestFn_finish_child)e YeJ ds/\ eval ds(Cmp asm.Equal(Var Local(strlit "kind"))(panLang.Const(n2w 2)))=Some(ValWord w) /\negb(bool_decide(w=n2w 0))=true) ->YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232/\Yl u parent 8=Yl e parent 8.
Proof.
intros M Cur Word Fr Low Gap Emp Creation Roll Merge Site Here Kind.
destruct(Yg6a e u q args Site Here Kind)as(sn&mid&ds&v&F1&F2&F3&F4&F5&F6&F7&F8&Prefix).
destruct(Creation sn mid F1 F2 F3 F4)as(Pmid&Room& (hp&Hp&Hpl) &Hmid&Hcap&Hbase).
set(x:=set_var(strlit "empty")v ds)in*.
pose proof(path_mapped _ _ _ _ M(Y8 _ _ _ _ F5))as Ms.
assert(Mx:mapped x)by exact(conj(proj1 Ms)(proj2 Ms)).
assert(Evx:YF x parent)by exact(F7 rec parent Cur Word).
assert(Kx:forall k,k<>strlit "ev" ->k<>strlit "cur_cont" ->FLOOKUP(globals x)k=FLOOKUP(globals mid)k)by exact F8.
assert(Memx:memory x=memory mid)by exact F6.
assert(Px:Yhs x parent)by(apply(YfsZ mid x parent Memx);[apply Kx|apply Kx|exact Pmid];intro X;vm_compute in X;discriminate X).
assert(Roomx:Yss x parent prev)by exact(YfSg mid x parent prev Memx Room).
assert(Csn:code sn=Yi)by(change(code(Yj sn)=Yi);rewrite F2;exact(proj1 M)).
assert(Empx:FLOOKUP(globals x)(strlit "evm_empty")=Some(ValWord ew)).
{ rewrite Kx by(intro X;vm_compute in X;discriminate X).
rewrite(Yg6h sn mid None Csn F4);change(FLOOKUP(globals(Yj sn))(strlit "evm_empty")=Some(ValWord ew));rewrite F2;exact Emp. }
assert(Hpx:Yn x hp)by(unfold Yn;rewrite Kx;[exact Hp| |];intro X;vm_compute in X;discriminate X).
destruct Prefix as[(a&b&c&Ea&Eb&Ec&Ex)|(a&y&cargs&body&ls&rt&val&z&Ea&Ey&En&Run& ->)].
- assert(Acc:evaluate(Yo9,a)=(None,c)).
{ unfold Yo9;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,Eb;exact Ec. }
destruct(YfSc x a c u parent prev hp ew Mx Evx Fr Roomx Hpx Hpl Low Gap Empx Ea(Roll ds v a F5 Ea)Acc Ex)as(W&K).
split;[exact(YKC _ _ _ K Evx)|split;[|split];unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIR;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdIR;left;reflexivity)),Memx;exact Hbase]].
- pose proof(Merge ds v a F5 Ea)as Pa.
pose proof(pre_keys Ydt _ _ _(proj1 Mx)ltac:(cbn;tauto)Ea)as Ka.
pose proof(YI _ _ _ _ Ea Mx)as Ma.
destruct(Yg6e a y parent ew(proj1 Ma)(YKC _ _ _ Ka Evx)Fr(YfSV _ _ _ Ka Empx)Ey)as(Wy&Ky).
pose proof(eq_trans(evaluate_code_invariant _ _ _ _ Ey)(proj1 Ma))as Cy.
destruct(Yg6d y z cargs body ls rt val Cy En Run)as(Mz&Gz).
set(w:=set_var(strlit "av")val(set_locals(locals y)z)).
assert(W:YfS9 x w parent).
{ intros a0 H0;change(memory z a0=memory x a0);rewrite Mz;exact(YfSF _ _ _ _(YfSD _ _ _ Pa)Wy a0 H0). }
assert(K:YPM x w).
{ intros k I;change(FLOOKUP(globals z)k=FLOOKUP(globals x)k);rewrite Gz;exact(YfSU _ _ _ Ka Ky k I). }
split;[exact(YKC _ _ _ K Evx)|split;[|split];unfold Yl;[rewrite(W(parent+n2w 16)%w(or_intror eq_refl)),Memx;exact Hmid|rewrite(W(parent+n2w 232)%w ltac:(left;unfold YdIR;auto 20)),Memx;exact Hcap|rewrite(W(parent+n2w 8)%w ltac:(left;unfold YdIR;left;reflexivity)),Memx;exact Hbase]].
Qed.
Theorem YghJ {F}(e u:state 64 F)q args(rec parent prev rd cp hp ew:word 64):mapped e ->FLOOKUP(globals e)(strlit "cur_cont")=Some(ValWord rec) ->Yl e rec 0=panSem.Word parent ->YH parent ->Yhs e parent ->Yl e parent 144=panSem.Word rd ->Yl e parent 216=panSem.Word cp ->(cp=n2w 0 \/w2n rd+w2n cp<=w2n prev) ->scratchStart<=w2n prev ->w2n prev+104<=w2n parent ->Yn e hp ->w2n hp<=scratchStart ->FLOOKUP(globals e)(strlit "evm_empty")=Some(ValWord ew) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(YiJ,ds)=(None,a) ->parent_fields ds a parent) -> (forall ds a,lreach(Yh guestFn_finish_child)e YeJ ds ->memory ds=memory e ->evaluate(Ydt,ds)=(None,a) ->parent_fields ds a parent/\exists hp',Yn a hp' /\w2n hp'<=scratchStart) -> (forall sn mid,lreach(Yh guestFn_finish_child)e YcH sn ->Yj sn=Yj e ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals e)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl e parent 16/\Yl mid parent 232=Yl e parent 232/\Yl mid parent 8=Yl e parent 8) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(YiJ,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) -> (forall ds v a,lreach(Yh guestFn_finish_child)e YeJ ds ->evaluate(Ydt,set_var(strlit "empty")v ds)=(None,a) ->parent_fields(set_var(strlit "empty")v ds)a parent) ->lreach(Yh guestFn_finish_child)e q u ->YJ q(strlit "stack_push")args ->YF u parent/\Yl u parent 16=Yl e parent 16/\Yl u parent 232=Yl e parent 232/\Yl u parent 8=Yl e parent 8.
Proof.
intros M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Creation CRoll CMerge Site Here.
destruct(YghH e u q args rec parent prev rd cp hp ew M Cur Word Fr Placed R144 R216 Old Low Gap Hp Hpl Emp Roll Merge Site Here)as[Kind|Done];[|exact Done].
pose proof(proj1 M)as _;exact(YghI e u q args rec parent prev ew M Cur Word Fr Low Gap Emp Creation CRoll CMerge Site Here Kind).
Qed.
End Qbfq.
Module EndsPush.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QcI Qaf QbI ProtectedGlobal.
Import string.
Import lemmas.
Import finite_map.
Import SourceSemantics.
Import asm.
Import QT QN QU Qa1 Qam Qax QkO QaA QbX QeM QdS QfQ QcL QZ Qbc Qxr QtK QaN Qc8 Qma QaO QaK QmZ Qy8 QeL Qlg Qap Qa7 QCI QfR QvM.
Import MessageFields QkU Qaa QaC.
Import alignment.
Import QRG Qny Qaj Qg5 QQ Qsk QbQ Qhw QYK QdI QcO Qab Qym QbJ Qa2 QaA2 QZZ QYa QgH Qa2i QaA8 QaA7 Q8M QaA9 QjK QJU Qfh Q4e QaA6 Qa9E Qbr QCv Qa56 QxR Qdb QfQ Qc9 QdT QaAC QN6 QOV QZG QmC Qk2 QJV Qqp Qlc Qav Qfd Qcw QaS QMl QbB QcI.
Import Parameters.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QN QU Qcf Qa4 QbI Qbc Qez QlJ QaQ QsR Qap.
Import Qaa QZ QaG Qmn QeG QaH QaF FrameIterationWork QJ Qab QnO QaD.
Import Qdw Qby QQ Qag ProtectedGlobal Qae Qad QY Qdu Qpu QgH QbQ.
Import Qh6 Qao Qay Qam Qfh Qmy QaV Qnw QnV QdT Qka Qfx Qgu Qak QbK Qaq Qbk Qba Qac Qir QfR Qaf.
Import Qfa Qnh Qbo Qaj Qm7 Qob Qes QlK Qbf Qmp Qvw PlacedSites.
Import Qye Qv5 QwH Qhi QuH QcS Qa7 Qc9 Qbr Qyd RunInvCont QwF.
Import Qf2 QrZ SiteEm QwO QwQ QwV Qyk Qi9 Qjy.
Import Qwy Qxa Qq3 Qwj Qw0 QwI QiZ QmR QnH Qqa Qeh Qw1.
Import Qs9 HandlerFam3 QwR CoreSites2 QwE QwY Qrv Qvt Qs1 QpM CoreSites3.
Import Qvq Qhm Qbe Qg0 Qw8 Qar Qax Qbt QwN Qc0 QbN SiteTracker.
Import QwZ Qtc Qss Qwx Qkr QvR QkO Qwf Qe0 Qse QsI Qky QxC QwJ QgF Qfe QaY Qxj Qqf Qa1 QaB QeS Qwu QoD QCQ QCV QsK QJI QFA QbU QJF Qeq Qdc QbH QG QdD Qce Qe3 QL5 QHk QLM QLX QBu Qd7 QL1 QMk QDH QCr QDJ QhA Qdt QFp QfV QgG Qb9 Qki QIE QHp QHN QH5 QC8 Qzx Qbg QvQ QzT Qgi Qan QaW Qah QaI QcT Qa6 QAl Qbs QwG Qyy QbP QcB QdW Qkl Qef Qu5 Qel QwC QgK QD0 QnL Qc1 QHS Qfm QJb Qai QvK Ql1 QgV QdR Qg8 QIX Qow QbG QIg Qgj Qgh QbW QiB QaJ Qhk QCa QBH QHW QdC Qn3 QLO QJZ QLT Qwl QaA QxU QDB QHL Qjp QIR QI7 QLE QbX QeM QdS QfQ QcL Qxr QtK QaN Qc8 Qt7 Qma Qhw Qch Qnq Qea Qcu QEM QAH QCU Qx4 QC9 QIy Qrr Qwg QwL QEg QJx QId QJM Qg5 QIQ Qco QAd.
Import QEV QBf QJz QKT Qke QK7 LowCells QLh QLi QKU QKY Qj1.
Import Qbv QKu QLz QKj Qkf QER QLJ Qaw Qdy Qfr QMc QL6 QLx QLq Qqs QqE QB4 QMj QMi Qc4 QfS QbO Qcx Qc2 Qas Qaz QfK Qbj Qfv Qli QaU Qic QLA QJN Qc7 Qx6 QeX QiL Qcd Qbd Qbz QvW Qu4 QEK QFD QxE Qu2 QIp QJR Qe2 Qxc Qw5 QeH QeB QdO Qkv Qgq QEC QeO QHD Qkt QyJ QGw Qrq QbE Qau QkW Qa0 Qbm QaT Qbi QGZ QAz QF9 Qat QaL QcH QMa Qh7 QgL QiT QiR QaM Qcv QhG Qbw Qdi QgW Qhy QaX Qa5 QcW Qfq Qcq QeZ Qei QfM Qde Qe7 Qdn Qdf QcN Qg1 QfE QgN Qhp Qep Qhz Qdh QeV Qi0 QhZ QiU QiG QhR Qi8 QhI Qja QiJ Qjd Qi3 QiS Qje Qi1 Qii Qis QfN Qhu Qjk Qjm QiY Qi6 Qjs Qjg Qjh QhL QgP Qjt Qjn QcY QiO QeI Qjw Qi7 QiW Qiz QiC Qbl QcA QeT QjD QbY Qi5 QhY QjW Qb8 QjH QeP QiE QjQ Qi2 QjT QjZ QjC QfU QgC QcM QjA Qd5 QdK Qe8 QgT Qgg Qfi QhJ QaE QbV QdY Qeg Qa9 QhM Qj8 QhP QhX Qdq QmK QhB Qci Qex QhW Qh9 QmA QiI QnM Qd4 QxQ QbC QMb Qr5 QLL QAo QgJ.
Import panProps.
Import words alignment.
Import QL8 QMD QMN QMB QNy QN3 QMU QNE QG1 QNG QN4 QNH QOg QnI QOq Qzu QNF QN2 QOa Qnk QNv QNu QN1 QjY QjJ Qg2 Qbq Qlr Qcc QMA Qet Qrw QkU Qc6 QfG Qfs QaC QoM Qf6 Qms Qqu Qk6 QqM Qjb Qrh QoO Qnm Qns QcV Qbn QjB Qer Qiv QqD QmU Qsc QqL QaO QgX QcQ QqX QaK Qud Qt6 QaZ Qdo Qdd Qrx Qoe Qjl QgM Qto Qtk Qrp Qur QuA Qvn QuC QuL QuG Qmh Qu8 Qtv Qo6 QgS QuD Qtf Ql0 Qp0 Qsw Qui QsV Qpo QsH Qv4 Qtr QvY Qws Qwt QwA Qvp Qsr QmQ Qmo QqN QnP Qn5 QuI QCF Quj Qk8 QAR QBW Qf7 Qa3 QCl QBG QCy QDk QDy QMG QMJ QCu QMS Qlt QML QNb QOb Qkm Qkd QNN QOo Qkz Qck QdP Qdk Qib QgE Qda QcZ Qpm Qa2 Qg6 Qiw Qre QsS Qs3 Qlg QdV Qo0 QmJ QgO Qu1 QtN QDt QtV QtT QuS QkI Qzr Qxu QAh Qfc QfX QyH Qvl QOK QOF QNV QDf QC4 QOh QOp Qta QNd QMO Qva QOi Qv3 Qmf QdA QCH Qsq Qtg QOL QuU.
Import Parameters SourceSemantics.
Import option.
Import QNO Qy9 QM6 Qca QMp QMg QLR QK9 QEw QL3 QxR Qs5 Qbb QKt QFW QFw QMf Qdb QCq QNM QeQ Qp8 QAY Qkn QGy QK6 QNs QNR QxB QA8 QBq QJv QMK Qfq QeI Qv3 Qa6 Qmf QuU QOM QkH QiF Qnj Qha Qn1 Qpb Qpc Qlo Qho Qdr QdQ QeE Qkb Qh1 QkG Qjz Qhg Qo9 QjR Qox Qph QfT QiP QmI Qok Qpi Qpj QoC QgU QhU Qek Qe6 Qp4 Qfg Qm8 Qiy QlW QoS QpY QnW QlV QnD QlA Qkk QrA Qth QqF Qpa QAp Qo8 QzI Qnl Qvz Qfn QE3 Qy7 QHZ QIi QIj QIt QHC QHR QON QwS QBK QcY QB2 QBy QA3 QyX QKx QOY.
Import QOG QuK Qsb Qvd Qqb QOr LinRel QIS QEO QIq QJJ LinDom.
Import QIW QK3 QOj QPd QFt QBR QMt Qta.
Import ZArith.
Import QBx Qf9 QzE QJ0 QJ1 QFE QKJ QLB QLY Qr8 QzX QG0.
Import QdF QvF QAe QEr QNz QMH RmdEffect ShaEffect.
Import QPe QOZ QNC QuU QwS QBK QcY Qzu QGu QKf QJW QtC QNx QOy Qu3 QFB Qzn QKk Qv2 Qv0 QJ4 QKl QN5 QMh QNT QJ7 QOz QNS QOA QKH QOR QMQ QzW QLP QOP QDd QOE QN7 QPf Qyx QDq QO6 QPg QNQ QPl QJf QPo QAS QPh.
Import Qy9 Qk2 QsK Qky Qc0 SiteTracker QeS Qke.
Import QdQ QtZ QwX QqT Qr4 QeE Qae QaL QpR Qd1 Qfg Qe6 QZ Qef Qu5 Qa4 Qav QbI Qeh.
Import Classical.
Import QEi Ql3 Qeu QbX Qkm Qqb.
Import QcB Qtg Qan Qwr QJk QPm Qbm QKZ QKm QD2 Qb2 QbB QME Qbz QOB QEo QJy QOS QIJ QEW QjU Qy6 Qxy QC5 Qx5.
Import QwW QFl Qmz FirstDirectRows QAS QnC Qhl.
Import QRT QN0 QRv QM5 Qd0 QPy QPn QPK Qks QN9 QBA QJr Qat Qb3 Qc2 QbO Qbh QcF QcU QQy QPc Qbj Qfn QaJ QlH QJO QLs QH6 QeA Qa6 QEH QQ3 QBC QHq QRo QEE QMX QCK QsA Qau QQ4 QLU QSM Qbi Qfu QlN QJ2 QPU QKw QNc QuP.
Import QQ9 QSH QbE QS5 QTj QQq QPi QN8 QDL QNi QSp QTz QNo QS0 QpN QRw QiN QsF QS1 QTA QLK Qx2 QTc QqV Qsd Qm5 QT9 QTH QTu QTn Qyg QeZ QaT Qde Qa0 Qy7 QUe QDW QO7 Qve QeR QUx QGH QKe QHX QUy QjJ QCJ QRY Q7U QUD.
Import Qyx QJ6 QEN Q6D QdF QdG Qfc Qgj QzW QSZ Qcu QBE Qk2 QsK QQ5 Q8b Qdx Qfz QpI QBm QTB QSu QKg QyS QtD QaE QnT Qas QaL QR9 Qb5y Q9X QTo Qjj Q1b Q5Y Qbv Q9y Qb5z Qb60 QCR QQW Qdd QaM QbE8 Qca Q6Z Q81 QtL QjO QaN Q6q QDq QlJ Qmn.
Import Qdw ProtectedGlobal.
Import Qdu Qh6 Qnw QnV QdT Qgu Qba QgH Qpu Qm7 Qes.
Import Qye Qhi Qmy Qob QnO Qa4 Qnh QuH QcS Qyd RunInvCont QrZ Qyk Qi9 Qxa.
Import SiteEm Qwj QwI QiZ QmR QnH Qqa Qav Qeh Qw1 PlacedSites Qmp Qs9 HandlerFam3 Qvw QwR Qv5 CoreSites2 QwE QwY Qvt Qs1 Qg0 QwH QwF Qf2 Qar Qax Qbt Qc0 QbN SiteTracker QwZ Qtc Qss Qwx Qkr Qfh Qir Qbf QwQ QwO Qjy Qwy QvR QkO QfR Qwf QwV Qc9 QpM Qa7 Qe0 Qse QsI Qky QxC QwJ QgF Qfe QaY QaQ QsR Qxj Qqf Qhm Qbe Qw8 QwN Qw0 Qq3 CoreSites3 Qvq QbI QeS Qwu.
Import QG QT QN QQ QbQ QZ Qgk Qez QtA QaG Qck QaH QJ Qaf Qkd Qa3 Qb7 Qao Qay QaP Qch Qbr Qsh QLp Qab QaB QaA Qak QU QaD.
Import Qr0 QaF QlK Qfx Qap Qaa Qt4 QbS FrameIterationWork QkJ QaC QNa Qaj Qbc Qfa.
Import QKF Qdz QAA QsM QY Qgl Qlx QaZ QfD QeG QM9 Qm2 QAs Qam Q8o QvL Qag QfX Qa1 Qcs QaV QAF Qjc QcG QkS QaR Qby Qae Qad QaU QbP Q98 Q7Q Q2V QRp Qcf QcI Qka Qrv QoD QcK QPs Q6P Q9m QT5 QpW Qac Qaq QbK Qbo Qkj Qbk.
Import QQW QbBP QbRc Q8i Q7V QCR QdF QbBQ Q8q Q9h Qhh QPs Qfz QSZ Qvj Qea.
Import QbRd QSA QRp QBE Qnw Qhi QKg.
Import QUo QFr QDD Qes Qfa QbQ QdU Qs0 Qdb Qbq QSN QdT.
Import Qcf Qbc Qez QlJ Qmn QeG QaH QaF FrameIterationWork Qab.
Import QaK QaA QaZ Qao Qay Qix Qny Qa4 QaN QaO QbM Q9q QpT QqT QBT Qy1 Q8u Qtb Qd1 Qum Qal7 QCo QCd QkZ QaDI QcL Qdd QF4 Q4r QU4 QbF3 QbRg Qmx QrV.
Import SiteEm Qwj QwI QiZ QmR QnH Qqa Qeh Qw1 PlacedSites Qmp HandlerFam3 Qvw QwR Qv5 CoreSites2 QwE QwY Qrv Qvt Qs1 Qg0 QwH QwF Qf2 QaV Qar Qax QbN QwZ Qtc Qss Qwx Qkr Qfh Qir Qbf QwQ QwO Qjy Qwy Qak Qaj QvR QkO QfR Qwf QwV QpM Qa7 Qe0 Qse QsI Qky QxC QwJ QgF Qfe QaY QsR Qxj Qqf Qhm Qbe Qw8 QwN Qw0 Qq3 CoreSites3 Qa1 QaB Qvq QbI QeS QcI Qwu QoD QCQ QCV Qc0 Qs9 QsK Qk2 QBx QG1 Qv3 Qf9.
Import QzE QJ0 Qy9 QEO QIq QJJ LinDom LinRel QIS Qgh QEw QJ1.
Import QbRf QFt.
Import QP2 QR9 QtL QzB QU Que QaG Qaa Qap Qbr QZ SiteTracker QbRO QJ QQ QT QN QY Qac Qbv Qco Qc9 QAJ ProtectedGlobal.
Import QaQ QXe QKP QbD QbRh QbRi QbRj QbRk QbRR QbRl QbRm Qzp Qtl QbRn QbRo QJn QvD Qbt QbRp QbRr Qmt QCn QRk QbRs Qvs QbRe QhD QNh QsM QdJ QdE QMZ QvL QAA Qw4 Qct QaJ QmL QcT QaW Qdk QbG Qbp QqR Qaq Qav QaX Qd7 QTt QTF QdP Qnn Qbw QfH QTT QjU QEl Qdz QcO QbS QGb Qfc Qgj Qef QlR Qag Qcu QnF QD7 QjO Qbb QkX Qcy Qb6 QwG Qah Qaw Qai.
Import QbP Qam Qad Q7l QTf Qbk Qbo QQr QJl Qae Q5C Q7g QbN7 QbLB QbRt QYi QbRv QcS QaU QbRw QbRy QjI Q4s Qcs Qwn.
Import ffi.
Import QT QN QY QJ Q1T Qqb QvE QBF Qmx QD7 Qaf QaMp QAJ QbRz QPO QXw QQ Qap Qiu QbJ Qbb Qa2 QaN Qam QaK Qvf QZ QCd QjO Qca QCJ Qcs QzL QBt Qyx QaY.
Import Qag SiteTracker QaZ QZN QaC.
Open Scope N_scope.
  Fixpoint ends_push(p:prog 64):bool:=match p with|panLang.Call(Some(None,None))f _=>bool_decide(f=strlit "stack_push") |Seq _ b=>ends_push b|If _ a b=>ends_push a&&ends_push b|Dec _ _ _ a=>ends_push a|DecCall _ _ _ _ a=>ends_push a|_=>false end.
Section EndsPush.
Context {F:Type}(root:prog 64)(fin:state 64 F)(parent sp:word 64).
Hypothesis Site:forall u args z,lreach root fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->Yl z parent 16=panSem.Word(sp+n2w 1)%w.
Theorem YghK(x:prog 64*state 64 F):lreach root fin(fst x)(snd x) ->ends_push(fst x)=true ->forall w,evaluate x=(None,w) ->Yl w parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros R Q w E.
assert(Go:forall q u,lchild p s q u ->ends_push q=true ->forall w',evaluate(q,u)=(None,w') ->Yl w' parent 16=panSem.Word(sp+n2w 1)%w).
{ intros q u C Qq w' Eq;exact(IH(q,u)(YPw _ _ _ _(Ys6 _ _ _ _ C))(lrs _ _ _ _ _ _ R C)Qq w' Eq). }
clear IH;destruct p;cbn[ends_push]in Q;try discriminate Q.
all:lazymatch type of E with|evaluate(Dec ?x ?sh ?e ?a,_)=_=>pose proof E as E0;destruct(Yd3 _ _ _ _ _ _ E)as(val&u&V&Ea& ->);rewrite evaluate_eqn in E0;cbn[evaluate_body]in E0;rewrite ?fix_clock_evaluate in E0;rewrite V in E0;destruct(bool_decide _)eqn:S in E0;[apply bool_decide_spec in S|discriminate E0];exact(Go a(set_var x val s)(l_dec x sh e a s val V ltac:(first[exact S|exact(eq_sym S)]))Q u Ea) |evaluate(Seq ?a ?b,_)=_=>destruct(Ya5 _ _ _ _ E)as(m&Ea&Eb);exact(Go b m(l_seqr a b s m Ea)Q w Eb) |evaluate(If ?g ?a ?b,_)=_=>apply Bool.andb_true_iff in Q as[Qa Qb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E;destruct(eval s g)as[[[wd]| | ]|]eqn:G;try discriminate E;pose proof(l_branch g a b s wd G)as C;destruct(negb _)in C,E;[exact(Go a s C Qa w E)|exact(Go b s C Qb w E)] |evaluate(DecCall ?k ?sh ?f ?args ?a,_)=_=>rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E];destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E];destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E;destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]z]eqn:Run;[destruct r0 as[| | | |val|tag exn|evt]|];try discriminate E;destruct(_&&_)%bool eqn:Sh;[|discriminate E];apply Bool.andb_true_iff in Sh as[S1 S2];apply bool_decide_spec in S1,S2;destruct(evaluate(a,_))as[r' last]eqn:Body in E;injection E as -> <-;exact(Go a _(l_cont k sh f args a s b ls rt val z(ex_intro _ vs(conj A(conj L Ck)))Run ltac:(first[exact S1|exact(eq_sym S1)|exact S2|exact(eq_sym S2)])ltac:(first[exact S2|exact(eq_sym S2)|exact S1|exact(eq_sym S1)]))Q last Body) |evaluate(panLang.Call ?o ?f ?args,_)=_=>destruct o as[[d h]|];[|discriminate Q];destruct d;[discriminate Q|];destruct h;[discriminate Q|];apply bool_decide_spec in Q;subst f;exact(Site s args w R E)end.
Qed.
End EndsPush.
End EndsPush.
Module Qbfr.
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
Import QT QU QkO QbX QZ QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QQ Qab Qa2 Qa2i QaA8 QaA7 Qbr QxR Qc9 QOV QZG Qk2 Qlc.
Import Parameters.
Import list.
Import alist.
Import panSem.
Import SourceSemantics Parameters.
Import Base.
Import QT QU QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby QQ ProtectedGlobal.
Import Qfa Qvw PlacedSites.
Import Qa7 Qc9 Qbr RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QG QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import extra.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import QZ Qef.
Import Classical.
Import QbX Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qhl.
Import Qat QEH.
Import QiN QTA QaT QjJ QCJ QRY.
Import Qk2 Qdx QpI QSu Qas Qb5y Q9X Q9y Qb5z Qb60 QaM QtL QDq.
Import ProtectedGlobal.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO Qc9 QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import QG QT QQ QZ Qgk QaH QJ Qa3 QaP Qbr Qab QU.
Import Qap FrameIterationWork Qfa.
Import QeG Qcs Qjc QcG Qby Q2V QRp QcK.
Import SiteTracker.
Import Qvj QRp Qfa.
Open Scope N_scope.
  Theorem YghL {F} (s t:state 64 F)ev base capacity sp ret:mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yl s ev 8=panSem.Word base ->Yl s ev 16=panSem.Word sp ->Yl s ev 232=panSem.Word capacity ->w2n sp<w2n capacity ->w2n capacity<=1024 ->w2n base+32*w2n capacity<=w2n ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(Some(panSem.Return ret),t) ->globals t=globals s/\Yl t ev 8=panSem.Word base/\Yl t ev 232=panSem.Word capacity/\Yl t ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev Base Sp Cap Room Limit Gap Width E.
assert(D:forall i,List.In i[16;232] ->memaddrs s(ev+n2w i)%w)by(intros i In;apply(Ycr _ _ _ M Fr);destruct In as[<-|[<-|[]]];vm_compute;congruence).
destruct(YbUz _ _ _ s t sp _(Yfl s ev 16 sp Ev(D 16 ltac:(cbn;auto))Sp)E)as(u&B&Last).
set(x:=set_var(strlit "sp")(ValWord sp)s)in B.
destruct(YbUz _ _ _ x u capacity _(Yfl x ev 232 capacity Ev(D 232 ltac:(cbn;auto))Cap)B)as(v&Body&End).
set(y:=set_var(strlit "cap")(ValWord capacity)x)in Body.
assert(S:Ya y(strlit "sp")sp/\Ya y(strlit "cap")capacity)by(unfold y,x,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;auto).
destruct S as(S&C).
rewrite evaluate_eqn in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body.
rewrite S,C in Body;cbn[ValWord word_cmp]in Body;rewrite word_lo_w2n in Body.
assert(L:(w2n sp<?w2n capacity)=true)by(apply N.ltb_lt;exact Room);rewrite L in Body;cbn[negb]in Body.
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
rewrite(evaluate_eqn(Seq _ _))in Body;cbn[evaluate_body]in Body;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Body;cbn[evaluate_body eval]in Body;rewrite S in Body;cbn[ValWord word_cmp]in Body.
destruct(bool_decide(sp=n2w 1024))eqn:Full in Body.
{ apply bool_decide_spec in Full;subst sp;change(1024<w2n capacity)in Room;lia. }
change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Body;cbn iota in Body;rewrite(evaluate_eqn panLang.Skip)in Body;cbn[evaluate_body]in Body.
assert(Wid:forall z,FLOOKUP(locals y)(strlit "v")=Some z ->N.of_nat(List.length(flatten z))<=4).
{ intros z V;apply(Width z);unfold y,x in V;cbn[set_var set_locals locals]in V;rewrite !FLOOKUP_UPDATE in V;exact V. }
destruct(YbV5 y v ev base sp capacity ret M Fr Ev Base Cap S Gap Room Wid Body)as(Gl&Slot&C' &H).
pose proof(eq_trans Last End)as Eq;injection Eq as Mem Globals.
split;[exact(eq_trans Globals Gl)|unfold Yl in*;rewrite Mem;auto].
Qed.
  Lemma YghM {F}(x z:state 64 F)args body ls rt rv ev base sp cap:mapped x ->YH ev ->FLOOKUP(globals x)(strlit "ev")=Some(ValWord ev) ->Yl x ev 8=panSem.Word base ->Yl x ev 16=panSem.Word sp ->Yl x ev 232=panSem.Word cap ->w2n sp<w2n cap ->w2n cap<=1024 ->w2n base+32*w2n cap<=w2n ev ->QJ.entry_call x(strlit "stack_push")args body ls rt ->evaluate(body,set_locals ls(dec_clock x))=(Some(panSem.Return rv),z) ->globals z=globals x/\Yl z ev 8=panSem.Word base/\Yl z ev 232=panSem.Word cap/\Yl z ev 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros M Fr Ev B S C Room Lim Gap Enter Run.
destruct(YFr x args body ls rt(proj1 M)Enter)as(-> &Width).
exact(YghL(set_locals ls(dec_clock x))z ev base cap sp rv M Fr Ev B S C Room Lim Gap Width Run).
Qed.
End Qbfr.
Module Qbfs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import list.
Import Parameters.
Import QJ QT Qap ProtectedGlobal QcK Qk2 SiteTracker QZ.
Import panSem.
Import Qk2 Qdx QpI.
Import QSu QRp QT Qac QZ ProtectedGlobal Qas Qae Qab Qap.
Import Qb5y Q9X QaQ Q9y Qb5z Qb60 QaM QcK Q2V QJ.
Import SiteTracker QtL QjO QDq.
Import lemmas.
Import QT Qap QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import QZ Qac Qes.
Import RunInvCont.
Import SiteEm QiZ PlacedSites Qs9 HandlerFam3 Qvw CoreSites2 SiteTracker Qjy QvR QkO QpM Qa7 Qe0 QsI QxC QaQ Qqf Qbe Qq3 CoreSites3.
Import alignment.
Import alist.
Import QT QZ Qgk QaH QJ Qa3 QaP Qab.
Import Qap FrameIterationWork.
Import QeG Qcs Qjc QcG Qby Qae Q2V QRp QcK Qac.
Import extra.
Import Qvj.
Import QRp.
Import QP2 QUo SiteTracker QF4 Qe0 QtL QjO QAJ QZ Qap Qes Qae QT QJ Qac Qab.
Import Qtl Qk2 Qlc.
Import SourceSemantics Parameters.
Import SourceSemantics.
Import Base.
Import QT QaQ Qap.
Import QZ QeG QaH FrameIterationWork QJ Qab.
Import Qby ProtectedGlobal Qae.
Import Qac.
Import Qes Qvw PlacedSites.
Import Qa7 RunInvCont.
Import SiteEm Qjy.
Import Qq3 QiZ.
Import Qs9 HandlerFam3 CoreSites2 QpM CoreSites3.
Import Qbe SiteTracker.
Import QvR QkO Qe0 QsI QxC Qqf Qdc QLM QhA Qef QgV Qow QiB QJZ QLT QLE QbX QtK QEM Qx4 QEg QIQ.
Import QBf Qke LowCells QKU.
Import QLq QMj QfS Qas QLA QFD QdO QEC QaT Qat QMa QaM QaX QhI QbY Qa9 QMb Qr5 QLL.
Import panProps.
Import finite_map alist.
Import words alignment.
Import QL8 QMN QNy QN3 QN4 QNH QOg QOq QjJ Qg2 QMA QgM Qwt QCF Quj QAR Qa3 QCl QCy QDk QCu QOb Qkm QOo Qkz Qa2 QOF QNV QOp QOL.
Import Parameters SourceSemantics.
Import option.
Import QxR QeQ QiF Qnj Qha Qkb QiP.
Import Qqb LinRel LinDom.
Import QFt QBR.
Import ZArith.
Import QJ0 QFE QKJ QLB.
Import QEr RmdEffect ShaEffect.
Import QPe QJ7 QOR QDq QJf.
Import Qk2 SiteTracker Qke.
Import Qae QZ Qef.
Import Classical.
Import Qkm Qqb.
Import Qwr QD2 QME QC5.
Import QwW Qmz FirstDirectRows QnC Qas Qhl.
Import Qat.
Import QiN QTA QaT QjJ QCJ QRY QSu QcK Qdx Qby.
Import QbM Qum QF4.
Import SiteEm QiZ PlacedSites HandlerFam3 Qvw CoreSites2 Qjy QvR QkO QpM Qa7 Qe0 QsI QxC Qqf Qbe Qq3 CoreSites3 Qs9 Qk2.
Import QJ0 LinDom LinRel.
Import QFt.
Import QP2 SiteTracker QbRO QAJ ProtectedGlobal.
Import QaQ Qtl QRk QhD.
Import Qef.
Import Q7l Qae QbRy Qac Qbp QaP QaH Qbu Qa2 QPP QQh Qow Quj QbX Qap QCu.
Import QtL Qkz QVW QjO QF7 Qadj.
Import FrameIterationWork Qa3 QZ Qab Qcs QeG QJ QT.
Import QaX.
Import ffi.
Import Qqb QaMp QAJ QjO QCJ Qcs QzL.
Import QJ ProtectedGlobal.
Import QT QkO QbX QZ QtK QmZ Qap Qa7.
Import MessageFields.
Import Qab Qa2 Qa2i QaA8 QaA7 QxR.
Import SiteTracker.
Import Qbfq EndsPush Qbfr Qtd.
Open Scope N_scope.
Local Opaque evaluate.
  Lemma YghN {F}(s z:state 64 F)f args:evaluate(panLang.Call(Some(None,None))f args,s)=(None,z) ->exists vs b ls rt v u,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\clock s<>0/\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return v),u) /\z=set_locals(locals s)u.
Proof.
intros E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|discriminate E].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L;[|discriminate E].
destruct(clock s=?0)eqn:Ck;[discriminate E|apply N.eqb_neq in Ck];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[r0|]u]eqn:Run;[destruct r0 as[| | | |v|tag exn|evt]|];try solve[discriminate E];try solve[repeat match type of E with context[match ?x with _=>_ end]=>destruct x end;discriminate E].
destruct(bool_decide(shape_of v=rt))eqn:Sv in E;cbn[negb]in E;[|discriminate E].
injection E as<-;exists vs,b,ls,rt,v,u;auto.
Qed.
  Theorem YghO(fin:state 64 HostMemory.HostMemory)child rec parent prev:YGz fin child rec parent prev -> (forall sn mid,lreach(Yh guestFn_finish_child)fin YcH sn ->Yj sn=Yj fin ->FLOOKUP(locals sn)(strlit "child")=FLOOKUP(globals fin)(strlit "ev") ->evaluate(YcH,sn)=(None,mid) ->Yhs mid parent/\Yss mid parent prev/\(exists hp,Yn mid hp/\w2n hp<=scratchStart) /\Yl mid parent 16=Yl fin parent 16/\Yl mid parent 232=Yl fin parent 232/\Yl mid parent 8=Yl fin parent 8) ->exists sp cap,Yl fin parent 16=panSem.Word sp/\Yl fin parent 232=panSem.Word cap/\w2n sp<w2n cap/\ forall u args z,lreach(Yh guestFn_finish_child)fin(panLang.Call(Some(None,None))(strlit "stack_push")args)u ->evaluate(panLang.Call(Some(None,None))(strlit "stack_push")args,u)=(None,z) ->Yl z parent 16=panSem.Word(sp+n2w 1)%w.
Proof.
intros(rd&cp&hp&ew&base&sp&cap&fp&H0&H1&H2&H3&H4&H5&H6&H7&H8&H9&H10&H11&H12&H13&H14&H15&H16&H17&H18&H19&H20&H21&H22&H23&H24&H25&H26&H27&H28&H29&H30&H31&H32&H33&H34&H35&H36&H37&H38)Cr.
exists sp,cap;split;[exact H19|split;[exact H20|split;[exact H21|]]].
intros u args z L E.
destruct(YghJ fin u _ args rec parent prev rd cp hp ew H1 H3 H5 H7 H11 H12 H13 H14 H10 H9 H15 H16 H17 H31 H32 Cr H34 H35 L ltac:(split;reflexivity))as(Act&K16&K232&K8).
pose proof(path_mapped _ _ _ _ H1(Y8 _ _ _ _ L))as Mu.
destruct(YghN u z _ args E)as(vs&b&ls&rt&v&u' &A&Lk&Ck&Run& ->).
destruct(YghM u u' args b ls rt v parent base sp cap Mu H7 Act ltac:(rewrite K8;exact H18)ltac:(rewrite K16;exact H19)ltac:(rewrite K232;exact H20)H21 H22 H23(ex_intro _ vs(conj A(conj Lk Ck)))Run)as(_&_&_&Hh).
exact Hh.
Qed.
End Qbfs.
Module Qbft.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfZ QZ QEV QU QaC QaZ Qbfs QJ Qab Qvb QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import extra.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YghP:prog 64:=panLang.Call(Some(Some(Local,strlit "csnap"),None))(strlit "state_snapshot")[].
Definition YghQ f:prog 64:=panLang.Call(Some(None,None))f[Var Local(strlit "target")].
Definition YghR:=Seq(YghQ(strlit "destroy_storage")) (Seq(YghQ(strlit "mark_account_created"))(YghQ(strlit "increment_nonce"))).
Lemma YghS(s u:S)m:code s=Yi ->Ya s(strlit "cm")m ->evaluate(YghP,s)=(None,u) ->Yj u=Yj s/\Ya u(strlit "cm")m.
Proof.
intros C Cm Call.
assert(D:FLOOKUP Yi(strlit "state_snapshot")=Some([],(panLang.Return(Var Global(strlit "journal_n")),One)))by(vm_compute;reflexivity).
assert(Fn:lookup_code Yi(strlit "state_snapshot") (@nil(panSem.v 64))=Some(panLang.Return(Var Global(strlit "journal_n")),(FEMPTY,One))).
{ unfold lookup_code;rewrite D;lazymatch goal with|-context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;constructor);rewrite T;reflexivity end. }
rewrite evaluate_eqn in Call;cbn[YghP evaluate_body OPT_MMAP]in Call;rewrite C,Fn in Call.
destruct(clock s=?0);[discriminate Call|];rewrite fix_clock_evaluate in Call.
destruct(evaluate(panLang.Return _,_))as[[r|]z]eqn:Run;try destruct r;try discriminate Call.
destruct(negb _)in Call;[discriminate Call|];destruct(is_valid_value _ _ _ _)in Call;[injection Call as<-|discriminate Call].
rewrite(return_state _ _ _ _ Run);split;[reflexivity|].
unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Cm.
Qed.
Lemma YghT(s z:S)m ca:code s=Yi ->Ya s(strlit "cm")m ->Yl s m 32=panSem.Word ca ->evaluate(Yggj,s)=(None,z) ->exists x last,reached Yggj s YghR x/\Yj x=Yj s/\ Ya x(strlit "target")ca/\evaluate(YghR,x)=(None,last) /\Yj z=Yj last.
Proof.
intros C Cm Cell Run.
change(Yggj)with(Seq YghP(Dec(strlit "target")One(panLang.Load One(increment(strlit "cm")(n2w 32)))YghR))in*.
destruct(Ya5 _ _ _ _ Run)as(u&Snap&Rest).
destruct(YghS _ _ _ C Cm Snap)as(Eq&M).
destruct(Yd3 _ _ _ _ _ _ Rest)as(v&last&Arg&Body& ->).
destruct(Y0j _ _ _ _(Ybj _ _ _(n2w 32)M)Arg)as(w& -> &Mem).
rewrite(f_equal memory Eq:memory u=memory s)in Mem.
unfold Yl in Cell;rewrite Cell in Mem;injection Mem as<-.
exists(set_var(strlit "target")(ValWord ca)u),last;split.
- eapply reached_child;[eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Snap)]|].
exact(dec_run _ _ _ _ _ _ Arg eq_refl).
- split;[exact Eq|split;[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity|exact(conj Body eq_refl)]].
Qed.
Lemma YghU(s t:S)f key body ca:code s=Yi ->FLOOKUP Yi f=Some([(key,One)],(body,One)) ->Ya s(strlit "target")ca ->evaluate(YghQ f,s)=(None,t) ->exists en last ret,reached(YghQ f)s body en/\Yj en=Yj s/\ Ya en key ca/\evaluate(body,en)=(Some(panSem.Return ret),last) /\ Yj t=Yj last/\Ya t(strlit "target")ca.
Proof.
intros C Fn H Call.
destruct(YghN _ _ _ _ Call)as(vs&b&ls&rt&v&u&Args&Lookup&Clock&Run& ->).
cbn[OPT_MMAP eval]in Args;rewrite H in Args;injection Args as<-.
assert(Entry:QJ.entry_call s f[Var Local(strlit "target")]b ls rt).
{ exists[ValWord ca];split;[cbn[OPT_MMAP eval];rewrite H;reflexivity|auto]. }
unfold lookup_code in Lookup;rewrite C,Fn in Lookup.
lazymatch type of Lookup with context[bool_decide ?P] =>assert(T:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite T in Lookup end.
injection Lookup as<- <- <-.
eexists _,u,v;split;[eapply reached_child;[apply reached_root|exact(called_run _ _ _ _ _ _ _ Entry)]|].
split;[reflexivity|split;[unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];change(FLOOKUP(FEMPTY|+ (key,ValWord ca))key=Some(ValWord ca));rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact(conj Run(conj eq_refl H))]].
Qed.
End Qbft.
Module Qbfu.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qyi QbfZ Qbft QZ QT QU QaZ Qaf QJ Qab QY QN Qbfa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Definition YghV(s:S)ca body(u v:S):Prop:=reached(Yh guestFn_start_child)s body u/\Ya u(strlit "addr")ca/\ exists ret,evaluate(body,u)=(Some(panSem.Return ret),v).
Definition creation_trace(s:S)ca z:Prop:=exists a b c d e f,Yj a=Yj s/\YghV s ca(Yh guestFn_destroy_storage)a b/\ Yj c=Yj b/\YghV s ca(Yh guestFn_mark_account_created)c d/\ Yj e=Yj d/\YghV s ca(Yh guestFn_increment_nonce)e f/\ Yj z=Yj f.
Theorem YghW(s t:S)m ca r:code s=Yi ->Ya s(strlit "cm")m ->Ya s(strlit "kind")(n2w 2) ->Yl s m 32=panSem.Word ca ->YrA r ->evaluate(Yh guestFn_start_child,s)=(r,t) ->exists z last,Y7k s z/\creation_trace s ca z/\reached(Yh guestFn_start_child)s YWX z/\ evaluate(YWX,z)=(r,last) /\Yj t=Yj last.
Proof.
intros C Cm Kind Cell Flow Run.
destruct(Yggk s t m r C Cm Kind Flow Run)as(z&last&Site&M&Init&Guard&Rest&End).
exists z,last;split;[exact(Yggl _ _ Kind Init)|split;[|auto]].
destruct(YghT(set_var(strlit "csnap")(ValWord(n2w 0))s)z m ca C M Cell Init)as(x&fin&At&Eq&Target&Writes&Out).
pose proof(reached_trans _ _ _ _ _ _ Site At)as W.
destruct(Ya5 _ _ _ _ Writes)as(y&Delete&More).
destruct(Ya5 _ _ _ _ More)as(w&Mark&Nonce).
pose proof(reached_child _ _ _ _ _ _ W(seq_right_run _ _ _ _ Delete))as Y.
pose proof(reached_child _ _ _ _ _ _ Y(seq_right_run _ _ _ _ Mark))as N.
destruct(YghU x y(strlit "destroy_storage")(strlit "addr")(Yh guestFn_destroy_storage)ca(YN _ _ C _ _ W)ltac:(vm_compute;reflexivity)Target Delete)as(a&b&v&P&A&Addr&Del&B&Ty).
destruct(YghU y w(strlit "mark_account_created")(strlit "addr")(Yh guestFn_mark_account_created)ca(YN _ _ C _ _ Y)ltac:(vm_compute;reflexivity)Ty Mark)as(c&d&v' &Q&D&Adr&Mk&E&Tw).
destruct(YghU w fin(strlit "increment_nonce")(strlit "addr")(Yh guestFn_increment_nonce)ca(YN _ _ C _ _ N)ltac:(vm_compute;reflexivity)Tw Nonce)as(e&f&v'' &R&F&Arg&Inc&G&_).
exists a,b,c,d,e,f.
refine(conj(eq_trans A Eq)(conj _(conj(eq_trans D B)(conj _(conj(eq_trans F E)(conj _(eq_trans Out G))))))).
- split;[eapply reached_trans;[eapply reached_child;[exact W|apply seq_left_run]|exact P]|split;[exact Addr|now exists v]].
- split;[eapply reached_trans;[eapply reached_child;[exact Y|apply seq_left_run]|exact Q]|split;[exact Adr|now exists v']].
- split;[exact(reached_trans _ _ _ _ _ _ N R)|split;[exact Arg|now exists v'']].
Qed.
End Qbfu.
Module Qbfv.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfY QXZ QfZ Qvv Qbfo Qyi QbfZ QGM Qbfu QbZ QE5 QDl Qas QT QaF QaE QQ Qba Qac QJ Qab Qaj QY QN Qau Qc5 QG Qb1 Qap QmG QyV Qhw QZ QU QHY Qbfa Qbfl QbcF.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yci x bs tx msg fence first ca).
Lemma YghX(x y:S)ca:Yj y=Yj x ->Tables x ->Key x ca ->Tables y/\Key y ca.
Proof.
intros Eq Tbl K;split.
- exact(Yd0 x y bs pl rows n bo arr tx log builder msg fence first(f_equal Yx Eq)(f_equal memaddrs Eq)(f_equal be Eq)Tbl).
- exact(Yca x y bs tx msg fence first ca(Ya0 x y _ _ _ _ _ Eq)K).
Qed.
Definition YghY(h:S)second(en:S)ca o(last t:S) (r:option(result 64)):Prop:=exists after ev rec sender sp fp m fin,Yj fin=Yj last/\ Yj t=Yj fin/\ ((exists v w,o=Some(panSem.Return v) /\r=Some(panSem.Return w)) \/exists ex,o=Some(Exception(strlit "EvmErr")ex) /\r=o) /\ reached(creation_body second)h(nonce_tail false)after/\ reached(nonce_tail false)after(Yh guestFn_start_child)en/\ YrA o/\evaluate(Yh guestFn_start_child,en)=(o,fin) /\ Ya en(strlit "cm")m/\Ya en(strlit "kind")(n2w 2) /\ Ya en(strlit "contract_address")ca/\Ya en(strlit "child_mark")sp/\ Ya en(strlit "child_mem_mark")fp/\Ya en(strlit "out_start")(n2w 0) /\ Ya en(strlit "out_size")(n2w 0) /\Yiz en YfL/\ scratchStart<=w2n fp/\w2n fp<=w2n m/\w2n m+176<=w2n sp/\w2n sp<=w2n ev/\ globals en=globals after|+ (strlit "scratch_ptr",ValWord m) /\ Yl en m 16=panSem.Word sender/\Yl en m 32=panSem.Word ca/\ Yl en m 152=Yl after ev 168/\Yl en m 160=Yl after ev 176/\ (forall a,w2n a<w2n fp \/w2n sp<=w2n a ->memory en a=memory after a) /\ YH ev/\w2n rec+104<=w2n ev/\YaE after ev rec/\ Ybu after bs pl rows n bo arr tx log builder msg fence first/\ Ycv bs sender/\Yci en bs tx msg fence first ca/\ ~Ycv bs ca/\ FLOOKUP(globals after)(strlit "scratch_ptr")=Some(ValWord sp) /\ FLOOKUP(globals after)(strlit "frame_mem_ptr")=Some(ValWord fp) /\ Ygh5 bs tx msg fence first after ev rec.
Theorem YghZ input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygga s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca c endmark e f z last o,YghY h second en ca o last t r/\Y7k en z/\Y2W en c/\reached(creation_body second)h(Yh guestFn_start_child)en/\ reached Yz d(Yh guestFn_mark_account_created)c/\ mapped c/\Tables c/\Key c ca/\YKT en c bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory c a=memory en a) /\ (forall a,YD msg 176 a ->memory c a=memory en a) /\ YghV en ca(Yh guestFn_mark_account_created)c endmark/\ Yj e=Yj endmark/\YghV en ca(Yh guestFn_increment_nonce)e f/\ Yj z=Yj f/\reached(Yh guestFn_start_child)en YWX z/\ YrA o/\evaluate(YWX,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(YghB s bs pl rows n bo arr tx log buf address msg fence first lo h t second r M Loss)as(x&ev&rec&ca&sender&sp&fp&m&en&fin&o&Facts).
pose proof Facts as(_&_&At&Next&Flow&Run&Cm&Kind&_&_&_&_&_&_&Low&_&_&_&Gl&_&Cell&_&_&Outside&_&_&_&T&_&K&_).
pose proof(YghC x en _ _ bs pl rows n bo arr tx log builder msg fence first m fp sp Next T Gl Low Outside)as Te.
pose proof(reached_trans _ _ _ _ _ _ At Next)as Reach.
pose proof(reached_trans _ _ _ _ _ _ Path Reach)as Dispatch.
pose proof(path_mapped _ _ _ _ M Reach)as Me.
destruct(YghW en fin m ca o(proj1 Me)Cm Kind Cell Flow Run)as(z&last&Loc& (a&b&c&v&e&f&A& (Del&_&ret&Done) &B&Mark&E&Inc&F) &Guard&Rest&Exit).
destruct(YghX en a ca A Te K)as(Ta&Ka).
destruct(Ygh0 input ctxt s0 k d s a b bs pl rows n bo arr tx log buf address msg fence first lo kb ca ret D Site(reached_trans _ _ _ _ _ _ Dispatch Del)Eq Layout(path_mapped _ _ _ _ Me Del)Ta Ka SK Before After Done)as(Tb&Kb&Step&High&Msg).
destruct(YghX b c ca B Tb Kb)as(Tc&Kc).
exists en,ca,c,v,e,f,z,last,o.
split;[exists x,ev,rec,sender,sp,fp,m,fin;exact(conj Exit Facts)|].
split;[exact Loc|].
split.
{ intros k0 Mem;rewrite(f_equal globals B:globals c=globals b),<-(f_equal globals A:globals a=globals en).
exact(Yggo a b guestFn_destroy_storage ret(proj1(path_mapped _ _ _ _ Me Del)) (or_introl eq_refl)Done k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Dispatch(proj1 Mark))(conj(path_mapped _ _ _ _ Me(proj1 Mark)) (conj Tc(conj Kc(conj _(conj _(conj _(conj Mark(conj E(conj Inc(conj F(conj Guard(conj Flow Rest)))))))))))))).
- refine(YAB en a c _ _ _ _ _ _(YAB a b c _ _ _ _ _ Step _)).
+exact(Yrx en a _ _ _ _ _(f_equal Yx A)(f_equal memaddrs A)(f_equal be A)).
+exact(Yrx b c _ _ _ _ _(f_equal Yx B)(f_equal memaddrs B)(f_equal be B)).
- intros q H;rewrite(f_equal memory B:memory c=memory b),High by exact H;now rewrite(f_equal memory A:memory a=memory en).
- intros q H;rewrite(f_equal memory B:memory c=memory b),Msg by exact H;now rewrite(f_equal memory A:memory a=memory en).
Qed.
End Entry.
End Qbfv.
Module Qbfw.
Import Base.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QeO QaD QaB QfZ QbZ Qbfc QZn QZ QT QU QQ Qab Qaj QkM QDU Qau Qc5 Qat QaT Qae QbE Qa0 QcU QaA Qad.
Open Scope N_scope.
Local Abbreviation body:=(Yh guestFn_mark_account_created).
Local Definition created_row:=Build_record_table 56 20 24 8.
Local Definition created_mark:=Yep 56 "addr".
Local Definition marked_return:prog 64:=panLang.Return(Const(n2w 0)).
Local Example created_mark_shape:body=Seq created_mark marked_return.
Proof. reflexivity. Qed.
Theorem YQX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr ret:let R:=fun st=>Ybu st bs pl rows n bo arr tx log builder msg fence first in mapped s ->R s ->Ya s(strlit "addr")addr ->Yci s bs tx msg fence first addr ->evaluate(body,s)=(Some(panSem.Return ret),t) ->R t/\Ycb s t bs tx msg fence first/\ (forall a,w2n Yy<=w2n a ->memory t a=memory s a) /\forall a,YD msg 176 a ->memory t a=memory s a.
Proof.
intros R Map Ready Addr Safe Run.
rewrite created_mark_shape in Run.
destruct(YaG created_mark marked_return s t ret eq_refl Run)as(mid&Mark&Tail).
change(evaluate(panLang.Return(Const(n2w 0)),mid)=(Some(panSem.Return ret),t))in Tail.
apply Yqg in Tail;subst t.
pose proof(proj1 Ready)as(hp&old&fresh&warm&Ptr&Align&Hi&BsTx&TxFence&Fence&Msg&First&Bs&Ts&BlockRows&TxRows&WarmRows&OriginalGroup&Distinct&Bounds).
assert(Member:List.In created_row tx_rows)by(cbn[created_row tx_rows List.In];tauto).
destruct(Ybv s tx _ fresh created_row TxRows Member)as(pre&stored&post&Rows& (Slot&_)).
destruct(proj2(proj2(proj2 Ready))created_row Member)as(h&row&Hp&Cell&Live).
change(Yn s hp)in Ptr.
unfold Yn in Ptr,Hp;rewrite Ptr in Hp;injection Hp as<-.
assert(Val:Yo stored=Yo row)by(pose proof(proj2 Slot)as Stored;change(Yl s tx 56=Word(Yo stored))in Stored;change(Yl s tx 56=Word(Yo row))in Cell;congruence).
rewrite Val in Slot.
destruct(Ymj s mid 56 "addr" tx(Yo row)addr(proj1 Map)Ts Slot Addr Mark)as(en&fin&value&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Map).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Ce:Yl en tx 56=Word(Yo row))by(change(Yl(Yj en)tx 56=Word(Yo row));rewrite Entry;exact Cell).
pose proof(Yd0 s en bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Entry)(f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Ready)as LiveE.
pose proof(Yh6 s en hp row(f_equal(@memory 64 F)Entry) (f_equal(@memaddrs 64 F)Entry)(f_equal(@be 64 F)Entry)Live)as RowE.
pose proof(YgUf en bs tx msg fence first addr created_row hp row(Yca s en bs tx msg fence first addr(Ya0 s en _ _ _ _ _ Entry)Safe)Member eq_refl Ce Pe(proj1 RowE))as Query.
destruct(Yggr en fin bs pl rows n bo arr tx log builder msg fence first hp created_row row addr(n2w 1)value LiveE Member ltac:(discriminate)Ce RowE Pe Align Hi Query Me T K V Body)as(Last&Frame).
split.
- exact(Yd0 fin(empty_locals mid)bs pl rows n bo arr tx log builder msg fence first(f_equal(@Yx F)Exit)(f_equal(@memaddrs 64 F)Exit)(f_equal(@be 64 F)Exit)Last).
- split.
+intros X RX.
pose proof(Ya0 s en bs tx msg fence first Entry X RX)as RE.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
set(O:=fun ptr len=>base ptr len \/X ptr len).
pose proof(Yi6 en bs tx msg fence first base X(proj1 LiveE)RE)as Group.
assert(BsR:O bs 80)by(left;left;left;left;split;reflexivity).
assert(TxR:O tx 72)by(left;left;right;split;reflexivity).
assert(MsgR:O fence(w2n first-w2n fence))by(left;right;split;reflexivity).
assert(Q:Yf1P en(Yo row)addr)by(exists hp,row;exact(conj Pe(conj eq_refl(conj RowE Query)))).
destruct(Yf1S en fin bs tx msg fence first created_row(Yo row)addr(n2w 1)value O BsR TxR MsgR Me Group Member Q Ce T K V Body)as(Post&_).
exact(Ya0 fin(empty_locals mid)bs tx msg fence first Exit X(Yen fin bs tx msg fence first O X(fun ptr len I=>or_intror I)Post)).
+split.
{ intros a High;change(memory(Yj mid)a=memory(Yj s)a).
rewrite Exit,<-Entry;exact(YOh en fin hp row addr(n2w 1)value(proj1 RowE)Pe Hi Me T K V Body a High). }
intros a Own.
assert(CellIn:YD fence(w2n first-w2n fence)a)by(unfold YD in*;lia).
change(memory(Yj mid)a=memory(Yj s)a).
rewrite Exit,<-Entry.
exact(Frame fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))CellIn).
Qed.
End Qbfw.
Module Qbfx.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbfY QXZ QfZ Qbfo Qyi QbfZ Qbfu QbZ QE5 Qas QT QaF QaE QQ Qba Qac QJ Qab QY QN Qau Qc5 QG Qbfw Qbfv QU QHY Qbfa.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import SourceSemantics Parameters.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Section Entry.
Context(s:S)(bs pl rows n bo arr tx log buf address msg fence first:word 64)(lo:N).
Local Abbreviation builder:=(BuilderKeyBuffer buf).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Key:=(fun(x:S)ca=>Yci x bs tx msg fence first ca).
Theorem Ygha input ctxt s0 k d kb h t second r:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start Yz d ->reached Yz d(creation_body second)h ->Yj d=Yj s ->storage_layout start s bs pl rows n bo arr tx log buf address msg fence first lo kb ->Yaj bs tx ->w2n bs+80<=w2n log ->w2n log+YP<=w2n tx ->mapped h ->Ygga s bs pl rows n bo arr tx log buf address msg fence first lo h t second r ->exists en ca e f z last o,YghY bs pl rows n bo arr tx log buf msg fence first h second en ca o last t r/\Y7k en z/\Y2W en e/\ reached(creation_body second)h(Yh guestFn_start_child)en/\ reached Yz d(Yh guestFn_increment_nonce)e/\ mapped e/\Tables e/\Key e ca/\Ycb en e bs tx msg fence first/\ (forall a,scratchStart<=w2n a ->memory e a=memory en a) /\ (forall a,YD msg 176 a ->memory e a=memory en a) /\ Ya e(strlit "addr")ca/\(exists ret,evaluate(Yh guestFn_increment_nonce,e)=(Some(panSem.Return ret),f)) /\ Yj z=Yj f/\reached(Yh guestFn_start_child)en YWX z/\ YrA o/\evaluate(YWX,z)=(o,last).
Proof.
intros D start Site Path Eq Layout SK Before After M Loss.
destruct(YghZ s bs pl rows n bo arr tx log buf address msg fence first lo input ctxt s0 k d kb h t second r D Site Path Eq Layout SK Before After M Loss)as(en&ca&c&v&e&f&z&last&o&Init&Loc&Keys&Reach&_&Mc&Tc&Kc&Step&High&Msg& (_&Addr&ret&Mark) &E& (Visit&Arg&Run) &F&Guard&Flow&Tail).
destruct(YQX c v bs pl rows n bo arr tx log builder msg fence first ca ret Mc Tc Addr Kc Mark)as(Tv&Keep&Hi&Words).
pose proof(Yca c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(YghX bs pl rows n bo arr tx log buf msg fence first v e ca E Tv Kv)as(Te&Ke).
pose proof(reached_trans _ _ _ _ _ _ Reach Visit)as ToNonce.
exists en,ca,e,f,z,last,o.
split;[exact Init|split;[exact Loc|]].
split.
{ intros k0 Mem;rewrite(f_equal globals E:globals e=globals v),<-(Keys k0 Mem).
exact(Yggo c v guestFn_mark_account_created ret(proj1 Mc) (or_intror(or_introl eq_refl))Mark k0 Mem). }
refine(conj Reach(conj(reached_trans _ _ _ _ _ _ Path ToNonce)(conj(path_mapped _ _ _ _ M ToNonce) (conj Te(conj Ke(conj _(conj _(conj _(conj Arg(conj Run(conj F(conj Guard(conj Flow Tail))))))))))))).
- intros X R;exact(Ya0 v e _ _ _ _ _ E X(Keep X(proj1(proj2 Step X R)))).
- intros q H;rewrite(f_equal memory E:memory e=memory v),Hi,High;[reflexivity|exact H|exact H].
- intros q H;rewrite(f_equal memory E:memory e=memory v),Words,Msg;assumption||reflexivity.
Qed.
End Entry.
End Qbfx.
