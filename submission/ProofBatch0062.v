From Candidate Require Import ProofBatch0000 ProofBatch0007 ProofBatch0012 ProofBatch0024 ProofBatch0001 ProofBatch0034 ProofBatch0023 ProofBatch0022 ProofBatch0038 ProofBatch0046 ProofBatch0039 ProofBatch0003 ProofBatch0047 ProofBatch0036 ProofBatch0021 ProofBatch0006 ProofBatch0035 ProofBatch0040 ProofBatch0002 ProofBatch0053 ProofBatch0054 ProofBatch0013 ProofBatch0056 ProofBatch0005 ProofBatch0009 ProofBatch0004 ProofBatch0010 ProofBatch0018 ProofBatch0011 ProofBatch0020 ProofBatch0058 ProofBatch0043 ProofBatch0055 ProofBatch0061 ProofBatch0028 ProofBatch0014 ProofBatch0026 ProofBatch0025 ProofBatch0041 ProofBatch0045 ProofBatch0037 ProofBatch0057 ProofBatch0049 ProofBatch0029 ProofBatch0032 ProofBatch0042 ProofBatch0050 ProofBatch0052 ProofBatch0051 ProofBatch0044 ProofBatch0008 ProofBatch0060.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.InitE Require Parameters SourceSemantics.
From InitE.Guest Require Ast.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.semantics.ffi Require ffi.
From Galette.HOL.src.list.src Require list.
Module Qaic.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qaf QbK QBb Qfp QZ QCX QaI QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao Qab QhK QSk Qa2.
Theorem YdZ7 input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start preparation s ->exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yj s rec 16=panSem.Word(n2w 0).
Proof.
intros D start Site.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yd7M start s C Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(YeQ input ctxt s0 k QG.entry_call YfJ op(strlit "cur_cont")D Open ltac:(cbn;auto))as(prev&Cur).
destruct(YeQ input ctxt s0 k QG.entry_call YfJ op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(Y5h op z parent prev(n2w 0)msg ret(YJ _ _ C _ _ Open)Ev Cur K Arg Run)as(child&rec&Ret&Active&Current&A&B&Kind&Payload).
exists rec;change(FLOOKUP(globals(Yl s))(strlit "cur_cont")=Some(ValWord rec) /\Yj(Yl s)rec 16=panSem.Word(n2w 0));rewrite End;exact(conj Current Kind).
Qed.
End Qaic.
Module Qaid.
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
Import QT QN QU Qa1 Qax QjF QbJ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT Qc1 QlW Qao Qa6.
Import MessageFields Qaa.
Import alignment.
Import QGW QQ QgE Qa2 Qc1.
Import QaeN QbI Q0W ProtectedGlobal Qbv Qas.
Import Parameters.
Theorem YdZ8 {F}(s t:state 64 F)parent kind msg ret:mapped s ->Y7 s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yq0 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\YH child/\Yj t child 32=panSem.Word(n2w 0) /\Yad t child.
Proof.
intros Map(h&fp&sp& (Hp&Fp&Sp) &_&_&Floor&Order&Roof&_)Ev Cont K Msg E.
destruct(YaXc s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YdGV entry u msg fp sp val Map eq_refl Fp Sp Floor Order Roof New)as(child& -> &Fr&Gap&B&L&Cap&Placed).
destruct(YcNJ entry u msg(ValWord child)Map eq_refl New)as(ch&Eq&Arena&_);injection Eq as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y0h _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a ->memory z a=memory u a)).
{ apply(Yawh v z child parent kind msg ret Cv Arena(YaXa _ _ _ _(Cont:Yq0 entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(Position&Keep).
assert(Gf:FLOOKUP(globals z)(strlit "frame_mem_ptr")=FLOOKUP(globals v)(strlit "frame_mem_ptr")).
{ refine(YbP _ _(YbL _ 4)YaMg _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child;split;[exact Result|split;[exact Global|split;[exact Fr|]]].
assert(Field:forall i,i<=40 ->memory z(child+n2w i)%w=memory u(child+n2w i)%w).
{ intros i Off;apply Keep;rewrite Yo by(pose proof(w2n_lt sp);lia);lia. }
split;[change(memory z(child+n2w 32)%w=panSem.Word(n2w 0));rewrite Field by lia;exact L|].
change(Yad z child);unfold Yad,Y8 in*.
destruct Placed as(f&Low&Floor' &Len&Fit);exists f;split;[rewrite Gf;exact Low|].
rewrite !Field by lia;auto.
Qed.
Theorem YdZ9 {F}(s t:state 64 F)parent kind msg ret:mapped s ->Y7 s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yq0 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\YH child/\Yad t child.
Proof.
intros M A E C K Msg Run;destruct(YdZ8 s t parent kind msg ret M A E C K Msg Run)as(child&R&Ev&Fr&_&Buf).
exists child;auto.
Qed.
End Qaid.
Module Qaie.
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
Import QT QN QjF QbJ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QrT QlW Qao Qa6.
Import MessageFields.
Import alignment.
Import QGW.
Import ProtectedGlobal.
Import Parameters.
Import QaeS.
Definition YdZA {F}(s:state 64 F)child:=exists cur gas,Yj s child 32=panSem.Word cur/\Yj s child 64=panSem.Word gas/\ w2n cur mod 32=0/\ YVs(w2n cur/32)+w2n gas<=200000000.
End Qaie.
Module Qaif.
Import Base Classical.
Import words alignment.
Import extra.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Parameters SourceSemantics.
Import Ast.
Import QG QT QN QJ Qac QQ Qah Qaw QbK Qai Qas QBb Qfp QXK Qjm QZ QCX QU Qaa QaI QbJ.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao QgE QaYd QaG Qab QhK Qjq Qcq Qbv QSk Qaic Qaie Qaid QXK Qjh Qg3 Qa3.
Theorem YdZB input ctxt s0 k s child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YC QG.entry_call start(lower+1) ->YB QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YE s child ->exists msg rec gas,memory s(msg+n2w 40)%w=panSem.Word gas/\Yj s child 112=panSem.Word msg/\YqA s child rec/\ Yj s child 32=panSem.Word(n2w 0) /\Yj s child 64=panSem.Word gas/\Yj s child 192=panSem.Word(n2w 0) /\ (w2n gas<=200000000<->YdZA s child) /\ exists n,YAa 1 s=Some n/\ w2n gas+1<=n<=w2n gas+2.
Proof.
intros D start U P At Time Active.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yab _ _ _ D).
destruct(Yd7M start s C At)as(en&z&msg&ret&Open&Msg&Kind&Arg&Run&End&Clock).
destruct(Ycuw start s lower M B U P At Time)as(m&Arg' &Ext);unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(YWU en z _ Run)as Tick.
destruct(Y5L start en(lower+1)M B U P Open ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Y8(memory en)msg 120);pose proof(Ybs en msg 120)as L;destruct(Yj en msg 40)as[g]eqn:G;destruct(Yj en msg 48)as[bank]eqn:Bank.
pose proof(YHr en z parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Len.
destruct(YVa en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Len G Bank Run)as(f&_&Ret&Ef&_&Field&Gas&_).
pose proof(YeQ input ctxt s0 k QG.entry_call YfJ en(strlit "evm_empty")D Open ltac:(cbn;auto))as Empty.
destruct(YWT en z parent(n2w 0)msg hp fp sp ret Me Empty(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Len Ev Cur Kind Msg Run)as(_&Keep&_).
unfold YE in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ef in Active;injection Active as Align;subst f.
destruct(Yayl en z parent(n2w 0)msg fp sp len g bank ret Me Empty Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Len G Bank Run)as(ch&Rc&_&_&_&Spill).
rewrite Ret in Rc;injection Rc as<-.
assert(Arena:Y7 en)by(exists hp,fp,sp;repeat split;assumption).
destruct(YdZ8 en z parent(n2w 0)msg ret Me Arena Ev Cur Kind Msg Run)as(ch&Rc&_&_&Zero&_);rewrite Ret in Rc;injection Rc as<-.
pose proof(f_equal(@memory _ _)End)as Mem;change(memory s=memory z)in Mem.
assert(Cells:Yj s child 32=panSem.Word(n2w 0) /\Yj s child 64=panSem.Word g/\Yj s child 192=panSem.Word(n2w 0)).
{ unfold Yj in*;rewrite Mem;auto. }
destruct(YdZ7 input ctxt s0 k s D At)as(rec&Cr&Tag).
assert(HG:globals s=globals z)by exact(f_equal(@globals _ _)End).
assert(E:YE s child)by(unfold YE;now rewrite HG).
exists msg,rec,g;split;[rewrite Mem,Keep;[exact G|rewrite Yo by lia;lia]|split;[unfold Yj in*;now rewrite Mem|split;[exact(conj E(conj Cr Tag))|]]].
destruct Cells as(Z&R&S);split;[exact Z|split;[exact R|split;[exact S|split]]].
- split;[intro Cap;exists(n2w 0),g;exact(conj Z(conj R(conj eq_refl Cap)))|].
intros(cur&fuel&Hz&Hg&_&Cap);rewrite Z in Hz;rewrite R in Hg;injection Hz as<-;injection Hg as<-;exact Cap.
- assert(Ch:spill_chain s child rec[(child,rec)])by(now constructor).
exists(YgY s[(child,rec)]);split.
+unfold YAa,YcBa;unfold YE in E;rewrite E,Cr;cbn[ValWord];rewrite(YcBc _ _ _ _ Ch 1 ltac:(reflexivity));cbn[option_map];now rewrite YcBg.
+change(w2n g+1<=Ybk s child 64+Ybk s child 192+1+Ygn s child rec+0<=w2n g+2).
unfold Ybk;rewrite R,S;change(w2n(n2w 0:word 64))with 0;unfold Ygn;destruct(_&&_)%bool;lia.
Qed.
End Qaif.
Module QXw.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIH QJd Qbg QaI.
Definition YdZC(p:prog 64):=match p with If _(DecCall _ _ f[]_)_=>bool_decide(f=strlit "state_snapshot")|_=>false end.
Definition YB6:=map strlit["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"].
Definition Y3Q:=outside_names(map strlit["process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YB6).
Definition YdZD p:=negb(separated YdZC Y3Q p).
Lemma YdZE {F} mark p(sys s t:state 64 F):forallb(YaG mark Y3Q)(functions guestAst)=true ->forallb(YaG(fun q=>negb(separated mark Y3Q q))(outside_names YB6))(functions guestAst)=true ->excludes_site(fun q=>negb(separated mark Y3Q q))(outside_names YB6)(Yh guestFn_process_unchecked_system_transaction)=true ->mark p=true ->code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->reached(Yh guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_unchecked_system_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark Y3Q q=true).
{ intros q u At;pose proof(YaS(fun q=>negb(separated mark Y3Q q)) (outside_names YB6)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark Y3Q p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdYv mark Y3Q Closed root sys p s(YVr mark Y3Q Closed root sys p s C Safe A Live)Hit C p t(YVr mark Y3Q Closed root sys p t C Safe B Live)Hit)).
Qed.
Example preparation_unique_tables:forallb(YaG YdZC Y3Q)(functions guestAst)=true/\ forallb(YaG YdZD(outside_names YB6))(functions guestAst)=true/\ excludes_site YdZD(outside_names YB6)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YOO {F}(sys s t:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys preparation s ->reached(Yh guestFn_process_unchecked_system_transaction)sys preparation t ->s=t.
Proof. destruct preparation_unique_tables as(A&B&C);exact(YdZE YdZC preparation sys s t A B C eq_refl). Qed.
Import QhK.
Example prepared_unique_tables:forallb(YaG YbMy Y3Q)(functions guestAst)=true/\ forallb(YaG(fun q=>negb(separated YbMy Y3Q q))(outside_names YB6))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated YbMy Y3Q q))(outside_names YB6)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YdZF {F}(sys s t:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared t ->s=t.
Proof. destruct prepared_unique_tables as(A&B&C);exact(YdZE YbMy prepared sys s t A B C eq_refl). Qed.
End QXw.
Module Qaig.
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
Import QyQ.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaI Qaf.
Import SourceSemantics.
Import QbD QhK Qdu Qbf QcY Qao Qcc Qaa.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QaG Qkk QaMx.
Import asm.
Import panLang.
Import Q12 QacG Qao QQ Qkk.
Import Qhk Qacl.
Definition YYU j:=j<=272/\ ~List.In j[48;56;80].
Lemma YdZG child msg j:Yd4 child ->YH child ->w2n msg+176<=scratchStart ->YYU j -> (forall i,List.In i[104;112;120;168] ->(child+n2w j)%w<>(msg+n2w i)%w) /\ (forall i,List.In i[48;56;80] ->(child+n2w j)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size(Fit&Free);split;intros i In Eq;apply(f_equal w2n)in Eq.
- assert(I:i<=168)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite !Yo in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in*;lia);pose proof(proj1 Fr);lia.
- assert(I:i<=80)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite !Yo in Eq by(pose proof(proj1 Cells);lia);apply Free;replace j with i by lia;exact In.
Qed.
Lemma YdZH {F}(en:state 64 F)child msg j:mapped en ->YE en child ->Yd4 child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->YYU j ->forall initial p,Y25 p=true ->forall s r t,reached YaL en p s ->Ynj(child+n2w j)%w initial s ->evaluate(p,s)=(r,t) ->Ynj(child+n2w j)%w initial t.
Proof.
intros M Ev Cells Fr Link Size Slot initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(YxQ _ _ _ _(YdA _(@YhD _)p Pure s t r(YJ _ _(proj1 M)_ _ At)Run)Before).
- destruct p;try discriminate Direct;destruct(YdZG child msg j Cells Fr Size Slot)as(Msg&Frame).
unfold Ynj in*;rewrite(Yd7p en s t child msg(child+n2w j)%w _ _ r M Ev Cells Link(fun i I _=>Msg i I)Frame At Direct Run);exact Before.
Qed.
Lemma YdZI {F}(en s t:state 64 F)child msg rv j:mapped en ->YE en child ->Yd4 child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->YYU j ->YgA en(child+n2w j)%w ->reached YaL en YfZ s ->evaluate(YfZ,s)=(Some(panSem.Return rv),t) ->Yj t child j=Yj s child j.
Proof.
intros M Ev Cells Fr Link Size Slot Order At Run.
assert(Kept:Yea YaL en(Ynj(child+n2w j)%w(Yj s child j))YfZ).
{ refine(Yzj _ _ _(YxQ _ _)Y25 _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(YdZH en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(YbqQ en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma YdZJ {F}(en s t:state 64 F)child msg j:mapped en ->YE en child ->Yd4 child ->YH child ->Yj en child 112=Word msg ->w2n msg+176<=scratchStart ->YYU j ->reached YaL en Yo6 s ->evaluate(Yo6,s)=(None,t) ->Yj t child j=Yj s child j.
Proof.
intros M Ev Cells Fr Link Size Slot At Run.
assert(Kept:Yea YaL en(Ynj(child+n2w j)%w(Yj s child j))Yo6).
{ refine(Yzj _ _ _(YxQ _ _)Y25 _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(YdZH en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End Qaig.
Module Qaih.
Import QP2 QaC QaW Qai Qaa.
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
Import QQ QY Qgj QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaK Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac QgU Qan QbX Qab Qau Qfq Qa7 Qar.
Import alignment.
Import alignment.
Import Qa9 QbS Qha Qhk Qaa Qbn QlZ QacL QacO QacR Qcc Qao Q12 QNC Qaci Qkk QP2 Qacn Qaco QUq QZf Qbb Qaig.
Theorem YdZK input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->reached YaL en YfI gate ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->Yc7 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->List.In j[8;16;232] ->YgA en(child+n2w j)%w ->Ydq gate child msg ->evaluate(YfI,gate)=(Some(panSem.Return rv),ended) -> (Yj ended msg 136=Yj gate msg 136/\Yj ended child j=Yj gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:YYU j/\ j<>64/\ j<>184)by(destruct J as[<-|[<-|[<-|[]]]];unfold YYU;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YTS start en u ended lower child msg rv a M(Yab _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yo by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Ylg en msg x/\Ylg en msg y).
{ split;[left;unfold YA;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaL en YfZ u ->evaluate(YfZ,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZI en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YIm gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfI gate YfZ end_arm/\evaluate(YfZ,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yai base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMg gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycm copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd7v copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsO key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd7x input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yo in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdZJ en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Ylg en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YIp owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YTV en msg a O)))).
change(memory(Yl end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qaih.
Module Qaii.
Import QaC Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaK Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QgU Qan Qag QbX Qab Qau Qfq Qa7 Qct Qar.
Import alignment.
Import QbA QcQ.
Import alignment.
Import Qa9 Qha Qhk Qaa QlZ Qcc Qao QkV Q5R QZf Q7l QNP QDf QNC Qcl QEj Qoo Qkk Qaih.
Theorem YdZL input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->List.In j[8;16;232] ->YgA en(child+n2w j)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->Yj ended child j=Yj en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd7c input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaL en YfI gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ exact(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split;[rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(YdZK input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(Yj(Yl ended)child j=Yj en child j);rewrite Final,Exit,Z;change(Yj z child j=Yj en child j).
rewrite Held;unfold Yj;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[]]]];lia);rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qaii.
Module Qaij.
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
Import QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import Qa2 ProtectedGlobal.
Import Qab Qao.
Local Opaque guestAst Yi evaluate.
Import ProtectedGlobal.
Import Parameters.
Import QaI QaN.
Import QYK QYq QcP Qdj ProtectedGlobal QhF.
Lemma YdZM {F}(en z:state 64 F)v cap:code en=Yi ->Yek cap(globals en) ->evaluate(Ya0,en)=(Some(panSem.Return v),z) ->Yek cap(globals z).
Proof.
intros C Order Run.
assert(Marks:YbqB en cap 0)by(intros st sh tail R _;exact(YbqI en st cap _ C Order R eq_refl)).
exact(YbqE en cap 0 C Marks(Ya0,en)(reached_root _ _)depth_locally_safe _ _ Run Logic.I(N.le_0_l _)Order).
Qed.
Example depth_keeps_frame_floor:call_global_check(strlit "frame_mem_ptr")(enabled(YGl(strlit "frame_mem_ptr")))Ya0=true.
Proof. vm_compute;reflexivity. Qed.
End Qaij.
Module Qaik.
Import Qat QP2 QaC Qai.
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
Import QQ QY Qgj QgK QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac QgU Qan Qgb Qag QbX Qab Qau Qce Qfq Qa7 Qct Qar.
Import alignment.
Import QbC.
Import alignment.
Import QC7 Qa9 QQb Qce QA5 Qbl Qdi QZf QP2 QacU Qhk QHY QaiX Qacg QbC.
Theorem YdZN input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaV ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ya sys(strlit "target")target ->96<=w2n target ->w2n target+24<=w2n bs ->memory ef target=memory ex target.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Target Low High.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7I _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaV mark bs tx msg fence first owns)by(change(YaV(Yl mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd3Q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Obs:YIp owns target).
{ left;exists(n2w 88),(w2n bs+80-88);split;[apply Cover;left;left;unfold Ybz;right;right;right;right;right;auto|unfold YA;change(w2n(n2w 88:word 64))with 88;lia]. }
assert(Rpair:YaV result bs tx msg fence first owns/\memory result target=memory after target).
{ destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|change(memory(Yl result)target=memory after target);now rewrite Hit].
change(YaV(Yl result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaV m bs tx msg fence first owns)by(change(YaV(Yl m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
destruct(Yd3Q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yd7G input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb).
split;[change(YaV(Yl result)bs tx msg fence first owns);rewrite Final;exact End|].
change(memory(Yl result)target=memory after target);rewrite Final;change(memory last target=memory after target).
pose proof(reached_trans _ _ _ _ _ _ Site Where)as ReadAt.
rewrite(YdZ0 input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder target v D Sys ReadAt U P(Yo9 z bs pl rows n bo arr tx log builder msg fence first owns Cover G3)Floor K3 Low ltac:(lia)Read Time Target),(Wz target Obs).
change(memory(Yl m)target=memory after target);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YZX start lookup next M(Yab _ _ _ D)Root Hn)as An.
destruct(YmX input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaV lookup bs tx msg fence first owns).
{ apply(YIw result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
change(memory(Yl ef)target=memory ex target);rewrite Exit;change(memory codefin target=memory ex target).
rewrite(YdZ2 lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M Root) (Yo9 lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code ltac:(lia)ltac:(lia)).
pose proof Gr as(h2&_o&_f&_w&H2&_&_&Bf&Tf&Mf&Mt&End&_);unfold Yn in H,H2;rewrite H in H2;injection H2 as<-.
rewrite(Old target ltac:(lia)),Wr,(Wa target Obs);change(memory(Yl mark)target=memory ex target);now rewrite Entry.
Qed.
End Qaik.
Module Qail.
Import QaC Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaK Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac QgU Qan Qag QbX Qab Qau Qfq Qa7 Qct Qar.
Import alignment.
Import QbA QcQ.
Import alignment.
Import Qa9 Qha Qhk Qaa QlZ Qcc Qao QkV Q5R QZf Q7l QNP QDf QNC Qcl QEj Qoo Qkk Qack Qaik.
Theorem YdZO input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first operand:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd4 child ->YH child ->Yao en child 112 msg ->Ydq en child msg ->Ygk en msg bs ->Yc7 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgA en(child+n2w 168)%w ->YgA en(child+n2w 112)%w ->evaluate(YaL,en)=(YdK false rv,ended) ->Ya sys(strlit "target")operand ->Yj en msg 104=panSem.Word operand ->Yj ended msg 168=panSem.Word(n2w 1) \/memory ended operand=memory en operand.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run Targ Op.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFg false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFI en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_&Field104&_);rewrite Field104 in Op;injection Op as<-;rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHn),site)=(YdK false rv,last))in Eval.
destruct(YFJ false YaL en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yin(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc7 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcJ ptr 20 a ->exists b len,base b len/\YA b len a).
{ intros a Owned;destruct(Yyk bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd7c input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
pose proof(YdZN input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Targ ltac:(unfold sourceBase in Low;lia)High)as Hold.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaL en YfI gate/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ assert(Both:exists gate z,reached YaL en YfI gate/\Ya gate(strlit "msg")msg/\Yl gate=Yl post/\evaluate(YfI,gate)=(YdK false rv,z) /\Yl end_post=Yl z).
{ exact(YK1 _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc7 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc7(Yl gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Ylg en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydq gate child msg).
{ exists tab;split;[rewrite(proj2(Yaj _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yj;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yd7o input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yj(Yl ended)msg 168=panSem.Word(n2w 1) \/memory(Yl ended)ptr=memory en ptr);rewrite Final,Exit,Z.
- left;exact Disabled.
- right;change(memory z ptr=memory en ptr);rewrite Same.
+change(memory(Yl gate)ptr=memory en ptr);rewrite Gp,FramePost;change(memory ef ptr=memory en ptr);rewrite Hold;change(memory(Yl ex)ptr=memory en ptr);now rewrite Frame,Eq.
+pose proof G as(hp0&o&f&w&_&_&Hi&Bf0&Tf0&Mf0&Top0&Hf&_);change(w2n Yy)with scratchStart in Hi;lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yo in V by(pose proof(w2n_lt hp);lia);lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yo in V by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qail.
Module Qaim.
Import Qbs QaI.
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
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import QbJ Qfp Qfx.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yj t child 112=Word msg/\Yj t msg 136=Word(n2w 0) /\(Yj t msg 168=Word(n2w 1) \/Yj t msg 104=Yj s msg 24).
Import ProtectedGlobal.
End Qaim.
Module Qain.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ Qof QUp QZ QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0 Qad Qaa.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT QaK Qaa.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Qbl Qad QqB Qbb QaK Qjo.
Import QY5 QaT QiN.
Definition warm_mark_args:list(exp 64):=[YgT 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qha Qa7 Q5V Qao.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yd6R fee,s)=(None,t) ->locals t=locals s/\globals t=globals s/\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(Ydi s t None _ _ Charge)as(pc&l&sh&rv&done_& (vals&_&L&_) &Call&Fr&Names).
assert(Fee:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YIX(set_locals l(dec_clock s))done_ child rv Ev Call)as(G&Word).
split;[exact Names|split;[change(globals(Yl t)=globals s);now rewrite Fr|intros a A B;change(memory(Yl t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Import QcI Qi5 QadA Qfj Qbi Qbv.
Lemma YdZP {F}(s t:state 64 F)child fee floor a b tab:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yfp s floor child a b ->evaluate(Yd6R fee,s)=(None,t) ->Yfp t floor child a b/\locals t=locals s/\globals t=globals s/\Yao t child 168 tab.
Proof.
intros M Fr Ev(D&Cell) (Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)E.
destruct(returning_delegation_fee s t child fee M Ev E)as(Names&Gl&W).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite Yo by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Keep:forall i,i=168 \/i=176 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia. }
assert(Row:forall r,YaR s floor r ->YaR t floor r).
{ intros r R;apply(YeM s t floor r R Dom Byte).
pose proof(YdAy s floor r R)as((Base&Width&Wide&Rep) &_).
intros base len addr Seg(Lo&Hi);pose proof(YcF s Yy _ _ _ _ Rep Base Wide base len Seg)as(_&_&End).
pose proof(proj1 Fr)as Bound;change(w2n Yy<=w2n child)in Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia. }
split;[|split;[exact Names|split;[exact Gl|split;[now rewrite Dom|unfold Yj;rewrite Keep by auto;exact Cell]]]].
unfold Yfp,Y8 in*;rewrite !Keep by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Row a Ra)(conj(Row b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qain.
Module Qaio.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab QqB Qbb.
Import QaT QiN.
Definition warm_mark_args:list(exp 64):=[YgT 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qha Qa7 Q5V QacH Qain Qao.
End Qaio.
Module Q5A.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qi5 Qao Qaa Qbv QcI Qfj Qbi Qa7.
Open Scope N_scope.
Lemma YdZQ {F}(s t:state 64 F)hp child a b:Yfp s hp child a b ->YH child ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) -> (forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) ->Yfp t hp child a b.
Proof.
intros(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)(Low&End&_)Dom Byte Old High.
assert(P:forall r,YaR s hp r ->YaR t hp r).
{ intros r R;apply(YeM s t hp r R Dom Byte).
pose proof R as((Base&Width&Wide&Rep) &_);intros base len addr Seg(Lo&Hi).
pose proof(YcF s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound);apply Old;lia. }
assert(C:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply High;change(w2n child+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yfp;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra)(conj(P b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Q5A.
Module Qaip.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qof QUp QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0 Qad Qaa.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import FrameIterationWork Qfx Qab.
Import QaT Qaa.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab QEv Qad QqB Qbb Qac3 QzU.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F)k sh f args q err:code s=Yi ->@YbNh F f ->reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\Yl t=Yl last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(Yd67 _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&Site&End&Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(YBo _ _ _ _ _ _ _ _ _ R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&_&Site&End& ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Import Qi5 Qao Qbv QacB Q5A Qb1.
Lemma YdZR {F}(s t:state 64 F)floor hp stop child a b:Yfp s floor child a b ->w2n floor<=w2n hp ->YH child ->w2n hp+20<=w2n Yy ->Yd6Z s t hp stop ->memaddrs t=memaddrs s ->be t=be s ->Yfp t floor child a b.
Proof.
intros Rows Older Fr Room(_&_&W)Dom Byte.
apply(YdZQ s t floor child a b Rows Fr Dom Byte).
- intros addr Low;apply W;left;lia.
- intros addr High;apply W;right;change(w2n hp+20<=scratchStart)in Room;lia.
Qed.
Lemma YdZS {F}(s t:state 64 F)msg child hp stop:Ybi s child msg ->YH child ->w2n msg+176<=w2n hp ->w2n hp+20<=w2n Yy ->Yd6Z s t hp stop ->Ybi t child msg.
Proof.
intros(A&B)(Low&End&_)Msg Room(_&_&W);change(w2n child+280<=2965299200)in End;change(w2n hp+20<=scratchStart)in Room.
assert(C:forall i,i<=176 ->Y8(memory t)child i=Y8(memory s)child i).
{ intros i I;unfold Y8;f_equal;apply W;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;f_equal;apply W;left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
unfold Ybi;rewrite !C,!M by lia;exact(conj A B).
Qed.
End Qaip.
Module Qaiq.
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
Import QyQ.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import Qa2 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaI Qaf QG.
Import SourceSemantics.
Import QbD Qaq QhK Qac Qdu Qbf QcY Qao Qcc Qaa.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import QY.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP Qkk QaMx Qac6.
Import asm.
Import panLang.
Import Q12 Qdi Qa2 Qac Qao QacP QaEo QaAL QlN Qai QQ Qa5s Qkk QaW.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YfZ s ->lower<=clock(snd(evaluate(YfZ,s))) ->w2n addr<scratchStart ->forall initial site args,YN site(strlit "compute_jumpdests")args ->YcQ YfZ s(Ynj addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaP _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(Yd70 start u site args lower M B U P Here Site ltac:(lia))as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mu)in Look.
exfalso;exact(YnQ 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(YbUx u t args b ls rt v Mu Enter Run)as(len& -> &Len&Fit).
destruct(Y2Y(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)as(bm&_&Lo&_&_&Keep);unfold Ynj in*;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)YfZ)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QpD Qaig QaL Qi5 Qb1.
Theorem YdZT {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv pl rows n bo arr log builder floor a b:mapped start ->base_addr start=n2w sourceBase ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->reached QG.entry_call start YaL en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->reached YaL en YfZ s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(YfZ,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfp s floor child a b ->Ybi s child msg -> (forall f,f=168 \/f=176 ->YgA en(child+n2w f)%w) ->exists hp,Yfp t hp child a b/\Ybi t child msg.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Rt R L Order.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof G as(hp&_&_&_&Ptr&_&Hi&_&_&_&Top&First&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp;apply(YdBC s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yea YfZ s(Ynj addr(memory s addr))YfZ).
{ refine(Yzj _ _ _(YxQ addr(memory s addr))Y25 _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y25 in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YxQ _ _ _ _(YdA _(@YhD _)p Pure u z o(YJ _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold Ynj in*;rewrite(Yd6M en u z child msg addr _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower addr M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
- intros j J;apply(YdZI en s t child msg rv j Me Ev Cells Fr Link);try assumption.
+change(w2n hp<=scratchStart)in Hi;lia.
+split;[lia|cbn;lia].
+exact(Order j J).
Qed.
End Qaiq.
Module Qair.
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
Import QyQ.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import Qa2 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaI Qaf.
Import SourceSemantics.
Import QbD QhK Qdu Qbf QcY Qao Qcc Qaa.
Import asm.
Import panLang.
Import Qhk.
Import Parameters.
Import SourceSemantics Parameters.
Import QFK Qxe QWs QaP QaMx Qac6.
Import asm.
Import panLang.
Import Q12 QacG Qdi Qa2 Qao.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd4 ev ->Yj en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->Yea YaL en(Ynj addr initial)Yo6.
Proof.
intros M Ev Cells V Away Below.
refine(Yzj _ _ _(YxQ addr initial)Y25 _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold Y25 in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(YxQ _ _ _ _(YdA _(@YhD _)p Pure s z o(YJ _ _(proj1 M)_ _ Visit)E)Val).
+destruct p;try discriminate Direct;unfold Ynj in*;rewrite(Yd6M en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)Yo6)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QpD Qaig QaL Qi5 Qb1.
Theorem YdZU {F}(en s t:state 64 F)child bs tx msg fence first owns pl rows n bo arr log builder floor a b:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd4 child ->YH child ->Yj en child 112=Word msg ->reached YaL en Yo6 s ->owns fence(w2n first-w2n fence) ->YaV s bs tx msg fence first owns ->evaluate(Yo6,s)=(None,t) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfp s floor child a b ->Ybi s child msg ->exists hp,Yfp t hp child a b/\Ybi t child msg.
Proof.
intros M Ev Cells Fr Link At Reg G Run Rt R L.
pose proof G as(hp&_&_&_&Ptr&_&Hi&_&_&_&Top&First&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp;apply(YdBC s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg addr(memory s addr)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
- intros j J;apply(YdZJ en s t child msg j M Ev Cells Fr Link);try assumption.
+change(w2n hp<=scratchStart)in Hi;lia.
+split;[lia|cbn;lia].
Qed.
End Qair.
Module Qais.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ QU Qof QUp QZ QaP Qhi Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhl Qj0 Qad Qae.
Import SourceSemantics.
Import QBb QaI Qab Qao Qfp.
Local Opaque guestAst.
Import Qac.
Import FrameIterationWork Qfx Qab.
Import QaT QaK Qae.
Import alignment.
Import QTO Qf1.
Import lemmas.
Import asm.
Import panLang.
Import QbJ.
Local Opaque guestAst Yi evaluate.
Import QaN Qab Qxi QEv Qbl QaZ Qad Qae QqB Qbb Qac7 QaK.
Import QaT Qacm QP2 Qdi Qha Qa7 Qct Qar QC7 QacH Qac7 QY5 Qain Qi5 Qxm QcI Qao.
Theorem YdZV {F}(copied last:state 64 F)child tab key bs tx msg fence first owns floor hp account storage:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 tab ->Yj copied msg 152=Word tab ->YaV copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcJ key 20 a ->exists b len,owns b len/\YA b len a) ->Yfp copied floor child account storage ->w2n floor<=w2n key ->aligned 3 key ->Yn copied hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->evaluate(Yla,copied)=(None,last) ->exists warmed fin,reached Yla copied YjM warmed/\evaluate(YjM,warmed)=(None,fin) /\Yl last=Yl fin/\ Ya warmed(strlit "daddr")key/\YaV warmed bs tx msg fence first owns/\(exists stop target,w2n floor<=w2n stop/\Yfp warmed stop child target storage) /\forall a,YIp owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Rows Low Ak H Ah Lim FitHp Run;pose proof(reached_root Yla copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBo _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd6P c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YEY,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yao mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yj;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yj mid msg 152=Word tab)by(unfold Yj;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(Hm:Yn mid hp)by(unfold Yn;rewrite Gl;exact H).
assert(Rm:Yfp mid floor child account storage).
{ destruct Rows as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
unfold Yfp;rewrite Mem;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Yid copied mid floor account Mem Dom Byte Ra)(conj(Yid copied mid floor storage Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))). }
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaV mid bs tx msg fence first owns).
{ refine(YIw copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya1 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd6k mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
destruct(YdZP mid warmed child 100 floor account storage tab Mm Fr Em Sm Rm Branch)as(Rw&_).
split;[exists floor,account;exact(conj(N.le_refl _)Rw)|].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid a X Y),Mem.
- destruct(Ya1 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd6k mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd7u paid warmed child tab key bs tx msg fence first owns(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
destruct(YdZP mid paid child 3000 floor account storage tab Mm Fr Em Sm Rm Fee)as(Rp&_).
assert(Hp:Yn paid hp)by(unfold Yn;rewrite GpGl;exact Hm).
destruct(YdB6 paid warmed child tab key floor hp account storage(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Rp Fr Low Ak Hp Ah Lim FitHp Warm)as(_&stop&target&Span&Rw).
split;[exists stop,target;split;[lia|exact Rw]|].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End Qais.
Module Qait.
Import QP2 Qaa.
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
Import QaX Qad.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa QgU QbX Qab Qau Qfq Qa7 Qar.
Import alignment.
Import alignment.
Import Qdi QUq QP2 Qar Qao Qbv Qb1.
Lemma YdZW {F}(s t:state 64 F)bs tx msg fence first owns child:YaV s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->YH child -> (forall a,YIp owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a) ->Ybi s child msg ->Ybi t child msg/\ Y8(memory t)child 168=Y8(memory s)child 168.
Proof.
intros G Region Fr Keep(Ac&St).
pose proof G as(hp&old&fresh&warm&_&_&Lim&_&_&_&MsgEnd&First&_).
destruct Fr as(Scratch&End&_);change(w2n child+280<=2965299200)in End.
assert(C:forall off,off=168 \/off=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off O;unfold Y8;f_equal;apply Keep.
- right;change(w2n Yy)with scratchStart;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall off,off+8<=176 ->Y8(memory t)msg off=Y8(memory s)msg off).
{ intros off Small;unfold Y8;f_equal;apply Keep.
- assert(Ext:message_external_word msg(msg+n2w off)%w).
{ left;unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exact(proj1(message_external_region s bs tx msg fence first owns _ G Region Ext)).
- intro E;apply(f_equal w2n)in E;change(w2n Yy)with scratchStart in Lim;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in*;lia);lia.
- intro E;apply(f_equal w2n)in E;change(w2n Yy)with scratchStart in Lim;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in*;lia);lia. }
unfold Ybi;rewrite !C,!M by lia;auto.
Qed.
End Qait.
Module Q8w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QaK QU Qar QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QgS QaL Qha Qau Qa7 QxZ QYZ QcI QaC.
Theorem YdZX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key item hp:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let owns:=YS bs pl rows n bo arr tx log builder fence first in R s ->List.In row tx_rows ->Yao s tx(record_offset row)(Yq item) ->Yn s hp ->YaR s hp item ->YK8(Yq item)(array_order(table_arrays_at item))(Yc9(table_arrays_at item))key hp(Yav item) ->mapped s ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->R t/\ (exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\Yq target=Yq item/\Yav target=Yav item/\YaR t stop target) /\ forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YlX s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
destruct(YdEP en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiF s en hp item Entry Row)Pe Al Limit Rel Me T Key V Body)as(stop&target&Hp&Span&Addr&Size&Done&Tables' &Keep).
split;[eapply Ycr;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yn(Yl t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(YiF fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(Yl t)addr=memory(Yl s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End Q8w.
Module Qaiu.
Import Qde Qbk.
Import alignment.
Import Qay.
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
Import QaX Qae.
Import SourceSemantics.
Import Qbk QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa0 Qa7 Qar QbA Qde QaL QaC Qbi QhH Qay Qbb.
Lemma YdZY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n buf)52 ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yn;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(Yls s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
assert(Key:YS bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold YU in Away;apply W;lia.
Qed.
End Qaiu.
Module QtX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaK Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qa7 QcI Qfj Q8w.
Definition Yf5 {F}(s:state 64 F)(tx buf:word 64):=exists hp item,Yn s hp/\Yao s tx 40(Yq item) /\YaR s hp item/\ Yav item=52/\ w2n buf+59<=w2n(Yq item).
Lemma Yw0 {F}(s t:state 64 F)tx buf:Yf5 s tx buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->Yf5 t tx buf.
Proof.
intros(hp&item&Ptr& (D&G) &Row&Size&Older)Gl Dom Byte Mem;exists hp,item.
split;[unfold Yn;now rewrite Gl|split;[split;[now rewrite Dom|unfold Yj in*;now rewrite Mem]|]].
exact(conj(Yid s t _ _ Mem Dom Byte Row)(conj Size Older)).
Qed.
Lemma YdZZ {F}(s t:state 64 F)tx buf:Yf5 s tx buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n buf)52 ->Yf5 t tx buf.
Proof.
intros(hp&item&Ptr& (D&G) &Row&Size&Older)Floor Fit Gl Dom Byte W.
exists hp,item;split;[unfold Yn;now rewrite Gl|split].
- split;[now rewrite Dom|unfold Yj in*;rewrite W;[exact G|right;rewrite Yo by lia;lia]].
- split;[|exact(conj Size Older)].
apply(YeM s t hp item Row Dom Byte).
pose proof Row as((Base&Width&Stride&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_) &_).
destruct Layout as((F0&N0&O0) &K0&K1&_).
intros b n a[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]] [Low Top];apply W;right;unfold Yc9 in*;nia.
Qed.
End QtX.
Module QTY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau QbA Qbi Qa7 QcI QaC Q8w QtX QkU Qcv QrW QqV Qfj Qbh.
Theorem YdZa {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yf5 s tx buf ->Yn s hp ->Ybj s hp r ->Yau owns r ->(forall q,YaR s hp q ->Yao s tx 40(Yq q) ->Yau(YV q)r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yf5 t tx buf.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size&Low)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Yk7 s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YpM s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L&N&End).
rewrite(W tx 72 _ L N End(proj1(YfH _ _)Outside tx 72 O));[exact Cell|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size Low)];apply(Yrr t hp stop q(proj1 Span)).
apply(YeM s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcF s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfH _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YdZb {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf o row tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yf5 s tx buf ->List.In row(owner_rows o) ->record_key_size row=20 ->Yj s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yf5 t tx buf.
Proof.
intros Tables Cache Member Width Slot M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaU s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybo _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybo _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybo _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&target&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as ->.
assert(It:List.In target((old++fresh)++warm))by(rewrite ListEq;apply in_elt).
destruct(proj1 Group target It)as(Ready&Away).
apply(YdZa s t bs pl rows n bo arr tx log builder msg fence first buf hp target key value ret Tables Cache H Ready Away);try assumption.
intros q Row Qslot.
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh code_row Tx Mem)as(prefix&actual&suffix&Id& ((_&Cell) &Sz&_)).
assert(Iq:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Id;apply in_elt).
assert(Eq:q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Iq)));pose proof(proj2 Qslot)as S;change(Yj s tx 40=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Group target actual It Iq);intro Same.
pose proof(Ya8 s hp hp target actual Ready(proj1(proj1 Group actual Iq))Same)as ->.
change(Yav actual=52)in Sz;lia.
Qed.
End QTY.
Module QxN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qqa.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QgS QaL Qha Qau QbA Qa7 Q8w QtX Qbh QTY.
Lemma YjB {F}(s t:state 64 F)tx buf:Yl t=Yl s ->Yf5 s tx buf ->Yf5 t tx buf.
Proof.
intros E C;exact(Yw0 s t _ _ C(f_equal(@globals 64 F)E) (f_equal(@memaddrs 64 F)E) (f_equal(@be 64 F)E) (f_equal(@memory 64 F)E)).
Qed.
Theorem Y4J {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yf5 s tx buf ->List.In row tx_rows ->record_key_size row=20 ->mapped s ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->Yf5 t tx buf.
Proof.
intros G C Member Width M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t(record_offset row)name tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(YjB fin t _ _ Exit).
exact(YdZb en fin bs pl rows n bo arr tx log builder msg fence first buf transaction_fields row _ key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YjB s en _ _ Entry C)Member Width SlotE Me T K V Body).
Qed.
Import Qbk Qqa.
Theorem YdZc {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yf5 s tx buf ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Yf5 t tx buf.
Proof.
intros G C M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YpK s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Field:Yj en bs(record_offset row)=Word(Yq item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(YjB fin t _ _ Exit).
exact(YdZb en fin bs pl rows n bo arr tx log builder msg fence first buf block_fields row _ key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YjB s en _ _ Entry C)Member eq_refl Field Me T K V Body).
Qed.
End QxN.
Module QgN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qqa.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QgS QaL Qha Qau Qa7 QYZ QcI Q8w QtX QxN Qbk Qqa.
Definition YcM {F}(s:state 64 F)bs:=exists hp item,Yn s hp/\Yao s bs 72(Yq item) /\YaR s hp item/\Yav item=20.
Lemma YnZ {F}(s t:state 64 F)bs:Yl t=Yl s ->YcM s bs ->YcM t bs.
Proof.
intros E(hp&item&H&S&Row&Width);exists hp,item;split;[change(Yn(Yl t)hp);now rewrite E|].
split;[change(Yao(Yl t)bs 72(Yq item));now rewrite E|exact(conj(YiF s t _ _ E Row)Width)].
Qed.
Theorem Y9U {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->YcM s bs ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\YcM t bs.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size)High Fit M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YpK s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yq item))by(change(Yj(Yl en)bs 72=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YdEP en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaJ item hp key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiF s en hp item Entry Row)Pe Al Limit ltac:(right;rewrite Size;auto)Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
split;[eapply Ycr;[exact Exit|exact Rt]|].
apply(YnZ fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(Yl en)(bs+n2w 72)%w=Word(Yq item));rewrite Entry;exact Slot.
- unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QgN.
Module QTf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau Qa7 QcI Q8w QtX QxN.
Definition Y1x {F}(s:state 64 F)tx:=exists hp item,Yn s hp/\Yao s tx 8(Yq item) /\YaR s hp item/\Yav item=20.
Lemma Y4K {F}(s t:state 64 F)tx:Yl t=Yl s ->Y1x s tx ->Y1x t tx.
Proof.
intros E(hp&item&H&S&Row&Width);exists hp,item;split;[change(Yn(Yl t)hp);now rewrite E|].
split;[change(Yao(Yl t)tx 8(Yq item));now rewrite E|exact(conj(YiF s t _ _ E Row)Width)].
Qed.
Theorem YdZd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->Y1x s tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yd5 8 "addr",s)=(None,t) ->R t/\Y1x t tx.
Proof.
intros R Tables(hp&item&H&Slot&Row&Width)High Fit M Key Run.
destruct(YdZX s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key item hp Tables(or_introl eq_refl)Slot H Row ltac:(right;rewrite Width;auto)M Key Run)as(Rt& (stop&target&Hp&Span&Addr&Sz&Done) &Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YA;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
End QTf.
Module Qeq.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panSem.
Import QaC Qbk QZ QkU QTf QgN QaK Qbh Qab Qcv QaL Qar Qau QaT Qae QbA Qa0 Qfj QcI.
Open Scope N_scope.
Definition Yb1 {F}(s:state 64 F)bs tx:=Y1x s tx/\YcM s bs.
Lemma YdY {F}(s t:state 64 F)bs tx:Yl t=Yl s ->Yb1 s bs tx ->Yb1 t bs tx.
Proof. intros E(A&B);exact(conj(Y4K s t _ E A)(YnZ s t _ E B)). Qed.
Lemma YFt {F}(s t:state 64 F)bs tx:Yb1 s bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->Yb1 t bs tx.
Proof.
intros(A&B)G D End Mem.
assert(Carry:forall base off,(exists hp r,Yn s hp/\Yao s base off(Yq r) /\YaR s hp r/\Yav r=20) ->exists hp r,Yn t hp/\Yao t base off(Yq r) /\YaR t hp r/\Yav r=20).
{ intros base off(hp&r&H& (Dom&Cell) &Row&Size);exists hp,r;split;[unfold Yn;now rewrite G|].
split;[split;[now rewrite D|unfold Yj in*;now rewrite Mem]|exact(conj(Yid s t _ _ Mem D End Row)Size)]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Theorem YdZe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb1 s bs tx ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Yj t tx 8=Yj s tx 8 ->Yj t bs 72=Yj s bs 72 -> (forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yao s base off(Yq q) ->YaR s hp q ->Yau owns q ->forall b n a,YV q b n ->YA b n a ->memory t a=memory s a) ->Yb1 t bs tx.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (A&B)Ptr Next Grow Dom Byte TxC BsC Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Carry:forall base row rs items, (base=bs/\record_offset row=72 \/base=tx/\record_offset row=8) -> (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaU s base)rs items ->List.In row rs -> (exists h q,Yn s h/\Yao s base(record_offset row)(Yq q) /\YaR s h q/\Yav q=20) ->exists h q,Yn t h/\Yao t base(record_offset row)(Yq q) /\YaR t h q/\Yav q=20).
{ intros base row rs items Which Side Bind Member(hq&q&P&S&R&Width).
unfold Yn in P;rewrite Ptr in P;injection P as<-.
destruct(Ybo s base rs items row Bind Member)as(pre&actual&post&E& ((_&Fld) &_)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite E;apply in_elt).
destruct(proj1 Group actual I)as(Ra&Away).
assert(Eq:q=actual)by(apply(Ya8 s hp hp q actual(proj1 R)Ra);pose proof(proj2 S);congruence);subst actual.
exists stop,q;split;[exact Next|split].
- destruct S as(D&C);split;[now rewrite Dom|destruct Which as[(-> &Ofs)|(-> &Ofs)];rewrite Ofs in*;congruence].
- split;[apply(Yrr t hp stop q Grow);apply(YeM s t _ _ R Dom Byte);exact(Keep base _ q Which S R Away)|exact Width]. }
split.
- apply(Carry tx(Build_record_table 8 20 24 32)tx_rows fresh);[right;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact A].
- apply(Carry bs YaJ(block_rows++[YaJ])old);[left;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact B].
Qed.
End Qeq.
Module Q7n.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qbi Qa7 Q8w QtX Qfj Qbh QTY QkU.
Lemma YdZf {F}(s t:state 64 F)hp stop tx buf:Yf5 s tx buf ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yf5 t tx buf.
Proof.
intros(h&item&H& (D&G) &R&Width&Lo)Ptr New Grow End Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact G|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]].
- split;[|exact(conj Width Lo)];apply(Yrr t hp stop item Grow).
apply(YeM s t hp item R Dom Byte);intros b len a Seg[L E].
pose proof R as((Base&Wi&Stride&Rep) &_).
destruct(YcF s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Roof);apply Keep;lia.
Qed.
End Q7n.
Module Qaiv.
Import QP2 QaC QaW Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qac QgU Qan QbX Qab Qau Qfq Qa7 Qct Qar.
Import alignment.
Import QcQ.
Import alignment.
Import QjH Qdi QP2 Qkk Qhk Qar QZf Qb1 QzY Qi5 Qao Qbv QgS Qxm QadF QadG.
Lemma YdZg {F}(s t dispatch:state 64 F)child msg:YH child ->w2n msg+176<=dimword 64 -> (forall f,f=168 \/f=176 ->YgA dispatch(child+n2w f)%w) -> (forall addr,Ylg dispatch msg addr ->memory t addr=memory s addr) ->Ybi s child msg ->Ybi t child msg.
Proof.
intros(Low&End&_)Room Ord W(Ac&St);change(w2n child+280<=2965299200)in End.
assert(C:forall f,f=168 \/f=176 ->Y8(memory t)child f=Y8(memory s)child f).
{ intros f Fld;unfold Y8;f_equal;apply W;right;split;[rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia|exact(Ord _ Fld)]. }
assert(M:forall f,f+8<=176 ->Y8(memory t)msg f=Y8(memory s)msg f).
{ intros f Off;unfold Y8;f_equal;apply W;left;unfold YA;rewrite Yo by lia;lia. }
unfold Ybi;rewrite !C,!M by(auto||lia);auto.
Qed.
Theorem YdZh input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv child floor a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaL dispatch ->reached YaL dispatch block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->YaV st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcJ target 20 a ->exists b len,owns b len/\YA b len a) ->Yfp st floor child a b ->Ybi st child msg ->YH child ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->(forall f,f=168 \/f=176 ->YgA dispatch(child+n2w f)%w) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->exists hp,Yfp last hp child a b/\Ybi last child msg.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query R Links Fr LA LB Order Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yd7G input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time)as(EndG&Changed).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(LinksT:Ybi last child msg)by(apply(YdZg st last dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Order Changed Links)).
destruct(Yqj _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- exists floor;split;[exact(YiU st last _ _ _ _ Eq R)|exact LinksT].
- assert(MarkG:YaV en bs tx msg fence first owns)by(change(YaV(Yl en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
pose proof(YiU st en _ _ _ _ Entry R)as Ren.
pose proof(Yoq st en _ _(f_equal(@memory _ _)Entry)Links)as Le.
pose proof(YdBA en bs pl rows n bo arr tx log builder msg fence first owns MarkG Cover)as Runtime.
destruct(YFu en bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime Ren(proj1 Le)(proj2 Le))as(hp&Ptr&Al&Hi&Reb).
pose proof(YdB8 en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Runtime Ptr Fr Reb(proj1 Le)(proj2 Le)Key Mark)as RowsF.
destruct(Yd3S en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(YdAt en fin bs tx msg fence first owns child MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr Kept Le)as Lf.
pose proof(Yoq fin before _ _(f_equal(@memory _ _)Next)Lf)as Lw.
pose proof(YiU fin before _ _ _ _ Next RowsF)as Rw.
assert(Gw:YaV before bs tx msg fence first owns)by(change(YaV(Yl before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(YdBA before bs pl rows n bo arr tx log builder msg fence first owns Gw Cover)as Rt.
destruct(YFu before bs pl rows n bo arr tx log builder msg fence first child hp a b Rt Rw(proj1 Lw)(proj2 Lw))as(next&Hn&An&Roof&Rn).
pose proof Gw as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ EntryD AtW))as End;rewrite Read in End;cbn[snd]in End.
pose proof(YdB9 input ctxt s0 k sys dispatch before done_ lower bs child next a b rv D Sys EntryD AtW U P Bs Hn Roof Floor LA LB Fr Order Rn Read ltac:(lia))as Finished.
exists next;exact(conj(YiU done_ last _ _ _ _ Exit Finished)LinksT).
Qed.
End Qaiv.
Module Qaiw.
Import QP2 QaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QgU QbX Qab Qau Qfq Qa0 Qa7 Qct Qar.
Import alignment.
Import Qez.
Import alignment.
Import Qdi QP2 Qar Qb1 QzY Qi5 Qao QgS QadG.
Lemma YdZi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns child floor a b row key name: (forall base len,YS bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->mapped s ->YaV s bs tx msg fence first owns ->YH child ->Yfp s floor child a b ->Ybi s child msg ->List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 -> (forall c,YcJ key(record_key_size row)c ->exists base len,owns base len/\YA base len c) ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->YaV t bs tx msg fence first owns/\Ybi t child msg/\exists hp,Yfp t hp child a b.
Proof.
intros Cover M G Fr R Links I K Fit Query Run.
destruct(Yd3Q s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G I K Fit Query Run)as(Gt&W).
pose proof(YdBA s bs pl rows n bo arr tx log builder msg fence first owns G Cover)as Runtime.
destruct(YFu s bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime R(proj1 Links)(proj2 Links))as(hp&Ptr&Al&Limit&Rh).
split;[exact Gt|split;[exact(YdAt s t bs tx msg fence first owns child G(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr W Links)|]].
exists hp;exact(YdB7 s t bs pl rows n bo arr tx log builder msg fence first hp child a b row key name M Runtime Ptr Fr Rh(proj1 Links)(proj2 Links)I K Run).
Qed.
End Qaiw.
Module Qaix.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qad Qab QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Q9J Qay QaC Qa9 Qdi QP2 Qar.
Definition message_external_word(msg a:word 64):=YA msg 176 a \/w2n Yy<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:YaV s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->YIp owns a/\w2n tx<=w2n a.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&Bf&Tf&Mf&Top&First&_)Reg[Cell|High].
- destruct Cell as(L&E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Import Qi5 Qxm QgS QzY QIv Qb1 QadG Qao.
Theorem YdZj {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret floor child account storage:let buf:=YD bs in mapped s ->YaV s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YH child ->Yfp s floor child account storage ->Ybi s child msg ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,Yfp t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data)Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd3W s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(Yoq s en child msg(f_equal fst Before)Links)as Le.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);let Gentry:=fresh "Gentry" in pose proof(YdBA en bs pl rows n bo arr tx log builder msg fence first owns Ge0 Cover)as Gentry;destruct(YdBG entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage(Ycr en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Gentry)(YiU en entry _ _ _ _ eq_refl Re)Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Rz&Lz);pose proof(Yd3V entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YdBA u bs pl rows n bo arr tx log builder msg fence first owns Gz0 Cover)as Runtime.
pose proof(YiU z u _ _ _ _ eq_refl Rz)as Ru.
destruct(YFu u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru(proj1 Lz)(proj2 Lz))as(h&H&Al&Lim&R).
pose proof(YdB7 u mid bs pl rows n bo arr tx log builder msg fence first h child account storage(Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz)ltac:(cbn;tauto)Key Write)as Rm.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qaix.
Module Qaiy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau QbA QDj Qbi.
Theorem YdZk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(YlX s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
assert(Ready:Ybj en hp item).
{ pose proof(Yls s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YMN en fin hp item key(n2w 1)ret Ready Ptr Limit Me T Key V Body)as High.
intros a Big;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End Qaiy.
Module Qaiz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qab QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau Qa7 Q8w QtX.
Theorem YdZl {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->Yf5 s tx buf ->mapped s ->Ya s(strlit "k")buf ->evaluate(Yd5 40 "k",s)=(None,t) ->R t/\Yf5 t tx buf.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Older)M Key Run.
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YdZX s t bs pl rows n bo arr tx log builder msg fence first code_row "k" buf item hp Tables Member Slot Ptr Row ltac:(left;left;rewrite Size;lia)M Key Run)as(Rt& (stop&target&Hp&Span&Addr&Sz&Done) &Keep).
split;[exact Rt|exists stop,target].
pose proof Tables as(h&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
split;[exact Hp|split;[|rewrite Addr,Sz;exact(conj Done(conj Size Older))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YA;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
End Qaiz.
Module Q2Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Qyj Q9J Qay QDg Qbi Qaiu QgS Qaiy QaL QtX Qaiz.
Lemma YS9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Data Dom Byte;pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&Rest).
pose proof(f_equal snd Data:globals t=globals s)as G.
refine(YXc s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ Dom Byte _).
- unfold Yn;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;exact(f_equal(fun pair=>fst pair a)Data).
Qed.
Theorem YdZm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->Yf5 s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->R t/\Yf5 t tx buf.
Proof.
intros buf R Tables Cache Lo Floor M Buf Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[eapply YS9;eassumption|exact(Yw0 s t _ _ Cache(f_equal snd Data)D B(f_equal fst Data))].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YXc s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yn;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ce:Yf5 en tx buf)by(apply(Yw0 s en _ _ Cache Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around);assert(Rentry:R entry)by(eapply(Ycr en entry);[reflexivity|exact Re]);pose proof(YdZY entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz;assert(Centry:Yf5 entry tx buf)by(exact(Yw0 en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl));pose proof(YdZZ entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycr z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:Yf5 u tx buf)by(exact(Yw0 z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct(YdZl u mid bs pl rows n bo arr tx log builder msg fence first buf Ru Cu Mu Key Write)as(Rmid&Cmid).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split;[exact(YS9 mid t _ _ _ _ _ _ _ _ _ _ _ _ Rmid All D B)|exact(Yw0 mid t _ _ Cmid Gl D B Mem)].
Qed.
End Q2Z.
Module Qaj0.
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
Import QT QU QN QQ QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qaa Qad QN QT Qa6 QaZ Qao Qbb Qgv Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QaL QXi Qha Qv6 QNX QFn QcI Q2h QaaS Qnm Qon QtC.
Definition YdZn {F}(s:state 64 F)r:=exists pos frontier live tag root,0<w2n pos/\Yr7 s r pos frontier live tag[]root.
Theorem YdZo {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:let a:=table_arrays_at r in let tab:=Yq r in let cap:=Yc9 a in let size:=Yav r in Ybj s hp r ->0<w2n pos ->Yr7 s r pos frontier live tag[]root ->w2n frontier=cap ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpJ tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qau.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (YaR t hp r/\YdZn t r) \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaR t stop(relocated_row r hp nodes order) /\YdZn t(relocated_row r hp nodes order).
Proof.
intros a tab cap size(Base&Width&Wide&Min&Ak&An&Ao&End&Rep)Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(Yd4I s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold Yuu in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,Yc9,a;lia).
destruct(Yd0y s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qau.table_stride r)(table_lanes r)cap frontier value key ret Ready(proj1 Nx)AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)as[Same|(ns&ord&New&ks' &ns' &ord' &stop&KCell&NCell&OCell&Aks&Ans&Aord&Hp&Stop&Top)].
- left;destruct(Yd4J t r pos frontier Same Bal Nx)as(l&g&rt&Link).
split.
+split;[exact(conj Base(conj Width(conj Wide(Yd44 t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
+exists pos,frontier,l,g,rt;exact(conj Pos Link).
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite Yo by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !Yo by(rewrite ?Yo by lia;lia);lia).
assert(Bal':Yuu cnt next[])by(unfold Yuu;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=Yc9(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(Yd4J t q cnt next New Bal' Nx')as(l&g&rt&Link).
pose proof Link as(Lt&_);destruct Lt as(_&_&_&_&_&_&_& (_&Ks) & (_&Ns) &_& (_&Os)).
change(Yj t tab 32=Word hp)in Ks;change(Yj t tab 40=Word ns)in Ns;change(Yj t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as<-;rewrite Ns in NCell;injection NCell as<-;rewrite Os in OCell;injection OCell as<-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split;[split|exists cnt,next,l,g,rt;split;[lia|exact Link]]]].
+split;[exact Base|split;[exact Width|split;[exact Wide|apply(Yd44 t q stop cnt next l g[]rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
Theorem YdZp {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:let a:=table_arrays_at r in let tab:=Yq r in let cap:=Yc9 a in let size:=Yav r in Ybj s hp r ->0<w2n pos ->Yr7 s r pos frontier live tag[]root ->w2n frontier=cap ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpJ tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qau.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaR t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaR t stop(relocated_row r hp nodes order) /\YdZn t(relocated_row r hp nodes order).
Proof.
intros a tab cap size Ready Pos Row Full Heap Align Limit Region Map T V K Run.
destruct(YdZo s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Align Limit Region Map T V K Run)as[(Same&_)|Grown].
- left;exact Same.
- right;exact Grown.
Qed.
End Qaj0.
Module Qaj1.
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
Import QT QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qao Qbb Qgv Qab QCU.
Import Parameters.
Import Qa7.
Import alignment.
Import Qau QXi Qha QcI QtC QgQ Qon Qwy Qaj0.
Definition YdZq {F}(s:state 64 F)(hp:word 64)r key:=let a:=table_arrays_at r in let tab:=Yq r in let size:=Yav r in YdAz tab(array_order a)(Yc9 a)key hp size \/ (YdZn s r/\YpJ tab hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride r)key size).
Lemma YdZr {F}(t:state 64 F)stop r keys nodes order key:let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in YpJ(Yq r)keys(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride r)key(Yav r) ->w2n keys<=w2n stop ->YaR t stop q ->YdZn t q ->YdZq t stop q key.
Proof.
intros a q(Foot&End&_)Grow((Base&Width&Str&Min&Ak&An&Ao&Roof&pos&next&live&slots&Lay&Rest) &Shape)Fresh.
right;split;[exact Fresh|];split.
- intros addr Word;destruct(Foot addr Word)as(B&H);split;[lia|exact H].
- split;[change(w2n key+Yav r<=w2n stop);lia|].
exact(Ybl2 t(Yq q)keys nodes order pos(Yav q)(table_stride q)(Yc9(table_arrays_at q))key Lay Foot End).
Qed.
End Qaj1.
Module Qaj2.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qaa Qad QN QT Qa6 Qao Qbb Qgv Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QXi Qha Qv6 QFn QcI QHA QtC Q1P Q0Y Qwy Qaj0 Qaj1 QqV.
Theorem YdZs {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yav r in YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdAz tab(array_order a)(Yc9 a)key hp size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaR t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaR t stop(relocated_row r hp nodes order) /\YdZq t stop(relocated_row r hp nodes order)key.
Proof.
intros a tab size(Ready&Shape)Heap Al Lim Relative M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
destruct(YdB0 s tab hp(array_keys a)(array_nodes a)(array_order a)pos0(Yc9 a)key size(Qau.table_stride r)Lay0 End0 Al Relative)as(Sep&Q).
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_&Bound&_);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd4H s t hp r value ret Ready Empty M T V Run)). }
set(cap:=Yc9 a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- destruct(YdZp s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run)as[Same|(ns&ord&stop&Ptr&Align&Grown&Fresh)].
+left;exact Same.
+destruct(YpM s t hp ret M Heap Al Lim Run)as(_&h&H&_&Span).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
right;exists ns,ord,stop;split;[exact Ptr|split;[exact Align|split;[exact Grown|]]].
exact(YdZr t stop r hp ns ord key Q(proj1 Span)Grown Fresh).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd4n frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold Yuu in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,Yc9 in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd4u s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd44 t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yo;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd44 t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qaj2.
Module Qaj3.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS Qaa Qad QN QT Qa6 Qao Qbb Qgv QyN Qab QCU.
Import Parameters.
Import Qgg Qv6 Qa7.
Import alignment.
Import Qau Qgg QXi Qha Qv6 QNX Q3B Q3s QQA Q5D QyN QaCA QmP QmD QaCV QaaA QaE2 QgQ.
Theorem YdZt {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yq r in let size:=Yav r in let ord:=array_order a in let cap:=Yc9 a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>QmD.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yr7 s r pos frontier live tag[]root ->w2n frontier+2<=cap ->live n ->insertion_parent live tag(YlV s ns)root d p n ->w2n d<w2n(tag n) ->YDz s ns bits live tag stored n witness d side ->Yc5 s key d=Some side -> (forall q,w2n q<w2n d ->Yc5 s key q=Yc5 s(stored witness)q) ->YRi tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->Yr7 t r(pos+n2w 1)%w((ni+n2w 1)%w)(YkP live ni frontier)(Yl3 tag ni frontier d bits)[](YqL p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_&NR&OR) &_);change(w2n Yy)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yo by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yo by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold Yuu in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> &_)|(J&_)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(YbcC s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt&Ht).
pose proof(Yd0K s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(Ybl9 s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&Pt&St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yo by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YcTf t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold Yuu;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End Qaj3.
Module Qaj4.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QhS QN QT Qa6 Qao Qbb Qgv QyN Qab QCU.
Import Parameters.
Import Qa7.
Import alignment.
Import Qau QXi Qha QNX Q3B Q3s QQA Q5D QyN QaCA Qgx QmP QmD QabV Qaj3 QgQ Q0Y.
Definition YdZu(r:table_instance)(slots:list(word 64))(key:word 64):=let a:=table_arrays_at r in match slots with| []=>YRi(Yq r)(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride r)key(Yav r) |_::_=>YAQ(Yq r)(array_order a)(Yc9 a)key(Yav r)end.
Theorem YdZv {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yq r in let size:=Yav r in let ord:=array_order a in let cap:=Yc9 a in let i:=Yd4k frontier slots in let ni:=Yd4l frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>QmD.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yr7 s r pos frontier live tag slots root ->Yd4n frontier slots cap ->live n ->insertion_parent live tag(YlV s ns)root d p n ->w2n d<w2n(tag n) ->YDz s ns bits live tag stored n witness d side ->Yc5 s key d=Some side -> (forall q,w2n q<w2n d ->Yc5 s key q=Yc5 s(stored witness)q) ->YdZu r slots key ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ykg,s)=(Some(panSem.Return ret),t) ->Yr7 t r(pos+n2w 1)%w(Yd4m frontier slots)(YkP live ni i)(Yl3 tag ni i d bits)(tl(tl slots))(YqL p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(YdZt s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(Yd4j s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
Qed.
End Qaj4.
Module Qaj5.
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
Import alignment.
Import Parameters.
Import QT QU QN Qax QQ Qib QhS Qa1 Qr7 Qa6 Qbc Qao Qbb Qgv QyN QeL QaK QdP Q6y QQA Q5D Q3B Q3s QaBc Q8m QmP QaBZ QAh Qab QaCA QaBg QmD Q0Y QNX QFn Qau Qa7 QNL QQd QaC9 QUO QrI QxM Q7O Q1I Qd0 Qaj4 Q1P QabX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdZw {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yq r in let size:=Yav r in let ord:=array_order a in let cap:=Yc9 a in let i:=Yd4k frontier slots in let ni:=Yd4l frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Yr7 s r pos frontier live tag slots root ->Yd4n frontier slots cap ->YdZu r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->Yc5 s key d=Some side ->Yc5 s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Yc5 s key q=Yc5 s(stored leaf)q) ->lookup_path(YuD s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YFY Ykg,s)=(Some(panSem.Return ret),t) ->exists p,Yr7 t r(pos+n2w 1)%w(Yd4m frontier slots)(YkP live ni i)(Yl3 tag ni i d bits)(tl(tl slots))(YqL p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YLJ s ns live tag stored(n2w(size*8)))in Parts;change(YQR s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(YbaP s t Ykg ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydv s tab 40 ns T ND NV)(Ydv s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YDz s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:Yr7 u r pos frontier live tag slots root).
{ apply(YKK s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YDz u ns bits live tag stored n leaf d side)by(change(YDz(Yl u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(YlV u ns)root d p n)by(change(insertion_parent live tag(YlV(Yl u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:Yc5 u key d=Some side)by(change(Yc5(Yl u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->Yc5 u key q=Yc5 u(stored leaf)q)by(change(forall q,w2n q<w2n d ->Yc5(Yl u)key q=Yc5(Yl u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yl u));rewrite Fr;exact M).
pose proof(YdZv u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YKK fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.
Theorem YdZx {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yq r in let size:=Yav r in let order:=array_order a in let cap:=Yc9 a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yr7 s r pos frontier live tag slots root ->Yd4n frontier slots cap ->YdZu r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->Ylf size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Ypd=Some(ValWord(stored leaf)) ->lookup_path(YuD s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yr0,s)=(Some(panSem.Return ret),t) ->Yd4r t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbbK s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Yr7 pre r pos frontier live tag slots root)by(exact(YKK s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(Yd4q pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
apply(YKK fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Yr7 pre r pos frontier live tag slots root)by(exact(YKK s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
destruct(YdZw pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p&Post).
exists p,d;apply(YKK fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
Qed.
Theorem YdZy {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yq r in let size:=Yav r in let order:=array_order a in let cap:=Yc9 a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Yr7 s r pos frontier live tag slots root ->Yd4n frontier slots cap ->YdZu r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ylf size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yd4r t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(YeX 0)=Some len)in Read;rewrite(Ydv _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(YeX 8)=Some str)in ReadS.
rewrite(Ydv _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbbS entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXM entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yl z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(YeX 32)=Some keyptr)in KR;rewrite(Ydv _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yl st0=Yl s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If Ynf Ysx panLang.Skip)Yr0,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 Ynf=Some(ValWord(n2w 0))).
{ cbn[Ynf eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Ypd=Some(ValWord(stored leaf))).
{ unfold Ypd,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
apply(Yd4t last);[reflexivity|].
apply(YdZx st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(YKK s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
- exact Room.
- exact Above.
- exact SR.
- exact(YI _ entry _ _ Call M).
- unfold st0,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Tl.
- unfold st0,lookup_end,before;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K.
- unfold st0,lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exact Width.
- exact L.
- exact Valid.
- exact Tag.
- exact Adr.
- change(lookup_path(YuD(Yl st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
Qed.
End Qaj5.
Module Qaj6.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QhS Qaa Qad QN QT Qa6 Qao Qbb Qgv Qab QCU.
Import Parameters.
Import Qv6 Qa7.
Import alignment.
Import Qau QaL QXi Qha Qv6 QFn QcI QtC Q0Y Qon Qaj0 Qaj5.
Theorem YdZz {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yav r in Ybj s hp r ->YdZn s r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpJ tab hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (YaR t hp r/\YdZn t r) \/exists nodes order stop,Yn t stop/\aligned 3 stop/\ YaR t stop(relocated_row r hp nodes order) /\YdZn t(relocated_row r hp nodes order).
Proof.
intros a tab size Ready(pos&frontier&live&tag&root&Pos&Row)Heap Al Lim Q M T K V Run.
set(cap:=Yc9 a).
destruct(classical_dec(w2n frontier=cap))as[Full|Spare].
- exact(YdZo s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd4n frontier[]cap).
{ intros _;unfold Yuu in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,Yc9 in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct Q as(_&KeyBound&SeparatedRanges).
destruct(YdZy s t r pos frontier live tag[]root value key ret Base An Pos Row Room SeparatedRanges ltac:(pose proof(w2n_lt hp);lia)M T V K Width Run)as[Old|(p&d&New)].
+split.
*split;[exact(conj Base(conj Width(conj Step(Yd44 t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
*do 5 eexists;exact(conj Pos Old).
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yo;[lia|change(dimword 64)with 18446744073709551616;lia]).
split.
*split;[exact(conj Base(conj Width(conj Step(Yd44 t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
*do 5 eexists;exact(conj P New).
Qed.
Theorem Yda0 {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yav r in Ybj s hp r ->YdZn s r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpJ tab hp(array_keys a)(array_nodes a)(array_order a)(Yc9 a)(table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaR t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaR t stop(relocated_row r hp nodes order).
Proof.
intros a tab size Ready Fresh Ptr Align Limit Region Map T K V Run.
destruct(YdZz s t hp r key value ret Ready Fresh Ptr Align Limit Region Map T K V Run)as[(Same&_)|(nodes&order&stop&Next&Aligned&Grown&_)].
- left;exact Same.
- right;exists nodes,order,stop;exact(conj Next(conj Aligned Grown)).
Qed.
End Qaj6.
Module Qaj7.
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
Import QU QQ QZ Qao Qa3 QnV Qa6 QJ QaN.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal QcI.
Import Qab QK1 QaN QIs Qad Qha QaC QaT Qau Qar QaL Qa7 QtC Qadt QkU QLE QDD QqV QrW.
Theorem Yda1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(post:word 64->table_instance->Prop):let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> ( (YaR t hp r/\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaR t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ post stop target/\Yq target=Yq r/\Yav target=Yav r/\YaR t stop target/\ Yam t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(Yk7 s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(YpM s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same&SamePost)|(ns&ord&stop2&Hp2&_&Grown&Post)].
- pose proof(Yrr t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop(proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(YdE1 s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(YdE6 s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.
Theorem Yda2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(post:word 64->table_instance->Prop):let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall stop,w2n hp<=w2n stop ->post stop r) -> (YaR t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaR t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ post stop target/\Yq target=Yq r/\Yav target=Yav r/\YaR t stop target/\ Yam t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(Yda1 s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret post Tables Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.
End Qaj7.
Module Qaj8.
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
Import QU QQ QZ Qao Qa3 QnV Qa6 QJ QaN.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QK1 QaN QIs Qad Qha QaC QaT Qau Qar QaL Qa7 QtC Qadt QadB Qwy Qaj2 Qaj1 Qaj6 Qaj7 QcI.
Definition Y9J hp r key:=let a:=table_arrays_at r in YdAz(Yq r)(array_order a)(Yc9 a)key hp(Yav r).
Definition Yda3 {F}(first:bool)(s:state 64 F)hp r key:=if first then Y9J hp r key else YdZq s hp r key.
Definition Yda4 {F}(first:bool)(t:state 64 F)stop target key:=if first then YdZq t stop target key else True.
Theorem Yda5 {F}(first:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence firstmsg in Yam s bs pl rows n bo arr tx log builder msg fence firstmsg ->List.In row(owner_rows o) ->Yj s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaR s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->Yda3 first s hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ Yda4 first t stop target key/\Yq target=Yq r/\Yav target=Yav r/\YaR t stop target/\ Yam t bs pl rows n bo arr tx log builder msg fence firstmsg/\ forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
apply(Yda2 s t bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret(fun stop target=>Yda4 first t stop target key)Tables Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After&Align&Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+exact(YdZs s t hp r key(Word value)ret R H Al Limit Rel M T K V Run).
+assert(Cases:YaR t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaR t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh&Q)].
- exact(YdB1 s t hp r key(Word value)ret R H Al Limit Pos M T K V Run).
- exact(Yda0 s t hp r key(Word value)ret(proj1 R)Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns&ord&stop&Hp&Ast&Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.
End Qaj8.
Module Qaj9.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qbk QZ QT QU Qaa QaK QQ Qab QaL Qar Qau QaT Qae QbA Qa0 QcI.
Open Scope N_scope.
Import QkU Qcv QrW Qbi QqV Qfj.
Import QgN.
Lemma Yda6 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->YcM s bs ->Yn s hp ->Ybj s hp r ->Yau owns r ->(forall q,YaR s hp q ->Yao s bs 72(Yq q) ->Yau(YV q)r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcM t bs.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Yk7 s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YpM s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L&N&End).
rewrite(W bs 80 _ L N End(proj1(YfH _ _)Outside bs 80 O));[exact Cell|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(Yrr t hp stop q(proj1 Span)).
apply(YeM s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcF s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfH _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem Yda7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->YcM s bs ->List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcM t bs.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(Yda6 s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq(old++pre))(map Yq(post++warm))(Yq r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End Qaj9.
Module Q3u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qez QZ QT QU QQ QgS Qab QaL Qau QaT QbA Qa0.
Open Scope N_scope.
Import QgN Qaj9.
Theorem Y8T {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->YcM s bs ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->YcM t bs.
Proof.
intros G C Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t(record_offset row)name tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(YnZ fin t _ Exit).
exact(Yda7 en fin bs pl rows n bo arr tx log builder msg fence first row _ key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YnZ s en _ Entry C)Member SlotE Me T K V Body).
Qed.
End Q3u.
Module QRR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qbk QZ QT QU Qaa QaK QQ Qab QaL Qar Qau QaT Qae QbA Qa0 QcI.
Open Scope N_scope.
Import QkU Qcv QrW Qaj8 Qbi QqV Qfj.
Definition YZx {F}(s:state 64 F)bs addr:=exists hp item,Yn s hp/\Yao s bs 72(Yq item) /\YaR s hp item/\Yav item=20/\Y9J hp item addr.
Lemma YEO {F}(s t:state 64 F)bs addr:Yl t=Yl s ->YZx s bs addr ->YZx t bs addr.
Proof.
intros E(hp&item&H&S&Row&Size&Key);exists hp,item;split;[change(Yn(Yl t)hp);now rewrite E|].
split;[change(Yao(Yl t)bs 72(Yq item));now rewrite E|exact(conj(YiF s t _ _ E Row)(conj Size Key))].
Qed.
Lemma Yda8 hp stop r key:w2n hp<=w2n stop ->Y9J hp r key ->Y9J stop r key.
Proof. intros G[Below|(Above&A&End)];[now left|right;repeat split;try assumption;lia]. Qed.
Lemma Yda9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->YZx s bs addr ->Yn s hp ->Ybj s hp r ->Yau owns r ->(forall q,YaR s hp q ->Yao s bs 72(Yq q) ->Yau(YV q)r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YZx t bs addr.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size&Pos)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Yk7 s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YpM s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L&N&End).
rewrite(W bs 80 _ L N End(proj1(YfH _ _)Outside bs 80 O));[exact Cell|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size(Yda8 hp stop q addr(proj1 Span)Pos))];apply(Yrr t hp stop q(proj1 Span)).
apply(YeM s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcF s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfH _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YdaA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->YZx s bs addr ->List.In row tx_rows ->Yj s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YZx t bs addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(Yda9 s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s bs 72=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq(old++pre))(map Yq(post++warm))(Yq r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End QRR.
Module Q0Z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qez Qbk QZ QT QU QQ QgS Qab QaL Qau QaT Qae QbA Qa0 QcI.
Open Scope N_scope.
Import Qqa QRR Qha QYZ.
Theorem YdaB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->YZx s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Pos)M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YpK s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yq item))by(change(Yj(Yl en)bs 72=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YdEQ en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaJ item hp key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiF s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
eapply Ycr;[exact Exit|exact Rt].
Qed.
Theorem YdaC {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->YZx s bs key ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->YZx t bs key.
Proof.
intros G C Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t(record_offset row)name tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(YEO fin t _ _ Exit).
exact(YdaA en fin bs pl rows n bo arr tx log builder msg fence first key row _ key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YEO s en _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End Q0Z.
Module QajA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QaK QU Qar QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QgS QaL Qha Qau Qa7 QcI QaC Qaj8 Qaj1 QFn.
Lemma YdaD {F}(s t:state 64 F)hp r key:Yl t=Yl s ->YdZq s hp r key ->YdZq t hp r key.
Proof.
intros E[Rel|((pos&frontier&live&tag&root&Pos&Row) &Q)];[now left|right;split;[|exact Q]].
exists pos,frontier,live,tag,root;split;[exact Pos|exact(YKK s t _ _ _ _ _ _ _(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)Row)].
Qed.
Theorem YdaE {F}(initial:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key item hp:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let owns:=YS bs pl rows n bo arr tx log builder fence first in R s ->List.In row tx_rows ->Yao s tx(record_offset row)(Yq item) ->Yn s hp ->YaR s hp item ->Yda3 initial s hp item key ->mapped s ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->R t/\ (exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\Yda4 initial t stop target key/\Yq target=Yq item/\Yav target=Yav item/\YaR t stop target) /\ forall base bytes addr,owns base bytes ->YA base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YlX s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en tx(record_offset row)=Word(Yq item))by(change(Yj(Yl en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:Yda3 initial en hp item key)by(destruct initial;[exact Rel|exact(YdaD s en _ _ _ Entry Rel)]).
destruct(Yda5 initial en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiF s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Post&Addr&Size&Done&Tables' &Keep).
split;[eapply Ycr;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yn(Yl t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(YdaD fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(YiF fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(Yl t)addr=memory(Yl s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End QajA.
Module QSv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau Qa7 QcI Q8w QtX QxN QTf QajA Qaj8.
Definition YdaF {F}(first:bool)(s:state 64 F)tx key:=exists hp item,Yn s hp/\Yao s tx 8(Yq item) /\YaR s hp item/\Yav item=20/\Yda3 first s hp item key.
Lemma YLw {F}first(s t:state 64 F)tx key:Yl t=Yl s ->YdaF first s tx key ->YdaF first t tx key.
Proof.
intros E(hp&item&H&S&R&Size&Pos);exists hp,item;split;[change(Yn(Yl t)hp);now rewrite E|].
split;[change(Yao(Yl t)tx 8(Yq item));now rewrite E|].
split;[exact(YiF s t _ _ E R)|split;[exact Size|destruct first;[exact Pos|exact(YdaD s t _ _ _ E Pos)]]].
Qed.
Theorem YdaG {F}(initial:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->YdaF initial s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yd5 8 "addr",s)=(None,t) ->R t/\(if initial then YdaF false t tx key else Y1x t tx).
Proof.
intros R Tables(hp&item&H&Slot&Row&Width&Pos)M Key Run.
destruct(YdaE initial s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key item hp Tables(or_introl eq_refl)Slot H Row Pos M Key Run)as(Rt& (stop&target&Hp&Span&Post&Addr&Sz&Done) &Keep).
split;[exact Rt|].
assert(SlotT:Yao t tx 8(Yq target)).
{
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YA;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.
End QSv.
Module QQ6.
Import Qat.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaC Qbk Qde QbC Qbi QaL Qar Qau QaT Qae QbA Qa0 Qad.
Open Scope N_scope.
Lemma Y4o {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yi9 _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yls s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as((Base&Width&Wide&Rep) &Sep).
destruct(YcF s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB&Size&Limit).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybz;right;right;right;right;right;auto. }
specialize(Sep _ _ b len P Seg);unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.
End QQ6.
Module QUZ.
Import Base.
Import words.
Import panSem.
Import QaC QZ Qbh QaL QaT Qau Qae QbA Qa0 Qad.
Open Scope N_scope.
Theorem YzN {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->exists hp row,Yn s hp/\w2n hp<=w2n Yy/\Yq row=tab/\ YaU s tx spec row/\Ybj s hp row/\ Yau(YS bs pl rows n bo arr tx log builder fence first)row.
Proof.
intros Layout Member Field.
pose proof Layout as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_).
destruct(Ybo s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address.
assert(Found:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
exists hp,row;split;[exact Ptr|split;[exact Hi|split;[now symmetry|]]].
exact(conj Binding(proj1 Group row Found)).
Qed.
End QUZ.
Module QkR.
Import Base.
Import panSem.
Import QZ Qaj Qau QaT QcI Qae.
Definition Ygq {F}(s:state 64 F)tx spec:=exists hp row,Yn s hp/\ Yj s tx(record_offset spec)=Word(Yq row) /\YaR s hp row.
Lemma YCm {F}(s t:state 64 F)tx spec:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ygq s tx spec ->Ygq t tx spec.
Proof.
intros Data Domain Endian(hp&row&Hp&Field&Linked).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Glob.
exists hp,row;split;[unfold Yn;now rewrite Glob|].
split;[unfold Yj in*;now rewrite Mem|exact(Yid s t hp row Mem Domain Endian Linked)].
Qed.
End QkR.
Module QQJ.
Import Base.
Import words.
Import panSem.
Import QaC QZ QkU Qaa Qcv Qbi QaL QUZ Qar Qau QaT Qae QkR Qa0 Qfj.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YVw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop base bytes:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->YS bs pl rows n bo arr tx log builder fence first base bytes ->w2n base+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+bytes<=w2n a) ->memory t a=memory s a) -> (forall off,off+8<=72 ->Yj t tx off=Yj s tx off) /\ (forall spec,List.In spec tx_rows ->Ygq s tx spec ->Ygq t tx spec).
Proof.
intros Tables Ptr Stop Span Owned Before Domain Byte Keep.
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&_&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;[|right];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact RecordCell|].
intros spec Member(cap&row&H&Slot&Linked).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YzN s bs pl rows n bo arr tx log builder msg fence first spec(Yq row)Tables Member Slot)as(h&actual&Hp&_&Address&_&Actual&Apart).
assert(Eq:actual=row)by(exact(Ya8 s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(Yrr t hp stop row Span).
apply(YeM s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low&Width&Wide&Contents).
destruct(YcF s hp _ _ _ _ Contents Low Wide b len Seg)as(_&_&Top).
specialize(Apart base bytes b len Owned Seg).
unfold YU in Apart;unfold YA in Cell;apply Keep;lia.
Qed.
End QQJ.
Module QdS.
Import Base.
Import words.
Import panSem.
Import QZ Qau Qay QaT Qa0.
Open Scope N_scope.
Definition Yb6 {F}(s:state 64 F)tx:Prop:=forall spec tab,List.In spec tx_rows ->Yj s tx(record_offset spec)=Word tab ->w2n tx+72<=w2n tab.
Lemma Yh7 {F}(s t:state 64 F)tx:Yb6 s tx -> (forall spec,List.In spec tx_rows ->Yj t tx(record_offset spec)=Yj s tx(record_offset spec)) ->Yb6 t tx.
Proof.
intros Ordered Frame spec tab Member Field.
apply(Ordered spec tab Member);now rewrite<-(Frame spec Member).
Qed.
Lemma YdaH {F}(s:state 64 F)bs tx spec selected:Yb6 s tx ->List.In spec tx_rows ->w2n(YD bs)+64<=w2n tx ->Yj s tx(record_offset spec)=Word(Yq selected) ->Yav selected<=52 ->w2n(YD bs)+Yav selected+7<=w2n(Yq selected).
Proof.
intros Floor Member Before Field Width.
pose proof(Floor spec _ Member Field);lia.
Qed.
End QdS.
Module Qvg.
Import Base.
Import words.
Import panSem.
Import QaC QZ Qaa QQJ Qeq Qbi QaL Qau QaT Qae Qbs QdS QkR Qa0.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Ysn {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in R s ->Yb1 s bs tx ->Yb6 s tx -> (forall spec,List.In spec tx_rows ->Ygq s tx spec) ->table_heap_frame s t hp stop ->R t/\Yb1 t bs tx/\Yb6 t tx/\ (forall spec,List.In spec tx_rows ->Ygq t tx spec).
Proof.
intros R Layout Indexes Floor Links Frame.
split;[exact(YJl s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Frame)|].
destruct Frame as[Ptr Next Align Span Block Tx Domain Byte Keep].
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
split.
- refine(YdZe s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Indexes Ptr Next(proj1 Span)Domain Byte _ _ _).
+unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+intros base off q _ _ Q _ b len a Seg[Lo End].
destruct(proj1 Q)as(Min&Width&Wide&Contents).
destruct(YcF s hp _ _ _ _ Contents Min Wide b len Seg)as(_&_&Top).
apply Keep;lia.
- assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(YVw s t bs pl rows n bo arr tx log builder msg fence first hp stop bs 80 Layout Ptr Next(proj1 Span)Own BsTx Domain Byte(fun a Lo _=>Keep a Lo))as(Cells&Rows).
split.
+apply(Yh7 s t tx Floor);intros spec Member;exact(Cells _(transaction_field_fits spec Member)).
+intros spec Member;exact(Rows spec Member(Links spec Member)).
Qed.
End Qvg.
Module Q5F.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbf QT QU Qav QdX QdD Qaj Qaf Qaq QacZ QJ QN.
Local Definition move_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition YdaI:=Eval vm_compute in call_closure 5000[](QdX.callees prologue).
Local Definition YdaJ f:=existsb(fun k=>bool_decide(f=k))YdaI.
Local Example prologue_before_move_checked:forallb(YaG move_site YdaJ)(functions guestAst)=true/\ reached_prefix_check move_site YdaJ(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YdaK {F}(en caller:state 64 F)site args:code en=Yi ->reached prologue en site caller ->YN site(strlit "move_ether")args ->Yx caller=Yx en.
Proof.
intros Code Visit Called.
assert(Mark:move_site site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct prologue_before_move_checked as(Closed&Prefix).
refine(reached_prefix_sound move_site YdaJ(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue en(fun s=>Yx s=Yx en) (fun s t Same Prior=>eq_trans Same Prior)_ _ Closed prologue Prefix en site caller Code(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
rewrite(YdA _(@Yb2 F 3)p Pure u t outcome(YJ _ _ Code _ _ At)Run);exact Prior.
- intros p f args0 Pure Called0 u body ls rt outcome t At Prior(vs&Args&Lookup&Tick)Run Flow.
pose proof(YJ _ _ Code _ _ At)as Cu;rewrite Cu in Lookup.
change(Yx t=Yx en).
rewrite(Yb2 3 f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
exact Prior.
Qed.
Definition transfer_arguments:list(exp 64):= [panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")].
Local Definition YdaL(xs:list(exp 64)):bool:=match xs with| [panLang.Load One(Op asm.Add[Var Local s;Const so]);panLang.Load One(Op asm.Add[Var Local t;Const to]);Var Local v] =>bool_decide(s=strlit "msg")&&bool_decide(so=n2w 16)&&bool_decide(t=strlit "msg")&&bool_decide(to=n2w 32)&&bool_decide(v=strlit "v") |_=>false end.
Local Definition YdaM(p:prog 64):bool:=match p with Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "move_ether")&&negb(YdaL xs) |_=>false end.
Local Example move_operands_checked:forallb(YaG YdaM YdaJ)(functions guestAst)=true/\ excludes_site YdaM YdaJ prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem YdaN {F}(en s:state 64 F)site args:code en=Yi ->reached prologue en site s ->YN site(strlit "move_ether")args ->args=transfer_arguments.
Proof.
intros Code Visit Called.
pose proof(YaS _ _(proj1 move_operands_checked)_ _ _ _ Code(proj2 move_operands_checked)Visit)as Valid.
assert(Operands:YdaL args=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];cbn[YdaM]in Valid;rewrite(proj2(bool_decide_spec(strlit "move_ether"=strlit "move_ether"))eq_refl)in Valid;now apply Bool.negb_false_iff in Valid. }
unfold YdaL in Operands.
repeat match type of Operands with|context[match ?x with _=>_ end] =>first[is_var x;destruct x;try discriminate Operands|fail 1]end;try discriminate Operands.
cbn[YdaL]in Operands;repeat rewrite Bool.andb_true_iff in Operands.
destruct Operands as((((A&B)&C)&D)&E).
apply bool_decide_spec in A,B,C,D,E;subst;reflexivity.
Qed.
Import Qam Qbo QcB QbG Qa9t.
Local Definition YdaO:=match prologue with Seq _(Dec _ _ _ p)=>p|_=>panLang.Skip end.
Local Example prologue_message_shape:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)YdaO).
Proof. reflexivity. Qed.
Local Definition YdaP(p:prog 64):bool:=match p with Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "move_ether")&&YdaL xs|_=>false end.
Local Definition YdaQ(p:prog 64):bool:=match p with Seq a b=>YdaP a&&negb(YdaP b)|_=>false end.
Local Example prologue_move_parent_checked:forallb(Yrh YdaP(fun _=>false))(functions guestAst)=true/\ forallb(YaG(Yij YdaP YdaQ)(fun _=>true))(functions guestAst)=true/\ excludes_site(Yij YdaP YdaQ)(fun _=>true)YdaO=true/\ YdaP YdaO=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example prologue_move_msg_checked:forallb(YaG YdaQ YdaJ)(functions guestAst)=true/\ scoped_slot(strlit "msg")YdaQ YdaJ YdaO=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma YdaR {F}(en s:state 64 F)site:code en=Yi ->reached YdaO en site s ->YdaP site=true ->exists p,reached YdaO en p s/\YdaQ p=true.
Proof.
intros Code Visit Mark.
destruct prologue_move_parent_checked as(Decl&Parents&Root&Off).
destruct(Ygd YdaP YdaQ(fun _=>false)Decl Parents YdaO en s site Code Root Off Visit Mark)as(p&u&Path&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[YdaQ]in Good;apply andb_true_iff in Good as(Left&Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold YdaQ;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
Theorem YdaS {F}(en caller:state 64 F)site args msg:code en=Yi ->reached prologue en site caller ->YN site(strlit "move_ether")args ->eval en(Ybb(strlit "ev")112)=Some(ValWord msg) ->Ya caller(strlit "msg")msg.
Proof.
intros Code Visit Called Value.
pose proof(YdaN en caller site args Code Visit Called)as ->.
assert(Mark:move_site site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
assert(Exact:YdaP site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
destruct prologue_before_move_checked as(Closed&_).
rewrite prologue_message_shape in Visit.
destruct(Ya4 _ _ _ _ Visit)as[(<- &_)|(q&middle&Edge&Within)];[discriminate Mark|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &First)].
{ pose proof(YaS move_site YdaJ Closed panLang.Skip en site caller Code eq_refl Within)as NotMove.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya4 _ _ _ _ Within)as[(<- &_)|(p&entry&Bind&After)];[discriminate Mark|].
inversion Bind;subst.
match goal with Eq:eval en(Ybb _ _)=Some _|- _=>rewrite Value in Eq;injection Eq as<- end.
assert(Entry:code(set_var(strlit "msg")(ValWord msg)en)=Yi)by exact Code.
destruct(YdaR _ caller site Entry After Exact)as(p0&AtParent&Parent).
unfold Ya.
rewrite(YbQi(strlit "msg")YdaQ YdaJ(proj1 prologue_move_msg_checked)YdaO(proj2 prologue_move_msg_checked)_ caller p0 Entry AtParent Parent).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Q5F.
Module QajB.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qab QJ QN.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Abbreviation Yp1:= (Yh guestFn_get_account).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Example read_declarations:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yp1,One)) /\ FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque Yi.
End QajB.
Module QE4.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QT Qaj QJ Qbi QaL Qae.
Open Scope N_scope.
Theorem Yzr {F}(en enter:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yx enter=Yx en ->memaddrs enter=memaddrs en ->be enter=be en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yam enter bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte Tables.
assert(G:globals enter=globals en)by exact(f_equal snd Data).
assert(Mem:memory enter=memory en)by exact(f_equal fst Data).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Hi&_).
refine(YXc en enter bs pl rows n bo arr tx log builder msg fence first hp hp Tables Ptr _ Al(conj(N.le_refl _)Hi)_ _ Domain Byte _).
- unfold Yn;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;now rewrite Mem.
Qed.
End QE4.
Module QajC.
Import Base.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qav Qbj QQ Qac Qaj Qaf Qaq QacZ QJ QbD QY.
Section FramedPrefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis mapped_start:mapped start.
Theorem YdaT mark allow leaf callee p s target t: (forall q,leaf q=true ->Yea root start P q) -> (forall q f args,callee f=true ->YN q f args ->YcQ root start P q f args) ->forallb(YaG mark allow)(functions guestAst)=true ->reached_prefix_check mark allow leaf callee p=true ->reached root start p s ->P s ->reached p s target t ->mark target=true ->P t.
Proof.
intros Leaves Calls Closed Prefix Path Before Within Mark.
set(Lift:=fun y:state 64 F=>exists x,P x/\memaddrs x=memaddrs start/\ be x=be start/\Yx y=Yx x).
assert(Same:forall u v,Yx v=Yx u ->Lift u ->Lift v).
{ intros u v Data(x&Px&Mem&Byte&Eq);exists x;exact(conj Px(conj Mem(conj Byte(eq_trans Data Eq)))). }
assert(AtMapped:forall q u,reached root start q u ->memaddrs u=memaddrs start).
{ intros q u At;rewrite(proj2(path_mapped _ _ _ _ mapped_start At)),(proj2 mapped_start);reflexivity. }
assert(Supply:forall q u,reached root start q u ->Lift u ->P u).
{ intros q u At(x&Px&Mem&Byte&Data).
exact(transfer x u Data(eq_trans(AtMapped q u At)(eq_sym Mem)) (eq_trans(reached_byte_order _ _ _ _ At)(eq_sym Byte))Px). }
assert(Ready:forall q u,reached root start q u ->P u ->Lift u).
{ intros q u At Pu;exists u.
exact(conj Pu(conj(AtMapped q u At)(conj(reached_byte_order _ _ _ _ At)eq_refl))). }
assert(Returned:forall q(entry v:state 64 F)r,mapped entry ->be entry=be start ->P v ->evaluate(q,entry)=(r,v) ->Lift v).
{ intros q entry v r Me B Pv Run.
pose proof(YI _ _ _ _ Run Me)as Mv.
destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).
exists v;split;[exact Pv|split;[rewrite(proj2 Mv),(proj2 mapped_start);reflexivity|]].
exact(conj(eq_trans Byte B)eq_refl). }
apply(Supply target t(reached_trans _ _ _ _ _ _ Path Within)).
refine(reached_prefix_sound mark allow leaf callee root start Lift Same _ _ Closed p Prefix s target t(YJ _ _(proj1 mapped_start)_ _ Path)Path(Ready p s Path Before)Within Mark).
- intros q Ok u r v At Earlier Run End.
assert(Pv:P v)by exact(Leaves q Ok u r v At(Supply q u At Earlier)Run End).
pose proof(path_mapped _ _ _ _ mapped_start At)as Mu.
exact(Returned q u v r Mu(reached_byte_order _ _ _ _ At)Pv Run).
- intros q f args Ok Here u body ls rt r v At Earlier Entry Run End.
assert(Pv:P v)by exact(Calls q f args Ok Here u body ls rt r v At(Supply q u At Earlier)Entry Run End).
pose proof(path_mapped _ _ _ _ mapped_start At)as Mu.
exact(Returned body(set_locals ls(dec_clock u))v r Mu(reached_byte_order _ _ _ _ At)Pv Run).
Qed.
End FramedPrefix.
End QajC.
Module Q4M.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbf QT Qav QajC QQ QdX Qaj Qaf Qaq QacZ QJ QbD QN.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Definition YdaU(p:prog 64):bool:=match p with DecCall k One f[Var Local addr]_=>bool_decide(k=strlit "r")&&bool_decide(f=strlit "get_account")&&bool_decide(addr=strlit "recipient") |_=>false end.
Definition YdaV(p:prog 64):bool:=match p with Call(Some(None,None))f[Var Local addr;Var Local account]=>bool_decide(f=strlit "modify_state_commit")&&bool_decide(addr=strlit "sender")&&bool_decide(account=strlit "s") |_=>false end.
Definition Y2E(p:prog 64):bool:=YdaV p||YdaU p.
Definition YdaW(p:prog 64):bool:=match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb") |_=>false end.
Definition transfer_writer f:=bool_decide(f=strlit "get_account")||bool_decide(f=strlit "acct_copy")||bool_decide(f=strlit "modify_state_commit").
Local Definition YdaX:=Eval vm_compute in call_closure 5000[](QdX.callees move_body).
Local Definition YdaY f:=existsb(fun k=>bool_decide(k=f))YdaX.
Local Definition YdaZ:=arithmetic_reader 10.
Local Definition Ydaa p:=arithmetic_read_only YdaZ p||YdaW p.
Local Definition Ydab f:=YdaZ f||transfer_writer f.
Local Example recipient_prefix_checked:forallb(YaG Y2E YdaY)(functions guestAst)=true/\ reached_prefix_check Y2E YdaY Ydaa Ydab move_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only Yi evaluate.
Theorem Ydac {F}(en caller:state 64 F)site(R:state 64 F->Prop):mapped en ->R en -> (forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) -> (forall p,YdaW p=true ->Yea move_body en R p) -> (forall p f args,transfer_writer f=true ->YN p f args ->YcQ move_body en R p f args) ->reached move_body en site caller ->Y2E site=true ->R caller.
Proof.
intros Map Init Same Store Call Visit Mark.
destruct recipient_prefix_checked as(Closed&Prefix).
refine(YdaT move_body en R Same Map Y2E YdaY Ydaa Ydab move_body en site caller _ _ Closed Prefix(reached_root _ _)Init Visit Mark).
- intros p Checked;unfold Ydaa in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Store p Write)].
intros s r t At Prior Run Flow.
pose proof(YJ _ _(proj1 Map)_ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t(YdA YdaZ(@Yb2 F 10)p Read s t r Code Run)Domain Byte Prior).
- intros p f args Checked Here;unfold Ydab in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Call p f args Write Here)].
intros s body ls rt r t At Prior(vs&Args&Lookup&Tick)Run Flow.
pose proof(YJ _ _(proj1 Map)_ _ At)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
change(arithmetic_reader 10 f=true)in Read.
pose proof(@Yb2 F 10 f Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)as Data.
change(Yx t=Yx s)in Data.
change(memaddrs t=memaddrs s)in Domain;change(be t=be s)in Byte.
exact(Same s t Data Domain Byte Prior).
Qed.
End Q4M.
Module QRk.
Import Base Classical.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QQ QG QgF QPU Qke QaJ Qci QfT Qav QJ QcS Qbo Qlq Qaw Qah QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ydad {F}(s t:state 64 F)observe p:mapped s ->base_addr s=n2w sourceBase ->forallb(YaG observe Qke.writer_family)(functions guestAst)=true ->forallb(YaG observe YjP)(functions guestAst)=true ->observe QG.entry_call=false ->observe(Seq Ygu YoI)=false ->excludes_site observe YjP Ygu=true ->observe p=true ->reached QG.entry_call s p t ->YgD t.
Proof.
intros Map Base Writers Init Entry Main FirstInit Check At.
destruct(Ya4 _ _ _ _ At)as[(<- & <-)|(body&en&First&Tail)];[congruence|].
inversion First;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Lookup&_);unfold lookup_code in Lookup;rewrite(proj1 Map),entry_declaration in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq Ygu YoI)x p t)in Tail end.
destruct(Ya4 _ _ _ _ Tail)as[(<- & <-)|(body&en&Edge&Within)];[congruence|].
inversion Edge;subst.
- pose proof(YaS observe YjP Init Ygu(set_locals ls(dec_clock s))p t(proj1 Map)FirstInit Within)as No.
congruence.
- lazymatch goal with Boot:evaluate(Ygu,?st)=(None,?ready)|-_=>pose proof(YyQ st ready Map Base Boot)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Boot)as(_&_&_&_&BaseReady&_);assert(H:YgD ready)by exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align))));assert(Code:code ready=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Boot)(proj1 Map));assert(B:base_addr ready=n2w sourceBase)by exact(eq_trans BaseReady Base);assert(Rel:YVO YoI ready 0)by(apply(Yb2H YoI ready Code post_init_marks);intros lower Sites k sh tail u Visit Low;exact(YbL3 YoI ready lower Code B Sites H post_init_heap_frame _ u Visit eq_refl Low));exact(Ybcy YoI ready 0 Code B Rel observe Writers H post_init_heap_frame p t Within Check(N.le_0_l _))end.
Qed.
Local Definition allocation_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.
Local Example allocation_writers_closed:forallb(YaG allocation_mark Qke.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example allocation_init_closed:forallb(YaG allocation_mark YjP)(functions guestAst)=true/\ excludes_site allocation_mark YjP Ygu=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Transparent Yi.
Theorem Ydae input ctxt initial k key sh args tail s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)(DecCall key sh(strlit "alloc")args tail)s ->YgD s.
Proof.
intros Decls Visit.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
exact(Ydad start s allocation_mark(DecCall key sh(strlit "alloc")args tail)Map(Qaw.Yab _ _ _ Decls)allocation_writers_closed(proj1 allocation_init_closed)eq_refl eq_refl(proj2 allocation_init_closed)eq_refl Visit).
Qed.
End QRk.
Module QajD.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QhT QaD Qbw QRk Qci Qad QU QT QN QJ Qaq QG Qax.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition Ydaf:=Yh guestFn_acct_copy.
Local Definition Ydag:=Seq(copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))) (panLang.Return(Var Local(strlit "b"))).
Local Example account_copy_alloc:Ydaf=DecCall(strlit "b")One(strlit "alloc")[Const(n2w 56)]Ydag.
Proof. reflexivity. Qed.
Local Example account_copy_decl:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Ydaf,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Ydah {F}(s t:state 64 F)ret a:code s=Yi ->YgD s ->scratchStart<=w2n a ->evaluate(Ydaf,s)=(Some(panSem.Return ret),t) ->exists base,ret=ValWord base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Code(hp&Ptr&_&Upper&_)Above Run.
rewrite account_copy_alloc in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&value&z&finish&Args&Lookup&Alloc&Tail& ->).
injection Args as<-.
rewrite Code in Lookup.
destruct(Yd8 _ _ _ _ _ _ _ _ Yex Lookup)as(n&Eq&Narg& ->).
injection Eq as<-.
destruct(YdU(set_locals ls(dec_clock s))z(n2w 56)value Code Narg Alloc)as(base&Base&Room&Fit& -> &Same&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as<-.
specialize(Room Upper).
change(w2n hp+56<=w2n(Yac hp(n2w 56)))in Room.
change(w2n(Yac hp(n2w 56))<=scratchStart)in Fit.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YaE(copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))) (panLang.Return(Var Local(strlit "b")))en finish ret eq_refl Tail)as(u&Write&Return).
assert(Ce:code en=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Code).
assert(Destination:Ya en(strlit "b")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(QhT.copy_call_range en u(Var Local(strlit "b"))(Var Local(strlit "a")) (Const(n2w 56))hp 56 Ce Destination eq_refl ltac:(vm_compute;reflexivity)ltac:(unfold scratchStart in Fit;change(dimword 64)with 18446744073709551616;lia)Write)as(Lu&Keep).
assert(Returned:Ya u(strlit "b")hp)by(unfold Ya;rewrite Lu;exact Destination).
rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return;rewrite Returned in Return.
destruct(_<=?_)in Return;[injection Return as<- <-|discriminate Return].
exists hp;split;[reflexivity|split;[lia|]].
change(memory u a=memory s a);rewrite Keep by(right;lia).
change(memory z a=memory s a);rewrite Same;reflexivity.
Qed.
Theorem Ydai input ctxt initial k site s args body ls rt ret t a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site s ->YN site(strlit "acct_copy")args ->code s=Yi ->QJ.entry_call s(strlit "acct_copy")args body ls rt ->scratchStart<=w2n a ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->exists base,ret=ValWord base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Decls Visit Called Code Entry Above Run.
pose proof Entry as(vs&Values&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code,account_copy_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(CallEdge:child_run site s Ydaf(set_locals ls(dec_clock s))).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit CallEdge)as Actual.
rewrite account_copy_alloc in Actual.
pose proof(Ydae input ctxt initial k(strlit "b")One[Const(n2w 56)]Ydag(set_locals ls(dec_clock s))Decls Actual)as Heap.
exact(Ydah(set_locals ls(dec_clock s))t ret a Code Heap Above Run).
Qed.
Import lemmas.
Import list.
Import Qbl QdO Qaa Qab.
Definition Ydaj key:prog 64:=Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")).
Theorem Ydak {F}(s t:state 64 F)key hp v a:Ya s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->w2n hp+56<=scratchStart ->scratchStart<=w2n a ->evaluate(Ydaj key,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Above Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(Ybh s key hp(n2w 8)Ptr). }
assert(Narrow:w2n hp+56<dimword 64).
{ unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Offset:w2n dst=w2n hp+8)by(apply Yo;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(YM8 _(Var Local(strlit "nb"))s t None dst 32 Address ltac:(lia)Width Run)as(_&Keep).
apply Keep;right;lia.
Qed.
Definition Ydal key:prog 64:=panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key].
Theorem Ydam input ctxt initial k key s t a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)(Ydal key)s ->code s=Yi ->scratchStart<=w2n a ->evaluate(Ydal key,s)=(None,t) ->exists base,Ya t key base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Decls Visit Code Above Run.
destruct(Ydi s t(Some key)(strlit "acct_copy")[Var Local key]Run)as(body&ls&rt&value&out&Entry&Body&Frame&Bind).
destruct(Ydai input ctxt initial k(Ydal key)s[Var Local key]body ls rt value out a Decls Visit(conj eq_refl eq_refl)Code Entry Above Body)as(base& -> &Fit&Keep).
exists base;split.
- unfold Ya;rewrite Bind;cbn[YEY];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact Fit|change(memory(Yl t)a=memory s a);rewrite Frame;exact Keep].
Qed.
End QajD.
Module QajE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qagf QRj QT QU Qaa QQ QdO Qab QJ Qbl QN Qae Qbs Qak Qad.
Open Scope N_scope.
Local Example copy_decl:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Ydan {F}(s t:state 64 F)key hp:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->let next:=Yac hp(n2w 56)in Ya t key hp/\w2n hp+56<=w2n next/\globals t=globals s|+(strlit "heap_ptr",ValWord next) /\table_heap_frame s t hp next/\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Ptr Align Limit Run next.
destruct(Ydi s t(Some key)(strlit "acct_copy")[Var Local key]Run)as(body&ls&rt&value&out& (vs&Args&Lookup&Tick) &Body&Frame&Bind).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)copy_decl Lookup)as ->.
destruct(YdTZ(set_locals ls(dec_clock s))out hp value Map Ptr Limit Body)as(-> &Span&G&Keep).
change(w2n hp+56<=w2n next<=w2n Yy)in Span.
assert(NextAlign:aligned 3 next).
{ apply aligned_iff in Align;apply aligned_iff.
change(w2n hp mod 8=0)in Align.
unfold next;change 56 with(8*7);rewrite YcPn by(try exact Align;change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Gout:globals t=globals s|+(strlit "heap_ptr",ValWord next)).
{ change(globals(Yl t)=globals s|+(strlit "heap_ptr",ValWord next));rewrite Frame;exact G. }
split.
- unfold Ya;rewrite Bind;cbn[YEY];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact(proj1 Span)|split;[exact Gout|]].
split;[|intros a High;change(memory(Yl t)a=memory s a);rewrite Frame;apply Keep;right;change(w2n Yy<=w2n a)in High;lia].
constructor.
+exact Ptr.
+unfold Yn;rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+exact NextAlign.
+lia.
+rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+exact Domain.
+exact Byte.
+intros a End;change(memory(Yl t)a=memory s a);rewrite Frame;exact(Keep a(or_introl End)).
Qed.
Theorem Ydao {F}(s t:state 64 F)key hp:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->let next:=Yac hp(n2w 56)in Ya t key hp/\w2n hp+56<=w2n next/\table_heap_frame s t hp next.
Proof.
intros Map Ptr Al Hi Run;destruct(Ydan s t key hp Map Ptr Al Hi Run)as(A&B&_&Fr&_);auto.
Qed.
Theorem Ydap {F}(s t:state 64 F)key hp v:Ya s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->w2n hp+56<dimword 64 ->evaluate(Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(Ybh s key hp(n2w 8)Ptr). }
assert(Offset:w2n dst=w2n hp+8)by(apply Yo;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(YM8 _(Var Local(strlit "nb"))s t None dst 32 Address ltac:(lia)Width Run)as(G&Keep).
split;[exact G|intros a End;apply Keep;left;lia].
Qed.
End QajE.
Module QajF.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qav Qbo QbE QdX QJ QN.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Definition Ydaq:prog 64:=Store(Op asm.Add[Var Local(strlit "s");Const(n2w 8)])(Var Local(strlit "nb")).
Definition Ydar:prog 64:=panLang.Call(Some(Some(Local,strlit "s"),None))(strlit "acct_copy")[Var Local(strlit "s")].
Local Definition quad:=Comb[One;One;One;One].
Local Definition Ydas:list(exp 64):= [panLang.Load quad(Op asm.Add[Var Local(strlit "s");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition sender_check:prog 64:=If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0))) (Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition Ydat:=match move_body with DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Seq _(DecCall _ _ _ _(Seq _ tail)))))=>tail|_=>panLang.Skip end.
Local Definition store_tail:=Seq Ydaq Ydat.
Local Definition Ydau:=DecCall(strlit "nb")quad(strlit "u256_sub")Ydas store_tail.
Definition Ydav:=Seq Ydar Ydau.
Local Definition Ydaw:=Seq sender_check Ydav.
Local Definition Ydax:=DecCall(strlit "lt")One(strlit "u256_lt")Ydas Ydaw.
Local Example transfer_store_shape:move_body=DecCall(strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]Ydax.
Proof. reflexivity. Qed.
Definition Yday(p:prog 64):bool:=match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb") |_=>false end.
Local Definition Ydaz:=Eval vm_compute in call_closure 5000[](map strlit["get_account";"u256_lt";"acct_copy";"u256_sub";"modify_state_commit";
"u256_add"]).
Local Definition prefix_call f:=existsb(fun k=>bool_decide(k=f))Ydaz.
Local Example store_exclusion:forallb(YaG Yday prefix_call)(functions guestAst)=true/\ excludes_site Yday prefix_call Ydat=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma Ydb0 {F} key sh f args tail(en st:state 64 F)p:code en=Yi ->prefix_call f=true ->Yday(DecCall key sh f args tail)=false ->reached(DecCall key sh f args tail)en p st ->Yday p=true ->exists body ls rt v mid,QJ.entry_call en f args body ls rt/\ evaluate(body,set_locals ls(dec_clock en))=(Some(panSem.Return v),mid) /\shape_of v=sh/\ child_run(DecCall key sh f args tail)en tail(set_var key v(set_locals(locals en)mid)) /\ reached tail(set_var key v(set_locals(locals en)mid))p st.
Proof.
intros Code Allowed Off Visit Mark.
destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeL _ _(proj1 store_exclusion)_ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(YaS _ _(proj1 store_exclusion)body(set_locals ls(dec_clock en))_ _ Code Safe Rest)as No.
congruence.
- do 5 eexists;repeat first[eassumption|reflexivity|split].
Qed.
Local Lemma Ydb1 {F} first tail(en st:state 64 F)p:code en=Yi ->Yday(Seq first tail)=false ->excludes_site Yday prefix_call first=true ->reached(Seq first tail)en p st ->Yday p=true ->exists u,evaluate(first,en)=(None,u) /\reached tail u p st.
Proof.
intros Code Off Before Visit Mark.
destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- pose proof(YaS _ _(proj1 store_exclusion)_ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.
Local Lemma Ydb2 {F}(en st:state 64 F)p:code en=Yi ->reached store_tail en p st ->Yday p=true ->p=Ydaq/\st=en.
Proof.
intros Code Visit Mark.
destruct(Ya4 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)].
- assert(Off:Yday store_tail=false)by reflexivity;congruence.
- inversion Step;subst.
+destruct(Ya4 _ _ _ _ Rest)as[(<- & <-)|(? & ? &Edge&_)];[auto|inversion Edge].
+pose proof(YaS _ _(proj1 store_exclusion)Ydat entered _ _(YfB _ _ _ _ Code Step)(proj2 store_exclusion)Rest)as No.
exfalso;congruence.
Qed.
Theorem Ydb3 {F}(en st:state 64 F)p:code en=Yi ->reached move_body en p st ->Yday p=true ->exists pre copied body ls rt value fin,reached move_body en Ydav pre/\ evaluate(Ydar,pre)=(None,copied) /\ QJ.entry_call copied(strlit "u256_sub")Ydas body ls rt/\ evaluate(body,set_locals ls(dec_clock copied))=(Some(panSem.Return value),fin) /\ shape_of value=quad/\p=Ydaq/\ st=set_var(strlit "nb")value(set_locals(locals copied)fin).
Proof.
intros Code Visit Mark;rewrite transfer_store_shape in Visit.
destruct(Ydb0(strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]Ydax en st p Code eq_refl eq_refl Visit Mark)as(g&gl&gt&account&r1&A1&Get&_&S1&V1).
lazymatch type of V1 with reached _ ?s _ _=>set(b1:=s)in*end.
assert(C1:code b1=Yi)by exact(YfB _ _ _ _ Code S1).
destruct(Ydb0(strlit "lt")One(strlit "u256_lt")Ydas Ydaw b1 st p C1 eq_refl eq_refl V1 Mark)as(ltb&ltl&ltt&flag&r2&A2&Less&_&S2&V2).
lazymatch type of V2 with reached _ ?s _ _=>set(b2:=s)in*end.
assert(C2:code b2=Yi)by exact(YfB _ _ _ _ C1 S2).
destruct(Ydb1 sender_check Ydav b2 st p C2 eq_refl eq_refl V2 Mark)as(pre&Check&Tail).
assert(Cpre:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Check)C2).
destruct(Ydb1 Ydar Ydau pre st p Cpre eq_refl eq_refl Tail Mark)as(copied&Copy&Sub).
assert(Ccopied:code copied=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cpre).
destruct(Ydb0(strlit "nb")quad(strlit "u256_sub")Ydas store_tail copied st p Ccopied eq_refl eq_refl Sub Mark)as(body&ls&rt&value&fin&Entry&Run&Shape&S3&V3).
lazymatch type of V3 with reached _ ?s _ _=>set(b3:=s)in*end.
assert(C3:code b3=Yi)by exact(YfB _ _ _ _ Ccopied S3).
destruct(Ydb2 b3 st p C3 V3 Mark)as(Place&State).
exists pre,copied,body,ls,rt,value,fin;split.
- rewrite transfer_store_shape.
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)S1)S2) (seq_right_run _ _ _ _ Check)).
- repeat first[assumption|split].
Qed.
End QajF.
Module QajG.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QajD Qbf QT QU Qav QajC Qbm QQ QdX Qac Qaj Qaf Qaq QacZ QJ QbD Q4M QN Qae Qbs QajE QajF Qad.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Definition Ydb4(p:prog 64):=match p with Seq(panLang.Call _ f _) (DecCall _ _ g _ _)=>bool_decide(f=strlit "acct_copy")&&bool_decide(g=strlit "u256_sub") |_=>false end.
Local Definition callees:=Eval vm_compute in call_closure 5000[](QdX.callees move_body).
Local Definition called f:=existsb(fun k=>bool_decide(k=f))callees.
Local Definition is_get f:=bool_decide(f=strlit "get_account").
Local Definition Ydb5 f:=arithmetic_reader 10 f||is_get f.
Local Definition Ydb6 p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example before_copy_checked:forallb(YaG Ydb4 called)(functions guestAst)=true/\ reached_prefix_check Ydb4 called Ydb6 Ydb5 move_body=true/\ Ydb4 Ydav=true/\arithmetic_reader 10(strlit "u256_sub")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Theorem Ydb7 {F}(en pre:state 64 F)(R:state 64 F->Prop):mapped en ->R en -> (forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) -> (forall p args,YN p(strlit "get_account")args ->YcQ move_body en R p(strlit "get_account")args) ->reached move_body en Ydav pre ->R pre.
Proof.
intros Map Ready Same Read At.
destruct before_copy_checked as(Closed&Check&Mark&_).
refine(YdaT move_body en R Same Map Ydb4 called Ydb6 Ydb5 move_body en Ydav pre _ _ Closed Check(reached_root _ _)Ready At Mark).
- intros p Good s r t Visit Tables Run _.
change(arithmetic_read_only(arithmetic_reader 10)p=true)in Good.
pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t(YdA _(@Yb2 F 10)p Good s t r Code Run)Domain Byte Tables).
- intros p f args Good Here;apply orb_true_iff in Good as[Pure|Get].
+intros s body ls rt r t Visit Tables(vs&Args&Lookup&Tick)Run _.
pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t(@Yb2 F 10 f Pure vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Domain Byte Tables).
+unfold is_get in Get;apply bool_decide_spec in Get;subst f;exact(Read p args Here).
Qed.
Theorem Ydb8 {F}(en s t:state 64 F)p outcome:mapped en -> (forall pre,reached move_body en Ydav pre ->exists hp,Yn pre hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) ->YdaW p=true ->reached move_body en p s ->evaluate(p,s)=(outcome,t) ->YaZ outcome ->exists pre hp,reached move_body en Ydav pre/\ globals t=globals pre|+(strlit "heap_ptr",ValWord(Yac hp(n2w 56))) /\(forall a,scratchStart<=w2n a ->memory t a=memory pre a) /\table_heap_frame pre t hp(Yac hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow.
change(Yday p=true)in Mark.
destruct(Ydb3 en s p(proj1 Map)Site Mark)as(pre&copied&body&ls&rt&value&finish&Entry&Copy&Arg&Sub&Shape& -> &Eq).
destruct(Heap pre Entry)as(hp&Ptr&Align&Hi).
pose proof(path_mapped _ _ _ _ Map Entry)as Mp.
destruct(Ydan pre copied(strlit "s")hp Mp Ptr Align Hi Copy)as(Bound&Fit&Gcopy&Frame&CopyHigh).
destruct Frame as[_ Next Al Span Block Tx Dom Byte Older].
destruct Arg as(vs&Expr&Lookup&Tick).
pose proof(evaluate_code_invariant _ _ _ _ Copy)as Code;rewrite(proj1 Mp)in Code;rewrite Code in Lookup.
pose proof(@Yb2 F 10(strlit "u256_sub")(proj2(proj2(proj2 before_copy_checked)))vs body ls rt Lookup(set_locals ls(dec_clock copied))finish _ Code Sub)as Pure.
assert(Ps:Ya s(strlit "s")hp).
{ unfold Ya in*;rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Vs:FLOOKUP(locals s)(strlit "nb")=Some value).
{ rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Normal:outcome=None).
{ unfold Ydaq in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[addr]| |]|]in Run;try solve[injection Run as<- _;contradiction].
destruct(eval s _)as[v|]in Run;[|injection Run as<- _;contradiction].
destruct(mem_stores addr(flatten v)(memaddrs s)(memory s))in Run;injection Run as<- _;[reflexivity|contradiction]. }
subst outcome.
destruct(Ydap s t(strlit "s")hp value Ps Vs Shape ltac:(pose proof(w2n_lt(Yac hp(n2w 56)));lia)Run)as(Names&Stable).
assert(G:globals t=globals copied).
{ rewrite Names,Eq;exact(f_equal snd Pure). }
destruct(evaluate_invariants _ _ _ _ Sub)as(Dsub&_&Bsub&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dput&_&Bput&_).
exists pre,hp;split;[exact Entry|split;[exact(eq_trans G Gcopy)|split;[|constructor]]].
- intros a High;rewrite(Ydak s t(strlit "s")hp value a Ps Vs Shape ltac:(change(w2n hp+56<=w2n Yy);lia)High Run),Eq.
change(memory finish a=memory pre a);rewrite(f_equal fst Pure:memory finish=memory copied);exact(CopyHigh a High).
- exact Ptr.
- unfold Yn in*;now rewrite G.
- exact Al.
- exact Span.
- now rewrite G.
- now rewrite G.
- rewrite Dput,Eq;change(memaddrs finish=memaddrs pre);rewrite Dsub;exact Dom.
- rewrite Bput,Eq;change(be finish=be pre);rewrite Bsub;exact Byte.
- intros a End;rewrite Stable by exact End.
rewrite Eq;change(memory finish a=memory pre a).
rewrite(f_equal fst Pure:memory finish=memory copied);exact(Older a End).
Qed.
Theorem Ydb9 {F}(en s t:state 64 F)p outcome:mapped en -> (forall pre,reached move_body en Ydav pre ->exists hp,Yn pre hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) ->YdaW p=true ->reached move_body en p s ->evaluate(p,s)=(outcome,t) ->YaZ outcome ->exists pre hp,reached move_body en Ydav pre/\ table_heap_frame pre t hp(Yac hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow;destruct(Ydb8 en s t p outcome Map Heap Mark Site Run Flow)as(pre&hp&Entry&_&_&Frame).
exists pre,hp;auto.
Qed.
End QajG.
Module Qdm.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QT Qvg QQ QE4 Qeq Qaj Qaq QJ QbD Q4M QaL QajG QaT Qae QdS QkR Qa0 QajF Qad.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Definition Ybw {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yam s bs pl rows n bo arr tx log builder msg fence first/\ Yb1 s bs tx/\Yb6 s tx/\ forall spec,List.In spec tx_rows ->Ygq s tx spec.
Lemma Yeg {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ybw s bs pl rows n bo arr tx log builder msg fence first ->Ybw t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte(Tables&Reads&Floor&Links).
split.
- exact(Yzr s t bs pl rows n bo arr tx log builder msg fence first Data Domain Byte Tables).
- split.
+exact(YFt s t bs tx Reads(f_equal snd Data)Domain Byte(f_equal fst Data)).
+split.
*apply(Yh7 s t tx Floor);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YCm s t tx spec Data Domain Byte(Links spec Member)).
Qed.
Theorem YdbA {F}(en:state 64 F)p bs pl rows n bo arr tx log builder msg fence first:let R:=fun s=>Ybw s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en -> (forall q args,YN q(strlit "get_account")args ->YcQ move_body en R q(strlit "get_account")args) ->YdaW p=true ->Yea move_body en R p.
Proof.
intros R Map Ready Read Mark s outcome t Site _ Run Flow.
pose proof(fun pre At=>Ydb7 en pre R Map Ready(fun s t=>Yeg s t bs pl rows n bo arr tx log builder msg fence first)Read At)as Before.
assert(Heap:forall pre,reached move_body en Ydav pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy).
{ intros pre At;destruct(proj1(Before pre At))as(hp&old&fresh&warm&Ptr&Align&Bound&_).
exists hp;auto. }
destruct(Ydb9 en s t p outcome Map Heap Mark Site Run Flow)as(pre&hp&Entry&Frame).
destruct(Before pre Entry)as(Tables&Indexes&Floor&Links).
exact(Ysn pre t bs pl rows n bo arr tx log builder msg fence first hp _ Tables Indexes Floor Links Frame).
Qed.
End Qdm.
Module QajH.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaC QZ QkU Qaa QbC Qeq Qcv QQ6 Qbi QaL QUZ Qar Qdm Qau QaT Qae QdS Qa0 Qfj Qad.
Open Scope N_scope.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YdbB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Ybw s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ybw t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(Tables&Indexes&Floor&Links)Ptr Stop Align Span BG TG Domain Byte Keep.
split;[exact(Y4o s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span BG TG Domain Byte Keep)|].
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybz;right;right;right;right;right;auto. }
assert(Segments:forall row,Ybj s hp row ->Yau(YS bs pl rows n bo arr tx log builder fence first)row ->forall b len a,YV row b len ->YA b len a ->memory t a=memory s a).
{ intros row(Base&Width&Wide&Contents)Sep b len a Seg[Low End].
destruct(YcF s hp _ _ _ _ Contents Base Wide b len Seg)as(FloorB&Size&Limit).
specialize(Sep _ _ b len Gap Seg);unfold YU in Sep.
change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia. }
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YdZe s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Indexes Ptr Stop(proj1 Span)Domain Byte(Cells 8 ltac:(lia))_ _).
+unfold Yj;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+intros base off q _ _ Ready Apart;exact(Segments q(proj1 Ready)Apart).
- split.
+apply(Yh7 s t tx Floor);intros spec Member;exact(Cells _(field_fit spec Member)).
+intros spec Member;destruct(Links spec Member)as(h&q&H&Slot&Linked).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(YzN s bs pl rows n bo arr tx log builder msg fence first spec(Yq q)Tables Member Slot)as(h&actual&Hp&_&Addr&_&Ready&Apart).
assert(Eq:actual=q)by(exact(Ya8 s h hp actual q Ready(proj1 Linked)Addr));subst actual.
exists stop,q;split;[exact Stop|split;[rewrite Cells by(exact(field_fit spec Member));exact Slot|]].
apply(Yrr t hp stop q(proj1 Span)).
exact(YeM s t hp q Linked Domain Byte(Segments q(proj1 Linked)Apart)).
Qed.
End QajH.
Module QQX.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcQ Qci Qag Qaw Qan Qah Qd6 QajH QgF QQ QcR Qai Qaf Qaq QJ Qcr QQ6 QaL Qdm QG Qae Qho QlI Qg5 Qad Qhu.
Open Scope N_scope.
Theorem Yx6 input ctxt initial k en last lower(bs hp nib:word 64)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Yn en hp ->aligned 3 hp ->w2n bs<=w2n hp<=w2n Yy ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->exists next,Yn last next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ memaddrs last=memaddrs en/\be last=be en/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Ptr Al(Room&Hi)Sponge Nib Below Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yab _ _ _ D)as Base.
pose proof(YJ _ _(proj1 Map)_ _ At)as Code.
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Lo Fit;apply(YkD en last a ret Code);[|exact Run].
exact(initialized_witness_word input ctxt initial k en last hp nib a lower ret D At Ptr Hi Fit Nib ltac:(lia)ltac:(lia)Earlier Saved Run Low). }
destruct(YhV after_block_read en last(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Init:YgD en).
{ exists hp;split;[exact Ptr|unfold Yuj].
assert(Source:sourceBase<=w2n YG)by(vm_compute;discriminate).
split;[lia|exact(conj Hi Al)]. }
destruct(YwY QG.entry_call start 0(proj1 Map)Base(Ywd start Map Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Init)as(other&PtrAfter&_&_&Align).
unfold Yn in H;rewrite H in PtrAfter;injection PtrAfter as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Globals:Y4E en last).
{ intros g Member.
pose proof witness_withdrawal_globals as Checks;rewrite forallb_forall in Checks.
specialize(Checks g Member);apply andb_true_iff in Checks as(Closed&Scope).
exact(Yap _ _ Closed(_,en)Code Scope _ _ Run). }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[|split;[|exact(conj Domain(conj Byte Old))]]]]].
all:apply Globals;unfold Yxu;cbn[List.map List.In];tauto.
Qed.
Theorem YW9 input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->Yam last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Tables Sponge Nib Below Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Hi&BsFit&TxFit&Fence&Msg&First&_).
destruct(Yx6 input ctxt initial k en last lower bs hp nib ret D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)as(next&Stop&Align&Span&Block&Tx&Domain&Byte&Cells).
exact(Y4o en last bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Align Span Block Tx Domain Byte Cells).
Qed.
Import Qar.
Theorem YdbC input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->Ybw last bs pl rows n bo arr tx log builder msg fence first/\ forall a,YA msg 176 a ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Al&Hi&BsFit&TxFit&Fence&Msg&First&_).
destruct(Yx6 input ctxt initial k en last lower bs hp nib ret D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)as(next&Stop&Align&Span&Block&Tx&Domain&Byte&Cells).
split.
- exact(YdbB en last bs pl rows n bo arr tx log builder msg fence first hp next Live Ptr Stop Align Span Block Tx Domain Byte Cells).
- intros a Cell;unfold YA in Cell;apply Cells;lia.
Qed.
Theorem YdbD input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock last ->Ybw en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaF=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->Ybw last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
exact(proj1(YdbC input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret D At Earlier Saved Low Live Sponge Nib Below Run)).
Qed.
End QQX.
Module QajI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau QbA Qbi Qa7 QcI QaC Q8w QtX QkU Qcv QrW QqV Qfj Qbh QgN Qbk QTf.
Lemma YdbE {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->Y1x s tx ->Yn s hp ->Ybj s hp r ->Yau owns r ->(forall q,YaR s hp q ->Yao s tx 8(Yq q) ->Yau(YV q)r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y1x t tx.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Yk7 s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YpM s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L&N&End).
rewrite(W tx 72 _ L N End(proj1(YfH _ _)Outside tx 72 O));[exact Cell|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(Yrr t hp stop q(proj1 Span)).
apply(YeM s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcF s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfH _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YdbF {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Y1x s tx ->Yj s bs 72=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y1x t tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old YaJ Block Mem)as(pre&r&post&Eo& ((_&Cell) &_));change(Yj s bs 72=Word(Yq r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(YdbE s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
destruct(Ybo s tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(p&actual&z&Ef& ((_&Cell) &_)).
assert(In:List.In actual fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yj s tx 8=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=pre++r::(post++fresh++warm))by(rewrite Eo;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh++warm))(Yq r)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto.
Qed.
End QajI.
Module QajJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qqa.
Import Parameters.
Import alignment.
Import QaX QcQ.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QgS QaL Qha Qau QbA Qa7 Q8w QtX Qbh QgN Qbk QTf QajI.
Theorem YdbG {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Y1x s tx ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Y1x t tx.
Proof.
intros G C M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybo s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YpK s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Field:Yj en bs(record_offset row)=Word(Yq item))by(change(Yj(Yl en)bs(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(Y4K fin t tx Exit).
exact(YdbF en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Y4K s en tx Entry C)Field Me T K V Body).
Qed.
End QajJ.
Module QajK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg Qha Qau Qbi Qa7 Q8w QtX Qfj Qbh QTY QkU.
Lemma YdbH {F}(s t:state 64 F)hp stop(bs:word 64)tx buf:Yf5 s tx buf ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->w2n bs<=w2n buf ->w2n bs<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yf5 t tx buf.
Proof.
intros(h&item&H& (D&G) &R&Width&Lo)Ptr New Grow End Bbuf Btx Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact G| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- split;[|exact(conj Width Lo)];apply(Yrr t hp stop item Grow).
apply(YeM s t hp item R Dom Byte);intros b len a Seg[L E].
pose proof R as((Base&Wi&Stride&Rep) &_).
destruct(YcF s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Roof).
pose proof Rep as(_&_&_&_&_&pos&next&live&slots&Layout&_);destruct Layout as((F0&N0&O0) &K0&K1&_).
apply Keep;[destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]|];lia.
Qed.
End QajK.
Module QajL.
Import Qat.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QhH Qay QDg QbC QaL Qha Qau Qbi Qa7 QaC Q8w QtX Qbh QSv QTf QgN Qeq Qar.
Theorem YdbI {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb1 s bs tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdS s t(w2n buf)52 ->Yb1 t bs tx.
Proof.
intros buf Tables Idx Lo End G D B W.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&Rest).
apply(YdZe s t bs pl rows n bo arr tx log builder msg fence first hp hp Tables Idx H);try assumption.
- unfold Yn;now rewrite G.
- lia.
- unfold Yj;apply W;right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply W;left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg[L E].
assert(Key:YS bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold YU in Away;apply W;lia.
Qed.
Theorem YdbJ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb1 s bs tx ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yb1 t bs tx.
Proof.
intros Tables Idx H Ptr Grow D B W.
pose proof Tables as(h&old&fresh&warm&Eq&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&Rest).
unfold Yn in Eq;rewrite H in Eq;injection Eq as<-.
apply(YdZe s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Ptr Grow D B).
- unfold Yj;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yj;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg[L E].
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(FloorB&Size&Roof).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold Ybz;right;right;right;right;right;auto. }
specialize(Away _ _ b len P Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia.
Qed.
End QajL.
Module QajM.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG Qae Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QgU Qan Qcr Qag QbX Qab Qau Qfq Qa7.
Import alignment.
Import Qho QlI QgF Qaq Qci Qd6 Qcr Qg5 Qhu QcQ QlB.
Import alignment.
Import QQ6 QaL QtX QajK Qeq QajL.
Theorem YdbK input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yb1 en bs tx ->Yf5 en tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yam last bs pl rows n bo arr tx log builder msg fence first/\Yf5 last tx buf/\Yb1 last bs tx.
Proof.
intros D start Sys Site U P G Idx Cache Bbuf Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yab _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(Ycv6 input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkD en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(YhV after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgD en).
{ exists hp;split;[exact Hp|unfold Yuj;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(YwY QG.entry_call start 0(proj1 M)Base(Ywd start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y4E en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
split.
- apply(Y4o en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold Yxu;cbn[List.map List.In];tauto.
- split;[exact(YdbH en last hp next bs tx buf Cache Hp H(proj1 Span)ltac:(lia)Bbuf ltac:(lia)Dom Byte Old)|exact(YdbJ en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H(proj1 Span)Dom Byte Old)].
Qed.
End QajM.
Module QajN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Qqa.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QgS QaL Qha Qau Qa7 QYZ QcI Q8w QtX QxN Qbk Qqa QRR QTf QgN QSv.
Theorem YdbL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->YZx s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\YcM t bs.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Pos)M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YpK s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact Ptr).
assert(Field:Yj en bs 72=Word(Yq item))by(change(Yj(Yl en)bs 72=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YdEQ en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaJ item hp key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiF s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
split;[eapply Ycr;[exact Exit|exact Rt]|].
apply(YnZ fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yl en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yj in*;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(Yl en)(bs+n2w 72)%w=Word(Yq item));rewrite Entry;exact Slot.
- unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma YdbM {F}initial(s:state 64 F)tx key:YdaF initial s tx key ->Y1x s tx.
Proof. intros(h&q&H&S&R&Sz&_);exists h,q;auto 7. Qed.
Lemma YdbN {F}(s:state 64 F)bs key:YZx s bs key ->YcM s bs.
Proof. intros(h&q&H&S&R&Sz&_);exists h,q;auto 7. Qed.
End QajN.
Module QajO.
Import QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qau Qfq Qa7.
Import alignment.
Import QcQ.
Import alignment.
Import QjH QaL QxN QtX QgS QTf Qeq QajJ QajM QRR QajN.
Theorem YdbO input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R st ->Y1x st tx ->YZx st bs target ->Yf5 st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->R last/\Yf5 last tx buf/\Yb1 last bs tx.
Proof.
intros D start Sys Site U P R Tables Acc Block Cache Low Floor Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycr;[exact Eq|exact Tables]|exact(conj(YjB st last _ _ Eq Cache)(YdY st last _ _ Eq(conj Acc(YdbN st bs target Block))))].
- pose proof(Ycr st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(YdbL en fin bs pl rows n bo arr tx log builder msg fence first target v Re(YEO st en bs target Entry Block)Me Key Mark)as(Rf&Bf).
pose proof(YdbG en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y4K st en tx Entry Acc)Me Mark)as Af.
pose proof(YdZc en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(YjB st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(YdbK input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P(Ycr fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(YdY fin before _ _ Next(conj Af Bf))(YjB fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycr;[exact Exit|exact Rw]|exact(conj(YjB done_ last _ _ Exit Cw)(YdY done_ last _ _ Exit Iw))].
Qed.
End QajO.
Module QajP.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau QbA Qbi Qa7 QaC Q8w QtX Qcv QrW QqV Qbh Qbk QSv QTf QgN Qeq.
Theorem YdbP {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb1 s bs tx ->Yj s tx 40=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yb1 t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh code_row Tx Mem)as(pre&r&post&Ef& ((_&Cell) &Size&_)).
change(Yj s tx 40=Word(Yq r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YpM s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yk7 s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yj.
apply(W base len _ L Le End(proj1(YfH _ _)Away base len Own));unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
apply(YdZe s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaU s base)rs items ->List.In rw rs ->Yao s base(record_offset rw)(Yq q) ->List.In q((old++fresh)++warm) /\Yav q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybo s owner rs items rw Bind Member)as(p&actual&z&Eq& ((_&Sc) &Wi&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual I)));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q((old++fresh)++warm) /\Yav q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaJ _ old bs ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq&Width).
assert(Ne:Yq r<>Yq q)by(intro Eq;pose proof(Ya8 s hp hp r q Ready(proj1 Row)Eq)as ->;change(Yav q=52)in Size;lia).
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfH _ _)(proj2 Group r q Ir Iq Ne)b len Seg)C).
Qed.
End QajP.
Module QajQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QgS QaL Qha Qau QbA Qa7 Q8w QtX Qbh QSv QTf QgN Qeq QajP.
Lemma YdbQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb1 s bs tx ->mapped s ->Ya s(strlit "k")key ->evaluate(Yd5 40 "k",s)=(None,t) ->Yb1 t bs tx.
Proof.
intros G I M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybo s tx tx_rows fresh code_row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(YlX s t 40 "k" tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Field:Yj en tx 40=Word(Yq item))by(change(Yj(Yl en)tx 40=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(YdY fin t bs tx Exit).
exact(YdbP en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv(Ycr s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YdY s en _ _ Entry I)Field Me T K V Body).
Qed.
End QajQ.
Module QajR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Qyj Q9J Qay QDg Qbi Qaiu QgS Qaiy QaL QajQ Qeq QajL.
Theorem YdbR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->Yb1 s bs tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yb1 t bs tx.
Proof.
intros buf R Tables Idx Lo Floor M Buf Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(YFt s t _ _ Idx(f_equal snd Data)D B(f_equal fst Data)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YXc s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yn;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ie:Yb1 en bs tx)by(apply(YFt s en _ _ Idx Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around);assert(Rentry:R entry)by(eapply(Ycr en entry);[reflexivity|exact Re]);pose proof(YdZY entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz;pose proof(YdbI entry z bs pl rows n bo arr tx log builder msg fence first Rentry(YdY en entry _ _ eq_refl Ie)Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Iz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycr z u);[unfold u;reflexivity|exact Rz]).
pose proof(YdbQ u mid bs pl rows n bo arr tx log builder msg fence first buf Ru(YdY z u _ _ eq_refl Iz)Mu Key Write)as Iend.
apply(YFt mid t _ _ Iend Gl);[rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))| |exact Mem].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)).
Qed.
End QajR.
Module QajS.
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
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac QgU Qgb Qag QbX Qab Qay Qau Qce Qfq Qa7.
Import alignment.
Import Qez.
Import alignment.
Import Qa9 Qce QA5 QacU Qao QaL Qbi Qay Q7n Q2Z QxN QtX QgS Qeq QajL QajR.
Theorem YdbS input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let buf:=YD bs in R ex ->Yf5 ex tx buf ->Yal bs tx ->Ya ex(strlit "addr")target -> (forall mark after result rv,Yl mark=Yl ex ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->Yf5 after tx buf ->reached(Yh guestFn_ext_code_of)ex(YnA(Yh guestFn_get_account_optional))after ->evaluate(YnA(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->R result/\Yf5 result tx buf/\Yb1 result bs tx) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\Yf5 ef tx buf/\Yb1 ef bs tx.
Proof.
intros D start Sys Site R buf Tables C Order Key Prefix Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7I _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:R mark)by(eapply Ycr;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
pose proof(Y4J mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjB ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
destruct(Prefix mark after result rv Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(YZX start lookup next M(Yab _ _ _ D)Root Hn)as An.
destruct(YmX input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yaj _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:R lookup)by(eapply(YXc result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(YdZf result lookup hp next tx buf Cr H Hn(proj1 Span)ltac:(lia)Dom Byte Old)as Ck.
destruct(YdZm lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ck(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code)as(Rf&Cf).
pose proof(YdbJ result lookup bs pl rows n bo arr tx log builder msg fence first hp next Rr Ir H Hn(proj1 Span)Dom Byte(fun a _=>Old a))as Ik.
pose proof(YdbR lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ik(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code)as Ifin.
split;[eapply Ycr;[exact Exit|exact Rf]|exact(conj(YjB codefin ef _ _ Exit Cf)(YdY codefin ef _ _ Exit Ifin))].
Qed.
End QajS.
Module QajT.
Import QaW Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qau Qfq Qa7.
Import alignment.
Import QcQ.
Import alignment.
Import QjH QaL QgN QxN QtX QgS QTf Qeq QajJ QajM.
Theorem YdbT input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R st ->Yb1 st bs tx ->Yf5 st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->R last/\Yf5 last tx buf/\Yb1 last bs tx.
Proof.
intros D start Sys Site U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqj _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycr;[exact Eq|exact Tables]|exact(conj(YjB st last _ _ Eq Cache)(YdY st last _ _ Eq Idx))].
- pose proof(Ycr st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct(Y9U en fin bs pl rows n bo arr tx log builder msg fence first target v Re(YnZ st en bs Entry(proj2 Idx))High Fit Me Key Mark)as(Rf&Bf).
pose proof(YdbG en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y4K st en tx Entry(proj1 Idx))Me Mark)as Af.
pose proof(YdZc en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(YjB st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(YdbK input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P(Ycr fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(YdY fin before _ _ Next(conj Af Bf))(YjB fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycr;[exact Exit|exact Rw]|exact(conj(YjB done_ last _ _ Exit Cw)(YdY done_ last _ _ Exit Iw))].
Qed.
End QajT.
Module QajU.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qay Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qa9 Qbl Qao QaL Qay QxN QtX QgS QTf QQb QgN Q3u Qeq QajT QajS.
Theorem YdbU input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let buf:=YD bs in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->R ex ->YcM ex bs ->Y1x ex tx ->Yf5 ex tx buf ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\Yf5 ef tx buf/\Yb1 ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
apply(YdbS input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(YdZd mark after bs pl rows n bo arr tx log builder msg fence first target(Ycr ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y4K ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Y8T mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycr ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YnZ ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycr;[exact Hit|exact Ra]|exact(conj(YjB after result _ _ Hit Ca)(YdY after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycr after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdZd m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y4K after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y4J m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjB after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y8T m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YnZ after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(YdbT input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycr;[exact Final|exact Rf]|exact(conj(YjB last result _ _ Final Cf)(YdY last result _ _ Final Ifin))].
Qed.
End QajU.
Module QajV.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qay Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qa9 Qbl Qao QaL Qay QxN QtX QgS QQb QRR Q0Z QSv QajO Qeq QajN QajS.
Theorem YdbV input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let buf:=YD bs in YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->R ex ->YZx ex bs target ->YdaF true ex tx target ->Yf5 ex tx buf ->Yal bs tx ->Ya ex(strlit "addr")target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\Yf5 ef tx buf/\Yb1 ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
apply(YdbS input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(YdaG true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycr ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YLw true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(YdaC mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycr ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YEO ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycr;[exact Hit|exact Ra]|exact(conj(YjB after result _ _ Hit Ca)(YdY after result _ _ Hit(conj(YdbM false after tx target Aa)(YdbN after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycr after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdaG false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YLw false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y4J m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjB after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(YdaC m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YEO after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(YdbO input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycr;[exact Final|exact Rf]|exact(conj(YjB last result _ _ Final Cf)(YdY last result _ _ Final Ifin))].
Qed.
End QajV.
Module Qgy.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaj Qgj QgK QaX QG Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaj QgU Qan QbX Qab Qay Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qa9 Qao QaL Qay QtX QRR QSv Qeq QajU QajV Q2Z.
Definition Yd2 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yam s bs pl rows n bo arr tx log builder msg fence first/\ Yf5 s tx(YD bs) /\Yb1 s bs tx.
Definition Yec {F}(s:state 64 F)bs tx(addr:word 64):= (w2n Yy<=w2n addr/\w2n addr+20<=dimword 64) \/(YdaF true s tx addr/\YZx s bs addr).
Lemma YiT {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yd2 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R&C&I)G D B;split;[eapply YS9;eassumption|].
split;[eapply Yw0;[exact C|exact(f_equal snd G)|exact D|exact B|exact(f_equal fst G)]|exact(YFt s t _ _ I(f_equal snd G)D B(f_equal fst G))].
Qed.
Theorem YdbW input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->Yd2 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yec ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Yd2 ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Site U P Time Floor(R&C&A&B)Order Key[(High&Fit)|(Ap&Bp)]Run.
- exact(YdbU input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R B A C Order Key High Fit Run).
- exact(YdbV input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R Bp Ap C Order Key Run).
Qed.
End Qgy.
Module QajW.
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
Import QaX Qae.
Import SourceSemantics.
Import QaT QaK Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qao Qgy Qaj8 QcI Q7n QajL Qfj Qbi.
Theorem YdbX {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp addr:Yd2 s bs pl rows n bo arr tx log builder msg fence first ->Yec s bs tx addr ->Yn s hp ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yd2 t bs pl rows n bo arr tx log builder msg fence first/\Yec t bs tx addr.
Proof.
intros(R&Cache&Idx)Key Ptr G Dom Byte Keep.
pose proof R as(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Pt:Yn t hp)by(unfold Yn;now rewrite G).
split.
- split;[apply(YXc s t bs pl rows n bo arr tx log builder msg fence first hp hp R Ptr Pt Al(conj(N.le_refl _)Lim));try assumption;now rewrite G|].
split;[exact(YdZf s t hp hp tx _ Cache Ptr Pt(N.le_refl _)ltac:(lia)Dom Byte Keep)|exact(YdbJ s t bs pl rows n bo arr tx log builder msg fence first hp hp R Idx Ptr Pt(N.le_refl _)Dom Byte(fun a _=>Keep a))].
- destruct Key as[High|(A&B)];[now left|right].
assert(Carry:forall base off,w2n base+off+8<=w2n hp -> (exists h item,Yn s h/\Yao s base off(Yq item) /\YaR s h item/\Yav item=20/\Y9J h item addr) ->exists h item,Yn t h/\Yao t base off(Yq item) /\YaR t h item/\Yav item=20/\Y9J h item addr).
{ intros base off End(h&item&P& (D&Cell) &Row&Size&Pos);unfold Yn in P;rewrite Ptr in P;injection P as<-.
exists hp,item;split;[exact Pt|split;[split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[apply(YeM s t _ _ Row Dom Byte)|exact(conj Size Pos)].
intros b len a Seg[_ Top];pose proof Row as((Base&Wi&Str&Rep) &_).
destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&EndB);apply Keep;lia. }
exact(conj(Carry tx 8 ltac:(lia)A)(Carry bs 72 ltac:(lia)B)).
Qed.
End QajW.
Module QajX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau QbA QqV.
Theorem YdbY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->forall k,List.In k YxK ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(YlX s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
intros k InK;change(FLOOKUP(globals(Yl t))k=FLOOKUP(globals(Yl s))k);rewrite Exit,<-Entry.
exact(proj1(YpM en fin hp ret Me Ptr Al Limit Body)k InK).
Qed.
End QajX.
Module Q9s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import Qez.
Import alignment.
Import Qao QaL QTf QSv.
Local Opaque guestAst Yi evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:= (Y1x s tx/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/YdaF initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:Yl t=Yl s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A&Hi&Fit)|H];[left;exact(conj(Y4K s t tx E A)(conj Hi Fit))|right;exact(YLw phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yd5 8 "addr",s)=(None,t) ->R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(A&Hi&Fit)|H]M Key Run.
- destruct(YdZd s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt&At).
split;[exact Rt|intros _;left;auto].
- destruct(YdaG phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt&Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End Q9s.
Module QajY.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QgK QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qay Qau Qfq Qa7.
Import alignment.
Import Qez.
Import alignment.
Import Qa9 Qbl Qao Qay QxN QtX QgS QTf QQb QgN Q3u QRR Q0Z QSv QajO Qeq QajN Qgy.
Local Opaque guestAst Yi evaluate.
Import QajT QajO QajN.
Theorem YdbZ input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)ex ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->let buf:=YD bs in Yd2 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Yec ex bs tx target ->Yl mark=Yl ex ->Ya mark(strlit "addr")target ->evaluate(Yd5 8 "addr",mark)=(None,after) ->Yf5 after tx buf ->reached(Yh guestFn_ext_code_of)ex(YnA(Yh guestFn_get_account_optional))after ->evaluate(YnA(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->Yd2 result bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor buf(Tables&C&Tx&Bx)Order Mode Entry Addr Mark Ca After Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct Mode as[(High&Fit)|(A&B)].
{ rename Tx into A,Bx into B.
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(YdZd mark after bs pl rows n bo arr tx log builder msg fence first target(Ycr ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y4K ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Y8T mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycr ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YnZ ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycr;[exact Hit|exact Ra]|exact(conj(YjB after result _ _ Hit Ca)(YdY after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycr after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdZd m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y4K after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y4J m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjB after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y8T m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YnZ after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(YdbT input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycr;[exact Final|exact Rf]|exact(conj(YjB last result _ _ Final Cf)(YdY last result _ _ Final Ifin))].
}
{
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Entry;exact Me).
destruct(YdaG true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycr ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YLw true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(YdaC mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycr ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YEO ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(YyX _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycr;[exact Hit|exact Ra]|exact(conj(YjB after result _ _ Hit Ca)(YdY after result _ _ Hit(conj(YdbM false after tx target Aa)(YdbN after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yl m));rewrite Fm;exact Ma).
pose proof(Ycr after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(YdaG false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YLw false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y4J m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjB after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(YdaC m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YEO after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(YdbO input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycr;[exact Final|exact Rf]|exact(conj(YjB last result _ _ Final Cf)(YdY last result _ _ Final Ifin))].
}
Qed.
End QajY.
Module QdY.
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
Import QmE Qbs QQ ProtectedGlobal.
Import Qam Qe0 QlD QaU Qmn QmB QZ Qaa QgT QadJ Qs8 Qef Qao Qa6 Qaj Qc2 Qbn QbI QmR Qbv.
Definition Ynv(i:N):=i=24 \/i=32 \/i=40.
Lemma Yjm {F}(s t:state 64 F)ev:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") -> (forall i,Ynv i ->Yj t ev i=Yj s ev i) ->Yad s ev ->Yad t ev.
Proof.
intros Key Cells(fp&Ptr&Low&Len&Fit);exists fp;unfold Y8;unfold Yj in Cells;rewrite Key,!Cells by(unfold Ynv;auto);exact(conj Ptr(conj Low(conj Len Fit))).
Qed.
Lemma Yed {F}(s t:state 64 F)ev:Yx t=Yx s ->Yad s ev ->Yad t ev.
Proof. intro E;apply Yjm;[rewrite(f_equal snd E:globals t=globals s)|intros;unfold Yj;rewrite(f_equal fst E:memory t=memory s)];reflexivity. Qed.
Lemma Ydba {F}(s t:state 64 F)f args p ls rt ev r:Ydx Yd38 f=true ->mapped s ->YE s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yad s ev ->Yad t ev.
Proof.
intros Name M Ev Enter Run P.
destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Yw9 _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[24;32;40] ->Yj t ev i=Yj s ev i).
{ intros i In;assert(Away:forall j,List.In j Y7U ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply Ydy in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YCR p en ev _ _ _(proj1 M)Ev(YzP _ _ Globals) (Yw9 _ _ Calls)Check Away)as Safe.
exact(YhB p en _(proj1 M)Safe(p,en)(reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(YbL k 5 f((proj1(forallb_forall _ _))Q f(YmZ _ _ Name))vs p ls rt L en t r(proj1 M)Run). }
apply(Yjm s t ev);[apply Keys;cbn;auto|intros i I;apply Keep;destruct I as[->|[->| ->]];cbn;auto|exact P].
Qed.
Lemma Ydbb {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YE s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev Run Flow P;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(Yj s ev 16)as[sp]eqn:Sp.
assert(Read:eval s(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye1 s ev 16 sp Ev);[apply(Ycm s ev 16 M Fr);[lia|reflexivity]|exact Sp]).
destruct(YFC s t ev sp rv Ev Read Run)as(Gl&_&Rest).
apply(Yjm s t ev);[now rewrite Gl| |exact P].
intros i I;unfold Yj;apply Rest;intro Eq;apply Ydy in Eq;unfold Ynv in I;change(dimword 64)with 18446744073709551616 in*;intuition lia.
- exact(Yed s t ev(YQF s t tag ex(proj1 M)Run)P).
Qed.
Lemma Ydbc {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YE s ev ->Yg1 s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Ev Stack Width Run Flow P.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,Ynv i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold Ynv in I;rewrite Yo by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,Ynv i ->YdBJ ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;unfold Ynv in I;apply Ydy in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Yjm s t ev);[| |exact P].
{ refine(YbP _ _(YbL _ 6) (Yh guestFn_stack_push)_ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yj;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y0f s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdBO s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbUb s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YQ9 s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yj;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End QdY.
Module QajZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Qyj Q9J Qay QDg Qbi Qaiu QgS Qaiy QaL.
Theorem Ydbd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros buf R Tables Lo Floor M Buf Run a High.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YXc s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yn;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around);assert(Rentry:R entry)by(eapply(Ycr en entry);[reflexivity|exact Re]);pose proof(YdZY entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycr z u);[unfold u;reflexivity|exact Rz]).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
rewrite Mem,(YdZk u mid bs pl rows n bo arr tx log builder msg fence first code_row "k" buf Ru Member Mu Key Write a High).
change(memory z a=memory s a);rewrite(Around a ltac:(right;lia));exact(f_equal(fun pair=>fst pair a)Before).
Qed.
Import Qao.
End QajZ.
Module Qaja.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU Qag QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qao.
Local Opaque guestAst Yi evaluate.
Import Qao Qlu.
Example ext_keeps_frame_pointer:keeps_key YZu Yb68(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
End Qaja.
Module Qajb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QhC Qa1 Qax QU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition normal_or_return(r:option(result 64)) :=match r with None|Some(panSem.Return _)=>True|_=>False end.
Import Qaz.
Theorem Ydbe {F}(s t:state 64 F)sp v:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->evaluate(Yh guestFn_rlp_validate_items,s)=(Some(panSem.Return v),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp).
Proof.
intros C Ptr E.
unfold Yh in E;cbn[guestFn_rlp_validate_items body]in E.
destruct(Ybd _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite C in L.
destruct(mark_result pc ls rt s z sp mark L Ptr Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(zero&y& [= <-] &Body& ->).
match type of Body with evaluate(Seq ?handler _,?entry)=_=>set(start:=entry)in*;set(h:=handler)in*end.
assert(No:forall(a b:state 64 F)v,evaluate(h,a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YaCt _ _ _ _ _ _ a b _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdE _ _ _ _ _ No Body)as(middle&Hand&Tail).
destruct(YaCt _ _ _ _ _ _ start middle _ Hand I)as(vs&body0&ls0&sh&result0&parsed&A&L0&Run&_& ->).
assert(Cp:code parsed=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
assert(NoR:forall(a b:state 64 F)v,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YbM _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdE _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbM _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya start(strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
cbn[extra.OPT_MMAP eval set_locals locals]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_locals code]in Look;rewrite Cp in Look.
destruct(YaCu _ _ _ _ _ _ _ Look Ran)as[G Mem].
pose proof(YpX _ _ _ Finish)as Final. subst y.
change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End Qajb.
Module QFz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbq QT Qag Qdd Qajb QN.
Local Opaque evaluate Yi.
Definition scratch_key:=strlit "scratch_ptr".
Definition Ymz(sp:word 64)(g:fmap mlstring(panSem.v 64)):=FLOOKUP g scratch_key=Some(ValWord sp).
Lemma YVU sp g k v:YaD5 Global k=true ->Ymz sp g ->Ymz sp(g|+ (k,v)).
Proof. intros Ok V;apply bool_decide_spec in Ok;unfold Ymz,scratch_key in*;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||tauto. Qed.
Definition Ydbf:=List.map strlit["acct_empty";"acct_new";"alloc";"get_code";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_fail";"rlp_item_header";"rlp_item_total_unchecked";"rlp_read_length";"scratch_mark";"sk_make";"trap_with";"trie_lookup";"trie_walk";"ws_account_leaf";"ws_get_code"].
Definition Ydbg f:=existsb(fun g=>bool_decide(f=g))Ydbf.
Example scratch_pure_closed:forallb(Qag.entry_ok scratch_key Ydbg)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ydbh f:=bool_decide(f=strlit "rlp_validate_items") ||Ydbg f.
Lemma Ydbi {F} sp:@Yta(Ymz sp)F Ydbh.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold Ydbh in Q;apply orb_true_iff in Q as[V|Pure].
- apply bool_decide_spec in V;subst f.
assert(Fn:FLOOKUP Yi(strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Ydbe(set_locals ls s)t sp v(proj1 M)S E).
- destruct(FLOOKUP Yi f)as[[args[b shape]]|]eqn:Decl;unfold lookup_code in L;rewrite Decl in L;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
unfold Ymz in*;rewrite(Yap _ _ scratch_pure_closed(_,set_locals ls s)(proj1 M)(Yaz0 _ _ _ _ _ _ scratch_pure_closed Decl Pure)_ _ E);exact S.
Qed.
Definition Ydbj:=List.map strlit["rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_list_to_slices"].
Definition Ydbk:=Eval vm_compute in fold_left YqS Ydbj Ydbh.
Lemma Ydbl {F} sp:@Yta(Ymz sp)F Ydbk.
Proof. exact(Ypf YqS(@Yta(Ymz sp)F) (@YDk(Ymz sp)(YVU sp)F)Ydbj Ydbh(Ydbi sp)). Qed.
End QFz.
Module Qajc.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QQ QJ QhK QT Qke.
Open Scope N_scope.
Local Opaque evaluate.
Import QDC QBN Qa1 QaP.
Import asm.
Import lemmas.
Import panLang.
Import QDC QB9 QaMn QtE QaMm Qbm QaP.
Example mpt_fail_safe:safe_caught_callee 4(strlit "mpt_fail")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Import QFz QaMo Qdd Qbq Qa1.
Lemma Ydbm {F}(s t:state 64 F)sp r:mapped s ->Ymz sp(globals s) ->evaluate(YcO6,s)=(r,t) ->YaZ r ->r=None/\Ymz sp(globals t).
Proof.
intros M Ptr E Flow;pose proof(proj1 M)as C.
unfold YcO6,Yafs in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as<- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
split;[reflexivity|rewrite C in L;exact(Ydbl sp(strlit "rlp_decode_fully")eq_refl vs b ls sh L(dec_clock s)z v M Ptr Body)].
- destruct(bool_decide _)in E.
+destruct(FLOOKUP _ _)in E;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
exfalso;eapply YcOF;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(YcOC 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
Example decoder_tail_scratch_check:arena_check Ydbk account_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydbn {F}(s t:state 64 F)sp v:mapped s ->Ymz sp(globals s) ->evaluate(decoder_body,s)=(Some(panSem.Return v),t) ->Ymz sp(globals t).
Proof.
intros M Ptr E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&E1& ->).
destruct(returned_decl _ _ _ _ _ _ _ E1)as(y&z&_&E2& ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(en:=st)in*end.
change(evaluate(Seq YcO6 account_tail,en)=(Some(panSem.Return v),z))in E2.
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;rewrite fix_clock_evaluate in E2.
destruct(evaluate(YcO6,en))as[[r|]mid]eqn:Call.
- injection E2 as -> <-;destruct(Ydbm en mid sp _ M Ptr Call Logic.I)as[Bad _];discriminate Bad.
- destruct(Ydbm en mid sp _ M Ptr Call Logic.I)as[_ V].
exact(Yql _(YVU sp)_(Ydbl sp)_ decoder_tail_scratch_check mid z _(YI _ _ _ _ Call M)V E2 Logic.I).
Qed.
End Qajc.
Module QPm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbq QT QB9 Qajc Qdd QQ QFz QN.
Local Opaque evaluate Yi.
Definition Ydbo f:=bool_decide(f=strlit "decode_account_from_leaf") ||Ydbg f.
Lemma Ydbp {F} sp:@Yta(Ymz sp)F Ydbo.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold Ydbo in Q;apply orb_true_iff in Q as[D|Pure].
- apply bool_decide_spec in D;subst f.
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(decoder_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Ydbn(set_locals ls s)t sp v M S E).
- exact(Ydbi sp f(proj2(orb_true_iff _ _)(or_intror Pure))vs pc ls sh L s t v M S E).
Qed.
Definition Ydbq:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account"].
Definition Ydbr:=Eval vm_compute in fold_left YqS Ydbq Ydbo.
Example ext_scratch_check:arena_check Ydbr(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydbs {F}(s t:state 64 F)sp v:mapped s ->Ymz sp(globals s) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->Ymz sp(globals t).
Proof.
intros M Sp Run.
pose proof(Ypf YqS(@Yta(Ymz sp)F) (@YDk(Ymz sp)(YVU sp)F)Ydbq Ydbo(Ydbp sp))as Env.
exact(Yql _(YVU sp)_ Env _ ext_scratch_check s t _ M Sp Run Logic.I).
Qed.
End QPm.
Module Qajd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qag Qc4 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QgU Qag QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qao.
Local Opaque guestAst Yi evaluate.
Import Qao QPm QFz Qcp QaG Ql5.
Definition Ydbt f:=Ydbg f||existsb(fun g=>bool_decide(f=g))(List.map strlit["_rlp_validate_items_body";"decode_account_from_leaf";"ext_code_of";"get_account";"get_account_optional";"get_pre_state_account_optional";"rlp_decode_fully";"rlp_item";"rlp_item_total";"rlp_list_count";"rlp_list_to_slices";"rlp_validate_items";"scratch_alloc";"scratch_release";"ws_get_account_optional"]).
Definition live_keys:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Example ext_live_keys:forallb(fun k=>forallb(Qag.entry_ok k Ydbt)(functions guestAst) &&keeps_key k Ydbt(Yh guestFn_ext_code_of))live_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem Ydbu {F}(s t:state 64 F)ev rec v:mapped s ->Ya6 s ev rec ->child_arena s rec -> (forall i,i<280 ->Yj t ev i=Yj s ev i) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->Ya6 t ev rec/\child_arena t rec.
Proof.
intros M(Active&Cont& (w&Empty) &base&height&cap&fp&top&B&H&C&Hc&Cf&Bl&Br&Top&Fp&Low&Ord&Bound) (fp' &sp' &Fp' &Sp' &Fit)Fields Run.
assert(G:forall k,List.In k live_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))ext_live_keys k In)as Checks;apply andb_true_iff in Checks as[Closed Check];exact(Yap _ _ Closed(_,s)(proj1 M)Check _ _ Run). }
assert(Pt:FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top))by(exact(Ydbs s t top v M Top Run)).
rewrite Top in Sp';injection Sp' as<-.
assert(Ft:FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite G;[exact Fp|unfold live_keys;cbn[List.In List.map];tauto]).
rewrite Fp in Fp';injection Fp' as<-.
split;[|exists fp,top;auto].
unfold Ya6,YE;split;[rewrite G;[exact Active|left;reflexivity]|split;[rewrite G;[exact Cont|right;left;reflexivity]|split]].
- exists w;rewrite G;[exact Empty|right;right;left;reflexivity].
- exists base,height,cap,fp,top;rewrite !Fields by lia;repeat split;tauto.
Qed.
End Qajd.
Module Qaje.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qbc Qak Q6h QPP Qbf Qaj Qac Qd8 QcW QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Q9J Qay Qi5 Qxm QgS QzY QIv Qb1 Qao QaL Qaiu Q2Z.
Theorem Ydbv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret floor child account storage:let buf:=YD bs in mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YH child ->Yfp s floor child account storage ->Ybi s child msg ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,Yfp t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPE _(Yb2 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data)Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(YS9 s en bs pl rows n bo arr tx log builder msg fence first G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(Yoq s en child msg(f_equal fst Before)Links)as Le.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybd _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfC val(Ypw _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YQV entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjL entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);destruct(YdBG entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage(Ycr en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0)(YiU en entry _ _ _ _ eq_refl Re)Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Rz&Lz);pose proof(YdZY entry z bs pl rows n bo arr tx log builder msg fence first(Ycr en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0)Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yd5 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(Ycr z u bs pl rows n bo arr tx log builder msg fence first eq_refl Gz0)as Runtime.
pose proof(YiU z u _ _ _ _ eq_refl Rz)as Ru.
destruct(YFu u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru(proj1 Lz)(proj2 Lz))as(h&H&Al&Lim&R).
pose proof(YdB7 u mid bs pl rows n bo arr tx log builder msg fence first h child account storage(Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz)ltac:(cbn;tauto)Key Write)as Rm.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdA _(Yb2 8)YIR(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qaje.
Module Qajf.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qae Qab QU Qar.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau QbA Qbi QrW QaC.
Theorem Ydbw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YA b len a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybo s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(YlX s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yl en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybj en hp item).
{ pose proof(Yls s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bound b len Own)as(Low&Size&End).
change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry.
exact(Yk7 en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(YfH _ _)Apart b len Own)Cell).
Qed.
End Qajf.
Module Qajg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ Qez QaT Qab QU Qar Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy Qar Qi5 Qb1 Qao Qbv QaL Q2Z Qau Qoq QcI Qa7 Qgg Qaiy Qajf.
Lemma YYT {F}(s:state 64 F)hp next r:YaR s hp r ->w2n hp<=w2n next ->YaR s next r.
Proof.
intros((Base&Wi&Str&Rep) &Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Wi|split;[exact Str|]]].
exact(Yl6 s s hp next _ _ _(table_lanes r)_ Rep Le Wi eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma Ydbx {F}(s:state 64 F)hp next child a b:Yfp s hp child a b ->w2n hp<=w2n next ->Yfp s next child a b.
Proof.
intros(A&B&Wa&Wb&Ra&Rb&Sep)Le.
exact(conj A(conj B(conj Wa(conj Wb(conj(YYT s hp next a Ra Le)(conj(YYT s hp next b Rb Le)Sep)))))).
Qed.
Lemma Ydby {F}(s t:state 64 F)child msg(fence first:word 64):YH child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) -> (forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->Ybi s child msg ->Ybi t child msg.
Proof.
intros(Hi&Fit&Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->Y8(memory t)child i=Y8(memory s)child i).
{ intros i Small;unfold Y8;f_equal;apply Above;rewrite Yo by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Small;unfold Y8;f_equal;apply Below;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
unfold Ybi in*;rewrite !C,!B by lia;exact Links.
Qed.
Theorem Ydbz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key child:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yd5(record_offset row)name,s)=(None,t) ->YH child ->Ybi s child msg ->Ybi t child msg.
Proof.
intros R Member M Key Run Fr Links;pose proof R as(h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_).
apply(Ydby s t child msg fence first Fr Fence Msg);[| |exact Links].
- exact(YdZk s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run).
- intros a Lo End;exact(Ydbw s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))ltac:(unfold YA;lia)).
Qed.
End Qajg.
Module Qajh.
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
Import Qaa QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qao Qb1.
Local Opaque guestAst Yi evaluate.
Import Qb1 Qbv Qao.
Lemma ordered_region_links {F}(s t:state 64 F)child msg(fence first:word 64):YH child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first -> (forall a,w2n child<=w2n a ->memory t a=memory s a) -> (forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->Ybi s child msg ->Ybi t child msg.
Proof.
intros(Hi&Fit&Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->Y8(memory t)child i=Y8(memory s)child i).
{ intros i Small;unfold Y8;f_equal;apply Above;rewrite Yo by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Small;unfold Y8;f_equal;apply Below;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
unfold Ybi in*;rewrite !C,!B by lia;exact Links.
Qed.
End Qajh.
Module Qaji.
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
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qao.
Local Opaque guestAst Yi evaluate.
Import Qbv Qao.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=w2n bs<=w2n(Y8(memory s)msg 152) /\w2n bs<=w2n(Y8(memory s)msg 160).
End Qaji.
Module Qajj.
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
Import QT QN QU QQ QZ Qao Qa3 QnV Qa6 QJ QaN.
Import alignment.
Import Qbv Qcq QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QzY ProtectedGlobal.
Import Qab QK1 QaN QIs Qp0 QZr Qha QaT Qdg Qau Qar Qadr QadC Qgx Q6p Qad Qbi Qa7 QxZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae0 Qae1.
Theorem Ydc0 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first value ret:YH ev ->YH root ->mapped s ->let tab:=Y8(memory s)ev 168 in Yga s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yej s tab ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top&Ptr&Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Zero Tab Val Run.
destruct(YFu s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yq a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word tab)by(unfold tab;rewrite Av;apply Ybs).
pose proof(YdDw s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)tab value ret Tables(or_introl eq_refl)Field M Tab Zero Val Run)as(New&Regions&High).
exact High.
Qed.
Theorem Ydc1 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=Y8(memory s)ev 168 in Yga s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YdDy s tab ->YdET s tab key ->w2n key+20<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Space HighKey Fit Tab K V Run.
destruct(YFu s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yq a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yq a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybs).
rewrite<-Addr in Space,Tab.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
assert(Sep:YAQ(Yq a)(array_order(table_arrays_at a))(Yc9(table_arrays_at a))key(Yav a)).
{ destruct HighKey as[HighKey|Rel].
2:{ rewrite<-Addr in Rel. destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
destruct Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia). now rewrite Wa. }
left;unfold YbZ1;change(w2n(array_order(table_arrays_at a))+(Yc9(table_arrays_at a)+1)*8<=w2n hp)in End;change(w2n hp<=scratchStart)in Limit;lia. }
rewrite<-Wa in Fit;pose proof(YdB2 s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YA;lia].
apply(proj1(YfH(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcF s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
exact High.
Qed.
Theorem Ydc2 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=Y8(memory s)ev 168 in Yga s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YxS s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B)) (start&Start&Rel)Tab K V Run.
destruct(YFu s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yq a=tab)by(unfold tab;congruence).
assert(Field:Yj s msg 152=panSem.Word(Yq a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybs).
rewrite<-Addr in Tab,Rel;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Y8 in Rel;unfold Yj in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
destruct(YdEN s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep&Fit).
pose proof(YdB2 s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YA;lia].
apply(proj1(YfH(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcF s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
exact High.
Qed.
End Qajj.
Module Qajk.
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
Import QU QQ QiN Qc2 Qao Qa3 QnV Qa6 QJ QaN Qbn.
Import alignment.
Import Qbv Qcq QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa7.
Import Qab QK1 QaN QIs Qp0 Qha QaT Qau Qbl QaD QCV Qae2 Qajj Qad.
Theorem Ydc3 {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:YH child ->YH root ->mapped s ->Yga s child rec root bs pl rows n bo arr tx log builder msg fence first ->YdEV s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros Fr Root M Live Empty Run.
set(tab:=Y8(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycm s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybs s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Yga en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(YoT s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
assert(Post:forall addr,w2n Yy<=w2n addr ->memory fin addr=memory en addr).
{ destruct Empty as[Z|[(Space&addr&Addr&High&Fit)|(addr&Addr&Relative)]].
- exact(Ydc0 en fin child rec root bs pl rows n bo arr tx log builder msg fence first(Word(n2w 1))rv Fr Root M At Z eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(Ydc1 en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Space High Fit eq_refl eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(Ydc2 en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Relative eq_refl eq_refl eq_refl SetCall). }
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
intros addr High;rewrite(f_equal(@memory _ _)FrT:memory t=memory fin);exact(Post addr High).
Qed.
End Qajk.
Module Qajl.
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
Import QQ QZ Qao Qa3 QnV Qa6 QJ QaN.
Import alignment.
Import Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa7.
Import Qab QK1 QaN QIs Qp0 Qha QaT Qau Qae2 QbI QdY Qajk Qlu.
Theorem Ydc4 {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:YH child ->YH root ->mapped s ->Yga s child rec root bs pl rows n bo arr tx log builder msg fence first ->YdEV s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yad s child ->Yad t child.
Proof.
intros Fr Root M Live Key Run;apply(Yjm s t child).
- exact(Yb69(Yh guestFn_warm_address)s t _(proj1 M)ltac:(vm_compute;reflexivity)Run).
- intros j I;unfold Yj;apply(Ydc3 s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Key Run).
destruct Fr as(Low&Roof&_);change(scratchStart<=w2n(child+n2w j)%w);change(w2n child+280<=2965299200)in Roof;unfold Ynv in I;rewrite Yo by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Qajl.
Module Qajm.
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
Import QU QQ Qao Qa3 QnV Qa6 QJ QaN Qaj Qak.
Import alignment.
Import Qbv QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa7.
Import Qab Qaj QK1 QaN Qp0 QIs QCE Q0g QF0 Qbl Q3T Qae0 Qa6 Q59 Q0t Qajl QdY QbI.
Lemma Ydc5 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->let P:=fun u=>Yga u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Ya s(strlit "code_address")key ->YxS s(Y8(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root P Live Word Key E Buf;destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y8X s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(Yed z t ev(f_equal(@Yx _)Frame)).
apply(Ydc4 en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M);[exact(YoT s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)|right;right;exists key;auto|exact Run|exact Buf].
Qed.
Theorem Ydc6 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Yga u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->YdEt s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YU1,s)=(None,t) ->Yad s ev ->Yad t ev.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E Buf.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;exact Buf.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdEv s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
assert(Bm:Yad mid ev).
{ destruct(Ydi s mid None _ _ C)as(p&ls&rt&rv&z&Enter&Call&Frame&_).
apply(Yed z mid ev(f_equal(@Yx _)Frame)).
exact(Ydba s z(strlit "charge_gas")_ p ls rt ev _ eq_refl M(proj1(proj1(proj2(proj2 Live))))Enter Call Buf). }
refine(Ydc5 mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm _ At E Bm).
unfold Ya;now rewrite L.
Qed.
End Qajm.
Module QrA.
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
Import Qfd QfK Qak Qac QeR Qmd QbL Qbm Qaj Ql2 QmR Qef QkO.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdY QbI Qcp.
Definition Yjj {F}(s:state 64 F)ev rec:=Ya6 s ev rec/\Yad s ev.
Lemma Ytn {F}(s t:state 64 F)ev rec:Yx t=Yx s ->Yjj s ev rec ->Yjj t ev rec.
Proof. intros E(S&B);split;[exact(YiC s t ev rec E S)|exact(Yed s t ev E B)]. Qed.
Theorem Ys7 {F}p(s t:state 64 F)ev rec fuel r:Yel(effect_function YcP fuel)p=true ->mapped s ->YH ev ->Yjj s ev rec ->evaluate(p,s)=(r,t) ->YaZ r ->Yjj t ev rec.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>Yjj x ev rec).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(Ytn x y ev rec E)).
refine(Yu9 p s P Transport _(YpQ p s P Transport YcP _ M fuel)M p Static s r t(reached_root _ _)Live Run Flow).
- intros site f args Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key Yd8U ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YCi f Check))as K.
exact(YbL key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YE z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold YE;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Yg1 z ev ->Yad z ev ->P z)by(intros St Buf;split;[unfold Ya6;tauto|exact Buf]).
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(Yd8o x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Ydba x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(Yd8n(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Ydbb(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yed x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YEa x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(Yd8m(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Ydbc(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yed x _ ev eq_refl Gx)).
Qed.
End QrA.
Module QoV.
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
Import QyQ.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qer.
Import Qvv Qa6 Qa3 Qa5 QJ.
Import Qa2 ProtectedGlobal.
Import Qhj QQ QbL Qaa QCd QzL QfX Qaj Qab Qao.
Local Opaque guestAst Yi evaluate.
Import Qee ProtectedGlobal QQ.
Import Parameters.
Import Qf0 QbI Qbv Qa5B Qee.
Lemma Ydc7 {F}(s t:state 64 F)child rec ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Yko s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr").
Proof.
intros M Ev Cur Quiet Run.
destruct(Yays _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\FLOOKUP(globals before)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8L s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same;injection Same as Mt Gt;rewrite Gt;split;[exact Cur|reflexivity].
- pose proof(Yd8L s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yh5 handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yl st=Yl z)by exact Eq.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as St;pose proof(f_equal snd St:globals st=globals s)as G.
assert(Cs:code st=Yi)by exact Hcode.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite G.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite G.
destruct(YMp st u child rec rv Cs V R Hand)as(_&Cu&_).
assert(Key:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals st)(strlit "frame_mem_ptr")).
{ refine(YbP _ _(YbL _ 5)Ynl _ st u _ Cs Hand);vm_compute;reflexivity. }
pose proof(f_equal(@Yx F)Res)as Fin;change(Yx before=Yx u)in Fin;injection Fin as Bm Bg;rewrite Bg;split;[exact Cu|rewrite Key,G;reflexivity]. }
destruct Pre as[R P];destruct(YK6 _ _ _ _ R Tail)as(Gl&_);injection End as _ G;now rewrite G,Gl.
Qed.
Lemma Ydc8 {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->Yko s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yad s child ->Yad t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(Yd8N s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold Yad,Y8 in*;rewrite !Fields by auto.
rewrite(Ydc7 s t child rec ret M Ev Cur Quiet Run);exact P.
Qed.
End QoV.
Module QGm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qaa QZ QaG Qer QaI QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qhj QZ Qaa Qfd QaU QeR QfX QbL QaF QnH QaA Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QEH.
Import lemmas.
Import QrA QdY Qf0 QbI.
Lemma Ydc9 {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->YE s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(Ynl,s)=(Some(panSem.Return rv),t) ->Yad s ev ->Yad t ev.
Proof.
intros M Empty Ev Cur Fr Gap Arg Run Buf.
destruct(exception_table_frame s t ev rec err rv M Empty Ev Cur Fr Gap Arg Run)as(_&Keep).
apply(Yjm s t ev);[| |exact Buf].
- refine(YbP _ _(YbL _ 5)Ynl _ s t _(proj1 M)Run);vm_compute;reflexivity.
- intros i I;unfold Yj;apply Keep;unfold Ynv in I;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros j J E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);cbn in J;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
Lemma YO3 {F}(s t:state 64 F)ev rec:Yl t=Yl s ->Yjj s ev rec ->Yjj t ev rec.
Proof. intro E;apply Ytn;exact(f_equal(@Yx F)E). Qed.
Theorem YdcA {F}(s t:state 64 F)ev rec op:eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjj s ev rec -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->Yjj z ev rec) ->evaluate(Yz,s)=(None,t) ->Yjj t ev rec.
Proof.
intros Fetch M Fr Gap G Transfer Call;set(en:=YaY s op)in*.
destruct(YaD YF Yz s)as(k&W).
destruct(YgS s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(YO3 z(set_locals(locals s)z)ev rec eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yh5 caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YO3 z entry ev rec eq_refl Pre)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YX6 entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
apply(YO3 u t ev rec End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(Ydc9 entry u ev rec err v Mz Bz Ez Cz Fr Gap Arg Body Gz).
Qed.
Theorem YdcB {F}(s t:state 64 F)ev rec op fuel:Yxl YcP fuel op=true ->eval s Yar=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjj s ev rec ->evaluate(Yz,s)=(None,t) ->Yjj t ev rec.
Proof.
intros Check Fetch M Fr Gap L Call;apply(YdcA s t ev rec op Fetch M Fr Gap L);[|exact Call].
intros z r Run Flow;unfold Yxl in Check;destruct(Yf6 op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(Yly _ _ _ Path(YaY s op)eq_refl)as(_&Eq&_);rewrite Eq in Run.
eapply(Ys7 leaf(YaY s op)z ev rec fuel r Check M Fr(YO3 s(YaY s op)ev rec eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QGm.
Module QHQ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao Qfx QaI QJ Qa5 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qfd Qao FrameIterationWork QeR.
Import Parameters.
Import Qbr QGm QrA QUx Qam.
Definition YGY {F}(s:state 64 F):=exists ev rec,YH ev/\w2n rec+104<=w2n ev/\Yjj s ev rec.
Definition YdcC {F}(s:state 64 F)(op:word 8):=Yxl YcP 3(w2w op)=true \/(Yd8k(w2w op)=true/\eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0))).
Lemma YdcD {F}(s t:state 64 F):Yl t=Yl s ->YGY s ->YGY t.
Proof. intros Eq(ev&rec&Fr&Gap&Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|exact(YO3 s t ev rec Eq Stack)]]. Qed.
Lemma YdcE {F}(s t:state 64 F)(op:word 8):YdcC s op ->eval s Yar=Some(ValWord(w2w op)) ->mapped s ->YGY s ->evaluate(Yz,s)=(None,t) ->YGY t.
Proof.
intros Check Fetch M(ev&rec&Fr&Gap&Stack)Run;exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Check as[Static|(Pop&Empty)].
- exact(YdcB s t ev rec(w2w op)3 Static Fetch M Fr Gap Stack Run).
- apply(YdcA s t ev rec(w2w op)Fetch M Fr Gap Stack);[|exact Run].
intros z r Body Flow;pose proof(proj2(Yd8l(YaY s(w2w op))z _ r Pop eq_refl(proj1 M)Empty Body))as Eq.
exact(YO3 s z ev rec Eq Stack).
Qed.
End QHQ.
Module Qajn.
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
Import Qam QdO QZ Qaa QbL.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QdO QlW QjF QaM Qbb.
Import asm.
Import lemmas.
Import Qad4 QaNY Qa1 Qbc Qc2 Qbn QGm QrA QdY.
Lemma YdcF {F}(s t:state 64 F)ev rec a e dst r:YH ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) -> (forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->Yjj s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->Yjj t ev rec.
Proof.
intros Fr Low High A Width((V&C&B&Stack) &G)E.
destruct(YM8 a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
split.
{ split;[unfold YE;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yj in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yo by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Yjm s t ev);[now rewrite Gl| |exact G].
intros off I;unfold Yj;apply Keep;right;unfold Ynv in I;rewrite Yo by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma YdcG {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yj s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yjj s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->Yjj t ev rec.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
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
destruct(YdAh base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdAh base sp j cap ev Gap Size Lj)as(LoB&HiB).
pose proof(YdcF s6 u ev rec _ _ pa None Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB) (YO3 s s6 ev rec eq_refl Live)WriteA)as Lu.
destruct(Ybl _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(YdcF u z ev rec _ _ pb None Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;eapply(YO3 z);[reflexivity|exact Lz]|discriminate End].
Qed.
End Qajn.
Module Q3o.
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
Import Qam QZ QaU Qbm Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QlW QjF Qbb.
Import asm.
Import lemmas.
Import QlN QKE QaY Qc2 Qbn.
Import asm.
Import lemmas.
Import QadO QGm QrA Qajn QTJ.
Lemma YdcH {F}(s t:state 64 F)ev rec item sp r:mapped s ->YH ev ->Ya s(strlit "item")item ->Yj s ev 16=panSem.Word sp ->w2n item<w2n sp ->Yjj s ev rec ->evaluate(swap_call,s)=(r,t) ->YaZ r ->Yjj t ev rec.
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
apply(YO3 u(set_locals(locals s)u)ev rec eq_refl);exact(YdcG en u ev rec(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(YO3 s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YA0(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem YdcI {F}(s t:state 64 F)ev rec item r:mapped s ->YH ev ->Ya s(strlit "item")item ->Yjj s ev rec ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yah r ->Yjj t ev rec.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ys7 _ s x ev rec 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(Ys7 _ s x ev rec 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YI _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yh8 _ _ _ _ Charge);exact Item).
assert(H:eval x(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye1 x ev _ _ V);[apply(Ycm x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ybb(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(YO3 x(empty_locals x)ev rec eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(YdcH x u ev rec item sp _ Mx Fr It Height Test Lx Swap Flow).
*pose proof(YdcH x u ev rec item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(Ys7 swap_end u t ev rec 1 r eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem YdcJ {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->Yjj s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Yjj t ev rec.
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
pose proof(YdcI en u ev rec _ result M Fr A Live Body G)as Lu.
exact(Ytn u t ev rec End Lu).
Qed.
End Q3o.
Module Qajo.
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
Import QMI QMP QMj Qbb QOz Qa6 Qn3.
Import QdY QrA.
Theorem YdcK {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yjj s ev rec ->evaluate(YRs,s)=(r,t) ->Yah r ->Yjj t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;pose proof Live as((V&C&B&Stack) &G).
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
assert(Lu:Yjj u ev rec).
{ split.
{ split;[unfold YE;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(Yjm s u ev);[now rewrite Gl|intros i I;apply Upper;unfold Ynv in I;intuition lia|exact G]. }
pose proof(Ys7 YSF u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
exact(Ytn z t ev rec(eq_trans End Last)Lz).
Qed.
End Qajo.
Module Q3v.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qer QaI FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qad.
Import QaU Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QMj Qbb Qa6 QaY Q0A Q2y Q2L QKE Qajo QGm QrA.
Lemma YdcL {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yjj s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->Yjj t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;rewrite(YbVD s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YRs,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Ys7(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(Ys7(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yh8 s u _ _ E);exact Arg).
assert(Hu:FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite(YbP(strlit "heap_ptr")_(YbL _ 4) (push_charge nbytes)eq_refl s u None(proj1 M)E);exact Hp. }
exact(YdcK u t ev rec hp nbytes r(YI _ _ _ _ E M)Fr A Size Hu Hi Lu Run Good).
Qed.
Theorem YdcM {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yjj s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Yjj t ev rec.
Proof.
intros Range O M Fr Hp Hi Live Run Good;pose proof(YbtM b Range)as L.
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
pose proof(YdcL en u ev rec hp _ result M Fr A Size Hp Hi(YO3 s en ev rec eq_refl Live)Body G)as Lu.
exact(Ytn u t ev rec End Lu).
Qed.
End Q3v.
Module QX0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao Qfx QaI QJ Qa5 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbr Qad.
Definition YdcN {F}(s:state 64 F):=exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy.
End QX0.
Module Qajp.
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
Import QU QQ Qao Qa3 QnV Qa6 QJ QaN Qax QeC.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QK1 QaN QIs Qha QaT Qau Qad Qa7 Qbs Qbc QaD QqB Qbb Qao Qae6 QX0.
Lemma YdcO {F}(s t:state 64 F)name src rest ret:mapped s ->YdcN s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists u last,mapped u/\(forall addr,w2n Yy<=w2n addr ->memory u addr=memory s addr) /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros M(hp&Ptr&Ceiling)Run.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yac hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaE(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaT.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yac hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists u,last;split;[exact(YI _ _ _ _ Copy Mb)|split;[|split;[exact Keys|split;[exact Tail|now rewrite Exit]]]].
intros addr Above;rewrite(Kept addr);[exact(f_equal(fun m=>m addr)Mem)|right].
change(w2n stop<=scratchStart)in Limit;change(scratchStart<=w2n addr)in Above;lia.
Qed.
End Qajp.
Module Qajq.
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
Import QQ Qao Qa3 QnV Qa6 QJ QaN Qaj Qax QeC.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab Qaj QK1 QaN Qha QaT Qau Qad Qa7 Qbs QqB Qbb Qao Qbf QIs QDS QX0 Qajp.
Theorem YdcP {F}(s t:state 64 F)(P:state 64 F->Prop)ret: (forall x y, (forall a,w2n Yy<=w2n a ->memory y a=memory x a) -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y) ->mapped s ->evaluate(Yjn,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z/\YdcN z) ->P t.
Proof.
intros Frame M Run Code.
assert(Same:forall x y:state 64 F,Yx y=Yx x ->P x ->P y)by(intros x y Eq;apply Frame;[intros;now rewrite(f_equal fst Eq:memory y=memory x)|intros;now rewrite(f_equal snd Eq:globals y=globals x)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdEi,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao7 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto)Call)as(Bz&Hz).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdEj,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb2 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Bg:P gate)by exact(Same z gate Ec Bz).
assert(Hg:YdcN gate)by(destruct Hz as(h&Hp&Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq YTG YdEk,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YTG,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Same gate after(YdA _(Yb2 12)YTG(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)Bg).
- pose proof(YdA _(Yb2 12)YTG(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
assert(Ha:YdcN after)by(destruct Hg as(h&Hp&Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(YdcO after fin(strlit "da")YdEm YdEl ret(YI _ _ _ _ Guard Mg)Ha Decision)as(u&out&Mu&High&Keys&Q&Eq).
assert(Bu:P u)by(exact(Frame after u High Keys(Same gate after Data Bg))).
apply(Same out fin(f_equal(@Yx _)Eq)).
exact(Same u out(YdA _(Yb2 12)YdEl(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)Bu).
Qed.
End Qajq.
Module Qajr.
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
Import QQ QZ Qao Qa3 QnV Qa6 QJ QaN.
Import alignment.
Import Qaa QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab QK1 QaN Qha QaT Qau Qa7 Qbs QqB Qbb Qao QIs QDS QX0 QbI QdY Qajq.
Theorem YdcQ {F}(s t:state 64 F)ev ret:mapped s ->YH ev ->evaluate(Yjn,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->Yad z ev/\YdcN z) ->Yad t ev.
Proof.
intros M Fr Run Code;apply(YdcP s t(fun u=>Yad u ev)ret);[|exact M|exact Run|exact Code].
intros x y High Keys;apply(Yjm x y ev).
- apply Keys;discriminate.
- intros i I;unfold Yj;apply High;destruct Fr as(Low&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold Ynv in I;change(scratchStart<=w2n(ev+n2w i)%w);rewrite Yo by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Qajr.
Module QEZ.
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
Import Qaj QaX Qae.
Import SourceSemantics.
Import QaT QaK.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaj QgU QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qao Qgy Qaj8 QcI.
Lemma YCn {F}(s t:state 64 F)bs tx addr:Yec s bs tx addr ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yec t bs tx addr.
Proof.
intros[High|(A&B)]Eq Dom Byte;[now left|right].
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as G.
assert(Carry:forall base off,(exists hp item,Yn s hp/\Yao s base off(Yq item) /\YaR s hp item/\Yav item=20/\Y9J hp item addr) ->exists hp item,Yn t hp/\Yao t base off(Yq item) /\YaR t hp item/\Yav item=20/\Y9J hp item addr).
{ intros base off(h&item&P& (D&Cell) &R&Sz&Pos);exists h,item;split;[unfold Yn;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yj in*;now rewrite Mem]|exact(conj(Yid s t _ _ Mem Dom Byte R)(conj Sz Pos))]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Definition YdcR {F}(s:state 64 F)bs tx ret:=exists flag addr fee,ret=panSem.RStruct[ValWord(n2w flag);ValWord addr;ValWord(n2w fee)] /\Yec s bs tx addr.
Lemma YdcS {F}(s t:state 64 F)bs tx ret:YdcR s bs tx ret ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->YdcR t bs tx ret.
Proof. intros(flag&addr&fee&Val&Key)E D B;exists flag,addr,fee;exact(conj Val(YCn s t _ _ _ Key E D B)). Qed.
End QEZ.
Module Qajs.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaK Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau Qbi Qa7 QcI Q8w QtX QxN QTf QajA Qaj8 QSv QRR QgN QkU Qfj.
Lemma YdcT {F}(s t:state 64 F)base off hp stop: (exists h item,Yn s h/\Yao s base off(Yq item) /\YaR s h item/\Yav item=20) ->Yn s hp ->Yn t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->w2n base+off+8<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->exists item,Yao t base off(Yq item) /\YaR t stop item/\Yav item=20/\Y9J stop item hp.
Proof.
intros(h&item&H& (D&Cell) &R&Width)Ptr Next Al End Room Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof R as((Base&W&Str&Rep) &_);pose proof Rep as(_&_&_&_&Roof&_).
exists item;split;[split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]|].
split;[apply(Yrr t hp stop item ltac:(lia));apply(YeM s t _ _ R Dom Byte)|].
- intros b len a Seg[L E];destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&Cap);apply Keep;lia.
- split;[exact Width|right;split;[exact Roof|split;[exact Al|now rewrite Width]]].
Qed.
Lemma YdcU {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Y1x s tx ->YcM s bs ->Yn s hp ->Yn t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->YdaF true t tx hp/\YZx t bs hp.
Proof.
intros(h&old&fresh&warm&H&A&Lim&BsLo&TxLo&Fence&Msg&Hi&_)Acc Block Ptr Next Al End Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YdcT s t tx 8 hp stop Acc Ptr Next Al End ltac:(lia)Dom Byte Keep)as(i&S&R&W&P).
destruct(YdcT s t bs 72 hp stop Block Ptr Next Al End ltac:(lia)Dom Byte Keep)as(j&Sj&Rj&Wj&Pj).
split;[exists stop,i;auto 8|exists stop,j;auto 8].
Qed.
End Qajs.
Module Qajt.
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
Import QU QQ Qao Qa3 QnV Qa6 QJ QaN Qax QeC.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QK1 QaN QIs Qha QaT Qau QaL Qad Qbi Qa7 Qbs Qbc QaD QqB Qbb Qd8 Qbl Qao.
Definition copy_twenty name(src:exp 64):prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local name;src;panLang.Const(n2w 20)].
Definition alloc_copy_twenty name src rest:prog 64:=DecCall name One(strlit "alloc")[panLang.Const(n2w 24)](Seq(copy_twenty name src)rest).
Lemma copy_twenty_frame {F}(s t:state 64 F)name src dst:mapped s ->Ya s name dst ->w2n dst+20<=dimword 64 ->evaluate(copy_twenty name src,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdS s t(w2n dst)20.
Proof.
intros M Key Room Run;destruct(Ydi s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args;rewrite Key in Args;destruct(eval s src)as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YXV en z dst 20 ret eq_refl eq_refl ltac:(reflexivity)Room Body)as Cells;pose proof(YOk en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[change(globals(Yl t)=globals s);rewrite Frame;exact Globals|]].
intros q Away;change(memory(Yl t)q=memory s q);rewrite Frame;exact(Cells q Away).
Qed.
Import Qae6 Qajs Qgy Qay Q7n QajN Qbi.
Theorem YdcV {F}(s t:state 64 F)name src rest bs pl rows n bo arr tx log builder msg fence first ret:Yd2 s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists hp u last,Yn s hp/\Ya u name hp/\Yd2 u bs pl rows n bo arr tx log builder msg fence first/\Yec u bs tx hp/\ reached(alloc_copy_twenty name src rest)s rest u/\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yl t=Yl last.
Proof.
intros(Tables&Cache&Acc&Block)M Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Ceiling&BsFit&TxFit&Fence&Msg&First&Rest).
unfold Yn in Ptr.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUu _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),Yex in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdU en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yac hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaE(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaT.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yac hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yac hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
destruct(YdcU s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Acc Block Ptr S Al ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1)ltac:(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)))as(Au&Bu).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a)by(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)).
assert(Ru:Yam u bs pl rows n bo arr tx log builder msg fence first).
{ apply(YXc s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr S);[apply aligned_align| | | |exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[lia|exact Limit].
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity. }
pose proof(YdZf s u hp stop tx(YD bs)Cache Ptr S ltac:(lia)ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1)Old)as Cu.
exists hp,u,last;split;[exact Ptr|split;[unfold Ya;rewrite Names;exact K|split;[exact(conj Ru(conj Cu(conj(YdbM true u tx hp Au)(YdbN u bs hp Bu))))|split;[right;exact(conj Au Bu)|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]]]]].
Qed.
End Qajt.
Module Qaju.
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
Import QU QQ Qao Qa3 QnV Qa6 QJ QaN Qaj Qax QeC.
Import alignment.
Import Qac QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab Qaj QK1 QaN Qha QaT Qau Qad Qa7 Qbs QqB Qbb Qao Qbf QIs QDS Qae7 Qgy QEZ Qajt.
Theorem YdcW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first orig ret:let P:=fun u=>Yd2 u bs pl rows n bo arr tx log builder msg fence first in mapped s ->Ya s(strlit "addr")orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(Yjn,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t/\YdcR t bs tx ret.
Proof.
intros P M Original High Fit Run Code.
assert(Transfer:forall x y:state 64 F,Yl y=Yl x ->P x/\YdcR x bs tx ret ->P y/\YdcR y bs tx ret).
{ intros x y E(Px&Key);split;[eapply YiT;[exact Px|exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]|exact(YdcS x y _ _ _ Key(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))]. }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdEi,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yao7 _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Transfer last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdEj,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybd _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb2 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(YiT z y _ _ _ _ _ _ _ _ _ _ _ _ Pz Ec D B)).
apply(Transfer fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(YiT y gate _ _ _ _ _ _ _ _ _ _ _ _ Py eq_refl eq_refl eq_refl)).
change(evaluate(Seq YTG YdEk,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YTG,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-.
pose proof(YdA _(Yb2 12)YTG(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg&_&Bg&_).
split;[exact(YiT gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)|].
assert(Kg:Ya gate(strlit "addr")orig)by(unfold gate,mid,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Original).
change(evaluate(If(Cmp Equal(Var Local(strlit "v"))(panLang.Const(n2w 0)))(panLang.Return(YdEo 0(strlit "addr")0))panLang.Skip,gate)=(Some(panSem.Return ret),after))in Guard.
destruct(proj2(YdEq _ _ _ _ _ _ _ Guard)ret eq_refl)as(w&W&E).
unfold Ya in Kg;rewrite Kg in W;injection W as<-;exists 0,orig,0;split;[exact E|left;auto].
- pose proof(YdA _(Yb2 12)YTG(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg&_&Bg&_).
pose proof(YiT gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)as Pa.
pose proof(YI _ _ _ _ Guard Mg)as Ma.
rewrite cost_buffer_shape in Decision.
destruct(YdcV after fin(strlit "da")YdEm YdEl bs pl rows n bo arr tx log builder msg fence first ret Pa Ma Decision)as(hp&u&out&Hp&Key&Pu&Ku&Site&Q&Eq).
apply(Transfer out fin Eq);pose proof(path_mapped _ _ _ _ Ma Site)as Mu.
pose proof(YdA _(Yb2 12)YdEl(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)as EndData.
pose proof(evaluate_invariants _ _ _ _ Q)as(Dq&_&Bq&_).
split;[exact(YiT u out _ _ _ _ _ _ _ _ _ _ _ _ Pu EndData Dq Bq)|].
destruct(YdEs u out hp ret Key Q)as(fee&E);exists 1,hp,fee;exact(conj E(YCn u out _ _ _ Ku EndData Dq Bq)).
Qed.
End Qaju.
Module Qajv.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaN Qc4 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgj QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac QgU Qan QbX Qab Qau Qfq Qa7.
Import alignment.
Import alignment.
Import Qa9 Qao Qaju QEZ Qgy QDS.
Theorem YdcX input ctxt s0 k sys s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yjn s ->YC QG.entry_call start lower ->YB QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->let P:=fun u=>Yd2 u bs pl rows n bo arr tx log builder msg fence first in P s ->Yal bs tx ->Ya s(strlit "addr")addr ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->evaluate(Yjn,s)=(Some(panSem.Return ret),t) ->P t/\YdcR t bs tx ret.
Proof.
intros D start Sys Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
apply(YdcW s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs&Args&Look&Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in*end.
assert(Reach:reached Yjn s(Yh guestFn_ext_code_of)u).
{ change Yjn with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdEi).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }
apply(YdbW input ctxt s0 k sys u z lower addr val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Site Reach)U P Time Floor).
- exact(YiT s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl).
- exact Order.
- reflexivity.
- left;auto.
- exact Call.
Qed.
End Qajv.
Module Qajw.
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
Import QQ Qao Qa3 QnV Qa6 QJ QaN Qak.
Import alignment.
Import Qbv Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QzY ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN Qp0 Qco Qado Qbz Qcd QIs QCE Q0g Qbl Qi0 Qae0 Qa6.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:YH ev ->Yga s ev rec root bs pl rows n bo arr tx log builder msg fence first ->globals t=globals s -> (forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->YxS s(Y8(memory s)ev 168)key ->YxS t(Y8(memory t)ev 168)key.
Proof.
intros Fr(_&_&_& (Av&Sv) &a&b&Tables& (floor&Rows) &A&B)Gl Mem(hp&Hp&Rel).
destruct(YFu s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((HL&NR&_) &_) &_).
assert(Tab:Y8(memory s)ev 168=Yq a)by congruence.
assert(Hd:Y8(memory t)ev 168=Y8(memory s)ev 168).
{ unfold Y8;rewrite Mem;[reflexivity|]. intros i[<-|[<-|[]]]E;apply Qa6.Ydy in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Word:forall i,i<=80 ->Y8(memory t)(Yq a)i=Y8(memory s)(Yq a)i).
{ intros i Small;unfold Y8;rewrite Mem;[reflexivity|]. intros j J;apply YqX;[exact Fr|cbn in J;intuition lia|rewrite Yo by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold Yn;now rewrite Gl|]. rewrite Hd,Tab in*;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Import QajW Qgy.
Theorem YdcY {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->Yga s ev rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd2 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Yec s bs tx key ->evaluate(delegation_charge,s)=(None,t) ->Ready t/\Yec t bs tx key.
Proof.
intros M Fr Live Ready Ix Key E;destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Gl:globals t=globals s)by(change(globals(Yl t)=globals s);rewrite Frame;exact(YdDu en z _ _(or_intror eq_refl)(proj1 M)Run)).
assert(Mem:forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(Yl t)addr=memory s addr);rewrite Frame.
assert(Safe:Yfs(Yh guestFn_charge_gas)en addr).
{ apply(YCR(Yh guestFn_charge_gas)en ev(Ydx[]) [64;184]addr(proj1 M) (proj1(proj1(proj2(proj2 Live)))) (YzP[]0 eq_refl) (Yw9[]_ eq_refl)eq_refl Away). }
exact(YhB(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (Qbz.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Run). }
pose proof Ix as((hp&old&fresh&warm&H&Al&Lim&Rest) &_).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(YdbX s t bs pl rows n bo arr tx log builder msg fence first hp key Ix Key H Gl D B).
intros addr Bound;apply Mem;intros i In Eq;rewrite Eq in Bound.
destruct Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct In as[<-|[<-|[]]];rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End Qajw.
Module Qajx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcQ Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau QbA Qbi Qa7 QcI QaC Q8w QtX QkU Qcv QrW QqV Qfj Qbh QgN Qbk Qaj8 QRR QSv QTf.
Theorem YdcZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab addr key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->YdaF true s tx addr ->YZx s bs addr ->Yj s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YdaF true t tx addr/\YZx t bs addr.
Proof.
intros Tables Acc Block Slot M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&BsRows&TxRows&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Field) &_);change(Yj s msg 152=Word(Yq r))in Field;rewrite Slot in Field;injection Field as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YpM s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yk7 s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Carry:forall base bytes off q,YS bs pl rows n bo arr tx log builder fence first base bytes ->off+8<=bytes ->List.In q(old++fresh) ->Yao s base off(Yq q) ->YaR s hp q ->Y9J hp q addr ->Yao t base off(Yq q) /\YaR t stop q/\Y9J stop q addr).
{ intros base bytes off q Own Fit Iq(D&Cell)Row Pos;split.
- destruct(Bounds base bytes Own)as(L&N&End);split;[now rewrite Dom|unfold Yj in*].
rewrite(W base bytes _ L N End(proj1(YfH _ _)Away _ _ Own));[exact Cell|].
unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(Yda8 _ _ _ _(proj1 Span)Pos)].
apply(Yrr t hp stop q(proj1 Span));apply(YeM s t _ _ Row Dom Byte).
assert(Ne:Yq r<>Yq q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq.
apply(List.NoDup_remove_2(map Yq(old++fresh))(map Yq siblings)(Yq r)ND).
apply in_or_app;left;rewrite Eq;now apply in_map. }
pose proof(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)as Sep.
intros base' len a Seg C;pose proof Row as((Lo&Wi&Str&Rep) &_).
destruct(YcF s hp _ _ _ _ Rep Lo Str base' len Seg)as(L&N&End).
exact(W base' len a L N End(proj1(YfH _ _)Sep _ _ Seg)C). }
assert(Find:forall base rs items row q, (forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(YaU s base)rs items ->List.In row rs ->YaR s hp q ->Yao s base(record_offset row)(Yq q) ->List.In q(old++fresh)).
{ intros base rs items row q Side Bind Member Row QS.
destruct(Ybo s base rs items row Bind Member)as(pre&actual&post&Eq& ((_&Sc) &_)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
congruence. }
split.
- destruct Acc as(h&q&Ptr&S&R&Size&Pos);unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof(Find tx tx_rows fresh(Build_record_table 8 20 24 32)q(fun i I=>in_or_app _ _ _(or_intror I))TxRows(or_introl eq_refl)R S)as I.
destruct(Carry tx 72 8 q ltac:(left;right;auto)ltac:(lia)I S R Pos)as(S' &R' &P').
exists stop,q;exact(conj Hp(conj S'(conj R'(conj Size P')))).
- destruct Block as(h&q&Ptr&S&R&Size&Pos);unfold Yn in Ptr;rewrite H in Ptr;injection Ptr as<-.
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
pose proof(Find bs _ old YaJ q(fun i I=>in_or_app _ _ _(or_introl I))BsRows Member R S)as I.
destruct(Carry bs 80 72 q ltac:(left;left;left;auto)ltac:(lia)I S R Pos)as(S' &R' &P').
exists stop,q;exact(conj Hp(conj S'(conj R'(conj Size P')))).
Qed.
End Qajx.
Module QUg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QaK QU Qar Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh8 Qhl.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfl Qar QPP QbJ.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQv Qmc Qbb QaYY QTy QDg QaL Qha Qau QbA Qbi Qa7 QaC Q8w QtX Qcv QrW QqV Qbh Qbk QSv QTf QgN Qeq.
Theorem Ydca {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb1 s bs tx ->Yj s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yb1 t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yj s msg 152=Word(Yq r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YpM s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yk7 s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yj t base off=Yj s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yj.
apply(W base len _ L Le End(proj1(YfH _ _)Away base len Own));unfold YA;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
apply(YdZe s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(YaU s base)rs items ->List.In rw rs ->Yao s base(record_offset rw)(Yq q) ->List.In q(old++fresh) /\Yav q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybo s owner rs items rw Bind Member)as(p&actual&z&Eq& ((_&Sc) &Wi&_)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya8 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q(old++fresh) /\Yav q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaJ _ old bs ltac:(intros;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq&Width).
assert(Ne:Yq r<>Yq q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yq(old++fresh))(map Yq siblings)(Yq r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcF s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfH _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
Qed.
End QUg.
Module Qajy.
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
Import QU QQ QZ QiN Qc2 Qao Qa3 QnV Qa6 QJ QaN Qbn.
Import alignment.
Import Qbv Qcq QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa7.
Import Qab QK1 QaN QIs Qp0 Qha QaT Qau Qbl QaD QCV Qae2 QRR QSv Qay Qgy QUg QTY QtX Qeq Qajx.
Theorem Ydcb {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:YH child ->YH root ->mapped s ->Yga s child rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd2 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Yec s bs tx addr ->Ya s(strlit "addr")addr ->YdEV s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Ready t/\Yec t bs tx addr.
Proof.
intros Fr Root M Live Ready(R&Cache&Idx)Mode Addr Supported Run.
pose proof(YdEW s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Supported Run)as(_&_&_&_&a0&b0&Rt&_).
set(tab:=Y8(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycm s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybs s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgT 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye1 s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Yga en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(YoT s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yj en msg 152=Word tab)by(change(Yj s msg 152=Word tab);change(Y8(memory s)child 168=Y8(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybs).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
pose proof(YdZb en fin bs pl rows n bo arr tx log builder msg fence first(YD bs)warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv Tables(Yw0 s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl)eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(Ydca en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables(YdY s en _ _ eq_refl Idx)Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
split;[exact(conj Rt(conj(Yw0 fin t _ _ Cf(f_equal(@globals 64 F)FrT)(f_equal(@memaddrs 64 F)FrT)(f_equal(@be 64 F)FrT)(f_equal(@memory 64 F)FrT))(YdY fin t _ _ FrT Ifin)))|].
destruct Mode as[High|(Acc&Block)];[now left|right].
destruct(YdcZ en fin bs pl rows n bo arr tx log builder msg fence first tab addr addr(n2w 1)rv Tables(YLw true s en _ _ eq_refl Acc) (YEO s en _ _ eq_refl Block)Field M eq_refl eq_refl eq_refl SetCall)as(Af&Bf).
exact(conj(YLw true fin t _ _ FrT Af)(YEO fin t _ _ FrT Bf)).
Qed.
End Qajy.
Module Q82.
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
Import QU QQ Qao Qa3 QnV Qa6 QJ QaN Qaj Qak.
Import alignment.
Import Qbv QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa7.
Import Qab Qaj QK1 QaN Qp0 QIs QCE Q0g QF0 Qbl Q3T Qae0 Qa6 Q59 Q0t Qgy QEZ Qajw Qajy.
Lemma Ydcc {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->Yga s ev rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd2 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Yec s bs tx key ->Ya s(strlit "code_address")key ->YxS s(Y8(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->Ready t/\Yec t bs tx key.
Proof.
intros M Fr Root Live Ready Ix Mode Word Key E;destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y8X s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Ydcb en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M(YoT s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (YiT s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)(YCn s en _ _ _ Mode eq_refl eq_refl eq_refl)Addr ltac:(right;right;exists key;auto)Run)as(Iz&Kz).
split;[eapply YiT;[exact Iz|exact(f_equal(@Yx _)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)]|exact(YCn z t _ _ _ Kz(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame))].
Qed.
Theorem Ydcd {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Yga s ev rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd2 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->YdcR s bs tx ret ->YdEt s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YU1,s)=(None,t) ->Ready t/\YdcR t bs tx ret/\locals t=locals s.
Proof.
intros M Fr Root Geo Live Ready Ix(flag&addr&num&Shape&Mode)Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;split;[exact Ix|split;[exists flag,addr,num;auto|reflexivity]].
- pose proof(Project key fee R)as Word;rewrite R in Shape;injection Shape as _ Addr _;subst addr;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdEv s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
destruct(YdcY s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Live Ix Mode C)as(Im&Km).
assert(Wm:Ya mid(strlit "code_address")key)by(unfold Ya;now rewrite L).
destruct(Ydcc mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm Im Km Wm At E)as(It&Kt).
split;[exact It|split;[exists 1,key,fee;auto|]].
destruct(Ydi mid t None _ _ E)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);exact(eq_trans Names L).
Qed.
End Q82.
Module Qajz.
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
Import Qao Qa3 QnV Qa6 QJ QaN.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa7.
Import Qab QK1 QaN QIs QCE Q0g Qa6 Q0t.
Definition after_price rest:=Dec(strlit "code_address")One(RField 1(Var Local(strlit "dl")))(Seq YU1 rest).
Definition price_and_warm name rest:=DecCall(strlit "dl")(Comb[One;One;One])(strlit "calculate_delegation_cost")[Var Local name](after_price rest).
End Qajz.
