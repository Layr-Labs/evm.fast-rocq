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
Module QaiY.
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
Import QG QT QN QJ Qaf QbJ QBa Qfv QZ QCQ QaH QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao Qab QhS QSw Qa2.
Theorem YdZV input ctxt s0 k s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start preparation s ->exists rec,FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) /\Yl s rec 16=panSem.Word(n2w 0).
Proof.
intros D start Site.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
destruct(Yd7l start s C Site)as(op&z&msg&ret&Open&Arg&K&Msg&Run&End&Clock).
destruct(YeV input ctxt s0 k QG.entry_call YfN op(strlit "cur_cont")D Open ltac:(cbn;auto))as(prev&Cur).
destruct(YeV input ctxt s0 k QG.entry_call YfN op(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
destruct(Y5E op z parent prev(n2w 0)msg ret(YJ _ _ C _ _ Open)Ev Cur K Arg Run)as(child&rec&Ret&Active&Current&A&B&Kind&Payload).
exists rec;change(FLOOKUP(globals(Yj s))(strlit "cur_cont")=Some(ValWord rec) /\Yl(Yj s)rec 16=panSem.Word(n2w 0));rewrite End;exact(conj Current Kind).
Qed.
End QaiY.
Module QaiZ.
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
Import QT QN QU Qa1 Qax Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qc5 Qmk Qao Qa6.
Import MessageFields Qaa.
Import alignment.
Import QG5 QQ QgM Qa2 Qc5.
Import QaeJ QbE Q1m ProtectedGlobal Qbu Qar.
Import Parameters.
Theorem YdZW {F}(s t:state 64 F)parent kind msg ret:mapped s ->YZ s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yq6 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\YH child/\Yl t child 32=panSem.Word(n2w 0) /\Yae t child.
Proof.
intros Map(h&fp&sp& (Hp&Fp&Sp) &_&_&Floor&Order&Roof&_)Ev Cont K Msg E.
destruct(YaXc s t parent kind msg ret Ev Cont K Msg E)as(active&rec&prev&Ret&Global&_).
destruct(returned_decl _ _ _ _ _ _ _ E)as(pv&last&Read&Body& ->).
change(FLOOKUP(globals s) (strlit "ev")=Some pv)in Read;rewrite Ev in Read;injection Read as<-.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&pc&ls&sh&val&u&z&Args&Lookup&New&Tail& ->).
assert(Arg:vs=[ValWord msg]).
{ cbn[extra.OPT_MMAP eval set_var set_locals locals]in Args;rewrite FLOOKUP_UPDATE in Args;cbn in Args;rewrite Msg in Args;injection Args as<-;reflexivity. }
subst vs.
assert(Fn:FLOOKUP Yi(strlit "frame_new")=Some([(strlit "msg",One)],(Yh guestFn_frame_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;cbn[set_var set_locals code]in Lookup;rewrite(proj1 Map),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of New with evaluate(_,?st)=_=>set(entry:=st)in New end.
destruct(YdGu entry u msg fp sp val Map eq_refl Fp Sp Floor Order Roof New)as(child& -> &Fr&Gap&B&L&Cap&Placed).
destruct(YcNh entry u msg(ValWord child)Map eq_refl New)as(ch&Eq&Arena&_);injection Eq as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>set(v:=st)in Tail end.
assert(Ch:Ya v(strlit "child")child)by(unfold v,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
pose proof(Y0B _ _ checked_open_return v z child ret Ch Tail)as Result.
rewrite Result in Ret;injection Ret as<-.
assert(Cv:code v=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ New) (proj1 Map)).
assert(Post:(exists ptr,FLOOKUP(globals z) (strlit "cur_cont")=Some(ValWord ptr) /\ w2n ptr+104<=w2n child) /\ (forall a,w2n child<=w2n a ->memory z a=memory u a)).
{ apply(YaxD v z child parent kind msg ret Cv Arena(YaXa _ _ _ _(Cont:Yq6 entry)New));try exact Ch;try exact Tail;unfold v,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
destruct Post as(Position&Keep).
assert(Gf:FLOOKUP(globals z)(strlit "frame_mem_ptr")=FLOOKUP(globals v)(strlit "frame_mem_ptr")).
{ refine(YbN _ _(YbK _ 4)YaMg _ v z _ Cv Tail);vm_compute;reflexivity. }
exists child;split;[exact Result|split;[exact Global|split;[exact Fr|]]].
assert(Field:forall i,i<=40 ->memory z(child+n2w i)%w=memory u(child+n2w i)%w).
{ intros i Off;apply Keep;rewrite Yo by(pose proof(w2n_lt sp);lia);lia. }
split;[change(memory z(child+n2w 32)%w=panSem.Word(n2w 0));rewrite Field by lia;exact L|].
change(Yae z child);unfold Yae,Y8 in*.
destruct Placed as(f&Low&Floor' &Len&Fit);exists f;split;[rewrite Gf;exact Low|].
rewrite !Field by lia;auto.
Qed.
Theorem YdZX {F}(s t:state 64 F)parent kind msg ret:mapped s ->YZ s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord parent) ->Yq6 s ->Ya s(strlit "kind")kind ->Ya s(strlit "msg")msg ->evaluate(Yh guestFn_frame_open,s)=(Some(panSem.Return ret),t) ->exists child,ret=ValWord child/\FLOOKUP(globals t)(strlit "ev")=Some(ValWord child) /\YH child/\Yae t child.
Proof.
intros M A E C K Msg Run;destruct(YdZW s t parent kind msg ret M A E C K Msg Run)as(child&R&Ev&Fr&_&Buf).
exists child;auto.
Qed.
End QaiZ.
Module Qaia.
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
Import QT QN Qj4 QbL QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QsC Qmk Qao Qa6.
Import MessageFields.
Import alignment.
Import QG5.
Import ProtectedGlobal.
Import Parameters.
Import QaeO.
Definition YdZY {F}(s:state 64 F)child:=exists cur gas,Yl s child 32=panSem.Word cur/\Yl s child 64=panSem.Word gas/\ w2n cur mod 32=0/\ YVK(w2n cur/32)+w2n gas<=200000000.
End Qaia.
Module Qaib.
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
Import QG QT QN QJ Qac QQ Qah Qaw QbJ Qai Qar QBa Qfv QXQ Qju QZ QCQ QU Qaa QaH QbL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qao QgM QaYZ QaG Qab QhS Qjv Qcl Qbu QSw QaiY Qaia QaiZ QXQ Qi0 QgI Qa3.
Theorem YdZZ input ctxt s0 k s child lower:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in YB QG.entry_call start(lower+1) ->YA QG.entry_call start(lower+1) ->reached QG.entry_call start preparation s ->lower<=clock s ->YF s child ->exists msg rec gas,memory s(msg+n2w 40)%w=panSem.Word gas/\Yl s child 112=panSem.Word msg/\YqB s child rec/\ Yl s child 32=panSem.Word(n2w 0) /\Yl s child 64=panSem.Word gas/\Yl s child 192=panSem.Word(n2w 0) /\ (w2n gas<=200000000<->YdZY s child) /\ exists n,YAo 1 s=Some n/\ w2n gas+1<=n<=w2n gas+2.
Proof.
intros D start U P At Time Active.
assert(C:code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
assert(M:mapped start)by(split;[exact C|exact(YQ guestAst _ s0 D)]).
assert(B:base_addr start=n2w sourceBase)by exact(Yac _ _ _ D).
destruct(Yd7l start s C At)as(en&z&msg&ret&Open&Msg&Kind&Arg&Run&End&Clock).
destruct(YcvL start s lower M B U P At Time)as(m&Arg' &Ext);unfold Ya in Arg,Arg';rewrite Arg in Arg';injection Arg' as<-.
pose proof(path_mapped _ _ _ _ M Open)as Me;pose proof(YXd en z _ Run)as Tick.
destruct(Y59 start en(lower+1)M B U P Open ltac:(lia))as(hp&fp&sp& (Hp&Fp&Sp) &Lo&Hi&Floor&Order&Top&Ah&Af&As_).
pose proof(YeV input ctxt s0 k QG.entry_call YfN en(strlit "cur_cont")D Open ltac:(cbn;auto))as Cur.
destruct(YeV input ctxt s0 k QG.entry_call YfN en(strlit "ev")D Open ltac:(cbn;auto))as(parent&Ev).
assert(Gap:w2n msg+176<=w2n fp)by lia;assert(Room:w2n msg+176<=dimword 64)by(pose proof(w2n_lt fp);lia).
set(len:=Y8(memory en)msg 120);pose proof(Ybt en msg 120)as L;destruct(Yl en msg 40)as[g]eqn:G;destruct(Yl en msg 48)as[bank]eqn:Bank.
pose proof(YHC en z parent msg fp sp len _ Me Ev Msg Fp Sp Order(or_introl Gap)Room L Run)as Len.
destruct(YVt en z parent(n2w 0)msg fp sp len g bank _ Me Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Len G Bank Run)as(f&_&Ret&Ef&_&Field&Gas&_).
pose proof(YeV input ctxt s0 k QG.entry_call YfN en(strlit "evm_empty")D Open ltac:(cbn;auto))as Empty.
destruct(YXc en z parent(n2w 0)msg hp fp sp ret Me Empty(conj Hp(conj Fp Sp)) (conj Lo(conj Hi(conj Floor(conj Order(conj Top(conj Ah(conj Af As_))))))) (or_introl Gap)Room Len Ev Cur Kind Msg Run)as(_&Keep&_).
unfold YF in Active;rewrite(f_equal(@globals _ _)End:globals s=globals z),Ef in Active;injection Active as Align;subst f.
destruct(YazH en z parent(n2w 0)msg fp sp len g bank ret Me Empty Ev Cur Kind Msg Fp Sp Order(or_introl Gap)Room L Len G Bank Run)as(ch&Rc&_&_&_&Spill).
rewrite Ret in Rc;injection Rc as<-.
assert(Arena:YZ en)by(exists hp,fp,sp;repeat split;assumption).
destruct(YdZW en z parent(n2w 0)msg ret Me Arena Ev Cur Kind Msg Run)as(ch&Rc&_&_&Zero&_);rewrite Ret in Rc;injection Rc as<-.
pose proof(f_equal(@memory _ _)End)as Mem;change(memory s=memory z)in Mem.
assert(Cells:Yl s child 32=panSem.Word(n2w 0) /\Yl s child 64=panSem.Word g/\Yl s child 192=panSem.Word(n2w 0)).
{ unfold Yl in*;rewrite Mem;auto. }
destruct(YdZV input ctxt s0 k s D At)as(rec&Cr&Tag).
assert(HG:globals s=globals z)by exact(f_equal(@globals _ _)End).
assert(E:YF s child)by(unfold YF;now rewrite HG).
exists msg,rec,g;split;[rewrite Mem,Keep;[exact G|rewrite Yo by lia;lia]|split;[unfold Yl in*;now rewrite Mem|split;[exact(conj E(conj Cr Tag))|]]].
destruct Cells as(Z&R&S);split;[exact Z|split;[exact R|split;[exact S|split]]].
- split;[intro Cap;exists(n2w 0),g;exact(conj Z(conj R(conj eq_refl Cap)))|].
intros(cur&fuel&Hz&Hg&_&Cap);rewrite Z in Hz;rewrite R in Hg;injection Hz as<-;injection Hg as<-;exact Cap.
- assert(Ch:spill_chain s child rec[(child,rec)])by(now constructor).
exists(Yg1 s[(child,rec)]);split.
+unfold YAo,YcBz;unfold YF in E;rewrite E,Cr;cbn[ValWord];rewrite(YcC1 _ _ _ _ Ch 1 ltac:(reflexivity));cbn[option_map];now rewrite YcC5.
+change(w2n g+1<=Ybn s child 64+Ybn s child 192+1+Ygv s child rec+0<=w2n g+2).
unfold Ybn;rewrite R,S;change(w2n(n2w 0:word 64))with 0;unfold Ygv;destruct(_&&_)%bool;lia.
Qed.
End Qaib.
Module QXB.
Import Base Classical.
Import extra.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QN QT QJ.
Import Qav QIS QJk Qbg QaH.
Definition YdZa(p:prog 64):=match p with If _(DecCall _ _ f[]_)_=>bool_decide(f=strlit "state_snapshot")|_=>false end.
Definition YCk:=map strlit["process_transaction";"process_checked_system_transaction";"process_general_purpose_requests";"execute_block";"main";"verify_stateless_new_payload";"run_attempt";"attempt_l1";"attempt_l2";"attempt_l3";"attempt_l4";"attempt_l5";"attempt_l6";"attempt_l7"].
Definition Y4c:=outside_names(map strlit["process_message";"process_message_call";"process_create_message";"process_unchecked_system_transaction"]++YCk).
Definition YdZb p:=negb(separated YdZa Y4c p).
Lemma YdZc {F} mark p(sys s t:state 64 F):forallb(YaF mark Y4c)(functions guestAst)=true ->forallb(YaF(fun q=>negb(separated mark Y4c q))(outside_names YCk))(functions guestAst)=true ->excludes_site(fun q=>negb(separated mark Y4c q))(outside_names YCk)(Yh guestFn_process_unchecked_system_transaction)=true ->mark p=true ->code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys p s ->reached(Yh guestFn_process_unchecked_system_transaction)sys p t ->s=t.
Proof.
intros Closed Inv Body Hit C A B.
set(root:=Yh guestFn_process_unchecked_system_transaction)in*.
assert(Safe:forall q u,reached root sys q u ->separated mark Y4c q=true).
{ intros q u At;pose proof(YaU(fun q=>negb(separated mark Y4c q)) (outside_names YCk)Inv root sys q u C Body At)as No.
cbn beta in No;destruct(separated _ _ q);[reflexivity|discriminate]. }
assert(Live:excludes_site mark Y4c p=false)by(destruct p;cbn[excludes_site];rewrite Hit;reflexivity).
exact(proj2(YdZJ mark Y4c Closed root sys p s(YVJ mark Y4c Closed root sys p s C Safe A Live)Hit C p t(YVJ mark Y4c Closed root sys p t C Safe B Live)Hit)).
Qed.
Example preparation_unique_tables:forallb(YaF YdZa Y4c)(functions guestAst)=true/\ forallb(YaF YdZb(outside_names YCk))(functions guestAst)=true/\ excludes_site YdZb(outside_names YCk)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YPc {F}(sys s t:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys preparation s ->reached(Yh guestFn_process_unchecked_system_transaction)sys preparation t ->s=t.
Proof. destruct preparation_unique_tables as(A&B&C);exact(YdZc YdZa preparation sys s t A B C eq_refl). Qed.
Import QhS.
Example prepared_unique_tables:forallb(YaF YbNS Y4c)(functions guestAst)=true/\ forallb(YaF(fun q=>negb(separated YbNS Y4c q))(outside_names YCk))(functions guestAst)=true/\ excludes_site(fun q=>negb(separated YbNS Y4c q))(outside_names YCk)(Yh guestFn_process_unchecked_system_transaction)=true.
Proof. vm_compute;split;[reflexivity|split;reflexivity]. Qed.
Theorem YdZd {F}(sys s t:state 64 F):code sys=Yi ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared s ->reached(Yh guestFn_process_unchecked_system_transaction)sys prepared t ->s=t.
Proof. destruct prepared_unique_tables as(A&B&C);exact(YdZc YbNS prepared sys s t A B C eq_refl). Qed.
End QXB.
Module Qaic.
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
Import Qzk.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import QbD QhS Qdu Qbc QcZ Qao Qca Qaa.
Import asm.
Import panLang.
Import QhA.
Import Parameters.
Import SourceSemantics Parameters.
Import QF5 QxB QWM QaP QaG QkG QaMt.
Import asm.
Import panLang.
Import Q2s QacC Qao QQ QkG.
Import QhA Qach.
Definition YZa j:=j<=272/\ ~List.In j[48;56;80].
Lemma YdZe child msg j:Yd9 child ->YH child ->w2n msg+176<=scratchStart ->YZa j -> (forall i,List.In i[104;112;120;168] ->(child+n2w j)%w<>(msg+n2w i)%w) /\ (forall i,List.In i[48;56;80] ->(child+n2w j)%w<>(child+n2w i)%w).
Proof.
intros Cells Fr Size(Fit&Free);split;intros i In Eq;apply(f_equal w2n)in Eq.
- assert(I:i<=168)by(destruct In as[<-|[<-|[<-|[<-|[]]]]];lia).
rewrite !Yo in Eq by(pose proof(proj1 Cells);change scratchStart with 2952790016 in Size;change(dimword 64)with 18446744073709551616 in*;lia);pose proof(proj1 Fr);lia.
- assert(I:i<=80)by(destruct In as[<-|[<-|[<-|[]]]];lia).
rewrite !Yo in Eq by(pose proof(proj1 Cells);lia);apply Free;replace j with i by lia;exact In.
Qed.
Lemma YdZf {F}(en:state 64 F)child msg j:mapped en ->YF en child ->Yd9 child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->YZa j ->forall initial p,Y3t p=true ->forall s r t,reached YaM en p s ->Ynp(child+n2w j)%w initial s ->evaluate(p,s)=(r,t) ->Ynp(child+n2w j)%w initial t.
Proof.
intros M Ev Cells Fr Link Size Slot initial p Mark s r t At Before Run.
apply Bool.orb_true_iff in Mark as[Pure|Direct].
- exact(Yx2 _ _ _ _(YdD _(@YhH _)p Pure s t r(YJ _ _(proj1 M)_ _ At)Run)Before).
- destruct p;try discriminate Direct;destruct(YdZe child msg j Cells Fr Size Slot)as(Msg&Frame).
unfold Ynp in*;rewrite(Yd8E en s t child msg(child+n2w j)%w _ _ r M Ev Cells Link(fun i I _=>Msg i I)Frame At Direct Run);exact Before.
Qed.
Lemma YdZg {F}(en s t:state 64 F)child msg rv j:mapped en ->YF en child ->Yd9 child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->YZa j ->YgG en(child+n2w j)%w ->reached YaM en Yf1 s ->evaluate(Yf1,s)=(Some(panSem.Return rv),t) ->Yl t child j=Yl s child j.
Proof.
intros M Ev Cells Fr Link Size Slot Order At Run.
assert(Kept:Yej YaM en(Ynp(child+n2w j)%w(Yl s child j))Yf1).
{ refine(YzC _ _ _(Yx2 _ _)Y3t _ _ _ _ dispatch_final_check).
- intros p H u r z R Own E Good;exact(YdZf en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Name Here;apply bool_decide_spec in Name;subst f;exact(Ybqs en _ _ M Order p args Here). }
exact(Kept s _ t At eq_refl Run Logic.I).
Qed.
Lemma YdZh {F}(en s t:state 64 F)child msg j:mapped en ->YF en child ->Yd9 child ->YH child ->Yl en child 112=Word msg ->w2n msg+176<=scratchStart ->YZa j ->reached YaM en Ype s ->evaluate(Ype,s)=(None,t) ->Yl t child j=Yl s child j.
Proof.
intros M Ev Cells Fr Link Size Slot At Run.
assert(Kept:Yej YaM en(Ynp(child+n2w j)%w(Yl s child j))Ype).
{ refine(YzC _ _ _(Yx2 _ _)Y3t _ _ _ _ delegated_stores_checked).
- intros p H u r z R Own E Good;exact(YdZf en child msg j M Ev Cells Fr Link Size Slot _ p H u r z R Own E).
- intros p f args Bad;discriminate Bad. }
exact(Kept s None t At eq_refl Run Logic.I).
Qed.
End Qaic.
Module Qaid.
Import QQl QaC QaV Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG Qae Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QZ Qaa Qac Qhf Qan QbY Qab Qau Qfw Qa8 Qat.
Import alignment.
Import alignment.
Import Qa9 QbU Qg7 QhA Qaa Qbm Qmm QacH QacK QacN Qca Qao Q2s QMu Qace QkG QQl Qacj Qack QUK QZU Qbb Qaic.
Theorem YdZi input ctxt s0 k sys en gate ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->reached YaM en YfL gate ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->Yc8 gate bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->List.In j[8;16;232] ->YgG en(child+n2w j)%w ->Ydu gate child msg ->evaluate(YfL,gate)=(Some(panSem.Return rv),ended) -> (Yl ended msg 136=Yl gate msg 136/\Yl ended child j=Yl gate child j).
Proof.
intros D start Sys Entry At U P Time Ev Cells Fr Link G Order Floor J Ord Handle Run.
assert(Safe:YZa j/\ j<>64/\ j<>184)by(destruct J as[<-|[<-|[<-|[]]]];unfold YZa;cbn;intuition lia).
destruct Safe as(Safe&D64&D184);pose proof(proj1 Safe)as Max.
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(reached_trans _ _ _ _ _ _ Sys Entry)as Root;pose proof(path_mapped _ _ _ _ M Root)as Me;pose proof(path_mapped _ _ _ _ Me At)as Mg.
assert(Tm:lower<=clock ended)by(pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ Entry At))as C;rewrite Run in C;cbn[snd]in C;lia).
assert(Reg:base fence(w2n first-w2n fence))by(right;auto).
assert(Finish:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->forall a,w2n a<scratchStart ->a<>(msg+n2w 112)%w ->a<>(msg+n2w 120)%w ->memory ended a=memory u a).
{ intros u Visit End a Low X Y;exact(YT9 start en u ended lower child msg rv a M(Yac _ _ _ D)U P Root Ev Cells Fr Link Visit Low X Y End Tm). }
pose proof G as(hp&old&fresh&warm&Hptr&Alb&Hi&_&_&F0&F1&F2&_).
assert(Size:w2n msg+176<=scratchStart)by(change(w2n Yy)with scratchStart in Hi;lia).
set(x:=(msg+n2w 136)%w);set(y:=(child+n2w j)%w).
assert(X:w2n x=w2n msg+136)by(unfold x;rewrite Yo by(pose proof(w2n_lt hp);lia);reflexivity).
assert(Y:w2n y=w2n child+j)by(unfold y;rewrite Yo by(pose proof(proj1 Cells);lia);reflexivity).
assert(Old:Yll en msg x/\Yll en msg y).
{ split;[left;unfold YC;lia|right;split;[pose proof(proj1 Fr);lia|exact Ord]]. }
assert(Away:forall a,a=x \/a=y ->a<>(child+n2w 64)%w/\a<>(child+n2w 184)%w).
{ intros a[->| ->];split;intro Bad;apply(f_equal w2n)in Bad;rewrite Yo in Bad by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
assert(Fin:forall u,reached YaM en Yf1 u ->evaluate(Yf1,u)=(Some(panSem.Return rv),ended) ->memory ended x=memory u x/\memory ended y=memory u y).
{ intros u AtF End;split.
- apply(Finish u AtF End x);[lia|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad|unfold x;intro Bad;apply WORD_EQ_ADD_LCANCEL in Bad;discriminate Bad].
- exact(YdZg en u ended child msg rv j Me Ev Cells Fr Link Size Safe Ord AtF End). }
destruct(YIv gate ended false rv bs tx msg fence first base Mg G Run)as[(_&Visit&End)|(end_arm&key&stop&copied&last&Where&Rest&Frame&K& (Al&Gap&Obs) &Gc&Exit)].
- exact(Fin gate(reached_trans _ _ _ _ _ _ At Visit)End).
- change(reached YfL gate Yf1 end_arm/\evaluate(Yf1,end_arm)=(Some(panSem.Return rv),ended))in Exit;destruct Exit as(Next&End).
destruct(Fin end_arm(reached_trans _ _ _ _ _ _ At Next)End)as(Fx&Fy).
set(owns:=Yaj base key stop);pose proof(path_mapped _ _ _ _ Mg Where)as Mc.
destruct(YMt gate copied child bs tx msg fence first base key stop Fr G Handle Obs)as(tab&Ec&Wc&Field).
assert(Slot:Yao copied child 168 tab)by(split;[exact(Ycn copied child 168 Mc Fr ltac:(lia)eq_refl)|exact Wc]).
destruct(Yd8K copied last child tab key bs tx msg fence first owns Mc Fr K Ec Slot Field Gc ltac:(left;left;left;left;auto)ltac:(left;left;right;auto) (or_introl Reg)ltac:(pose proof(w2n_lt stop);lia) (YsX key stop base Al Gap)Rest)as(warmed&fin&Warm&Tail&Eq&Kw&Gw&Wwarm).
pose proof(reached_trans _ _ _ _ _ _ At(reached_trans _ _ _ _ _ _ Where Warm))as Site.
destruct(Yd8M input ctxt s0 k sys en warmed fin key stop lower bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Gw Order Floor Kw Al Gap Tail)as(post&z&Stores&Done&Back&Gz&Wcode).
pose proof(reached_trans _ _ _ _ _ _ Site Stores)as AtStores.
assert(Miss:forall i,List.In i[104;112;120;168] ->x<>(msg+n2w i)%w).
{ intros i I EqX;unfold x in EqX;apply WORD_EQ_ADD_LCANCEL in EqX;destruct I as[<-|[<-|[<-|[<-|[]]]]];discriminate EqX. }
assert(Upper:forall i,i<=192 ->x<>(child+n2w i)%w).
{ intros i I EqX;apply(f_equal w2n)in EqX;rewrite Yo in EqX by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia. }
pose proof(delegated_result_away en child msg x(memory post x)Me Ev Cells Link Miss Upper post None z AtStores eq_refl Done Logic.I)as Dx.
pose proof(YdZh en post z child msg j Me Ev Cells Fr Link Size Safe AtStores Done)as Dy.
destruct Obs as(Ptr&_&Wcopy);unfold Yn in Hptr,Ptr;rewrite Ptr in Hptr;injection Hptr as ->.
assert(Copy:forall a,a=x \/a=y ->memory copied a=memory gate a).
{ intros a[->| ->];apply Wcopy;[left;lia|right;change(w2n Yy)with scratchStart in Hi;pose proof(proj1 Fr);pose proof Gc as(hh&_o&_f&_w&_&_&Limit&_&_&_&_&_&_&_&_&_&_&_&Bounds);destruct(proj2 Bounds hp(w2n stop-w2n hp)(or_intror(conj eq_refl eq_refl)))as(_&_&EndKey);change(w2n Yy)with scratchStart in Limit;lia]. }
assert(Kept:forall a,a=x \/a=y ->memory end_arm a=memory gate a).
{ intros a Sel;assert(O:Yll en msg a)by(destruct Sel as[->| ->];apply Old).
assert(Observed:YIy owns a)by(exact(proj1(message_external_region copied bs tx msg fence first owns a Gc(or_introl Reg)(YUa en msg a O)))).
change(memory(Yj end_arm)a=memory gate a);rewrite Frame,Eq,Back;change(memory z a=memory gate a).
assert(Dz:memory z a=memory post a)by(destruct Sel as[->| ->];assumption).
rewrite Dz,(Wcode a O),(Wwarm a Observed(proj1(Away a Sel))(proj2(Away a Sel)));exact(Copy a Sel). }
change(memory ended x=memory gate x/\memory ended y=memory gate y);rewrite Fx,Fy;split;apply Kept;auto.
Qed.
End Qaid.
Module Qaie.
Import QaC Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac Qhf Qan Qag QbY Qab Qau Qfw Qa8 Qcw Qat.
Import alignment.
Import QbC QcX.
Import alignment.
Import Qa9 Qg7 QhA Qaa Qmm Qca Qao Qlh Q6h QZU Q7l QND QDm QMu Qck QEC Qod QkG Qaid.
Theorem YdZj input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first j:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->List.In j[8;16;232] ->YgG en(child+n2w j)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->Yl ended child j=Yl en child j.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord J OrdLink Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_);rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFY false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd81 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaM en YfL gate/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaM en YfL gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ exact(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split;[rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(YdZi input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first j D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor J OrdLink Handle R)as(_&Held).
change(Yl(Yj ended)child j=Yl en child j);rewrite Final,Exit,Z;change(Yl z child j=Yl en child j).
rewrite Held;unfold Yl;apply Obs;right;split;[assert(j<=232)by(destruct J as[<-|[<-|[<-|[]]]];lia);rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact OrdLink].
Qed.
End Qaie.
Module Qaif.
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
Import Qzk.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import Qa2 ProtectedGlobal.
Import Qab Qao.
Local Opaque guestAst Yi evaluate.
Import ProtectedGlobal.
Import Parameters.
Import QaH QaM.
Import QYX QYC QcQ Qdg ProtectedGlobal QhN.
Lemma YdZk {F}(en z:state 64 F)v cap:code en=Yi ->Yeq cap(globals en) ->evaluate(Ya1,en)=(Some(panSem.Return v),z) ->Yeq cap(globals z).
Proof.
intros C Order Run.
assert(Marks:Ybqd en cap 0)by(intros st sh tail R _;exact(Ybqk en st cap _ C Order R eq_refl)).
exact(Ybqg en cap 0 C Marks(Ya1,en)(reached_root _ _)depth_locally_safe _ _ Run Logic.I(N.le_0_l _)Order).
Qed.
Example depth_keeps_frame_floor:call_global_check(strlit "frame_mem_ptr")(enabled(YGC(strlit "frame_mem_ptr")))Ya1=true.
Proof. vm_compute;reflexivity. Qed.
End Qaif.
Module Qaig.
Import Qas QQl QaC Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG Qae.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac Qhf Qan Qgr Qag QbY Qab Qau Qcg Qfw Qa8 Qcw Qat.
Import alignment.
Import QbG.
Import alignment.
Import QDg Qa9 QQf Qcg QBo Qbk Qdl QZU QQl QacQ QhA QIk QaiT Qacc QbG.
Theorem YdZl input ctxt s0 k sys dispatch ex ef target value lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l):evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->YaW ex bs tx msg fence first owns ->Yal bs tx ->w2n YG<=w2n bs ->Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Ya sys(strlit "target")target ->96<=w2n target ->w2n target+24<=w2n bs ->memory ef target=memory ex target.
Proof.
intros D start Sys Active LocalSite U P Time G Order Floor Key Fit Query Run Target Low High.
pose proof(reached_trans _ _ _ _ _ _ Active LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7h _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Gm:YaW mark bs tx msg fence first owns)by(change(YaW(Yj mark)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
set(row:=Build_record_table 8 20 24 32).
destruct(Yd3q mark after bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" Mm Gm(or_introl eq_refl)Addr Fit Query Mark)as(Ga&Wa).
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&l&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Obs:YIy owns target).
{ left;exists(n2w 88),(w2n bs+80-88);split;[apply Cover;left;left;unfold YbC;right;right;right;right;right;auto|unfold YC;change(w2n(n2w 88:word 64))with 88;lia]. }
assert(Rpair:YaW result bs tx msg fence first owns/\memory result target=memory after target).
{ destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&A&Fm&W&Where&Read&Final)].
- split;[|change(memory(Yj result)target=memory after target);now rewrite Hit].
change(YaW(Yj result)bs tx msg fence first owns);rewrite Hit;exact Ga.
- assert(G2:YaW m bs tx msg fence first owns)by(change(YaW(Yj m)bs tx msg fence first owns);rewrite Fm;exact Ga).
assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
destruct(Yd3q m z bs pl rows n bo arr tx log builder msg fence first owns Cover row target "addr" M2 G2(or_introl eq_refl)A Fit Query W)as(G3&Wz).
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ W)as(pc&l&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact A).
destruct(Yd7f input ctxt s0 k sys dispatch z last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target v D Sys Active(reached_trans _ _ _ _ _ _ LocalSite Where)U P G3 Floor K3 Fit Query Read Time)as(End&Wb).
split;[change(YaW(Yj result)bs tx msg fence first owns);rewrite Final;exact End|].
change(memory(Yj result)target=memory after target);rewrite Final;change(memory last target=memory after target).
pose proof(reached_trans _ _ _ _ _ _ Site Where)as ReadAt.
rewrite(YdZO input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder target v D Sys ReadAt U P(Yph z bs pl rows n bo arr tx log builder msg fence first owns Cover G3)Floor K3 Low ltac:(lia)Read Time Target),(Wz target Obs).
change(memory(Yj m)target=memory after target);now rewrite Fm. }
destruct Rpair as(Gr&Wr).
pose proof Gr as(hp&old&fresh&warm&H&Al&Hi&_&_&_&MsgTop&FirstBound&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y0g start lookup next M(Yac _ _ _ D)Root Hn)as An.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof G as(h&o&f&warm0&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Gl:YaW lookup bs tx msg fence first owns).
{ apply(YIF result lookup bs tx msg fence first owns hp next);try assumption;now rewrite B,B0,BG. }
change(memory(Yj ef)target=memory ex target);rewrite Exit;change(memory codefin target=memory ex target).
rewrite(YdZQ lookup codefin bs pl rows n bo arr tx log builder cv target(path_mapped _ _ _ _ M Root) (Yph lookup bs pl rows n bo arr tx log builder msg fence first owns Cover Gl)Buf(proj1 Order)(proj2 Order)Code ltac:(lia)ltac:(lia)).
pose proof Gr as(h2&_o&_f&_w&H2&_&_&Bf&Tf&Mf&Mt&End&_);unfold Yn in H,H2;rewrite H in H2;injection H2 as<-.
rewrite(Old target ltac:(lia)),Wr,(Wa target Obs);change(memory(Yj mark)target=memory ex target);now rewrite Entry.
Qed.
End Qaig.
Module Qaih.
Import QaC Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QaL Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ QU Qaa Qac Qhf Qan Qag QbY Qab Qau Qfw Qa8 Qcw Qat.
Import alignment.
Import QbC QcX.
Import alignment.
Import Qa9 Qg7 QhA Qaa Qmm Qca Qao Qlh Q6h QZU Q7l QND QDm QMu Qck QEC Qod QkG Qacg Qaig.
Theorem YdZm input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log builder msg fence first operand:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->Yd9 child ->YH child ->Yao en child 112 msg ->Ydu en child msg ->Ygt en msg bs ->Yc8 en bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->w2n YG<=w2n bs ->YgG en(child+n2w 168)%w ->YgG en(child+n2w 112)%w ->evaluate(YaM,en)=(YdN false rv,ended) ->Ya sys(strlit "target")operand ->Yl en msg 104=panSem.Word operand ->Yl ended msg 168=panSem.Word(n2w 1) \/memory ended operand=memory en operand.
Proof.
intros D start Sys Entry U P Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs G Order Floor Ord OrdLink Run Targ Op.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Entry))as Me.
destruct(YFq false _ _ en ended child msg rv(reached_root _ _) (proj1 Me)Ev Link(YFX en msg bs Inputs)Run)as(site&last&target&Visit&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_&Field104&_);rewrite Field104 in Op;injection Op as<-;rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me Visit)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "recipient")](local_tail YHy),site)=(YdN false rv,last))in Eval.
destruct(YFY false YaM en site last _ _ _ _ _ _ _ ptr rv(proj1 Ms) (Yis(strlit "ext_code_of")eq_refl)Visit Fn Key Eval)as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Gx:Yc8 ex bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj ex)bs pl rows n bo arr tx log builder msg fence first);rewrite Frame,Eq;exact G).
pose proof G as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
set(base:=YS bs pl rows n bo arr tx log builder fence first).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Q:forall a,YcM ptr 20 a ->exists b len,base b len/\YC b len a).
{ intros a Owned;destruct(Yyw bs pl rows n log bo arr builder tx ptr 20 ltac:(unfold sourceBase in Low;lia)ltac:(lia)Fit a Owned)as(b&len&Cover&Cell);exists b,len;exact(conj(or_introl Cover)Cell). }
destruct(Yd81 input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call)as(Ge&Word).
pose proof(YdZl input ctxt s0 k sys en ex ef ptr val lower bs pl rows n bo arr tx log builder msg fence first base(fun _ _ O=>O)D Sys Entry AtEx U P Time Gx Order Floor Arg ltac:(lia)Q Call Targ ltac:(unfold sourceBase in Low;lia)High)as Hold.
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
assert(Guard:exists gate z,reached YaM en YfL gate/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ assert(Both:exists gate z,reached YaM en YfL gate/\Ya gate(strlit "msg")msg/\Yj gate=Yj post/\evaluate(YfL,gate)=(YdN false rv,z) /\Yj end_post=Yj z).
{ exact(YLf _ _ _ _ msg rv(YJ _ _(proj1 Me)_ _ Post)Post Mp Tail). }
destruct Both as(gate&z&A&_&B&R&Z);exists gate,z;exact(conj A(conj B(conj R Z))). }
destruct Guard as(gate&z&Site&Gp&R&Z).
assert(Gg:Yc8 gate bs pl rows n bo arr tx log builder msg fence first)by(change(Yc8(Yj gate)bs pl rows n bo arr tx log builder msg fence first);rewrite Gp,FramePost;exact Ge).
assert(Obs:forall a,Yll en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yj gate)a=memory en a);rewrite Gp,FramePost;change(memory ef a=memory en a);rewrite(Word a Where);change(memory(Yj ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydu gate child msg).
{ exists tab;split;[rewrite(proj2(Yai _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Site));exact Ev|split];unfold Yl;rewrite Obs;try assumption.
- right;split;[rewrite Yo by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
- left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
destruct(Yd8D input ctxt s0 k sys en gate z rv lower child bs pl rows n bo arr tx log builder msg fence first D Sys Entry Site U P Time Ev Cells Fr(proj2 Link)Gg Order Floor Handle R)as[Disabled|Same].
all:change(Yl(Yj ended)msg 168=panSem.Word(n2w 1) \/memory(Yj ended)ptr=memory en ptr);rewrite Final,Exit,Z.
- left;exact Disabled.
- right;change(memory z ptr=memory en ptr);rewrite Same.
+change(memory(Yj gate)ptr=memory en ptr);rewrite Gp,FramePost;change(memory ef ptr=memory en ptr);rewrite Hold;change(memory(Yj ex)ptr=memory en ptr);now rewrite Frame,Eq.
+pose proof G as(hp0&o&f&w&_&_&Hi&Bf0&Tf0&Mf0&Top0&Hf&_);change(w2n Yy)with scratchStart in Hi;lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yo in V by(pose proof(w2n_lt hp);lia);lia.
+intro E;pose proof(f_equal(@w2n 64)E)as V;rewrite Yo in V by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qaih.
Module Qaii.
Import Qbs QaH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import QbL Qfv QfG.
Definition dispatch_startup_fields {F}(s t:state 64 F)child msg:=Yl t child 112=Word msg/\Yl t msg 136=Word(n2w 0) /\(Yl t msg 168=Word(n2w 1) \/Yl t msg 104=Yl s msg 24).
Import ProtectedGlobal.
End Qaii.
Module Qaij.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ QQ Qoz QTO QZ QaP Qhl Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhx Qj7 Qad Qaa.
Import SourceSemantics.
Import QBa QaH Qab Qao Qfv.
Local Opaque guestAst.
Import FrameIterationWork QfG Qab.
Import QaT QaL Qaa.
Import alignment.
Import QTP Qgb.
Import lemmas.
Import asm.
Import panLang.
Import QbL.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qbk Qad Qrl Qbb QaL QjF.
Import QZs QaT QiF.
Definition warm_mark_args:list(exp 64):=[YgZ 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qg7 Qa8 Q5x Qao.
Lemma returning_delegation_fee {F}(s t:state 64 F)child fee:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->evaluate(Yd6q fee,s)=(None,t) ->locals t=locals s/\globals t=globals s/\forall a,a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a.
Proof.
intros M Ev Charge;destruct(Ydi s t None _ _ Charge)as(pc&l&sh&rv&done_& (vals&_&L&_) &Call&Fr&Names).
assert(Fee:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fee in L;destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
destruct(YI6(set_locals l(dec_clock s))done_ child rv Ev Call)as(G&Word).
split;[exact Names|split;[change(globals(Yj t)=globals s);now rewrite Fr|intros a A B;change(memory(Yj t)a=memory s a);rewrite Fr;exact(Word a A B)]].
Qed.
Import QcN Qjm Qad6 Qfk Qbi Qbu.
Lemma YdZn {F}(s t:state 64 F)child fee floor a b tab:mapped s ->YH child ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->Yao s child 168 tab ->Yfs s floor child a b ->evaluate(Yd6q fee,s)=(None,t) ->Yfs t floor child a b/\locals t=locals s/\globals t=globals s/\Yao t child 168 tab.
Proof.
intros M Fr Ev(D&Cell) (Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)E.
destruct(returning_delegation_fee s t child fee M Ev E)as(Names&Gl&W).
pose proof(evaluate_invariants _ _ _ _ E)as(Dom&_&Byte&_).
assert(Off:forall i,i<=200 ->w2n(child+n2w i)%w=w2n child+i)by(intros i I;rewrite Yo by(pose proof(proj1(proj2 Fr))as Cap;change(w2n child+280<=2965299200)in Cap;change(dimword 64)with 18446744073709551616;lia);reflexivity).
assert(Keep:forall i,i=168 \/i=176 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite !Off in Eq by lia;lia. }
assert(Row:forall r,YaS s floor r ->YaS t floor r).
{ intros r R;apply(YeU s t floor r R Dom Byte).
pose proof(YdBN s floor r R)as((Base&Width&Wide&Rep) &_).
intros base len addr Seg(Lo&Hi);pose proof(YcI s Yy _ _ _ _ Rep Base Wide base len Seg)as(_&_&End).
pose proof(proj1 Fr)as Bound;change(w2n Yy<=w2n child)in Bound;apply W;intro Eq;apply(f_equal w2n)in Eq;rewrite Off in Eq by lia;lia. }
split;[|split;[exact Names|split;[exact Gl|split;[now rewrite Dom|unfold Yl;rewrite Keep by auto;exact Cell]]]].
unfold Yfs,Y8 in*;rewrite !Keep by auto;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Row a Ra)(conj(Row b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Qaij.
Module Qaik.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qoz QTO QaP Qhl Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhx Qj7.
Import SourceSemantics.
Import QBa QaH Qab Qao Qfv.
Local Opaque guestAst.
Import FrameIterationWork QfG Qab.
Import QaT.
Import alignment.
Import QTP Qgb.
Import lemmas.
Import asm.
Import panLang.
Import QbL.
Local Opaque guestAst Yi evaluate.
Import QaM Qab Qrl Qbb.
Import QaT QiF.
Definition warm_mark_args:list(exp 64):=[YgZ 168;Var Local(strlit "addr");Const(n2w 1)].
Definition warm_mark:=Call(Some(None,None))(strlit "htab_set")warm_mark_args.
Import Qg7 Qa8 Q5x QacD Qaij Qao.
End Qaik.
Module Q5L.
Import Base.
Import words.
Import panSem.
Import Parameters.
Import Qjm Qao Qaa Qbu QcN Qfk Qbi Qa8.
Open Scope N_scope.
Lemma YdZo {F}(s t:state 64 F)hp child a b:Yfs s hp child a b ->YH child ->memaddrs t=memaddrs s ->be t=be s -> (forall addr,w2n addr+8<=w2n hp ->memory t addr=memory s addr) -> (forall addr,scratchStart<=w2n addr ->memory t addr=memory s addr) ->Yfs t hp child a b.
Proof.
intros(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb)(Low&End&_)Dom Byte Old High.
assert(P:forall r,YaS s hp r ->YaS t hp r).
{ intros r R;apply(YeU s t hp r R Dom Byte).
pose proof R as((Base&Width&Wide&Rep) &_);intros base len addr Seg(Lo&Hi).
pose proof(YcI s hp _ _ _ _ Rep Base Wide base len Seg)as(_&_&Bound);apply Old;lia. }
assert(C:forall off,off<=176 ->Y8(memory t)child off=Y8(memory s)child off).
{ intros off Small;unfold Y8;f_equal;apply High;change(w2n child+280<=2965299200)in End;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
unfold Yfs;rewrite !C by lia;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(P a Ra)(conj(P b Rb)(conj Apart(conj Ca Cb)))))))).
Qed.
End Q5L.
Module Qail.
Import Base Classical.
Import words alignment.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QT QN QJ Qoz QTO QaP Qhl Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhx Qj7 Qad Qaa.
Import SourceSemantics.
Import QBa QaH Qab Qao Qfv.
Local Opaque guestAst.
Import FrameIterationWork QfG Qab.
Import QaT Qaa.
Import alignment.
Import QTP Qgb.
Import lemmas.
Import asm.
Import panLang.
Import QbL.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QER Qad Qrl Qbb Qabz QAp.
Definition delegation_outcome(err:option(v 64)):=match err with Some e=>Some(Exception(strlit "EvmErr")e)|None=>None end.
Lemma finished_delegation_bind {F} root(start s t:state 64 F)k sh f args q err:code s=Yi ->@YbOB F f ->reached root start(DecCall k sh f args q)s ->evaluate(DecCall k sh f args q,s)=(delegation_outcome err,t) ->exists vs b ls rt val z last,extra.OPT_MMAP(eval s)args=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\reached root start q(set_var k val(set_locals(locals s)z)) /\ evaluate(q,set_var k val(set_locals(locals s)z))=(delegation_outcome err,last) /\Yj t=Yj last.
Proof.
intros C Safe R E;destruct err as[e|].
- destruct(Yd6W _ _ _ _ _ _ _ _ _ _ C Safe R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&Site&End&Exit).
exists vs,b,ls,rt,v0,z,last;auto 7.
- destruct(YBz _ _ _ _ _ _ _ _ _ R E)as(vs&b&ls&rt&v0&z&last&Args&Look&_&Run&_&Site&End& ->).
exists vs,b,ls,rt,v0,z,last;repeat first[split;[assumption|]|assumption|reflexivity].
Qed.
Import Qjm Qao Qbu Qac7 Q5L Qb0.
Lemma YdZp {F}(s t:state 64 F)floor hp stop child a b:Yfs s floor child a b ->w2n floor<=w2n hp ->YH child ->w2n hp+20<=w2n Yy ->Yd6y s t hp stop ->memaddrs t=memaddrs s ->be t=be s ->Yfs t floor child a b.
Proof.
intros Rows Older Fr Room(_&_&W)Dom Byte.
apply(YdZo s t floor child a b Rows Fr Dom Byte).
- intros addr Low;apply W;left;lia.
- intros addr High;apply W;right;change(w2n hp+20<=scratchStart)in Room;lia.
Qed.
Lemma YdZq {F}(s t:state 64 F)msg child hp stop:Ybh s child msg ->YH child ->w2n msg+176<=w2n hp ->w2n hp+20<=w2n Yy ->Yd6y s t hp stop ->Ybh t child msg.
Proof.
intros(A&B)(Low&End&_)Msg Room(_&_&W);change(w2n child+280<=2965299200)in End;change(w2n hp+20<=scratchStart)in Room.
assert(C:forall i,i<=176 ->Y8(memory t)child i=Y8(memory s)child i).
{ intros i I;unfold Y8;f_equal;apply W;right;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(M:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i I;unfold Y8;f_equal;apply W;left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
unfold Ybh;rewrite !C,!M by lia;exact(conj A B).
Qed.
End Qail.
Module Qaim.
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
Import Qzk.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import Qa2 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf QG.
Import SourceSemantics.
Import QbD Qaq QhS Qac Qdu Qbc QcZ Qao Qca Qaa.
Import asm.
Import panLang.
Import QhA.
Import Parameters.
Import QY.
Import SourceSemantics Parameters.
Import QF5 QxB QWM QaP QkG QaMt Qac2.
Import asm.
Import panLang.
Import Q2s Qdl Qa2 Qac Qao QacL QaEp QaAL QlW Qai QQ Qa5s QkG QaV.
Lemma bitmap_keeps_heap_word {F}(start s:state 64 F)lower addr:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start Yf1 s ->lower<=clock(snd(evaluate(Yf1,s))) ->w2n addr<scratchStart ->forall initial site args,YN site(strlit "compute_jumpdests")args ->YcR Yf1 s(Ynp addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros M B U P Root Time Low initial site args Here u b ls rt r t At Prior Enter Run Flow.
pose proof(reached_trans _ _ _ _ _ _ Root At)as Site;pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YaP _ _ _ _ At)as Cut;destruct(evaluate(site,u))as[res final]eqn:E in Cut;cbn[snd]in Cut;pose proof(evaluate_clock _ _ _ _ E)as Clock.
destruct(Yd7P start u site args lower M B U P Here Site ltac:(lia))as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 Mu)in Look.
exfalso;exact(Yn2 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock u))t x(proj1 Mu)Run). }
destruct(YbVR u t args b ls rt v Mu Enter Run)as(len& -> &Len&Fit).
destruct(Y3l(set_locals ls(dec_clock u))t len fp sp v(proj1 Mu)Len Fit Fp Sp Order Run)as(bm&_&Lo&_&_&Keep);unfold Ynp in*;rewrite Keep;[exact Prior|left;lia].
Qed.
Example dispatch_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 6)Yf1)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QoT Qaic QaK Qjm Qb0.
Theorem YdZr {F}(start en s t:state 64 F)lower child bs tx msg fence first owns rv pl rows n bo arr log builder floor a b:mapped start ->base_addr start=n2w sourceBase ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->reached QG.entry_call start YaM en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->reached YaM en Yf1 s ->owns fence(w2n first-w2n fence) ->YaW s bs tx msg fence first owns ->evaluate(Yf1,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfs s floor child a b ->Ybh s child msg -> (forall f,f=168 \/f=176 ->YgG en(child+n2w f)%w) ->exists hp,Yfs t hp child a b/\Ybh t child msg.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G Run Time Rt R L Order.
pose proof(path_mapped _ _ _ _ M Root)as Me.
pose proof G as(hp&_&_&_&Ptr&_&Hi&_&_&_&Top&First&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp;apply(YdBb s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w)by(intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia).
assert(Kept:Yej Yf1 s(Ynp addr(memory s addr))Yf1).
{ refine(YzC _ _ _(Yx2 addr(memory s addr))Y3t _ _ _ _ dispatch_final_check).
- intros p H u o z Visit Val E Good;unfold Y3t in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(Yx2 _ _ _ _(YdD _(@YhH _)p Pure u z o(YJ _ _(proj1 Me)_ _(reached_trans _ _ _ _ _ _ At Visit))E)Val).
+destruct p;try discriminate Direct;unfold Ynp in*;rewrite(Yd6l en u z child msg addr _ _ o Me Ev Cells Link Away Below(reached_trans _ _ _ _ _ _ At Visit)Direct E);exact Val.
- intros site f args Name Here;apply bool_decide_spec in Name;subst f;apply(bitmap_keeps_heap_word start s lower addr M B U P(reached_trans _ _ _ _ _ _ Root At));[now rewrite Run|change(w2n hp<=scratchStart)in Hi;lia|exact Here]. }
exact(Kept s _ t(reached_root _ _)eq_refl Run Logic.I).
- intros j J;apply(YdZg en s t child msg rv j Me Ev Cells Fr Link);try assumption.
+change(w2n hp<=scratchStart)in Hi;lia.
+split;[lia|cbn;lia].
+exact(Order j J).
Qed.
End Qaim.
Module Qain.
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
Import Qzk.
Open Scope N_scope.
Import QZ QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import Qa2 ProtectedGlobal.
Import QQ Qaa Qab.
Local Opaque evaluate.
Import QaH Qaf.
Import SourceSemantics.
Import QbD QhS Qdu Qbc QcZ Qao Qca Qaa.
Import asm.
Import panLang.
Import QhA.
Import Parameters.
Import SourceSemantics Parameters.
Import QF5 QxB QWM QaP QaMt Qac2.
Import asm.
Import panLang.
Import Q2s QacC Qdl Qa2 Qao.
Lemma delegated_result_away {F}(en:state 64 F)ev msg addr initial:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev) ->Yd9 ev ->Yl en ev 112=panSem.Word msg ->(forall i,List.In i[104;112;120;168] ->addr<>(msg+n2w i)%w) ->(forall i,i<=192 ->addr<>(ev+n2w i)%w) ->Yej YaM en(Ynp addr initial)Ype.
Proof.
intros M Ev Cells V Away Below.
refine(YzC _ _ _(Yx2 addr initial)Y3t _ _ _ _ delegated_stores_checked).
- intros p H s o z Visit Val E Good;unfold Y3t in H;apply Bool.orb_true_iff in H as[Pure|Direct].
+exact(Yx2 _ _ _ _(YdD _(@YhH _)p Pure s z o(YJ _ _(proj1 M)_ _ Visit)E)Val).
+destruct p;try discriminate Direct;unfold Ynp in*;rewrite(Yd6l en s z ev msg addr _ _ o M Ev Cells V Away Below Visit Direct E);exact Val.
- intros p f args Bad;discriminate Bad.
Qed.
Example delegated_tail_keys:forallb(fun k=>call_global_check k(preserves_key k 0)Ype)(map strlit["bs";"ts";"heap_ptr"])=true.
Proof. vm_compute;reflexivity. Qed.
Import QoT Qaic QaK Qjm Qb0.
Theorem YdZs {F}(en s t:state 64 F)child bs tx msg fence first owns pl rows n bo arr log builder floor a b:mapped en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->Yd9 child ->YH child ->Yl en child 112=Word msg ->reached YaM en Ype s ->owns fence(w2n first-w2n fence) ->YaW s bs tx msg fence first owns ->evaluate(Ype,s)=(None,t) ->Yam s bs pl rows n bo arr tx log builder msg fence first ->Yfs s floor child a b ->Ybh s child msg ->exists hp,Yfs t hp child a b/\Ybh t child msg.
Proof.
intros M Ev Cells Fr Link At Reg G Run Rt R L.
pose proof G as(hp&_&_&_&Ptr&_&Hi&_&_&_&Top&First&_).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists hp;apply(YdBb s t bs pl rows n bo arr tx log builder msg fence first child floor a b hp Rt Ptr R L Dom Byte).
- intros addr Fit Away.
assert(Below:forall i,i<=192 ->addr<>(child+n2w i)%w).
{ intros i I Eq;apply(f_equal w2n)in Eq;rewrite Yo in Eq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);change(w2n hp<=scratchStart)in Hi;lia. }
exact(delegated_result_away en child msg addr(memory s addr)M Ev Cells Link Away Below s _ t At eq_refl Run Logic.I).
- intros j J;apply(YdZh en s t child msg j M Ev Cells Fr Link);try assumption.
+change(w2n hp<=scratchStart)in Hi;lia.
+split;[lia|cbn;lia].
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
Import QT QN QJ QQ QU Qoz QTO QZ QaP Qhl Qeg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import finite_map.
Import panLang.
Import Qhx Qj7 Qad Qae.
Import SourceSemantics.
Import QBa QaH Qab Qao Qfv.
Local Opaque guestAst.
Import Qac.
Import FrameIterationWork QfG Qab.
Import QaT QaL Qae.
Import alignment.
Import QTP Qgb.
Import lemmas.
Import asm.
Import panLang.
Import QbL.
Local Opaque guestAst Yi evaluate.
Import QaM Qab QxD QER Qbk QaZ Qad Qae Qrl Qbb Qac3 QaL.
Import QaT Qaci QQl Qdl Qg7 Qa8 Qcw Qat QDg QacD Qac3 QZs Qaij Qjm QxH QcN Qao.
Theorem YdZt {F}(copied last:state 64 F)child tab key bs tx msg fence first owns floor hp account storage:mapped copied ->YH child ->Ya copied(strlit "daddr")key ->FLOOKUP(globals copied)(strlit "ev")=Some(ValWord child) ->Yao copied child 168 tab ->Yl copied msg 152=Word tab ->YaW copied bs tx msg fence first owns ->owns bs 80 ->owns tx 72 ->owns fence(w2n first-w2n fence) ->w2n key+20<=dimword 64 -> (forall a,YcM key 20 a ->exists b len,owns b len/\YC b len a) ->Yfs copied floor child account storage ->w2n floor<=w2n key ->aligned 3 key ->Yn copied hp ->aligned 3 hp ->w2n hp<=w2n Yy ->w2n key+20<=w2n hp ->evaluate(Yld,copied)=(None,last) ->exists warmed fin,reached Yld copied YjU warmed/\evaluate(YjU,warmed)=(None,fin) /\Yj last=Yj fin/\ Ya warmed(strlit "daddr")key/\YaW warmed bs tx msg fence first owns/\(exists stop target,w2n floor<=w2n stop/\Yfs warmed stop child target storage) /\forall a,YIy owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory warmed a=memory copied a.
Proof.
intros M Fr K Ev Slot Msg G Bs Tx Reg Fit Query Rows Low Ak H Ah Lim FitHp Run;pose proof(reached_root Yld copied)as At.
rewrite(proj1 cold_access_shape)in At,Run.
destruct(YBz _ _ _ _ _ _ _ _ _ At Run)as(vs&b&ls&rt&val&z&fin&Args&Look&_&Test&_&Site&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "is_warm_address")=Some([(strlit "addr",One)],(Yh guestFn_is_warm_address,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Test with evaluate(_,?c)=_=>pose proof(Yd6o c z _(proj1 M)Test)as Data end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
pose proof(path_mapped _ _ _ _ M Site)as Mm.
pose proof(f_equal fst Data:memory mid=memory copied)as Mem;pose proof(f_equal snd Data:globals mid=globals copied)as Gl.
pose proof(evaluate_invariants _ _ _ _ Test)as(Dom&_&Byte&_).
assert(Km:Ya mid(strlit "daddr")key)by(unfold mid,YE9,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K).
assert(Sm:Yao mid child 168 tab)by(split;[rewrite(Dom:memaddrs mid=memaddrs copied);exact(proj1 Slot)|unfold Yl;rewrite Mem;exact(proj2 Slot)]).
assert(Vm:Yl mid msg 152=Word tab)by(unfold Yl;rewrite Mem;exact Msg).
assert(Em:FLOOKUP(globals mid)(strlit "ev")=Some(ValWord child))by(now rewrite Gl).
assert(Hm:Yn mid hp)by(unfold Yn;rewrite Gl;exact H).
assert(Rm:Yfs mid floor child account storage).
{ destruct Rows as(Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
unfold Yfs;rewrite Mem;exact(conj Pa(conj Pb(conj Wa(conj Wb(conj(Yij copied mid floor account Mem Dom Byte Ra)(conj(Yij copied mid floor storage Mem Dom Byte Rb)(conj Apart(conj Ca Cb)))))))). }
pose proof G as(h&o&f&w&Ptr&Al&Hi&_).
assert(Gm:YaW mid bs tx msg fence first owns).
{ refine(YIF copied mid bs tx msg fence first owns h h G Ptr _ Al(conj(N.le_refl _)Hi) (f_equal(fun g=>FLOOKUP g(strlit "bs"))Gl) (f_equal(fun g=>FLOOKUP g(strlit "ts"))Gl)Dom Byte _).
- unfold Yn;now rewrite Gl.
- intros;now rewrite Mem. }
rewrite(proj2 cold_access_shape)in Site,Tail;destruct(Ya2 _ _ _ _ Tail)as(warmed&Branch&End).
exists warmed,fin;split;[eapply reached_child;[exact Site|apply seq_right_run;exact Branch]|split;[exact End|split;[reflexivity|]]].
rewrite evaluate_eqn in Branch;cbn[evaluate_body]in Branch;destruct(eval mid warm_test)as[[[flag]| |]|]eqn:V;try discriminate Branch.
destruct(negb _)in Branch.
- destruct(Yd79 mid warmed child 100 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Branch)as(Gw&Nm&_).
split;[unfold Ya;rewrite Nm;exact Km|split;[exact Gw|]].
destruct(YdZn mid warmed child 100 floor account storage tab Mm Fr Em Sm Rm Branch)as(Rw&_).
split;[exists floor,account;exact(conj(N.le_refl _)Rw)|].
intros a Obs X Y;destruct(returning_delegation_fee mid warmed child 100 Mm Em Branch)as(_&_&Paid);now rewrite(Paid a X Y),Mem.
- destruct(Ya2 _ _ _ _ Branch)as(paid&Fee&Warm).
destruct(Yd79 mid paid child 3000 bs tx msg fence first owns tab Mm Fr Em Sm Vm Gm Fee)as(Gp&Np&GpGl&Sp&Vp).
assert(Kp:Ya paid(strlit "daddr")key)by(unfold Ya;rewrite Np;exact Km).
destruct(Yd8J paid warmed child tab key bs tx msg fence first owns(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Vp Gp Bs Tx Reg Fit Query Warm)as(Nw&Gw&Keep).
split;[unfold Ya;rewrite Nw;exact Kp|split;[exact Gw|]].
destruct(YdZn mid paid child 3000 floor account storage tab Mm Fr Em Sm Rm Fee)as(Rp&_).
assert(Hp:Yn paid hp)by(unfold Yn;rewrite GpGl;exact Hm).
destruct(YdBV paid warmed child tab key floor hp account storage(YI _ _ _ _ Fee Mm)Kp ltac:(now rewrite GpGl)Sp Rp Fr Low Ak Hp Ah Lim FitHp Warm)as(_&stop&target&Span&Rw).
split;[exists stop,target;split;[lia|exact Rw]|].
intros a Obs X Y;destruct(returning_delegation_fee mid paid child 3000 Mm Em Fee)as(_&_&Paid);now rewrite(Keep a Obs),(Paid a X Y),Mem.
Qed.
End Qaio.
Module Qaip.
Import QQl Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qad.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qhf QbY Qab Qau Qfw Qa8 Qat.
Import alignment.
Import alignment.
Import Qdl QUK QQl Qat Qao Qbu Qb0.
Lemma YdZu {F}(s t:state 64 F)bs tx msg fence first owns child:YaW s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->YH child -> (forall a,YIy owns a ->a<>(child+n2w 64)%w ->a<>(child+n2w 184)%w ->memory t a=memory s a) ->Ybh s child msg ->Ybh t child msg/\ Y8(memory t)child 168=Y8(memory s)child 168.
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
{ left;unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
exact(proj1(message_external_region s bs tx msg fence first owns _ G Region Ext)).
- intro E;apply(f_equal w2n)in E;change(w2n Yy)with scratchStart in Lim;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in*;lia);lia.
- intro E;apply(f_equal w2n)in E;change(w2n Yy)with scratchStart in Lim;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;unfold scratchStart in*;lia);lia. }
unfold Ybh;rewrite !C,!M by lia;auto.
Qed.
End Qaip.
Module Q8z.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QaL QU Qat QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QgT QaK Qg7 Qau Qa8 Qx7 QZt QcN QaC.
Theorem YdZv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key item hp:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let owns:=YS bs pl rows n bo arr tx log builder fence first in R s ->List.In row tx_rows ->Yao s tx(record_offset row)(Yq item) ->Yn s hp ->YaS s hp item ->YLp(Yq item)(array_order(table_arrays_at item))(Yc5(table_arrays_at item))key hp(Yau item) ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->R t/\ (exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\Yq target=Yq item/\Yau target=Yau item/\YaS t stop target) /\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
destruct(YdEo en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiL s en hp item Entry Row)Pe Al Limit Rel Me T Key V Body)as(stop&target&Hp&Span&Addr&Size&Done&Tables' &Keep).
split;[eapply Ycs;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yn(Yj t)stop);rewrite Exit;exact Hp|exact(conj Span(conj Addr(conj Size(YiL fin t stop target Exit Done))))]|].
intros base bytes addr O C;change(memory(Yj t)addr=memory(Yj s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End Q8z.
Module Qaiq.
Import Qdi Qbl.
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
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import Qbl QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa0 Qa8 Qat QbC Qdi QaK QaC Qbi QhV Qay Qbb.
Lemma YdZw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros buf(hp&old&fresh&warm&Ptr&Al&Limit&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Lo End Gl Dom Byte W.
exists hp,old,fresh,warm;split;[unfold Yn;now rewrite Gl|].
split;[exact Al|split;[exact Limit|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[exact First|]]]]]]].
split;[rewrite Gl;exact Bs|split;[rewrite Gl;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply W;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|exact(conj Unique Bounds)].
apply(Yly s t hp hp _ _ Gr(N.le_refl _)Dom Byte).
intros r b len a R Seg[L E];destruct(proj1 Gr r R)as(Ready&Away).
assert(Key:YS bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold YU in Away;apply W;lia.
Qed.
End Qaiq.
Module QtD.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn Qg7 Qau Qa8 QcN Qfk Q8z.
Definition Ygb {F}(s:state 64 F)(tx buf:word 64):=exists hp item,Yn s hp/\Yao s tx 40(Yq item) /\YaS s hp item/\ Yau item=52/\ w2n buf+59<=w2n(Yq item).
Lemma Yxa {F}(s t:state 64 F)tx buf:Ygb s tx buf ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->Ygb t tx buf.
Proof.
intros(hp&item&Ptr& (D&G) &Row&Size&Older)Gl Dom Byte Mem;exists hp,item.
split;[unfold Yn;now rewrite Gl|split;[split;[now rewrite Dom|unfold Yl in*;now rewrite Mem]|]].
exact(conj(Yij s t _ _ Mem Dom Byte Row)(conj Size Older)).
Qed.
Lemma YdZx {F}(s t:state 64 F)tx buf:Ygb s tx buf ->w2n buf+64<=w2n tx ->w2n tx+72<=dimword 64 ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Ygb t tx buf.
Proof.
intros(hp&item&Ptr& (D&G) &Row&Size&Older)Floor Fit Gl Dom Byte W.
exists hp,item;split;[unfold Yn;now rewrite Gl|split].
- split;[now rewrite Dom|unfold Yl in*;rewrite W;[exact G|right;rewrite Yo by lia;lia]].
- split;[|exact(conj Size Older)].
apply(YeU s t hp item Row Dom Byte).
pose proof Row as((Base&Width&Stride&Min&Ak&An&Ao&End&pos&next&live&slots&Layout&_) &_).
destruct Layout as((F0&N0&O0) &K0&K1&_).
intros b n a[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]] [Low Top];apply W;right;unfold Yc5 in*;nia.
Qed.
End QtD.
Module QSt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau QbC Qbi Qa8 QcN QaC Q8z QtD Qlc Qcy QsM QrE Qfk Qbh.
Theorem YdZy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->Yn s hp ->Ybi s hp r ->Yav owns r ->(forall q,YaS s hp q ->Yao s tx 40(Yq q) ->Yav(YV q)r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ygb t tx buf.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size&Low)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Yla s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YpY s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L&N&End).
rewrite(W tx 72 _ L N End(proj1(YfK _ _)Outside tx 72 O));[exact Cell|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size Low)];apply(Yrw t hp stop q(proj1 Span)).
apply(YeU s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcI s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfK _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YdZz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf o row tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->List.In row(owner_rows o) ->record_key_size row=20 ->Yl s(owner_record o bs tx msg)(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ygb t tx buf.
Proof.
intros Tables Cache Member Width Slot M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Sel:exists pre item post,(old++fresh)++warm=pre++item::post/\YaV s(owner_record o bs tx msg)row item).
{ destruct o;cbn[owner_rows]in Member;cbn[owner_record].
- destruct(Ybq _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++(fresh++warm));split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,(post++warm);split;[repeat rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybq _ _ _ _ _ Warm Member)as(pre&item&post& -> &Binding).
exists((old++fresh)++pre),item,post;split;[repeat rewrite<-app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&target&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as ->.
assert(It:List.In target((old++fresh)++warm))by(rewrite ListEq;apply in_elt).
destruct(proj1 Group target It)as(Ready&Away).
apply(YdZy s t bs pl rows n bo arr tx log builder msg fence first buf hp target key value ret Tables Cache H Ready Away);try assumption.
intros q Row Qslot.
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh code_row Tx Mem)as(prefix&actual&suffix&Id& ((_&Cell) &Sz&_)).
assert(Iq:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Id;apply in_elt).
assert(Eq:q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Iq)));pose proof(proj2 Qslot)as S;change(Yl s tx 40=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Group target actual It Iq);intro Same.
pose proof(Ya9 s hp hp target actual Ready(proj1(proj1 Group actual Iq))Same)as ->.
change(Yau actual=52)in Sz;lia.
Qed.
End QSt.
Module Qxx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import QqS.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QgT QaK Qg7 Qau QbC Qa8 Q8z QtD Qbh QSt.
Lemma YjJ {F}(s t:state 64 F)tx buf:Yj t=Yj s ->Ygb s tx buf ->Ygb t tx buf.
Proof.
intros E C;exact(Yxa s t _ _ C(f_equal(@globals 64 F)E) (f_equal(@memaddrs 64 F)E) (f_equal(@be 64 F)E) (f_equal(@memory 64 F)E)).
Qed.
Theorem Y46 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->List.In row tx_rows ->record_key_size row=20 ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->Ygb t tx buf.
Proof.
intros G C Member Width M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t(record_offset row)name tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(YjJ fin t _ _ Exit).
exact(YdZz en fin bs pl rows n bo arr tx log builder msg fence first buf transaction_fields row _ key(n2w 1)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YjJ s en _ _ Entry C)Member Width SlotE Me T K V Body).
Qed.
Import Qbl QqS.
Theorem Yda0 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Ygb s tx buf ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Ygb t tx buf.
Proof.
intros G C M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YpW s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Field:Yl en bs(record_offset row)=Word(Yq item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(YjJ fin t _ _ Exit).
exact(YdZz en fin bs pl rows n bo arr tx log builder msg fence first buf block_fields row _ key(n2w 1)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YjJ s en _ _ Entry C)Member eq_refl Field Me T K V Body).
Qed.
End Qxx.
Module Qg2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qad Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import QqS.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QgT QaK Qg7 Qau Qa8 QZt QcN Q8z QtD Qxx Qbl QqS.
Definition YcO {F}(s:state 64 F)bs:=exists hp item,Yn s hp/\Yao s bs 72(Yq item) /\YaS s hp item/\Yau item=20.
Lemma Yoa {F}(s t:state 64 F)bs:Yj t=Yj s ->YcO s bs ->YcO t bs.
Proof.
intros E(hp&item&H&S&Row&Width);exists hp,item;split;[change(Yn(Yj t)hp);now rewrite E|].
split;[change(Yao(Yj t)bs 72(Yq item));now rewrite E|exact(conj(YiL s t _ _ E Row)Width)].
Qed.
Theorem Yda1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->YcO s bs ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\YcO t bs.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size)High Fit M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YpW s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en bs 72=Word(Yq item))by(change(Yl(Yj en)bs 72=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YdEo en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaJ item hp key(n2w 1)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiL s en hp item Entry Row)Pe Al Limit ltac:(right;rewrite Size;auto)Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
split;[eapply Ycs;[exact Exit|exact Rt]|].
apply(Yoa fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yj en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(Yj en)(bs+n2w 72)%w=Word(Yq item));rewrite Entry;exact Slot.
- unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
End Qg2.
Module QTC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau Qa8 QcN Q8z QtD Qxx.
Definition Y1V {F}(s:state 64 F)tx:=exists hp item,Yn s hp/\Yao s tx 8(Yq item) /\YaS s hp item/\Yau item=20.
Lemma Y47 {F}(s t:state 64 F)tx:Yj t=Yj s ->Y1V s tx ->Y1V t tx.
Proof.
intros E(hp&item&H&S&Row&Width);exists hp,item;split;[change(Yn(Yj t)hp);now rewrite E|].
split;[change(Yao(Yj t)tx 8(Yq item));now rewrite E|exact(conj(YiL s t _ _ E Row)Width)].
Qed.
Theorem Yda2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->Y1V s tx ->w2n Yy<=w2n key ->w2n key+20<=dimword 64 ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->R t/\Y1V t tx.
Proof.
intros R Tables(hp&item&H&Slot&Row&Width)High Fit M Key Run.
destruct(YdZv s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key item hp Tables(or_introl eq_refl)Slot H Row ltac:(right;rewrite Width;auto)M Key Run)as(Rt& (stop&target&Hp&Span&Addr&Sz&Done) &Keep).
split;[exact Rt|exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Width))]]].
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
End QTC.
Module Qeh.
Import Base.
Import words.
Import finite_map.
Import list.
Import string.
Import mlstring.
Import panSem.
Import QaC Qbl QZ Qlc QTC Qg2 QaL Qbh Qab Qcy QaK Qat Qau QaT Qae QbC Qa0 Qfk QcN.
Open Scope N_scope.
Definition Yb2 {F}(s:state 64 F)bs tx:=Y1V s tx/\YcO s bs.
Lemma Yd1 {F}(s t:state 64 F)bs tx:Yj t=Yj s ->Yb2 s bs tx ->Yb2 t bs tx.
Proof. intros E(A&B);exact(conj(Y47 s t _ E A)(Yoa s t _ E B)). Qed.
Lemma YFG {F}(s t:state 64 F)bs tx:Yb2 s bs tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->memory t=memory s ->Yb2 t bs tx.
Proof.
intros(A&B)G D End Mem.
assert(Carry:forall base off,(exists hp r,Yn s hp/\Yao s base off(Yq r) /\YaS s hp r/\Yau r=20) ->exists hp r,Yn t hp/\Yao t base off(Yq r) /\YaS t hp r/\Yau r=20).
{ intros base off(hp&r&H& (Dom&Cell) &Row&Size);exists hp,r;split;[unfold Yn;now rewrite G|].
split;[split;[now rewrite D|unfold Yl in*;now rewrite Mem]|exact(conj(Yij s t _ _ Mem D End Row)Size)]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Theorem Yda3 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb2 s bs tx ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->Yl t tx 8=Yl s tx 8 ->Yl t bs 72=Yl s bs 72 -> (forall base off q,(base=bs/\off=72 \/base=tx/\off=8) ->Yao s base off(Yq q) ->YaS s hp q ->Yav owns q ->forall b n a,YV q b n ->YC b n a ->memory t a=memory s a) ->Yb2 t bs tx.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (A&B)Ptr Next Grow Dom Byte TxC BsC Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Carry:forall base row rs items, (base=bs/\record_offset row=72 \/base=tx/\record_offset row=8) -> (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaV s base)rs items ->List.In row rs -> (exists h q,Yn s h/\Yao s base(record_offset row)(Yq q) /\YaS s h q/\Yau q=20) ->exists h q,Yn t h/\Yao t base(record_offset row)(Yq q) /\YaS t h q/\Yau q=20).
{ intros base row rs items Which Side Bind Member(hq&q&P&S&R&Width).
unfold Yn in P;rewrite Ptr in P;injection P as<-.
destruct(Ybq s base rs items row Bind Member)as(pre&actual&post&E& ((_&Fld) &_)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite E;apply in_elt).
destruct(proj1 Group actual I)as(Ra&Away).
assert(Eq:q=actual)by(apply(Ya9 s hp hp q actual(proj1 R)Ra);pose proof(proj2 S);congruence);subst actual.
exists stop,q;split;[exact Next|split].
- destruct S as(D&C);split;[now rewrite Dom|destruct Which as[(-> &Ofs)|(-> &Ofs)];rewrite Ofs in*;congruence].
- split;[apply(Yrw t hp stop q Grow);apply(YeU s t _ _ R Dom Byte);exact(Keep base _ q Which S R Away)|exact Width]. }
split.
- apply(Carry tx(Build_record_table 8 20 24 32)tx_rows fresh);[right;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Tx|left;reflexivity|exact A].
- apply(Carry bs YaJ(block_rows++[YaJ])old);[left;auto|intros;apply in_or_app;left;apply in_or_app;auto|exact Block|apply in_or_app;right;left;reflexivity|exact B].
Qed.
End Qeh.
Module Q7s.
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
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn Qg7 Qau Qbi Qa8 Q8z QtD Qfk Qbh QSt Qlc.
Lemma Yda4 {F}(s t:state 64 F)hp stop tx buf:Ygb s tx buf ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ygb t tx buf.
Proof.
intros(h&item&H& (D&G) &R&Width&Lo)Ptr New Grow End Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact G|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]].
- split;[|exact(conj Width Lo)];apply(Yrw t hp stop item Grow).
apply(YeU s t hp item R Dom Byte);intros b len a Seg[L E].
pose proof R as((Base&Wi&Stride&Rep) &_).
destruct(YcI s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Roof);apply Keep;lia.
Qed.
End Q7s.
Module Qair.
Import QQl QaC QaV Qai Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT Qaa QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaa Qac Qhf Qan QbY Qab Qau Qfw Qa8 Qcw Qat.
Import alignment.
Import QcX.
Import alignment.
Import Qj9 Qdl QQl QkG QhA Qat QZU Qb0 QAs Qjm Qao Qbu QgT QxH QadB QadC.
Lemma Yda5 {F}(s t dispatch:state 64 F)child msg:YH child ->w2n msg+176<=dimword 64 -> (forall f,f=168 \/f=176 ->YgG dispatch(child+n2w f)%w) -> (forall addr,Yll dispatch msg addr ->memory t addr=memory s addr) ->Ybh s child msg ->Ybh t child msg.
Proof.
intros(Low&End&_)Room Ord W(Ac&St);change(w2n child+280<=2965299200)in End.
assert(C:forall f,f=168 \/f=176 ->Y8(memory t)child f=Y8(memory s)child f).
{ intros f Fld;unfold Y8;f_equal;apply W;right;split;[rewrite Yo by(change(dimword 64)with 18446744073709551616;destruct Fld as[->| ->];lia);lia|exact(Ord _ Fld)]. }
assert(M:forall f,f+8<=176 ->Y8(memory t)msg f=Y8(memory s)msg f).
{ intros f Off;unfold Y8;f_equal;apply W;left;unfold YC;rewrite Yo by lia;lia. }
unfold Ybh;rewrite !C,!M by(auto||lia);auto.
Qed.
Theorem Yda6 input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)target rv child floor a b:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys YaM dispatch ->reached YaM dispatch block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->YaW st bs tx msg fence first owns ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n target+20<=dimword 64 -> (forall a,YcM target 20 a ->exists b len,owns b len/\YC b len a) ->Yfs st floor child a b ->Ybh st child msg ->YH child ->w2n bs<=w2n(Yq a) ->w2n bs<=w2n(Yq b) ->(forall f,f=168 \/f=176 ->YgG dispatch(child+n2w f)%w) ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->exists hp,Yfs last hp child a b/\Ybh last child msg.
Proof.
intros D start Sys EntryD LocalSite U P G Floor Addr Fit Query R Links Fr LA LB Order Run Time.
pose proof(reached_trans _ _ _ _ _ _ EntryD LocalSite)as Site.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yd7f input ctxt s0 k sys dispatch st last lower bs pl rows n bo arr tx log builder msg fence first owns Cover target rv D Sys EntryD LocalSite U P G Floor Addr Fit Query Run Time)as(EndG&Changed).
pose proof G as(h0&o0&f0&w0&_&_&_&_&_&_&MsgEnd&First&_).
assert(LinksT:Ybh last child msg)by(apply(Yda5 st last dispatch child msg Fr ltac:(pose proof(w2n_lt h0);lia)Order Changed Links)).
destruct(Yqn _ _ st last target rv LocalSite(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- exists floor;split;[exact(Yi2 st last _ _ _ _ Eq R)|exact LinksT].
- assert(MarkG:YaW en bs tx msg fence first owns)by(change(YaW(Yj en)bs tx msg fence first owns);rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
pose proof(Yi2 st en _ _ _ _ Entry R)as Ren.
pose proof(Yox st en _ _(f_equal(@memory _ _)Entry)Links)as Le.
pose proof(YdBZ en bs pl rows n bo arr tx log builder msg fence first owns MarkG Cover)as Runtime.
destruct(YFI en bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime Ren(proj1 Le)(proj2 Le))as(hp&Ptr&Al&Hi&Reb).
pose proof(YdBX en fin bs pl rows n bo arr tx log builder msg fence first hp child a b target v Me Runtime Ptr Fr Reb(proj1 Le)(proj2 Le)Key Mark)as RowsF.
destruct(Yd3s en fin bs pl rows n bo arr tx log builder msg fence first owns Cover target v Me MarkG Fit Query Key Mark)as(Fin&Kept).
pose proof(YdBI en fin bs tx msg fence first owns child MarkG(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr Kept Le)as Lf.
pose proof(Yox fin before _ _(f_equal(@memory _ _)Next)Lf)as Lw.
pose proof(Yi2 fin before _ _ _ _ Next RowsF)as Rw.
assert(Gw:YaW before bs tx msg fence first owns)by(change(YaW(Yj before)bs tx msg fence first owns);rewrite Next;exact Fin).
pose proof(YdBZ before bs pl rows n bo arr tx log builder msg fence first owns Gw Cover)as Rt.
destruct(YFI before bs pl rows n bo arr tx log builder msg fence first child hp a b Rt Rw(proj1 Lw)(proj2 Lw))as(next&Hn&An&Roof&Rn).
pose proof Gw as(_&_&_&_&_&_&_&_&_&_&_&_&Bs&_).
pose proof(YaP _ _ _ _(reached_trans _ _ _ _ _ _ EntryD AtW))as End;rewrite Read in End;cbn[snd]in End.
pose proof(YdBY input ctxt s0 k sys dispatch before done_ lower bs child next a b rv D Sys EntryD AtW U P Bs Hn Roof Floor LA LB Fr Order Rn Read ltac:(lia))as Finished.
exists next;exact(conj(Yi2 done_ last _ _ _ _ Exit Finished)LinksT).
Qed.
End Qair.
Module Qais.
Import QQl QaC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qhf QbY Qab Qau Qfw Qa0 Qa8 Qcw Qat.
Import alignment.
Import QeF.
Import alignment.
Import Qdl QQl Qat Qb0 QAs Qjm Qao QgT QadC.
Lemma Yda7 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns child floor a b row key name: (forall base len,YS bs pl rows n bo arr tx log builder fence first base len ->owns base len) ->mapped s ->YaW s bs tx msg fence first owns ->YH child ->Yfs s floor child a b ->Ybh s child msg ->List.In row tx_rows ->Ya s(strlit name)key ->w2n key+record_key_size row<=dimword 64 -> (forall c,YcM key(record_key_size row)c ->exists base len,owns base len/\YC base len c) ->evaluate(Yec(record_offset row)name,s)=(None,t) ->YaW t bs tx msg fence first owns/\Ybh t child msg/\exists hp,Yfs t hp child a b.
Proof.
intros Cover M G Fr R Links I K Fit Query Run.
destruct(Yd3q s t bs pl rows n bo arr tx log builder msg fence first owns Cover row key name M G I K Fit Query Run)as(Gt&W).
pose proof(YdBZ s bs pl rows n bo arr tx log builder msg fence first owns G Cover)as Runtime.
destruct(YFI s bs pl rows n bo arr tx log builder msg fence first child floor a b Runtime R(proj1 Links)(proj2 Links))as(hp&Ptr&Al&Limit&Rh).
split;[exact Gt|split;[exact(YdBI s t bs tx msg fence first owns child G(Cover _ _(or_intror(conj eq_refl eq_refl)))Fr W Links)|]].
exists hp;exact(YdBW s t bs pl rows n bo arr tx log builder msg fence first hp child a b row key name M Runtime Ptr Fr Rh(proj1 Links)(proj2 Links)I K Run).
Qed.
End Qais.
Module Qait.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qad Qab QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Q9V Qay QaC Qa9 Qdl QQl Qat.
Definition message_external_word(msg a:word 64):=YC msg 176 a \/w2n Yy<=w2n a.
Lemma message_external_region {F}(s:state 64 F)bs tx msg fence first owns a:YaW s bs tx msg fence first owns ->owns fence(w2n first-w2n fence) ->message_external_word msg a ->YIy owns a/\w2n tx<=w2n a.
Proof.
intros(hp&old&fresh&warm&H&Al&Hi&Bf&Tf&Mf&Top&First&_)Reg[Cell|High].
- destruct Cell as(L&E);split;[left;exists fence,(w2n first-w2n fence);split;[exact Reg|split;lia]|lia].
- split;[now right|lia].
Qed.
Import Qjm QxH QgT QAs QIR Qb0 QadC Qao.
Theorem Yda8 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first(owns:word 64->N->Prop)(Cover:forall b l,YS bs pl rows n bo arr tx log builder fence first b l ->owns b l)ret floor child account storage:let buf:=YD bs in mapped s ->YaW s bs tx msg fence first owns ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YH child ->Yfs s floor child account storage ->Ybh s child msg ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,Yfs t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data)Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(Yd3w s en bs pl rows n bo arr tx log builder msg fence first owns Cover G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(Yox s en child msg(f_equal fst Before)Links)as Le.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);let Gentry:=fresh "Gentry" in pose proof(YdBZ en bs pl rows n bo arr tx log builder msg fence first owns Ge0 Cover)as Gentry;destruct(YdBf entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage(Ycs en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Gentry)(Yi2 en entry _ _ _ _ eq_refl Re)Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Rz&Lz);pose proof(Yd3v entry z bs pl rows n bo arr tx log builder msg fence first owns Cover Ge0(conj Lo Floor)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YdBZ u bs pl rows n bo arr tx log builder msg fence first owns Gz0 Cover)as Runtime.
pose proof(Yi2 z u _ _ _ _ eq_refl Rz)as Ru.
destruct(YFI u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru(proj1 Lz)(proj2 Lz))as(h&H&Al&Lim&R).
pose proof(YdBW u mid bs pl rows n bo arr tx log builder msg fence first h child account storage(Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz)ltac:(cbn;tauto)Key Write)as Rm.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qait.
Module Qaiu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau QbC QDq Qbi.
Theorem Yda9 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
assert(Ready:Ybi en hp item).
{ pose proof(Yly s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
pose proof(YM3 en fin hp item key(n2w 1)ret Ready Ptr Limit Me T Key V Body)as High.
intros a Big;change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry;exact(High a Big).
Qed.
End Qaiu.
Module Qaiv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qab QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau Qa8 Q8z QtD.
Theorem YdaA {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first buf:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->Ygb s tx buf ->mapped s ->Ya s(strlit "k")buf ->evaluate(Yec 40 "k",s)=(None,t) ->R t/\Ygb t tx buf.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Older)M Key Run.
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(YdZv s t bs pl rows n bo arr tx log builder msg fence first code_row "k" buf item hp Tables Member Slot Ptr Row ltac:(left;left;rewrite Size;lia)M Key Run)as(Rt& (stop&target&Hp&Span&Addr&Sz&Done) &Keep).
split;[exact Rt|exists stop,target].
pose proof Tables as(h&old&fresh&warm&H&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
split;[exact Hp|split;[|rewrite Addr,Sz;exact(conj Done(conj Size Older))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
Qed.
End Qaiv.
Module Q3H.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Qyo Q9V Qay QDn Qbi Qaiq QgT Qaiu QaK QtD Qaiv.
Lemma YTs {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Tables Data Dom Byte;pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&Rest).
pose proof(f_equal snd Data:globals t=globals s)as G.
refine(YXt s t _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ Dom Byte _).
- unfold Yn;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;exact(f_equal(fun pair=>fst pair a)Data).
Qed.
Theorem YdaB {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->Ygb s tx buf ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->R t/\Ygb t tx buf.
Proof.
intros buf R Tables Cache Lo Floor M Buf Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
split;[eapply YTs;eassumption|exact(Yxa s t _ _ Cache(f_equal snd Data)D B(f_equal fst Data))].
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YXt s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yn;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ce:Ygb en tx buf)by(apply(Yxa s en _ _ Cache Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around);assert(Rentry:R entry)by(eapply(Ycs en entry);[reflexivity|exact Re]);pose proof(YdZw entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz;assert(Centry:Ygb entry tx buf)by(exact(Yxa en entry _ _ Ce eq_refl eq_refl eq_refl eq_refl));pose proof(YdZx entry z tx buf Centry Floor ltac:(pose proof(w2n_lt hp);lia)Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Cz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycs z u);[unfold u;reflexivity|exact Rz]).
assert(Cu:Ygb u tx buf)by(exact(Yxa z u _ _ Cz eq_refl eq_refl eq_refl eq_refl)).
destruct(YdaA u mid bs pl rows n bo arr tx log builder msg fence first buf Ru Cu Mu Key Write)as(Rmid&Cmid).
assert(D:memaddrs t=memaddrs mid)by(rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))).
assert(B:be t=be mid).
{ rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)). }
split;[exact(YTs mid t _ _ _ _ _ _ _ _ _ _ _ _ Rmid All D B)|exact(Yxa mid t _ _ Cmid Gl D B Mem)].
Qed.
End Q3H.
Module Qaiw.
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
Import Qae Qh5 Qaa Qad QN QT Qa6 QaZ Qao Qbb Qgn Qab QCM.
Import Parameters.
Import Qwo Qa8.
Import alignment.
Import Qau QaK QXJ Qg7 Qwo QMT QFD QcN Q25 QaaO QnD QoK QtM.
Definition YdaC {F}(s:state 64 F)r:=exists pos frontier live tag root,0<w2n pos/\Ysf s r pos frontier live tag[]root.
Theorem YdaD {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:let a:=table_arrays_at r in let tab:=Yq r in let cap:=Yc5 a in let size:=Yau r in Ybi s hp r ->0<w2n pos ->Ysf s r pos frontier live tag[]root ->w2n frontier=cap ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpV tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qau.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (YaS t hp r/\YdaC t r) \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaS t stop(relocated_row r hp nodes order) /\YdaC t(relocated_row r hp nodes order).
Proof.
intros a tab cap size(Base&Width&Wide&Min&Ak&An&Ao&End&Rep)Pos Row AtCap Heap Align Limit KeyRoom M T K V Run.
pose proof(Yd4i s r pos frontier live tag root Row)as Ready.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix).
pose proof Lay as((Lo&NR&OR) &KLo&_).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);pose proof Bal as B;unfold Yuk in B;rewrite E in B;change(w2n frontier=2*w2n pos+0)in B.
assert(Room:w2n pos<cap)by lia.
change(sourceBase<=w2n tab)in Base.
assert(KBase:sourceBase<=w2n(array_keys a))by(change(w2n tab+88<=w2n(array_keys a))in KLo;lia).
assert(Cap:2<=cap)by(unfold cap,Yc5,a;lia).
destruct(Yd1N s t tab hp(array_keys a)(array_nodes a)(array_order a)pos size(Qau.table_stride r)(table_lanes r)cap frontier value key ret Ready(proj1 Nx)AtCap Room Heap Limit KBase Ak An Ao Align End eq_refl Cap KeyRoom M T V K Width Run)as[Same|(ns&ord&New&ks' &ns' &ord' &stop&KCell&NCell&OCell&Aks&Ans&Aord&Hp&Stop&Top)].
- left;destruct(Yd4j t r pos frontier Same Bal Nx)as(l&g&rt&Link).
split.
+split;[exact(conj Base(conj Width(conj Wide(Yd4U t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Link))))|right;do 6 eexists;exact(conj Pos Link)].
+exists pos,frontier,l,g,rt;exact(conj Pos Link).
- set(q:=relocated_row r hp ns ord);set(cnt:=(pos+n2w 1)%w);set(next:=((frontier+n2w 1)+n2w 1)%w).
assert(Fit:cap+3<dimword 64)by(change(w2n Yy)with 2952790016 in OR;change(dimword 64)with 18446744073709551616;change(cap+3<18446744073709551616);change(w2n(array_order a)+(cap+1)*8<=2952790016)in OR;lia).
assert(Cn:w2n cnt=w2n pos+1)by(unfold cnt;rewrite Yo by lia;reflexivity).
assert(Nn:w2n next=w2n frontier+2)by(unfold next;rewrite !Yo by(rewrite ?Yo by lia;lia);lia).
assert(Bal':Yuk cnt next[])by(unfold Yuk;rewrite Cn,Nn;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia).
assert(Nx':0<w2n next<=Yc5(table_arrays_at q))by(change(0<w2n next<=2*cap);lia).
destruct(Yd4j t q cnt next New Bal' Nx')as(l&g&rt&Link).
pose proof Link as(Lt&_);destruct Lt as(_&_&_&_&_&_&_& (_&Ks) & (_&Ns) &_& (_&Os)).
change(Yl t tab 32=Word hp)in Ks;change(Yl t tab 40=Word ns)in Ns;change(Yl t tab 48=Word ord)in Os.
rewrite Ks in KCell;injection KCell as<-;rewrite Ns in NCell;injection NCell as<-;rewrite Os in OCell;injection OCell as<-.
right;exists ns,ord,stop;split;[exact Hp|split;[exact Stop|split;[split|exists cnt,next,l,g,rt;split;[lia|exact Link]]]].
+split;[exact Base|split;[exact Width|split;[exact Wide|apply(Yd4U t q stop cnt next l g[]rt);[change(1<=cap);lia|exact Aks|exact Ans|exact Aord|exact Top|lia|exact Link]]]].
+right;exists cnt,next,l,g,[],rt;split;[lia|exact Link].
Qed.
Theorem YdaE {F}(s t:state 64 F)hp r pos frontier live tag root key value ret:let a:=table_arrays_at r in let tab:=Yq r in let cap:=Yc5 a in let size:=Yau r in Ybi s hp r ->0<w2n pos ->Ysf s r pos frontier live tag[]root ->w2n frontier=cap ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpV tab hp(array_keys a)(array_nodes a)(array_order a)cap(Qau.table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaS t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaS t stop(relocated_row r hp nodes order) /\YdaC t(relocated_row r hp nodes order).
Proof.
intros a tab cap size Ready Pos Row Full Heap Align Limit Region Map T V K Run.
destruct(YdaD s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Align Limit Region Map T V K Run)as[(Same&_)|Grown].
- left;exact Same.
- right;exact Grown.
Qed.
End Qaiw.
Module Qaix.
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
Import Qh5 QN QT Qa6 Qao Qbb Qgn Qab QCM.
Import Parameters.
Import Qa8.
Import alignment.
Import Qau QXJ Qg7 QcN QtM Qg9 QoK QwJ Qaiw.
Definition YdaF {F}(s:state 64 F)(hp:word 64)r key:=let a:=table_arrays_at r in let tab:=Yq r in let size:=Yau r in YdBO tab(array_order a)(Yc5 a)key hp size \/ (YdaC s r/\YpV tab hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride r)key size).
Lemma YdaG {F}(t:state 64 F)stop r keys nodes order key:let a:=table_arrays_at r in let q:=relocated_row r keys nodes order in YpV(Yq r)keys(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride r)key(Yau r) ->w2n keys<=w2n stop ->YaS t stop q ->YdaC t q ->YdaF t stop q key.
Proof.
intros a q(Foot&End&_)Grow((Base&Width&Str&Min&Ak&An&Ao&Roof&pos&next&live&slots&Lay&Rest) &Shape)Fresh.
right;split;[exact Fresh|];split.
- intros addr Word;destruct(Foot addr Word)as(B&H);split;[lia|exact H].
- split;[change(w2n key+Yau r<=w2n stop);lia|].
exact(YblW t(Yq q)keys nodes order pos(Yau q)(table_stride q)(Yc5(table_arrays_at q))key Lay Foot End).
Qed.
End Qaix.
Module Qaiy.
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
Import Qae Qh5 Qaa Qad QN QT Qa6 Qao Qbb Qgn Qab QCM.
Import Parameters.
Import Qwo Qa8.
Import alignment.
Import Qau QXJ Qg7 Qwo QFD QcN QHg QtM Q2z Q1H QwJ Qaiw Qaix QrE.
Theorem YdaH {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yau r in YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdBO tab(array_order a)(Yc5 a)key hp size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaS t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaS t stop(relocated_row r hp nodes order) /\YdaF t stop(relocated_row r hp nodes order)key.
Proof.
intros a tab size(Ready&Shape)Heap Al Lim Relative M T K V Run.
pose proof Ready as(_&_&_&_&_&_&_&End0&pos0&z&ls&free&Lay0&_).
destruct(YdBP s tab hp(array_keys a)(array_nodes a)(array_order a)pos0(Yc5 a)key size(Qau.table_stride r)Lay0 End0 Al Relative)as(Sep&Q).
assert(KeyFit:w2n key+size<=dimword 64)by(destruct Q as(_&Bound&_);pose proof(w2n_lt hp);lia).
destruct Shape as[Empty|(pos&frontier&live&tag&slots&root&Pos&Row)].
{ left;exact(proj2(Yd4h s t hp r value ret Ready Empty M T V Run)). }
set(cap:=Yc5 a).
destruct(classical_dec(slots=[] /\w2n frontier=cap))as[(-> &Full)|Spare].
- destruct(YdaE s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run)as[Same|(ns&ord&stop&Ptr&Align&Grown&Fresh)].
+left;exact Same.
+destruct(YpY s t hp ret M Heap Al Lim Run)as(_&h&H&_&Span).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
right;exists ns,ord,stop;split;[exact Ptr|split;[exact Align|split;[exact Grown|]]].
exact(YdaG t stop r hp ns ord key Q(proj1 Span)Grown Fresh).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd5D frontier slots cap).
{ intro E;subst slots;assert(Ne:w2n frontier<>cap)by tauto.
unfold Yuk in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
unfold cap,Yc5 in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct(Yd5K s t r pos frontier live tag slots root value key ret Base An Pos Row Room Sep KeyFit M T V K Width Run)as[Old|(p&d&New)].
+split;[exact(conj Base(conj Width(conj Step(Yd4U t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yo;[lia|change(dimword 64)with 18446744073709551616;lia]).
split;[exact(conj Base(conj Width(conj Step(Yd4U t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
Qed.
End Qaiy.
Module Qaiz.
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
Import Qh5 Qaa Qad QN QT Qa6 Qao Qbb Qgn Qzu Qab QCM.
Import Parameters.
Import Qgm Qwo Qa8.
Import alignment.
Import Qau Qgm QXJ Qg7 Qwo QMT Q4d Q38 QQS Q5W Qzu QaCC Qna Qm0 QaCX Qaa6 QaE4 Qg9.
Theorem YdaI {F}(s t:state 64 F)r pos frontier live tag root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yq r in let size:=Yau r in let ord:=array_order a in let cap:=Yc5 a in let ni:=(frontier+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>Qm0.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Ysf s r pos frontier live tag[]root ->w2n frontier+2<=cap ->live n ->insertion_parent live tag(Yl2 s ns)root d p n ->w2n d<w2n(tag n) ->YDH s ns bits live tag stored n witness d side ->Yc6 s key d=Some side -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->YRB tab(array_keys a)ns ord cap(table_stride r)key size ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->Ysf t r(pos+n2w 1)%w((ni+n2w 1)%w)(YkS live ni frontier)(Ymb tag ni frontier d bits)[](YqN p ni root).
Proof.
intros a ns tab size ord cap ni bits stored Low Al Pos(Lay&Head&Pool&Bal&Nx&Bound&Journal&Part&Prefix)Spare Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run.
change(0<w2n frontier<=cap)in Nx.
pose proof Lay as((_&NR&OR) &_);change(w2n Yy)with 2952790016 in OR;change(w2n ord+(cap+1)*8<=2952790016)in OR.
assert(Small:cap+3<dimword 64)by(change(dimword 64)with 18446744073709551616;lia).
assert(NI:w2n ni=w2n frontier+1)by(unfold ni;rewrite Yo by lia;reflexivity).
assert(Next:w2n(ni+n2w 1)%w=w2n frontier+2)by(rewrite Yo by lia;lia).
assert(E:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);unfold Yuk in Bal;rewrite E in Bal;change(w2n frontier=2*w2n pos+0)in Bal.
assert(Room:w2n pos<cap)by lia.
assert(FNZ:frontier<>n2w 0)by(intro Eq;rewrite Eq in Nx;change(0<0<=cap)in Nx;lia).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j J Eq;pose proof(Bound _ J)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
assert(Fresh:~live ni)by(intro J;pose proof(Bound _ J);lia).
assert(Free:~live frontier)by(intro J;pose proof(Bound _ J);lia).
assert(Bn:w2n n<=cap)by(pose proof(Bound _ Sub);lia).
assert(Bp:w2n p<=cap)by(destruct Par as[(-> &_)|(J&_)];[apply N.le_0_l|pose proof(Bound _ J);lia]).
assert(Pair:w2n frontier+1<=cap)by lia.
destruct(Ybcg s t tab(array_keys a)ns ord pos size(table_stride r)cap frontier n p d value ret(conj Lay Head)Pair Room Bn Bp M T D V N P Run)as(Lt&Ht).
pose proof(Yd0j s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag value ret Lay Journal Head Pair Room FNZ Fresh Free Sub Par Strict M T D V N P Run)as Jt.
destruct(Ybld s t tab(array_keys a)ns ord pos size(table_stride r)cap root frontier n p d live tag key witness side value ret Lay(proj1 Journal)Head Pair Room FNZ NZ Fresh Free Sub Par Strict Facts Query Earlier Apart Fit Key M T D V N P Run)as(_&Pt&St).
assert(C:w2n(pos+n2w 1)%w=w2n pos+1)by(rewrite Yo by lia;reflexivity).
split;[exact Lt|split;[exact Ht|split;[exact(YcU3 t tab ns(ni+n2w 1)%w cap(table_stride r)_ Ht)|split]]].
- unfold Yuk;rewrite C,Next;replace(w2n pos+1=?0)with false by(symmetry;apply N.eqb_neq;lia);cbn[length];lia.
- split;[change(0<w2n(ni+n2w 1)%w<=cap);lia|split;[|exact(conj Jt(conj Pt St))]].
intros j[J|[->| ->]];[pose proof(Bound _ J);lia|lia|lia].
Qed.
End Qaiz.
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
Import QT QU QN QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh5 QN QT Qa6 Qao Qbb Qgn Qzu Qab QCM.
Import Parameters.
Import Qa8.
Import alignment.
Import Qau QXJ Qg7 QMT Q4d Q38 QQS Q5W Qzu QaCC QgJ Qna Qm0 QabR Qaiz Qg9 Q1H.
Definition YdaJ(r:table_instance)(slots:list(word 64))(key:word 64):=let a:=table_arrays_at r in match slots with| []=>YRB(Yq r)(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride r)key(Yau r) |_::_=>YAZ(Yq r)(array_order a)(Yc5 a)key(Yau r)end.
Theorem YdaK {F}(s t:state 64 F)r pos frontier live tag slots root n p d value key witness side ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yq r in let size:=Yau r in let ord:=array_order a in let cap:=Yc5 a in let i:=Yd5A frontier slots in let ni:=Yd5B frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>Qm0.slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Ysf s r pos frontier live tag slots root ->Yd5D frontier slots cap ->live n ->insertion_parent live tag(Yl2 s ns)root d p n ->w2n d<w2n(tag n) ->YDH s ns bits live tag stored n witness d side ->Yc6 s key d=Some side -> (forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored witness)q) ->YdaJ r slots key ->w2n key+size<=dimword 64 ->Ya s(strlit "key")key ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjI,s)=(Some(panSem.Return ret),t) ->Ysf t r(pos+n2w 1)%w(Yd5C frontier slots)(YkS live ni i)(Ymb tag ni i d bits)(tl(tl slots))(YqN p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run.
destruct slots as[|idx tail].
- exact(YdaI s t r pos frontier live tag root n p d value key witness side ret Low Al Pos Row(Room eq_refl)Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
- exact(Yd59 s t r pos frontier live tag idx tail root n p d value key witness side ret Low Al Pos Row Sub Path Cut Facts Query Earlier Apart Fit Key M T D V N P Run).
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
Import alignment.
Import Parameters.
Import QT QU QN Qax QQ Qil Qh5 Qa1 QsX Qa6 Qbe Qao Qbb Qgn Qzu QeM QaL QdL Q6M QQS Q5W Q4d Q38 QaBe Q8y Qna QaBb QAh Qab QaCC QaBi Qm0 Q1H QMT QFD Qau Qa8 QOe QQx QaCB QU9 Qsz QxY Q7U Q2r Qd4 Qaj0 Q2z QabT.
Open Scope N_scope.
Local Opaque evaluate Yi.
Theorem YdaL {F}(s t:state 64 F)r pos frontier live tag slots root d value key side leaf ret:let a:=table_arrays_at r in let ns:=array_nodes a in let tab:=Yq r in let size:=Yau r in let ord:=array_order a in let cap:=Yc5 a in let i:=Yd5A frontier slots in let ni:=Yd5B frontier slots in let bits:=(n2w size*n2w 8)%w in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in sourceBase<=w2n tab ->aligned 3 ns ->0<w2n pos ->Ysf s r pos frontier live tag slots root ->Yd5D frontier slots cap ->YdaJ r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->Yc6 s key d=Some side ->Yc6 s(stored leaf)d=Some(negb side) ->(forall q,w2n q<w2n d ->Yc6 s key q=Yc6 s(stored leaf)q) ->lookup_path(YuK s ns key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE2 YjI,s)=(Some(panSem.Return ret),t) ->exists p,Ysf t r(pos+n2w 1)%w(Yd5C frontier slots)(YkS live ni i)(Ymb tag ni i d bits)(tl(tl slots))(YqN p ni root).
Proof.
intros a ns tab size ord cap i ni bits stored Low Al Pos Row Room Above SR M T D V Key Cut Leaf Query Opp Earlier Path Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
change(YLZ s ns live tag stored(n2w(size*8)))in Parts;change(YRb s ns live tag stored(n2w(size*8)))in Prefix;rewrite<-word_mul_n2w in Parts,Prefix;fold bits in Parts,Prefix.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
assert(NZ:forall j,live j ->j<>n2w 0)by(intros j L Eq;specialize(Before j L);rewrite Eq in Before;change(0<0<w2n frontier)in Before;lia).
destruct(Ybat s t YjI ns root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(Ydt s tab 40 ns T ND NV)(Ydt s tab 56 root T RD RV)Run)as(u&fin& (n&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(Ku:Ya u(strlit "key")key)by(unfold Ya;rewrite(Loc(strlit "key")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact Key).
assert(Facts:YDH s ns bits live tag stored n leaf d side).
{ split;[exact Located|split;[exact Leaf|split;[exact Parts|split;[exact Prefix|]]]].
intros x X Desc;rewrite(Prefix n x leaf L X Leaf Desc Located d Strict);exact Opp. }
assert(Ru:Ysf u r pos frontier live tag slots root).
{ apply(YKY s u);[exact(f_equal(@memory 64 F)Fr)|exact(f_equal(@memaddrs 64 F)Fr)|exact(f_equal(@be 64 F)Fr)|exact Row]. }
assert(Fu:YDH u ns bits live tag stored n leaf d side)by(change(YDH(Yj u)ns bits live tag stored n leaf d side);rewrite Fr;exact Facts).
assert(Ju:insertion_parent live tag(Yl2 u ns)root d p n)by(change(insertion_parent live tag(Yl2(Yj u)ns)root d p n);rewrite Fr;exact Par).
assert(Qu:Yc6 u key d=Some side)by(change(Yc6(Yj u)key d=Some side);rewrite Fr;exact Query).
assert(Eu:forall q,w2n q<w2n d ->Yc6 u key q=Yc6 u(stored leaf)q)by(change(forall q,w2n q<w2n d ->Yc6(Yj u)key q=Yc6(Yj u)(stored leaf)q);rewrite Fr;exact Earlier).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
pose proof(YdaK u fin r pos frontier live tag slots root n p d value key leaf side ret Low Al Pos Ru Room L Ju Strict Fu Qu Eu Above SR Ku Mu Tu Du Vu I P Tail)as Post.
exists p;apply(YKY fin t);[exact(eq_sym(f_equal(@memory 64 F)Final))|exact(eq_sym(f_equal(@memaddrs 64 F)Final))|exact(eq_sym(f_equal(@be 64 F)Final))|exact Post].
Qed.
Theorem YdaM {F}(s t:state 64 F)r pos frontier live tag slots root value key leaf ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yq r in let size:=Yau r in let order:=array_order a in let cap:=Yc5 a in let stored:=fun j=>slot_address(array_keys a)j(table_stride r)in let bits:=(n2w size*n2w 8)%w in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Ysf s r pos frontier live tag slots root ->Yd5D frontier slots cap ->YdaJ r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->Ylj size ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yo7=Some(ValWord(stored leaf)) ->lookup_path(YuK s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YqM,s)=(Some(panSem.Return ret),t) ->Yd5H t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap stored bits Low Al Pos Row Room Above SR M T V Key Len Width Leaf Live Tag A Path Run.
destruct(Ybbo s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- left;lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
assert(Ru:Ysf pre r pos frontier live tag slots root)by(exact(YKY s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Iu:Ya pre(strlit "leaf")leaf)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf).
assert(Vu:eval pre(Var Local(strlit "value"))=Some(Val value))by(unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
pose proof(proj1(Yd5G pre fin r pos frontier live tag slots root leaf value ret Ru Live ltac:(rewrite<-word_mul_n2w;exact Tag)Tu Iu Vu Up))as Post.
apply(YKY fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
- right;lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
assert(Ru:Ysf pre r pos frontier live tag slots root)by(exact(YKY s pre _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Row)).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[[->|[->|[->| ->]]]| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaT.
destruct(YdaL pre fin r pos frontier live tag slots root d value key side leaf ret Low Al Pos Ru Room Above SR M Tu Du Vu Ku Cut Tag Side Opp Earlier Path New)as(p&Post).
exists p,d;apply(YKY fin t);[exact(f_equal(@memory 64 F)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)|exact Post].
Qed.
Theorem YdaN {F}(s t:state 64 F)r pos frontier live tag slots root value key ret:let a:=table_arrays_at r in let nodes:=array_nodes a in let tab:=Yq r in let size:=Yau r in let order:=array_order a in let cap:=Yc5 a in let keys:=array_keys a in let stride:=table_stride r in let stored:=fun j=>slot_address keys j stride in sourceBase<=w2n tab ->aligned 3 nodes ->0<w2n pos ->Ysf s r pos frontier live tag slots root ->Yd5D frontier slots cap ->YdaJ r slots key ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ylj size ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yd5H t r pos frontier live tag slots root.
Proof.
intros a nodes tab size order cap keys stride stored Low Al Pos Row Room Above SR M T V K Width Run.
pose proof Row as(Lay&Head&Pool&Bal&Nx&Before& (Index&_) &Parts&Prefix).
pose proof Index as(R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye3 0)=Some len)in Read;rewrite(Ydt _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye3 8)=Some str)in ReadS.
rewrite(Ydt _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybc _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Ybbw entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbXq entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n frontier)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(YzD entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yao lookup_end tab 32 keys)by(change(Yao(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye3 32)=Some keyptr)in KR;rewrite(Ydt _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmV YqE panLang.Skip)YqM,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmV=Some(ValWord(n2w 0))).
{ cbn[YmV eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yo7=Some(ValWord(stored leaf))).
{ unfold Yo7,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
apply(Yd5J last);[reflexivity|].
apply(YdaM st0 last r pos frontier live tag slots root value key leaf ret).
- exact Low.
- exact Al.
- exact Pos.
- apply(YKY s st0);[exact(f_equal(@memory 64 F)F0)|exact(f_equal(@memaddrs 64 F)F0)|exact(f_equal(@be 64 F)F0)|exact Row].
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
- change(lookup_path(YuK(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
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
Import Qae Qh5 Qaa Qad QN QT Qa6 Qao Qbb Qgn Qab QCM.
Import Parameters.
Import Qwo Qa8.
Import alignment.
Import Qau QaK QXJ Qg7 Qwo QFD QcN QtM Q1H QoK Qaiw Qaj1.
Theorem YdaO {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yau r in Ybi s hp r ->YdaC s r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpV tab hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) -> (YaS t hp r/\YdaC t r) \/exists nodes order stop,Yn t stop/\aligned 3 stop/\ YaS t stop(relocated_row r hp nodes order) /\YdaC t(relocated_row r hp nodes order).
Proof.
intros a tab size Ready(pos&frontier&live&tag&root&Pos&Row)Heap Al Lim Q M T K V Run.
set(cap:=Yc5 a).
destruct(classical_dec(w2n frontier=cap))as[Full|Spare].
- exact(YdaD s t hp r pos frontier live tag root key value ret Ready Pos Row Full Heap Al Lim Q M T K V Run).
- left;pose proof Row as(Lay&Head&Pool&Bal&Nx&Rest);change(0<w2n frontier<=cap)in Nx.
assert(Room:Yd5D frontier[]cap).
{ intros _;unfold Yuk in Bal;assert(Z:(w2n pos=?0)=false)by(apply N.eqb_neq;lia);rewrite Z in Bal;change(w2n frontier=2*w2n pos+0)in Bal;unfold cap,Yc5 in*;lia. }
destruct Ready as(Base&Width&Step&Min&Ak&An&Ao&End&Rep).
destruct Q as(_&KeyBound&SeparatedRanges).
destruct(YdaN s t r pos frontier live tag[]root value key ret Base An Pos Row Room SeparatedRanges ltac:(pose proof(w2n_lt hp);lia)M T V K Width Run)as[Old|(p&d&New)].
+split.
*split;[exact(conj Base(conj Width(conj Step(Yd4U t r hp _ _ _ _ _ _ Min Ak An Ao End Pos Old))))|right;do 6 eexists;exact(conj Pos Old)].
*do 5 eexists;exact(conj Pos Old).
+pose proof Lay as((_&_&Limit) &_&_&Bound&_);change(w2n Yy)with 2952790016 in Limit.
assert(P:0<w2n(pos+n2w 1)%w)by(rewrite Yo;[lia|change(dimword 64)with 18446744073709551616;lia]).
split.
*split;[exact(conj Base(conj Width(conj Step(Yd4U t r hp _ _ _ _ _ _ Min Ak An Ao End P New))))|right;do 6 eexists;exact(conj P New)].
*do 5 eexists;exact(conj P New).
Qed.
Theorem YdaP {F}(s t:state 64 F)hp r key value ret:let a:=table_arrays_at r in let tab:=Yq r in let size:=Yau r in Ybi s hp r ->YdaC s r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YpV tab hp(array_keys a)(array_nodes a)(array_order a)(Yc5 a)(table_stride r)key size ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YaS t hp r \/exists nodes order stop,Yn t stop/\aligned 3 stop/\YaS t stop(relocated_row r hp nodes order).
Proof.
intros a tab size Ready Fresh Ptr Align Limit Region Map T K V Run.
destruct(YdaO s t hp r key value ret Ready Fresh Ptr Align Limit Region Map T K V Run)as[(Same&_)|(nodes&order&stop&Next&Aligned&Grown&_)].
- left;exact Same.
- right;exists nodes,order,stop;exact(conj Next(conj Aligned Grown)).
Qed.
End Qaj2.
Module Qaj3.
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
Import QU QQ QZ Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal QcN.
Import Qab QLu QaM QIL Qad Qg7 QaC QaT Qau Qat QaK Qa8 QtM Qadp Qlc QL5 QDS QrE QsM.
Theorem YdaQ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(post:word 64->table_instance->Prop):let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> ( (YaS t hp r/\forall stop,w2n hp<=w2n stop ->post stop r) \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaS t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ post stop target/\Yq target=Yq r/\Yau target=Yau r/\YaS t stop target/\ Yam t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Cases M T K V Run.
pose proof(proj1 R)as Ready.
pose proof(Yla s t hp r key value ret Ready H Limit M T K V Run)as Keep.
destruct(YpY s t hp ret M H Al Limit Run)as(Keys&stop&Ptr&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Keys(strlit "bs")ltac:(cbn;auto))as Bg;pose proof(Keys(strlit "ts")ltac:(cbn;auto))as Tg.
destruct Cases as[(Same&SamePost)|(ns&ord&stop2&Hp2&_&Grown&Post)].
- pose proof(Yrw t hp stop r(proj1 Span)Same)as New.
exists stop,r;split;[exact Ptr|split;[exact Span|split;[exact(SamePost stop(proj1 Span))|split;[reflexivity|split;[reflexivity|split;[exact New|]]]]]].
exact(YdEQ s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop Tables Member Field H Ptr Ast Span Ready(proj1 New)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
- unfold Yn in Hp2,Ptr;rewrite Ptr in Hp2;injection Hp2 as<-.
exists stop,(relocated_row r hp ns ord);split;[exact Ptr|split;[exact Span|split;[exact Post|split;[reflexivity|split;[reflexivity|split;[exact Grown|]]]]]].
exact(YdEV s t bs pl rows n bo arr tx log builder msg fence first o row r hp stop ns ord Tables Member Field H Ptr Ast Span Ready(proj1 Grown)Dom Byte Bg Tg(fun b n a Bound=>Keep b n a(proj1 Bound)(proj1(proj2 Bound))(proj2(proj2 Bound)))).
Qed.
Theorem YdaR {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret(post:word 64->table_instance->Prop):let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy -> (forall stop,w2n hp<=w2n stop ->post stop r) -> (YaS t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaS t stop(relocated_row r hp ns ord) /\post stop(relocated_row r hp ns ord)) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ post stop target/\Yq target=Yq r/\Yau target=Yau r/\YaS t stop target/\ Yam t bs pl rows n bo arr tx log builder msg fence first/\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field Ready Ptr Align Limit Keep Cases Map T K V Run.
apply(YdaQ s t bs pl rows n bo arr tx log builder msg fence first o row r hp key value ret post Tables Member Field Ready Ptr Align Limit);try assumption.
destruct Cases as[Same|Grown].
- left;exact(conj Same Keep).
- right;exact Grown.
Qed.
End Qaj3.
Module Qaj4.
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
Import QU QQ QZ Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QLu QaM QIL Qad Qg7 QaC QaT Qau Qat QaK Qa8 QtM Qadp Qad7 QwJ Qaiy Qaix Qaj2 Qaj3 QcN.
Definition Y96 hp r key:=let a:=table_arrays_at r in YdBO(Yq r)(array_order a)(Yc5 a)key hp(Yau r).
Definition YdaS {F}(first:bool)(s:state 64 F)hp r key:=if first then Y96 hp r key else YdaF s hp r key.
Definition YdaT {F}(first:bool)(t:state 64 F)stop target key:=if first then YdaF t stop target key else True.
Theorem YdaU {F}(first:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence firstmsg in Yam s bs pl rows n bo arr tx log builder msg fence firstmsg ->List.In row(owner_rows o) ->Yl s(owner_record o bs tx msg)(record_offset row)=Word(Yq r) ->YaS s hp r ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->YdaS first s hp r key ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->exists stop target,Yn t stop/\ w2n hp<=w2n stop<=w2n Yy/\ YdaT first t stop target key/\Yq target=Yq r/\Yau target=Yau r/\YaS t stop target/\ Yam t bs pl rows n bo arr tx log builder msg fence firstmsg/\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros owns Tables Member Field R H Al Limit Rel M T K V Run.
apply(YdaR s t bs pl rows n bo arr tx log builder msg fence firstmsg o row r hp key value ret(fun stop target=>YdaT first t stop target key)Tables Member Field R H Al Limit);try assumption.
- intros stop Grow;destruct first;[left;destruct Rel as[Small|(After&Align&Top)];[now left|right;repeat split;try assumption;lia]|exact Logic.I].
- destruct first.
+exact(YdaH s t hp r key(Word value)ret R H Al Limit Rel M T K V Run).
+assert(Cases:YaS t hp r \/exists ns ord stop,Yn t stop/\aligned 3 stop/\YaS t stop(relocated_row r hp ns ord)).
{ destruct Rel as[Pos|(Fresh&Q)].
- exact(YdBQ s t hp r key(Word value)ret R H Al Limit Pos M T K V Run).
- exact(YdaP s t hp r key(Word value)ret(proj1 R)Fresh H Al Limit Q M T K V Run). }
destruct Cases as[Same|(ns&ord&stop&Hp&Ast&Done)];[now left|right;exists ns,ord,stop;exact(conj Hp(conj Ast(conj Done Logic.I)))].
Qed.
End Qaj4.
Module Qaj5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qbl QZ QT QU Qaa QaL QQ Qab QaK Qat Qau QaT Qae QbC Qa0 QcN.
Open Scope N_scope.
Import Qlc Qcy QsM Qbi QrE Qfk.
Import Qg2.
Lemma YdaV {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->YcO s bs ->Yn s hp ->Ybi s hp r ->Yav owns r ->(forall q,YaS s hp q ->Yao s bs 72(Yq q) ->Yav(YV q)r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcO t bs.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Yla s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YpY s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L&N&End).
rewrite(W bs 80 _ L N End(proj1(YfK _ _)Outside bs 80 O));[exact Cell|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(Yrw t hp stop q(proj1 Span)).
apply(YeU s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcI s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfK _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YdaW {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->YcO s bs ->List.In row tx_rows ->Yl s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YcO t bs.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(YdaV s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yl s bs 72=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq(old++pre))(map Yq(post++warm))(Yq r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End Qaj5.
Module Q3Y.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeF QZ QT QU QQ QgT Qab QaK Qau QaT QbC Qa0.
Open Scope N_scope.
Import Qg2 Qaj5.
Theorem Y9j {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->YcO s bs ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->YcO t bs.
Proof.
intros G C Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t(record_offset row)name tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(Yoa fin t _ Exit).
exact(YdaW en fin bs pl rows n bo arr tx log builder msg fence first row _ key(n2w 1)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Yoa s en _ Entry C)Member SlotE Me T K V Body).
Qed.
End Q3Y.
Module QRg.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC Qbl QZ QT QU Qaa QaL QQ Qab QaK Qat Qau QaT Qae QbC Qa0 QcN.
Open Scope N_scope.
Import Qlc Qcy QsM Qaj4 Qbi QrE Qfk.
Definition YZR {F}(s:state 64 F)bs addr:=exists hp item,Yn s hp/\Yao s bs 72(Yq item) /\YaS s hp item/\Yau item=20/\Y96 hp item addr.
Lemma YE0 {F}(s t:state 64 F)bs addr:Yj t=Yj s ->YZR s bs addr ->YZR t bs addr.
Proof.
intros E(hp&item&H&S&Row&Size&Key);exists hp,item;split;[change(Yn(Yj t)hp);now rewrite E|].
split;[change(Yao(Yj t)bs 72(Yq item));now rewrite E|exact(conj(YiL s t _ _ E Row)(conj Size Key))].
Qed.
Lemma YdaX hp stop r key:w2n hp<=w2n stop ->Y96 hp r key ->Y96 stop r key.
Proof. intros G[Below|(Above&A&End)];[now left|right;repeat split;try assumption;lia]. Qed.
Lemma YdaY {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->YZR s bs addr ->Yn s hp ->Ybi s hp r ->Yav owns r ->(forall q,YaS s hp q ->Yao s bs 72(Yq q) ->Yav(YV q)r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YZR t bs addr.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size&Pos)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Yla s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YpY s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*].
assert(O:owns bs 80)by(left;left;left;auto).
destruct(Bounds bs 80 O)as(L&N&End).
rewrite(W bs 80 _ L N End(proj1(YfK _ _)Outside bs 80 O));[exact Cell|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(conj Size(YdaX hp stop q addr(proj1 Span)Pos))];apply(Yrw t hp stop q(proj1 Span)).
apply(YeU s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcI s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfK _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem YdaZ {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first addr row tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->YZR s bs addr ->List.In row tx_rows ->Yl s tx(record_offset row)=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->YZR t bs addr.
Proof.
intros Tables Idx Member Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&r&post&Ef& ((_&Cell) &_));rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(YdaY s t bs pl rows n bo arr tx log builder msg fence first addr hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block Mem)as(p&actual&z&Eo& ((_&Cell) &_)).
assert(In:List.In actual old)by(rewrite Eo;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yl s bs 72=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=(old++pre)++r::(post++warm))by(rewrite Ef;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq(old++pre))(map Yq(post++warm))(Yq r)ND).
apply in_or_app;left;rewrite Same;apply in_map;apply in_or_app;auto.
Qed.
End QRg.
Module Q1u.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QeF Qbl QZ QT QU QQ QgT Qab QaK Qau QaT Qae QbC Qa0 QcN.
Open Scope N_scope.
Import QqS QRg Qg7 QZt.
Theorem Ydaa {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->YZR s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Pos)M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YpW s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en bs 72=Word(Yq item))by(change(Yl(Yj en)bs 72=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YdEp en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaJ item hp key(n2w 1)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiL s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
eapply Ycs;[exact Exit|exact Rt].
Qed.
Theorem Ydab {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->YZR s bs key ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->YZR t bs key.
Proof.
intros G C Member M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t(record_offset row)name tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(SlotE:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(YE0 fin t _ _ Exit).
exact(YdaZ en fin bs pl rows n bo arr tx log builder msg fence first key row _ key(n2w 1)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(YE0 s en _ _ Entry C)Member SlotE Me T K V Body).
Qed.
End Q1u.
Module Qaj6.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QaL QU Qat QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QgT QaK Qg7 Qau Qa8 QcN QaC Qaj4 Qaix QFD.
Lemma Ydac {F}(s t:state 64 F)hp r key:Yj t=Yj s ->YdaF s hp r key ->YdaF t hp r key.
Proof.
intros E[Rel|((pos&frontier&live&tag&root&Pos&Row) &Q)];[now left|right;split;[|exact Q]].
exists pos,frontier,live,tag,root;split;[exact Pos|exact(YKY s t _ _ _ _ _ _ _(f_equal(@memory 64 F)E)(f_equal(@memaddrs 64 F)E)(f_equal(@be 64 F)E)Row)].
Qed.
Theorem Ydad {F}(initial:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key item hp:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let owns:=YS bs pl rows n bo arr tx log builder fence first in R s ->List.In row tx_rows ->Yao s tx(record_offset row)(Yq item) ->Yn s hp ->YaS s hp item ->YdaS initial s hp item key ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->R t/\ (exists stop target,Yn t stop/\w2n hp<=w2n stop<=w2n Yy/\YdaT initial t stop target key/\Yq target=Yq item/\Yau target=Yau item/\YaS t stop target) /\ forall base bytes addr,owns base bytes ->YC base bytes addr ->memory t addr=memory s addr.
Proof.
intros R owns Tables Member Slot Ptr Row Rel M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en tx(record_offset row)=Word(Yq item))by(change(Yl(Yj en)tx(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Pos:YdaS initial en hp item key)by(destruct initial;[exact Rel|exact(Ydac s en _ _ _ Entry Rel)]).
destruct(YdaU initial en fin bs pl rows n bo arr tx log builder msg fence first transaction_fields row item hp key(n2w 1)ret(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiL s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Post&Addr&Size&Done&Tables' &Keep).
split;[eapply Ycs;[exact Exit|exact Tables']|].
split;[exists stop,target;split;[change(Yn(Yj t)stop);rewrite Exit;exact Hp|split;[exact Span|split;[destruct initial;[exact(Ydac fin t _ _ _ Exit Post)|exact Logic.I]|exact(conj Addr(conj Size(YiL fin t stop target Exit Done)))]]]|].
intros base bytes addr O C;change(memory(Yj t)addr=memory(Yj s)addr);rewrite Exit,<-Entry;exact(Keep base bytes addr O C).
Qed.
End Qaj6.
Module QR0.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau Qa8 QcN Q8z QtD Qxx QTC Qaj6 Qaj4.
Definition Ydae {F}(first:bool)(s:state 64 F)tx key:=exists hp item,Yn s hp/\Yao s tx 8(Yq item) /\YaS s hp item/\Yau item=20/\YdaS first s hp item key.
Lemma YLM {F}first(s t:state 64 F)tx key:Yj t=Yj s ->Ydae first s tx key ->Ydae first t tx key.
Proof.
intros E(hp&item&H&S&R&Size&Pos);exists hp,item;split;[change(Yn(Yj t)hp);now rewrite E|].
split;[change(Yao(Yj t)tx 8(Yq item));now rewrite E|].
split;[exact(YiL s t _ _ E R)|split;[exact Size|destruct first;[exact Pos|exact(Ydac s t _ _ _ E Pos)]]].
Qed.
Theorem Ydaf {F}(initial:bool)(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->Ydae initial s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->R t/\(if initial then Ydae false t tx key else Y1V t tx).
Proof.
intros R Tables(hp&item&H&Slot&Row&Width&Pos)M Key Run.
destruct(Ydad initial s t bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" key item hp Tables(or_introl eq_refl)Slot H Row Pos M Key Run)as(Rt& (stop&target&Hp&Span&Post&Addr&Sz&Done) &Keep).
split;[exact Rt|].
assert(SlotT:Yao t tx 8(Yq target)).
{
pose proof Tables as(h&old&fresh&warm&P&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Run));exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep tx 72 _ ltac:(left;right;auto));[exact Slot|].
unfold YC;rewrite Yo by(pose proof(w2n_lt h);lia);lia.
}
destruct initial;exists stop,target;[exact(conj Hp(conj SlotT(conj Done(conj(eq_trans Sz Width)Post))))|exact(conj Hp(conj SlotT(conj Done(eq_trans Sz Width))))].
Qed.
End QR0.
Module QRm.
Import Qas.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Parameters.
Import QaC Qbl Qdi QbG Qbi QaK Qat Qau QaT Qae QbC Qa0 Qad.
Open Scope N_scope.
Lemma Y4M {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yam t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,old,fresh,warm;split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yjg _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x[L E];apply Keep;lia]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split;[|split;[exact Unique|intros b len O;specialize(Bounds b len O);lia]].
apply(Yly s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg[Low End].
destruct(proj1 Gr r I)as((Base&Width&Wide&Rep) &Sep).
destruct(YcI s hp _ _ _ _ Rep Base Wide b len Seg)as(FloorB&Size&Limit).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbC;right;right;right;right;right;auto. }
specialize(Sep _ _ b len P Seg);unfold YU in Sep;change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia.
Qed.
End QRm.
Module QVo.
Import Base.
Import words.
Import panSem.
Import QaC QZ Qbh QaK QaT Qau Qae QbC Qa0 Qad.
Open Scope N_scope.
Theorem Yz4 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first spec tab:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->exists hp row,Yn s hp/\w2n hp<=w2n Yy/\Yq row=tab/\ YaV s tx spec row/\Ybi s hp row/\ Yav(YS bs pl rows n bo arr tx log builder fence first)row.
Proof.
intros Layout Member Field.
pose proof Layout as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&_&_&_&_&_&Tx&_&Group&_).
destruct(Ybq s tx tx_rows fresh spec Tx Member)as(pre&row&post&Rows&Binding).
pose proof Binding as((_&Actual) &_&_).
rewrite Field in Actual;injection Actual as Address.
assert(Found:List.In row((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Rows;apply in_elt).
exists hp,row;split;[exact Ptr|split;[exact Hi|split;[now symmetry|]]].
exact(conj Binding(proj1 Group row Found)).
Qed.
End QVo.
Module Qkh.
Import Base.
Import panSem.
Import QZ Qaj Qau QaT QcN Qae.
Definition Ygy {F}(s:state 64 F)tx spec:=exists hp row,Yn s hp/\ Yl s tx(record_offset spec)=Word(Yq row) /\YaS s hp row.
Lemma YCx {F}(s t:state 64 F)tx spec:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ygy s tx spec ->Ygy t tx spec.
Proof.
intros Data Domain Endian(hp&row&Hp&Field&Linked).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Glob.
exists hp,row;split;[unfold Yn;now rewrite Glob|].
split;[unfold Yl in*;now rewrite Mem|exact(Yij s t hp row Mem Domain Endian Linked)].
Qed.
End Qkh.
Module QP5.
Import Base.
Import words.
Import panSem.
Import QaC QZ Qlc Qaa Qcy Qbi QaK QVo Qat Qau QaT Qae Qkh Qa0 Qfk.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem YVN {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop base bytes:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->YS bs pl rows n bo arr tx log builder fence first base bytes ->w2n base+bytes<=w2n tx ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->(w2n a+8<=w2n base \/w2n base+bytes<=w2n a) ->memory t a=memory s a) -> (forall off,off+8<=72 ->Yl t tx off=Yl s tx off) /\ (forall spec,List.In spec tx_rows ->Ygy s tx spec ->Ygy t tx spec).
Proof.
intros Tables Ptr Stop Span Owned Before Domain Byte Keep.
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&_&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(RecordCell:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply Keep;[|right];rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split;[exact RecordCell|].
intros spec Member(cap&row&H&Slot&Linked).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Yz4 s bs pl rows n bo arr tx log builder msg fence first spec(Yq row)Tables Member Slot)as(h&actual&Hp&_&Address&_&Actual&Apart).
assert(Eq:actual=row)by(exact(Ya9 s h hp actual row Actual(proj1 Linked)Address)).
subst actual.
exists stop,row;split;[exact Stop|split;[rewrite RecordCell by(exact(transaction_field_fits spec Member));exact Slot|]].
apply(Yrw t hp stop row Span).
apply(YeU s t hp row Linked Domain Byte).
intros b len a Seg Cell.
destruct(proj1 Linked)as(Low&Width&Wide&Contents).
destruct(YcI s hp _ _ _ _ Contents Low Wide b len Seg)as(_&_&Top).
specialize(Apart base bytes b len Owned Seg).
unfold YU in Apart;unfold YC in Cell;apply Keep;lia.
Qed.
End QP5.
Module QdJ.
Import Base.
Import words.
Import panSem.
Import QZ Qau Qay QaT Qa0.
Open Scope N_scope.
Definition Yb8 {F}(s:state 64 F)tx:Prop:=forall spec tab,List.In spec tx_rows ->Yl s tx(record_offset spec)=Word tab ->w2n tx+72<=w2n tab.
Lemma Yih {F}(s t:state 64 F)tx:Yb8 s tx -> (forall spec,List.In spec tx_rows ->Yl t tx(record_offset spec)=Yl s tx(record_offset spec)) ->Yb8 t tx.
Proof.
intros Ordered Frame spec tab Member Field.
apply(Ordered spec tab Member);now rewrite<-(Frame spec Member).
Qed.
Lemma Ydag {F}(s:state 64 F)bs tx spec selected:Yb8 s tx ->List.In spec tx_rows ->w2n(YD bs)+64<=w2n tx ->Yl s tx(record_offset spec)=Word(Yq selected) ->Yau selected<=52 ->w2n(YD bs)+Yau selected+7<=w2n(Yq selected).
Proof.
intros Floor Member Before Field Width.
pose proof(Floor spec _ Member Field);lia.
Qed.
End QdJ.
Module Quh.
Import Base.
Import words.
Import panSem.
Import QaC QZ Qaa QP5 Qeh Qbi QaK Qau QaT Qae Qbs QdJ Qkh Qa0.
Open Scope N_scope.
Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Ysm {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:let R:=fun st=>Yam st bs pl rows n bo arr tx log builder msg fence first in R s ->Yb2 s bs tx ->Yb8 s tx -> (forall spec,List.In spec tx_rows ->Ygy s tx spec) ->table_heap_frame s t hp stop ->R t/\Yb2 t bs tx/\Yb8 t tx/\ (forall spec,List.In spec tx_rows ->Ygy t tx spec).
Proof.
intros R Layout Indexes Floor Links Frame.
split;[exact(YJu s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Frame)|].
destruct Frame as[Ptr Next Align Span Block Tx Domain Byte Keep].
pose proof Layout as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
split.
- refine(Yda3 s t bs pl rows n bo arr tx log builder msg fence first hp stop Layout Indexes Ptr Next(proj1 Span)Domain Byte _ _ _).
+unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+intros base off q _ _ Q _ b len a Seg[Lo End].
destruct(proj1 Q)as(Min&Width&Wide&Contents).
destruct(YcI s hp _ _ _ _ Contents Min Wide b len Seg)as(_&_&Top).
apply Keep;lia.
- assert(Own:YS bs pl rows n bo arr tx log builder fence first bs 80).
{ left;left;left;split;reflexivity. }
destruct(YVN s t bs pl rows n bo arr tx log builder msg fence first hp stop bs 80 Layout Ptr Next(proj1 Span)Own BsTx Domain Byte(fun a Lo _=>Keep a Lo))as(Cells&Rows).
split.
+apply(Yih s t tx Floor);intros spec Member;exact(Cells _(transaction_field_fits spec Member)).
+intros spec Member;exact(Rows spec Member(Links spec Member)).
Qed.
End Quh.
Module Q5M.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbc QT QU Qav Qd2 QdC Qaj Qaf Qaq QacV QJ QN.
Local Definition move_site(p:prog 64):bool:=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "move_ether")|_=>false end.
Local Definition Ydah:=Eval vm_compute in call_closure 5000[](Qd2.callees prologue).
Local Definition Ydai f:=existsb(fun k=>bool_decide(f=k))Ydah.
Local Example prologue_before_move_checked:forallb(YaF move_site Ydai)(functions guestAst)=true/\ reached_prefix_check move_site Ydai(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem Ydaj {F}(en caller:state 64 F)site args:code en=Yi ->reached prologue en site caller ->YN site(strlit "move_ether")args ->Yx caller=Yx en.
Proof.
intros Code Visit Called.
assert(Mark:move_site site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
destruct prologue_before_move_checked as(Closed&Prefix).
refine(reached_prefix_sound move_site Ydai(arithmetic_read_only(arithmetic_reader 3))(arithmetic_reader 3)prologue en(fun s=>Yx s=Yx en) (fun s t Same Prior=>eq_trans Same Prior)_ _ Closed prologue Prefix en site caller Code(reached_root _ _)eq_refl Visit Mark).
- intros p Pure u outcome t At Prior Run Flow.
rewrite(YdD _(@Yb3 F 3)p Pure u t outcome(YJ _ _ Code _ _ At)Run);exact Prior.
- intros p f args0 Pure Called0 u body ls rt outcome t At Prior(vs&Args&Lookup&Tick)Run Flow.
pose proof(YJ _ _ Code _ _ At)as Cu;rewrite Cu in Lookup.
change(Yx t=Yx en).
rewrite(Yb3 3 f Pure vs body ls rt Lookup(set_locals ls(dec_clock u))t outcome Cu Run).
exact Prior.
Qed.
Definition transfer_arguments:list(exp 64):= [panLang.Load One(increment(strlit "msg")(n2w 16));panLang.Load One(increment(strlit "msg")(n2w 32));Var Local(strlit "v")].
Local Definition Ydak(xs:list(exp 64)):bool:=match xs with| [panLang.Load One(Op asm.Add[Var Local s;Const so]);panLang.Load One(Op asm.Add[Var Local t;Const to]);Var Local v] =>bool_decide(s=strlit "msg")&&bool_decide(so=n2w 16)&&bool_decide(t=strlit "msg")&&bool_decide(to=n2w 32)&&bool_decide(v=strlit "v") |_=>false end.
Local Definition Ydal(p:prog 64):bool:=match p with Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "move_ether")&&negb(Ydak xs) |_=>false end.
Local Example move_operands_checked:forallb(YaF Ydal Ydai)(functions guestAst)=true/\ excludes_site Ydal Ydai prologue=true.
Proof. vm_compute;split;reflexivity. Qed.
Theorem Ydam {F}(en s:state 64 F)site args:code en=Yi ->reached prologue en site s ->YN site(strlit "move_ether")args ->args=transfer_arguments.
Proof.
intros Code Visit Called.
pose proof(YaU _ _(proj1 move_operands_checked)_ _ _ _ Code(proj2 move_operands_checked)Visit)as Valid.
assert(Operands:Ydak args=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];cbn[Ydal]in Valid;rewrite(proj2(bool_decide_spec(strlit "move_ether"=strlit "move_ether"))eq_refl)in Valid;now apply Bool.negb_false_iff in Valid. }
unfold Ydak in Operands.
repeat match type of Operands with|context[match ?x with _=>_ end] =>first[is_var x;destruct x;try discriminate Operands|fail 1]end;try discriminate Operands.
cbn[Ydak]in Operands;repeat rewrite Bool.andb_true_iff in Operands.
destruct Operands as((((A&B)&C)&D)&E).
apply bool_decide_spec in A,B,C,D,E;subst;reflexivity.
Qed.
Import Qam Qbp QcC QbF Qa9t.
Local Definition Ydan:=match prologue with Seq _(Dec _ _ _ p)=>p|_=>panLang.Skip end.
Local Example prologue_message_shape:prologue=Seq panLang.Skip(Dec(strlit "msg")One(Ybb(strlit "ev")112)Ydan).
Proof. reflexivity. Qed.
Local Definition Ydao(p:prog 64):bool:=match p with Call _ f xs|DecCall _ _ f xs _=>bool_decide(f=strlit "move_ether")&&Ydak xs|_=>false end.
Local Definition Ydap(p:prog 64):bool:=match p with Seq a b=>Ydao a&&negb(Ydao b)|_=>false end.
Local Example prologue_move_parent_checked:forallb(Yrn Ydao(fun _=>false))(functions guestAst)=true/\ forallb(YaF(Yip Ydao Ydap)(fun _=>true))(functions guestAst)=true/\ excludes_site(Yip Ydao Ydap)(fun _=>true)Ydan=true/\ Ydao Ydan=false.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Example prologue_move_msg_checked:forallb(YaF Ydap Ydai)(functions guestAst)=true/\ scoped_slot(strlit "msg")Ydap Ydai Ydan=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Lemma Ydaq {F}(en s:state 64 F)site:code en=Yi ->reached Ydan en site s ->Ydao site=true ->exists p,reached Ydan en p s/\Ydap p=true.
Proof.
intros Code Visit Mark.
destruct prologue_move_parent_checked as(Decl&Parents&Root&Off).
destruct(Ygi Ydao Ydap(fun _=>false)Decl Parents Ydan en s site Code Root Off Visit Mark)as(p&u&Path&Edge& [Good|(f&args&ls&rt&Bad&_)]);[|discriminate Bad].
destruct p;try discriminate Good.
cbn[Ydap]in Good;apply andb_true_iff in Good as(Left&Right).
inversion Edge;subst.
- exists(Seq site p2);split;[exact Path|unfold Ydap;now rewrite Left,Right].
- rewrite Mark in Right;discriminate Right.
Qed.
Theorem Ydar {F}(en caller:state 64 F)site args msg:code en=Yi ->reached prologue en site caller ->YN site(strlit "move_ether")args ->eval en(Ybb(strlit "ev")112)=Some(ValWord msg) ->Ya caller(strlit "msg")msg.
Proof.
intros Code Visit Called Value.
pose proof(Ydam en caller site args Code Visit Called)as ->.
assert(Mark:move_site site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[->_];reflexivity. }
assert(Exact:Ydao site=true).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->];reflexivity. }
destruct prologue_before_move_checked as(Closed&_).
rewrite prologue_message_shape in Visit.
destruct(Ya5 _ _ _ _ Visit)as[(<- &_)|(q&middle&Edge&Within)];[discriminate Mark|].
destruct(seq_child_cases _ _ _ _ _ Edge)as[(-> & ->)|(-> &First)].
{ pose proof(YaU move_site Ydai Closed panLang.Skip en site caller Code eq_refl Within)as NotMove.
congruence. }
rewrite evaluate_eqn in First;injection First as<-.
destruct(Ya5 _ _ _ _ Within)as[(<- &_)|(p&entry&Bind&After)];[discriminate Mark|].
inversion Bind;subst.
match goal with Eq:eval en(Ybb _ _)=Some _|- _=>rewrite Value in Eq;injection Eq as<- end.
assert(Entry:code(set_var(strlit "msg")(ValWord msg)en)=Yi)by exact Code.
destruct(Ydaq _ caller site Entry After Exact)as(p0&AtParent&Parent).
unfold Ya.
rewrite(YbRC(strlit "msg")Ydap Ydai(proj1 prologue_move_msg_checked)Ydan(proj2 prologue_move_msg_checked)_ caller p0 Entry AtParent Parent).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End Q5M.
Module Qaj7.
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
Local Abbreviation Yp9:= (Yh guestFn_get_account).
Local Abbreviation optional_body:= (Yh guestFn_get_account_optional).
Local Example read_declarations:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yp9,One)) /\ FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(optional_body,One)).
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque Yi.
End Qaj7.
Module QEf.
Import Base.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QT Qaj QJ Qbi QaK Qae.
Open Scope N_scope.
Theorem Yzl {F}(en enter:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yx enter=Yx en ->memaddrs enter=memaddrs en ->be enter=be en ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yam enter bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte Tables.
assert(G:globals enter=globals en)by exact(f_equal snd Data).
assert(Mem:memory enter=memory en)by exact(f_equal fst Data).
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Hi&_).
refine(YXt en enter bs pl rows n bo arr tx log builder msg fence first hp hp Tables Ptr _ Al(conj(N.le_refl _)Hi)_ _ Domain Byte _).
- unfold Yn;now rewrite G.
- now rewrite G.
- now rewrite G.
- intros a _;now rewrite Mem.
Qed.
End QEf.
Module Qaj8.
Import Base.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qav Qbj QQ Qac Qaj Qaf Qaq QacV QJ QbD QY.
Section FramedPrefix.
Context {F:Type}(root:prog 64)(start:state 64 F)(P:state 64 F->Prop).
Hypothesis transfer:forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->P s ->P t.
Hypothesis mapped_start:mapped start.
Theorem Ydas mark allow leaf callee p s target t: (forall q,leaf q=true ->Yej root start P q) -> (forall q f args,callee f=true ->YN q f args ->YcR root start P q f args) ->forallb(YaF mark allow)(functions guestAst)=true ->reached_prefix_check mark allow leaf callee p=true ->reached root start p s ->P s ->reached p s target t ->mark target=true ->P t.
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
End Qaj8.
Module Q4k.
Import Base Classical.
Import words.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qbc QT Qav Qaj8 QQ Qd2 Qaj Qaf Qaq QacV QJ QbD QN.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Definition Ydat(p:prog 64):bool:=match p with DecCall k One f[Var Local addr]_=>bool_decide(k=strlit "r")&&bool_decide(f=strlit "get_account")&&bool_decide(addr=strlit "recipient") |_=>false end.
Definition Ydau(p:prog 64):bool:=match p with Call(Some(None,None))f[Var Local addr;Var Local account]=>bool_decide(f=strlit "modify_state_commit")&&bool_decide(addr=strlit "sender")&&bool_decide(account=strlit "s") |_=>false end.
Definition YY8(p:prog 64):bool:=Ydau p||Ydat p.
Definition Ydav(p:prog 64):bool:=match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb") |_=>false end.
Definition transfer_writer f:=bool_decide(f=strlit "get_account")||bool_decide(f=strlit "acct_copy")||bool_decide(f=strlit "modify_state_commit").
Local Definition Ydaw:=Eval vm_compute in call_closure 5000[](Qd2.callees move_body).
Local Definition Ydax f:=existsb(fun k=>bool_decide(k=f))Ydaw.
Local Definition Yday:=arithmetic_reader 10.
Local Definition Ydaz p:=arithmetic_read_only Yday p||Ydav p.
Local Definition Ydb0 f:=Yday f||transfer_writer f.
Local Example recipient_prefix_checked:forallb(YaF YY8 Ydax)(functions guestAst)=true/\ reached_prefix_check YY8 Ydax Ydaz Ydb0 move_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque arithmetic_reader arithmetic_read_only Yi evaluate.
Theorem Ydb1 {F}(en caller:state 64 F)site(R:state 64 F->Prop):mapped en ->R en -> (forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) -> (forall p,Ydav p=true ->Yej move_body en R p) -> (forall p f args,transfer_writer f=true ->YN p f args ->YcR move_body en R p f args) ->reached move_body en site caller ->YY8 site=true ->R caller.
Proof.
intros Map Init Same Store Call Visit Mark.
destruct recipient_prefix_checked as(Closed&Prefix).
refine(Ydas move_body en R Same Map YY8 Ydax Ydaz Ydb0 move_body en site caller _ _ Closed Prefix(reached_root _ _)Init Visit Mark).
- intros p Checked;unfold Ydaz in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Store p Write)].
intros s r t At Prior Run Flow.
pose proof(YJ _ _(proj1 Map)_ _ At)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t(YdD Yday(@Yb3 F 10)p Read s t r Code Run)Domain Byte Prior).
- intros p f args Checked Here;unfold Ydb0 in Checked;apply orb_true_iff in Checked as[Read|Write];[|exact(Call p f args Write Here)].
intros s body ls rt r t At Prior(vs&Args&Lookup&Tick)Run Flow.
pose proof(YJ _ _(proj1 Map)_ _ At)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
change(arithmetic_reader 10 f=true)in Read.
pose proof(@Yb3 F 10 f Read vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)as Data.
change(Yx t=Yx s)in Data.
change(memaddrs t=memaddrs s)in Domain;change(be t=be s)in Byte.
exact(Same s t Data Domain Byte Prior).
Qed.
End Q4k.
Module QRt.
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
Import QQ QG Qg0 QPZ QkC QaJ Qcj QfT Qav QJ QcT Qbp QlJ Qaw Qah QN.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma Ydb2 {F}(s t:state 64 F)observe p:mapped s ->base_addr s=n2w sourceBase ->forallb(YaF observe QkC.writer_family)(functions guestAst)=true ->forallb(YaF observe YjX)(functions guestAst)=true ->observe QG.entry_call=false ->observe(Seq YgB YoO)=false ->excludes_site observe YjX YgB=true ->observe p=true ->reached QG.entry_call s p t ->YgH t.
Proof.
intros Map Base Writers Init Entry Main FirstInit Check At.
destruct(Ya5 _ _ _ _ At)as[(<- & <-)|(body&en&First&Tail)];[congruence|].
inversion First;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|-_=>destruct E as(vs&Args&Lookup&_);unfold lookup_code in Lookup;rewrite(proj1 Map),entry_declaration in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgB YoO)x p t)in Tail end.
destruct(Ya5 _ _ _ _ Tail)as[(<- & <-)|(body&en&Edge&Within)];[congruence|].
inversion Edge;subst.
- pose proof(YaU observe YjX Init YgB(set_locals ls(dec_clock s))p t(proj1 Map)FirstInit Within)as No.
congruence.
- lazymatch goal with Boot:evaluate(YgB,?st)=(None,?ready)|-_=>pose proof(Yy6 st ready Map Base Boot)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Boot)as(_&_&_&_&BaseReady&_);assert(H:YgH ready)by exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align))));assert(Code:code ready=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Boot)(proj1 Map));assert(B:base_addr ready=n2w sourceBase)by exact(eq_trans BaseReady Base);assert(Rel:YV5 YoO ready 0)by(apply(Yb2o YoO ready Code post_init_marks);intros lower Sites k sh tail u Visit Low;exact(YbLX YoO ready lower Code B Sites H post_init_heap_frame _ u Visit eq_refl Low));exact(YbdS YoO ready 0 Code B Rel observe Writers H post_init_heap_frame p t Within Check(N.le_0_l _))end.
Qed.
Local Definition allocation_mark(p:prog 64):bool:=match p with DecCall _ _ f _ _=>bool_decide(f=strlit "alloc")|_=>false end.
Local Example allocation_writers_closed:forallb(YaF allocation_mark QkC.writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Local Example allocation_init_closed:forallb(YaF allocation_mark YjX)(functions guestAst)=true/\ excludes_site allocation_mark YjX YgB=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Transparent Yi.
Theorem Ydb3 input ctxt initial k key sh args tail s:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)(DecCall key sh(strlit "alloc")args tail)s ->YgH s.
Proof.
intros Decls Visit.
set(start:=set_clock k initial)in*.
assert(Map:mapped start).
{ split.
- change(code initial=Yi);exact(evaluate_decls_functions _ guestAst initial Decls).
- change(memaddrs initial=ordinaryDomain);exact(YQ guestAst _ initial Decls). }
exact(Ydb2 start s allocation_mark(DecCall key sh(strlit "alloc")args tail)Map(Qaw.Yac _ _ _ Decls)allocation_writers_closed(proj1 allocation_init_closed)eq_refl eq_refl(proj2 allocation_init_closed)eq_refl Visit).
Qed.
End QRt.
Module Qaj9.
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
Import Qh4 QaD Qbw QRt Qcj Qad QU QT QN QJ Qaq QG Qax.
Open Scope N_scope.
Local Opaque evaluate.
Local Definition Ydb4:=Yh guestFn_acct_copy.
Local Definition Ydb5:=Seq(copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))) (panLang.Return(Var Local(strlit "b"))).
Local Example account_copy_alloc:Ydb4=DecCall(strlit "b")One(strlit "alloc")[Const(n2w 56)]Ydb5.
Proof. reflexivity. Qed.
Local Example account_copy_decl:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Ydb4,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Theorem Ydb6 {F}(s t:state 64 F)ret a:code s=Yi ->YgH s ->scratchStart<=w2n a ->evaluate(Ydb4,s)=(Some(panSem.Return ret),t) ->exists base,ret=ValWord base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Code(hp&Ptr&_&Upper&_)Above Run.
rewrite account_copy_alloc in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&body&ls&rt&value&z&finish&Args&Lookup&Alloc&Tail& ->).
injection Args as<-.
rewrite Code in Lookup.
destruct(Yeb _ _ _ _ _ _ _ _ YeA Lookup)as(n&Eq&Narg& ->).
injection Eq as<-.
destruct(YdX(set_locals ls(dec_clock s))z(n2w 56)value Code Narg Alloc)as(base&Base&Room&Fit& -> &Same&_).
change(FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord base))in Base.
rewrite Ptr in Base;injection Base as<-.
specialize(Room Upper).
change(w2n hp+56<=w2n(Yab hp(n2w 56)))in Room.
change(w2n(Yab hp(n2w 56))<=scratchStart)in Fit.
lazymatch type of Tail with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(YaE(copy_call(Var Local(strlit "b"))(Var Local(strlit "a"))(Const(n2w 56))) (panLang.Return(Var Local(strlit "b")))en finish ret eq_refl Tail)as(u&Write&Return).
assert(Ce:code en=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Alloc)Code).
assert(Destination:Ya en(strlit "b")hp)by(unfold en,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Qh4.copy_call_range en u(Var Local(strlit "b"))(Var Local(strlit "a")) (Const(n2w 56))hp 56 Ce Destination eq_refl ltac:(vm_compute;reflexivity)ltac:(unfold scratchStart in Fit;change(dimword 64)with 18446744073709551616;lia)Write)as(Lu&Keep).
assert(Returned:Ya u(strlit "b")hp)by(unfold Ya;rewrite Lu;exact Destination).
rewrite evaluate_eqn in Return;cbn[evaluate_body eval]in Return;rewrite Returned in Return.
destruct(_<=?_)in Return;[injection Return as<- <-|discriminate Return].
exists hp;split;[reflexivity|split;[lia|]].
change(memory u a=memory s a);rewrite Keep by(right;lia).
change(memory z a=memory s a);rewrite Same;reflexivity.
Qed.
Theorem Ydb7 input ctxt initial k site s args body ls rt ret t a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)site s ->YN site(strlit "acct_copy")args ->code s=Yi ->QJ.entry_call s(strlit "acct_copy")args body ls rt ->scratchStart<=w2n a ->evaluate(body,set_locals ls(dec_clock s))=(Some(panSem.Return ret),t) ->exists base,ret=ValWord base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Decls Visit Called Code Entry Above Run.
pose proof Entry as(vs&Values&Lookup&Tick).
unfold lookup_code in Lookup;rewrite Code,account_copy_decl in Lookup.
destruct(_&&_)%bool in Lookup;[injection Lookup as<- _ _|discriminate Lookup].
assert(CallEdge:child_run site s Ydb4(set_locals ls(dec_clock s))).
{ destruct site;cbn[YN]in Called;try contradiction;destruct Called as[-> ->].
- exact(called_run _ _ _ _ _ _ _ Entry).
- exact(bound_run _ _ _ _ _ _ _ _ _ Entry). }
pose proof(reached_child _ _ _ _ _ _ Visit CallEdge)as Actual.
rewrite account_copy_alloc in Actual.
pose proof(Ydb3 input ctxt initial k(strlit "b")One[Const(n2w 56)]Ydb5(set_locals ls(dec_clock s))Decls Actual)as Heap.
exact(Ydb6(set_locals ls(dec_clock s))t ret a Code Heap Above Run).
Qed.
Import lemmas.
Import list.
Import Qbk QdM Qaa Qab.
Definition Ydb8 key:prog 64:=Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")).
Theorem Ydb9 {F}(s t:state 64 F)key hp v a:Ya s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->w2n hp+56<=scratchStart ->scratchStart<=w2n a ->evaluate(Ydb8 key,s)=(None,t) ->memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Above Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(Ybg s key hp(n2w 8)Ptr). }
assert(Narrow:w2n hp+56<dimword 64).
{ unfold scratchStart in Room;change(dimword 64)with 18446744073709551616;lia. }
assert(Offset:w2n dst=w2n hp+8)by(apply Yo;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(YNp _(Var Local(strlit "nb"))s t None dst 32 Address ltac:(lia)Width Run)as(_&Keep).
apply Keep;right;lia.
Qed.
Definition YdbA key:prog 64:=panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key].
Theorem YdbB input ctxt initial k key s t a:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->reached QG.entry_call(set_clock k initial)(YdbA key)s ->code s=Yi ->scratchStart<=w2n a ->evaluate(YdbA key,s)=(None,t) ->exists base,Ya t key base/\w2n base+56<=scratchStart/\memory t a=memory s a.
Proof.
intros Decls Visit Code Above Run.
destruct(Ydi s t(Some key)(strlit "acct_copy")[Var Local key]Run)as(body&ls&rt&value&out&Entry&Body&Frame&Bind).
destruct(Ydb7 input ctxt initial k(YdbA key)s[Var Local key]body ls rt value out a Decls Visit(conj eq_refl eq_refl)Code Entry Above Body)as(base& -> &Fit&Keep).
exists base;split.
- unfold Ya;rewrite Bind;cbn[YE9];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact Fit|change(memory(Yj t)a=memory s a);rewrite Frame;exact Keep].
Qed.
End Qaj9.
Module QajA.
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
Import Qagb QRl QT QU Qaa QQ QdM Qab QJ Qbk QN Qae Qbs Qak Qad.
Open Scope N_scope.
Local Example copy_decl:FLOOKUP Yi(strlit "acct_copy")=Some([(strlit "a",One)],(Yh guestFn_acct_copy,One)).
Proof. vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi.
Theorem YdbC {F}(s t:state 64 F)key hp:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->let next:=Yab hp(n2w 56)in Ya t key hp/\w2n hp+56<=w2n next/\globals t=globals s|+(strlit "heap_ptr",ValWord next) /\table_heap_frame s t hp next/\forall a,scratchStart<=w2n a ->memory t a=memory s a.
Proof.
intros Map Ptr Align Limit Run next.
destruct(Ydi s t(Some key)(strlit "acct_copy")[Var Local key]Run)as(body&ls&rt&value&out& (vs&Args&Lookup&Tick) &Body&Frame&Bind).
pose proof(Yak s _ _ _ _ _ _ _ _(proj1 Map)copy_decl Lookup)as ->.
destruct(YdTx(set_locals ls(dec_clock s))out hp value Map Ptr Limit Body)as(-> &Span&G&Keep).
change(w2n hp+56<=w2n next<=w2n Yy)in Span.
assert(NextAlign:aligned 3 next).
{ apply aligned_iff in Align;apply aligned_iff.
change(w2n hp mod 8=0)in Align.
unfold next;change 56 with(8*7);rewrite YcQB by(try exact Align;change(w2n Yy)with 2952790016 in Limit;change(dimword 64)with 18446744073709551616;lia).
change((w2n hp+56)mod 8=0);lia. }
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Gout:globals t=globals s|+(strlit "heap_ptr",ValWord next)).
{ change(globals(Yj t)=globals s|+(strlit "heap_ptr",ValWord next));rewrite Frame;exact G. }
split.
- unfold Ya;rewrite Bind;cbn[YE9];rewrite FLOOKUP_UPDATE;destruct(decide(key=key));congruence.
- split;[exact(proj1 Span)|split;[exact Gout|]].
split;[|intros a High;change(memory(Yj t)a=memory s a);rewrite Frame;apply Keep;right;change(w2n Yy<=w2n a)in High;lia].
constructor.
+exact Ptr.
+unfold Yn;rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+exact NextAlign.
+lia.
+rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+rewrite Gout,FLOOKUP_UPDATE;reflexivity.
+exact Domain.
+exact Byte.
+intros a End;change(memory(Yj t)a=memory s a);rewrite Frame;exact(Keep a(or_introl End)).
Qed.
Theorem YdbD {F}(s t:state 64 F)key hp:mapped s ->Yn s hp ->aligned 3 hp ->w2n hp<=w2n Yy ->evaluate(panLang.Call(Some(Some(Local,key),None))(strlit "acct_copy")[Var Local key],s)=(None,t) ->let next:=Yab hp(n2w 56)in Ya t key hp/\w2n hp+56<=w2n next/\table_heap_frame s t hp next.
Proof.
intros Map Ptr Al Hi Run;destruct(YdbC s t key hp Map Ptr Al Hi Run)as(A&B&_&Fr&_);auto.
Qed.
Theorem YdbE {F}(s t:state 64 F)key hp v:Ya s key hp ->FLOOKUP(locals s)(strlit "nb")=Some v ->shape_of v=Comb[One;One;One;One] ->w2n hp+56<dimword 64 ->evaluate(Store(Op asm.Add[Var Local key;Const(n2w 8)])(Var Local(strlit "nb")),s)=(None,t) ->globals t=globals s/\forall a,w2n a+8<=w2n hp ->memory t a=memory s a.
Proof.
intros Ptr Value Shape Room Run.
set(dst:=(hp+n2w 8)%w).
assert(Address:eval s(Op asm.Add[Var Local key;Const(n2w 8)])=Some(ValWord dst)).
{ exact(Ybg s key hp(n2w 8)Ptr). }
assert(Offset:w2n dst=w2n hp+8)by(apply Yo;lia).
assert(Width:forall w,eval s(Var Local(strlit "nb"))=Some w ->8*N.of_nat(length(flatten w))<=32).
{ intros w Read;change(FLOOKUP(locals s)(strlit "nb")=Some w)in Read.
rewrite Value in Read;injection Read as<-.
pose proof(length_flatten_eq_size_of_shape v ltac:(rewrite Shape;reflexivity))as Size.
rewrite LENGTH_length in Size;rewrite Size,Shape;reflexivity. }
destruct(YNp _(Var Local(strlit "nb"))s t None dst 32 Address ltac:(lia)Width Run)as(G&Keep).
split;[exact G|intros a End;apply Keep;left;lia].
Qed.
End QajA.
Module QajB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qav Qbp QbH Qd2 QJ QN.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Definition YdbF:prog 64:=Store(Op asm.Add[Var Local(strlit "s");Const(n2w 8)])(Var Local(strlit "nb")).
Definition YdbG:prog 64:=panLang.Call(Some(Some(Local,strlit "s"),None))(strlit "acct_copy")[Var Local(strlit "s")].
Local Definition quad:=Comb[One;One;One;One].
Local Definition YdbH:list(exp 64):= [panLang.Load quad(Op asm.Add[Var Local(strlit "s");Const(n2w 8)]);Var Local(strlit "amount")].
Local Definition sender_check:prog 64:=If(Cmp asm.NotEqual(Var Local(strlit "lt"))(Const(n2w 0))) (Raise(strlit "StateErr")(Const(n2w 4)))panLang.Skip.
Local Definition YdbI:=match move_body with DecCall _ _ _ _(DecCall _ _ _ _(Seq _(Seq _(DecCall _ _ _ _(Seq _ tail)))))=>tail|_=>panLang.Skip end.
Local Definition store_tail:=Seq YdbF YdbI.
Local Definition YdbJ:=DecCall(strlit "nb")quad(strlit "u256_sub")YdbH store_tail.
Definition YdbK:=Seq YdbG YdbJ.
Local Definition YdbL:=Seq sender_check YdbK.
Local Definition YdbM:=DecCall(strlit "lt")One(strlit "u256_lt")YdbH YdbL.
Local Example transfer_store_shape:move_body=DecCall(strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]YdbM.
Proof. reflexivity. Qed.
Definition YdbN(p:prog 64):bool:=match p with Store(Op asm.Add[Var Local k;Const off])(Var Local v)=>bool_decide(k=strlit "s")&&bool_decide(off=n2w 8)&&bool_decide(v=strlit "nb") |_=>false end.
Local Definition YdbO:=Eval vm_compute in call_closure 5000[](map strlit["get_account";"u256_lt";"acct_copy";"u256_sub";"modify_state_commit";
"u256_add"]).
Local Definition prefix_call f:=existsb(fun k=>bool_decide(k=f))YdbO.
Local Example store_exclusion:forallb(YaF YdbN prefix_call)(functions guestAst)=true/\ excludes_site YdbN prefix_call YdbI=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Opaque evaluate Yi.
Local Lemma YdbP {F} key sh f args tail(en st:state 64 F)p:code en=Yi ->prefix_call f=true ->YdbN(DecCall key sh f args tail)=false ->reached(DecCall key sh f args tail)en p st ->YdbN p=true ->exists body ls rt v mid,QJ.entry_call en f args body ls rt/\ evaluate(body,set_locals ls(dec_clock en))=(Some(panSem.Return v),mid) /\shape_of v=sh/\ child_run(DecCall key sh f args tail)en tail(set_var key v(set_locals(locals en)mid)) /\ reached tail(set_var key v(set_locals(locals en)mid))p st.
Proof.
intros Code Allowed Off Visit Mark.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- match goal with Enter:QJ.entry_call _ _ _ _ _ _|-_=>pose proof(YeP _ _(proj1 store_exclusion)_ _ _ _ _ _ Code Enter Allowed)as Safe end.
pose proof(YaU _ _(proj1 store_exclusion)body(set_locals ls(dec_clock en))_ _ Code Safe Rest)as No.
congruence.
- do 5 eexists;repeat first[eassumption|reflexivity|split].
Qed.
Local Lemma YdbQ {F} first tail(en st:state 64 F)p:code en=Yi ->YdbN(Seq first tail)=false ->excludes_site YdbN prefix_call first=true ->reached(Seq first tail)en p st ->YdbN p=true ->exists u,evaluate(first,en)=(None,u) /\reached tail u p st.
Proof.
intros Code Off Before Visit Mark.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)];[congruence|].
inversion Step;subst.
- pose proof(YaU _ _(proj1 store_exclusion)_ _ _ _ Code Before Rest)as No;congruence.
- eexists;split;eassumption.
Qed.
Local Lemma YdbR {F}(en st:state 64 F)p:code en=Yi ->reached store_tail en p st ->YdbN p=true ->p=YdbF/\st=en.
Proof.
intros Code Visit Mark.
destruct(Ya5 _ _ _ _ Visit)as[(<- & <-)|(body&entered&Step&Rest)].
- assert(Off:YdbN store_tail=false)by reflexivity;congruence.
- inversion Step;subst.
+destruct(Ya5 _ _ _ _ Rest)as[(<- & <-)|(? & ? &Edge&_)];[auto|inversion Edge].
+pose proof(YaU _ _(proj1 store_exclusion)YdbI entered _ _(YfB _ _ _ _ Code Step)(proj2 store_exclusion)Rest)as No.
exfalso;congruence.
Qed.
Theorem YdbS {F}(en st:state 64 F)p:code en=Yi ->reached move_body en p st ->YdbN p=true ->exists pre copied body ls rt value fin,reached move_body en YdbK pre/\ evaluate(YdbG,pre)=(None,copied) /\ QJ.entry_call copied(strlit "u256_sub")YdbH body ls rt/\ evaluate(body,set_locals ls(dec_clock copied))=(Some(panSem.Return value),fin) /\ shape_of value=quad/\p=YdbF/\ st=set_var(strlit "nb")value(set_locals(locals copied)fin).
Proof.
intros Code Visit Mark;rewrite transfer_store_shape in Visit.
destruct(YdbP(strlit "s")One(strlit "get_account")[Var Local(strlit "sender")]YdbM en st p Code eq_refl eq_refl Visit Mark)as(g&gl&gt&account&r1&A1&Get&_&S1&V1).
lazymatch type of V1 with reached _ ?s _ _=>set(b1:=s)in*end.
assert(C1:code b1=Yi)by exact(YfB _ _ _ _ Code S1).
destruct(YdbP(strlit "lt")One(strlit "u256_lt")YdbH YdbL b1 st p C1 eq_refl eq_refl V1 Mark)as(ltb&ltl&ltt&flag&r2&A2&Less&_&S2&V2).
lazymatch type of V2 with reached _ ?s _ _=>set(b2:=s)in*end.
assert(C2:code b2=Yi)by exact(YfB _ _ _ _ C1 S2).
destruct(YdbQ sender_check YdbK b2 st p C2 eq_refl eq_refl V2 Mark)as(pre&Check&Tail).
assert(Cpre:code pre=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Check)C2).
destruct(YdbQ YdbG YdbJ pre st p Cpre eq_refl eq_refl Tail Mark)as(copied&Copy&Sub).
assert(Ccopied:code copied=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ Copy)Cpre).
destruct(YdbP(strlit "nb")quad(strlit "u256_sub")YdbH store_tail copied st p Ccopied eq_refl eq_refl Sub Mark)as(body&ls&rt&value&fin&Entry&Run&Shape&S3&V3).
lazymatch type of V3 with reached _ ?s _ _=>set(b3:=s)in*end.
assert(C3:code b3=Yi)by exact(YfB _ _ _ _ Ccopied S3).
destruct(YdbR b3 st p C3 V3 Mark)as(Place&State).
exists pre,copied,body,ls,rt,value,fin;split.
- rewrite transfer_store_shape.
exact(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_child _ _ _ _ _ _(reached_root _ _)S1)S2) (seq_right_run _ _ _ _ Check)).
- repeat first[assumption|split].
Qed.
End QajB.
Module QajC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import Qaj9 Qbc QT QU Qav Qaj8 Qbn QQ Qd2 Qac Qaj Qaf Qaq QacV QJ QbD Q4k QN Qae Qbs QajA QajB Qad.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Local Definition YdbT(p:prog 64):=match p with Seq(panLang.Call _ f _) (DecCall _ _ g _ _)=>bool_decide(f=strlit "acct_copy")&&bool_decide(g=strlit "u256_sub") |_=>false end.
Local Definition callees:=Eval vm_compute in call_closure 5000[](Qd2.callees move_body).
Local Definition called f:=existsb(fun k=>bool_decide(k=f))callees.
Local Definition is_get f:=bool_decide(f=strlit "get_account").
Local Definition YdbU f:=arithmetic_reader 10 f||is_get f.
Local Definition YdbV p:=arithmetic_read_only(arithmetic_reader 10)p.
Local Example before_copy_checked:forallb(YaF YdbT called)(functions guestAst)=true/\ reached_prefix_check YdbT called YdbV YdbU move_body=true/\ YdbT YdbK=true/\arithmetic_reader 10(strlit "u256_sub")=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi arithmetic_reader arithmetic_read_only.
Theorem YdbW {F}(en pre:state 64 F)(R:state 64 F->Prop):mapped en ->R en -> (forall s t,Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->R s ->R t) -> (forall p args,YN p(strlit "get_account")args ->YcR move_body en R p(strlit "get_account")args) ->reached move_body en YdbK pre ->R pre.
Proof.
intros Map Ready Same Read At.
destruct before_copy_checked as(Closed&Check&Mark&_).
refine(Ydas move_body en R Same Map YdbT called YdbV YdbU move_body en YdbK pre _ _ Closed Check(reached_root _ _)Ready At Mark).
- intros p Good s r t Visit Tables Run _.
change(arithmetic_read_only(arithmetic_reader 10)p=true)in Good.
pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t(YdD _(@Yb3 F 10)p Good s t r Code Run)Domain Byte Tables).
- intros p f args Good Here;apply orb_true_iff in Good as[Pure|Get].
+intros s body ls rt r t Visit Tables(vs&Args&Lookup&Tick)Run _.
pose proof(YJ _ _(proj1 Map)_ _ Visit)as Code;rewrite Code in Lookup.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
exact(Same s t(@Yb3 F 10 f Pure vs body ls rt Lookup(set_locals ls(dec_clock s))t r Code Run)Domain Byte Tables).
+unfold is_get in Get;apply bool_decide_spec in Get;subst f;exact(Read p args Here).
Qed.
Theorem YdbX {F}(en s t:state 64 F)p outcome:mapped en -> (forall pre,reached move_body en YdbK pre ->exists hp,Yn pre hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) ->Ydav p=true ->reached move_body en p s ->evaluate(p,s)=(outcome,t) ->YaZ outcome ->exists pre hp,reached move_body en YdbK pre/\ globals t=globals pre|+(strlit "heap_ptr",ValWord(Yab hp(n2w 56))) /\(forall a,scratchStart<=w2n a ->memory t a=memory pre a) /\table_heap_frame pre t hp(Yab hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow.
change(YdbN p=true)in Mark.
destruct(YdbS en s p(proj1 Map)Site Mark)as(pre&copied&body&ls&rt&value&finish&Entry&Copy&Arg&Sub&Shape& -> &Eq).
destruct(Heap pre Entry)as(hp&Ptr&Align&Hi).
pose proof(path_mapped _ _ _ _ Map Entry)as Mp.
destruct(YdbC pre copied(strlit "s")hp Mp Ptr Align Hi Copy)as(Bound&Fit&Gcopy&Frame&CopyHigh).
destruct Frame as[_ Next Al Span Block Tx Dom Byte Older].
destruct Arg as(vs&Expr&Lookup&Tick).
pose proof(evaluate_code_invariant _ _ _ _ Copy)as Code;rewrite(proj1 Mp)in Code;rewrite Code in Lookup.
pose proof(@Yb3 F 10(strlit "u256_sub")(proj2(proj2(proj2 before_copy_checked)))vs body ls rt Lookup(set_locals ls(dec_clock copied))finish _ Code Sub)as Pure.
assert(Ps:Ya s(strlit "s")hp).
{ unfold Ya in*;rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Bound. }
assert(Vs:FLOOKUP(locals s)(strlit "nb")=Some value).
{ rewrite Eq;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity. }
assert(Normal:outcome=None).
{ unfold YdbF in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
destruct(eval s _)as[[[addr]| |]|]in Run;try solve[injection Run as<- _;contradiction].
destruct(eval s _)as[v|]in Run;[|injection Run as<- _;contradiction].
destruct(mem_stores addr(flatten v)(memaddrs s)(memory s))in Run;injection Run as<- _;[reflexivity|contradiction]. }
subst outcome.
destruct(YdbE s t(strlit "s")hp value Ps Vs Shape ltac:(pose proof(w2n_lt(Yab hp(n2w 56)));lia)Run)as(Names&Stable).
assert(G:globals t=globals copied).
{ rewrite Names,Eq;exact(f_equal snd Pure). }
destruct(evaluate_invariants _ _ _ _ Sub)as(Dsub&_&Bsub&_).
destruct(evaluate_invariants _ _ _ _ Run)as(Dput&_&Bput&_).
exists pre,hp;split;[exact Entry|split;[exact(eq_trans G Gcopy)|split;[|constructor]]].
- intros a High;rewrite(Ydb9 s t(strlit "s")hp value a Ps Vs Shape ltac:(change(w2n hp+56<=w2n Yy);lia)High Run),Eq.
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
Theorem YdbY {F}(en s t:state 64 F)p outcome:mapped en -> (forall pre,reached move_body en YdbK pre ->exists hp,Yn pre hp/\alignment.aligned 3 hp/\w2n hp<=w2n Yy) ->Ydav p=true ->reached move_body en p s ->evaluate(p,s)=(outcome,t) ->YaZ outcome ->exists pre hp,reached move_body en YdbK pre/\ table_heap_frame pre t hp(Yab hp(n2w 56)).
Proof.
intros Map Heap Mark Site Run Flow;destruct(YdbX en s t p outcome Map Heap Mark Site Run Flow)as(pre&hp&Entry&_&_&Frame).
exists pre,hp;auto.
Qed.
End QajC.
Module Qdf.
Import Base.
Import words alignment.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QT Quh QQ QEf Qeh Qaj Qaq QJ QbD Q4k QaK QajC QaT Qae QdJ Qkh Qa0 QajB Qad.
Open Scope N_scope.
Local Abbreviation move_body:= (Yh guestFn_move_ether).
Definition Ybu {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yam s bs pl rows n bo arr tx log builder msg fence first/\ Yb2 s bs tx/\Yb8 s tx/\ forall spec,List.In spec tx_rows ->Ygy s tx spec.
Lemma Yef {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros Data Domain Byte(Tables&Reads&Floor&Links).
split.
- exact(Yzl s t bs pl rows n bo arr tx log builder msg fence first Data Domain Byte Tables).
- split.
+exact(YFG s t bs tx Reads(f_equal snd Data)Domain Byte(f_equal fst Data)).
+split.
*apply(Yih s t tx Floor);intros spec _.
exact(f_equal(fun m=>m(tx+n2w(record_offset spec))%w)(f_equal fst Data)).
*intros spec Member;exact(YCx s t tx spec Data Domain Byte(Links spec Member)).
Qed.
Theorem YdbZ {F}(en:state 64 F)p bs pl rows n bo arr tx log builder msg fence first:let R:=fun s=>Ybu s bs pl rows n bo arr tx log builder msg fence first in mapped en ->R en -> (forall q args,YN q(strlit "get_account")args ->YcR move_body en R q(strlit "get_account")args) ->Ydav p=true ->Yej move_body en R p.
Proof.
intros R Map Ready Read Mark s outcome t Site _ Run Flow.
pose proof(fun pre At=>YdbW en pre R Map Ready(fun s t=>Yef s t bs pl rows n bo arr tx log builder msg fence first)Read At)as Before.
assert(Heap:forall pre,reached move_body en YdbK pre ->exists hp,Yn pre hp/\aligned 3 hp/\w2n hp<=w2n Yy).
{ intros pre At;destruct(proj1(Before pre At))as(hp&old&fresh&warm&Ptr&Align&Bound&_).
exists hp;auto. }
destruct(YdbY en s t p outcome Map Heap Mark Site Run Flow)as(pre&hp&Entry&Frame).
destruct(Before pre Entry)as(Tables&Indexes&Floor&Links).
exact(Ysm pre t bs pl rows n bo arr tx log builder msg fence first hp _ Tables Indexes Floor Links Frame).
Qed.
End Qdf.
Module QajD.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QaC QZ Qlc Qaa QbG Qeh Qcy QRm Qbi QaK QVo Qat Qdf Qau QaT Qae QdJ Qa0 Qfk Qad.
Open Scope N_scope.
Local Lemma field_fit spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.
Theorem Ydba {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Ybu s bs pl rows n bo arr tx log builder msg fence first ->Yn s hp ->Yn t stop ->aligned 3 stop ->w2n hp<=w2n stop<=w2n Yy ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ybu t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(Tables&Indexes&Floor&Links)Ptr Stop Align Span BG TG Domain Byte Keep.
split;[exact(Y4M s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr Stop Align Span BG TG Domain Byte Keep)|].
pose proof Tables as(cap&old&fresh&warm&Heap&_&_&BsTx&TxFence&Fence&Msg&First&_).
unfold Yn in Ptr,Heap;rewrite Ptr in Heap;injection Heap as<-.
assert(Gap:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbC;right;right;right;right;right;auto. }
assert(Segments:forall row,Ybi s hp row ->Yav(YS bs pl rows n bo arr tx log builder fence first)row ->forall b len a,YV row b len ->YC b len a ->memory t a=memory s a).
{ intros row(Base&Width&Wide&Contents)Sep b len a Seg[Low End].
destruct(YcI s hp _ _ _ _ Contents Base Wide b len Seg)as(FloorB&Size&Limit).
specialize(Sep _ _ b len Gap Seg);unfold YU in Sep.
change(w2n(n2w 88:word 64))with 88 in Sep;apply Keep;lia. }
assert(Cells:forall off,off+8<=72 ->Yl t tx off=Yl s tx off).
{ intros off Fit;unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(Yda3 s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Indexes Ptr Stop(proj1 Span)Domain Byte(Cells 8 ltac:(lia))_ _).
+unfold Yl;apply Keep;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
+intros base off q _ _ Ready Apart;exact(Segments q(proj1 Ready)Apart).
- split.
+apply(Yih s t tx Floor);intros spec Member;exact(Cells _(field_fit spec Member)).
+intros spec Member;destruct(Links spec Member)as(h&q&H&Slot&Linked).
unfold Yn in Ptr,H;rewrite Ptr in H;injection H as<-.
destruct(Yz4 s bs pl rows n bo arr tx log builder msg fence first spec(Yq q)Tables Member Slot)as(h&actual&Hp&_&Addr&_&Ready&Apart).
assert(Eq:actual=q)by(exact(Ya9 s h hp actual q Ready(proj1 Linked)Addr));subst actual.
exists stop,q;split;[exact Stop|split;[rewrite Cells by(exact(field_fit spec Member));exact Slot|]].
apply(Yrw t hp stop q(proj1 Span)).
exact(YeU s t hp q Linked Domain Byte(Segments q(proj1 Linked)Apart)).
Qed.
End QajD.
Module QQ8.
Import Base.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QcX Qcj Qag Qaw Qan Qah Qeb QajD Qg0 QQ QcY Qai Qaf Qaq QJ Qcv QRm QaK Qdf QG Qae QhE Ql1 Qhp Qad QhG.
Open Scope N_scope.
Theorem Yyh input ctxt initial k en last lower(bs hp nib:word 64)ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->Yn en hp ->aligned 3 hp ->w2n bs<=w2n hp<=w2n Yy ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->exists next,Yn last next/\aligned 3 next/\w2n hp<=w2n next<=w2n Yy/\ FLOOKUP(globals last)(strlit "bs")=FLOOKUP(globals en)(strlit "bs") /\ FLOOKUP(globals last)(strlit "ts")=FLOOKUP(globals en)(strlit "ts") /\ memaddrs last=memaddrs en/\be last=be en/\ forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Ptr Al(Room&Hi)Sponge Nib Below Run.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst initial D)|exact(YQ _ _ _ D)]).
pose proof(Qaw.Yac _ _ _ D)as Base.
pose proof(YJ _ _(proj1 Map)_ _ At)as Code.
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a Lo Fit;apply(YkG en last a ret Code);[|exact Run].
exact(initialized_witness_word input ctxt initial k en last hp nib a lower ret D At Ptr Hi Fit Nib ltac:(lia)ltac:(lia)Earlier Saved Run Low). }
destruct(Yh2 after_block_read en last(w2n hp)ret Code eq_refl eq_refl eq_refl(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Init:YgH en).
{ exists hp;split;[exact Ptr|unfold Yus].
assert(Source:sourceBase<=w2n YG)by(vm_compute;discriminate).
split;[lia|exact(conj Hi Al)]. }
destruct(Yw8 QG.entry_call start 0(proj1 Map)Base(Ywo start Map Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Init)as(other&PtrAfter&_&_&Align).
unfold Yn in H;rewrite H in PtrAfter;injection PtrAfter as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Domain&_&Byte&_).
assert(Globals:Y41 en last).
{ intros g Member.
pose proof witness_withdrawal_globals as Checks;rewrite forallb_forall in Checks.
specialize(Checks g Member);apply andb_true_iff in Checks as(Closed&Scope).
exact(Yap _ _ Closed(_,en)Code Scope _ _ Run). }
exists next;split;[exact H|split;[exact Align|split;[exact Span|split;[|split;[|exact(conj Domain(conj Byte Old))]]]]].
all:apply Globals;unfold YxH;cbn[List.map List.In];tauto.
Qed.
Theorem YXr input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->Yam en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->Yam last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Tables Sponge Nib Below Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Hi&BsFit&TxFit&Fence&Msg&First&_).
destruct(Yyh input ctxt initial k en last lower bs hp nib ret D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)as(next&Stop&Align&Span&Block&Tx&Domain&Byte&Cells).
exact(Y4M en last bs pl rows n bo arr tx log builder msg fence first hp next Tables Ptr Stop Align Span Block Tx Domain Byte Cells).
Qed.
Import Qat.
Theorem Ydbb input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->Ybu last bs pl rows n bo arr tx log builder msg fence first/\ forall a,YC msg 176 a ->memory last a=memory en a.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
pose proof(proj1 Live)as(hp&old&fresh&warm&Ptr&Al&Hi&BsFit&TxFit&Fence&Msg&First&_).
destruct(Yyh input ctxt initial k en last lower bs hp nib ret D At Earlier Saved Low Ptr Al ltac:(lia)Sponge Nib Below Run)as(next&Stop&Align&Span&Block&Tx&Domain&Byte&Cells).
split.
- exact(Ydba en last bs pl rows n bo arr tx log builder msg fence first hp next Live Ptr Stop Align Span Block Tx Domain Byte Cells).
- intros a Cell;unfold YC in Cell;apply Cells;lia.
Qed.
Theorem Ydbc input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->let start:=set_clock k initial in reached QG.entry_call start after_block_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock last ->Ybu en bs pl rows n bo arr tx log builder msg fence first ->w2n YG<=w2n bs ->FLOOKUP(globals en)YaG=Some(ValWord nib) ->w2n nib+64<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return ret),last) ->Ybu last bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start At Earlier Saved Low Live Sponge Nib Below Run.
exact(proj1(Ydbb input ctxt initial k en last lower bs pl rows n bo arr tx log builder msg fence first nib ret D At Earlier Saved Low Live Sponge Nib Below Run)).
Qed.
End QQ8.
Module QajE.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau QbC Qbi Qa8 QcN QaC Q8z QtD Qlc Qcy QsM QrE Qfk Qbh Qg2 Qbl QTC.
Lemma Ydbd {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp r key value ret:let owns:=YS bs pl rows n bo arr tx log builder fence first in Yam s bs pl rows n bo arr tx log builder msg fence first ->Y1V s tx ->Yn s hp ->Ybi s hp r ->Yav owns r ->(forall q,YaS s hp q ->Yao s tx 8(Yq q) ->Yav(YV q)r) ->mapped s ->Ya s(strlit "t")(Yq r) ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y1V t tx.
Proof.
intros owns(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds) (h0&q&P0&Slot&Row&Size)Ptr Ready Outside Peers M T K V Run.
unfold Yn in H,P0;rewrite Ptr in H,P0;injection H as<-;injection P0 as<-.
pose proof(Yla s t hp r key value ret Ready Ptr Lim M T K V Run)as W.
destruct(YpY s t hp ret M Ptr Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
exists stop,q;split;[exact Hp|split].
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yl in*].
assert(O:owns tx 72)by(left;right;auto).
destruct(Bounds tx 72 O)as(L&N&End).
rewrite(W tx 72 _ L N End(proj1(YfK _ _)Outside tx 72 O));[exact Cell|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact Size];apply(Yrw t hp stop q(proj1 Span)).
apply(YeU s t hp q Row Dom Byte);intros b len a Seg C.
pose proof Row as((Base&WidthQ&Stride&Rep) &_).
destruct(YcI s hp _ _ _ _ Rep Base Stride b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfK _ _)(Peers q Row Slot)b len Seg)C).
Qed.
Theorem Ydbe {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Y1V s tx ->Yl s bs 72=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Y1V t tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Mem:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old YaJ Block Mem)as(pre&r&post&Eo& ((_&Cell) &_));change(Yl s bs 72=Word(Yq r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;left;rewrite Eo;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
apply(Ydbd s t bs pl rows n bo arr tx log builder msg fence first hp r key value ret Tables Idx H Ready Away);try assumption.
intros q Row Slot.
destruct(Ybq s tx tx_rows fresh(Build_record_table 8 20 24 32)Tx(or_introl eq_refl))as(p&actual&z&Ef& ((_&Cell) &_)).
assert(In:List.In actual fresh)by(rewrite Ef;apply in_elt).
assert(Ia:List.In actual((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;auto).
assert(Eq:q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual Ia)));pose proof(proj2 Slot);change(Yl s tx 8=Word(Yq actual))in Cell;congruence).
subst q;apply(proj2 Group r actual Ir Ia);intro Same.
assert(Cut:(old++fresh)++warm=pre++r::(post++fresh++warm))by(rewrite Eo;repeat rewrite<-app_assoc;reflexivity).
rewrite Cut,map_app in ND;cbn[map]in ND.
apply(List.NoDup_remove_2(map Yq pre)(map Yq(post++fresh++warm))(Yq r)ND).
apply in_or_app;right;rewrite Same;apply in_map;apply in_or_app;right;apply in_or_app;auto.
Qed.
End QajE.
Module QajF.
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
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import QqS.
Import Parameters.
Import alignment.
Import QaX QcX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QgT QaK Qg7 Qau QbC Qa8 Q8z QtD Qbh Qg2 Qbl QTC QajE.
Theorem Ydbf {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Y1V s tx ->mapped s ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->Y1V t tx.
Proof.
intros G C M Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
set(row:=YaJ).
assert(Member:List.In row(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybq s bs _ old row Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YpW s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Field:Yl en bs(record_offset row)=Word(Yq item))by(change(Yl(Yj en)bs(record_offset row)=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(Y47 fin t tx Exit).
exact(Ydbe en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Y47 s en tx Entry C)Field Me T K V Body).
Qed.
End QajF.
Module QajG.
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
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn Qg7 Qau Qbi Qa8 Q8z QtD Qfk Qbh QSt Qlc.
Lemma Ydbg {F}(s t:state 64 F)hp stop(bs:word 64)tx buf:Ygb s tx buf ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->w2n tx+72<=w2n hp ->w2n bs<=w2n buf ->w2n bs<=w2n tx ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Ygb t tx buf.
Proof.
intros(h&item&H& (D&G) &R&Width&Lo)Ptr New Grow End Bbuf Btx Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
exists stop,item;split;[exact New|split].
- split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact G| |];rewrite Yo by(pose proof(w2n_lt hp);lia);lia].
- split;[|exact(conj Width Lo)];apply(Yrw t hp stop item Grow).
apply(YeU s t hp item R Dom Byte);intros b len a Seg[L E].
pose proof R as((Base&Wi&Stride&Rep) &_).
destruct(YcI s hp _ _ _ _ Rep Base Stride b len Seg)as(_&_&Roof).
pose proof Rep as(_&_&_&_&_&pos&next&live&slots&Layout&_);destruct Layout as((F0&N0&O0) &K0&K1&_).
apply Keep;[destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]]|];lia.
Qed.
End QajG.
Module QajH.
Import Qas.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QhV Qay QDn QbG QaK Qg7 Qau Qbi Qa8 QaC Q8z QtD Qbh QR0 QTC Qg2 Qeh Qat.
Theorem Ydbh {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:let buf:=YD bs in Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb2 s bs tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s ->YdV s t(w2n buf)52 ->Yb2 t bs tx.
Proof.
intros buf Tables Idx Lo End G D B W.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&Rest).
apply(Yda3 s t bs pl rows n bo arr tx log builder msg fence first hp hp Tables Idx H);try assumption.
- unfold Yn;now rewrite G.
- lia.
- unfold Yl;apply W;right;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;apply W;left;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg[L E].
assert(Key:YS bs pl rows n bo arr tx log builder fence first buf 64)by(left;apply active_key_region).
specialize(Away buf 64 b len Key Seg);unfold YU in Away;apply W;lia.
Qed.
Theorem Ydbi {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb2 s bs tx ->Yn s hp ->Yn t stop ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a) ->Yb2 t bs tx.
Proof.
intros Tables Idx H Ptr Grow D B W.
pose proof Tables as(h&old&fresh&warm&Eq&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&Rest).
unfold Yn in Eq;rewrite H in Eq;injection Eq as<-.
apply(Yda3 s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Ptr Grow D B).
- unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- unfold Yl;apply W;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- intros base off q Which Slot Row Away b len a Seg[L E].
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(FloorB&Size&Roof).
assert(P:YS bs pl rows n bo arr tx log builder fence first(n2w 88) (w2n bs+80-88)).
{ left;left;unfold YbC;right;right;right;right;right;auto. }
specialize(Away _ _ b len P Seg);unfold YU in Away;change(w2n(n2w 88:word 64))with 88 in Away;apply W;lia.
Qed.
End QajH.
Module QajI.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG Qae Qaq.
Import SourceSemantics.
Import Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw Qhf Qan Qcv Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import QhE Ql1 Qg0 Qaq Qcj Qeb Qcv Qhp QhG QcX QlU.
Import alignment.
Import QRm QaK QtD QajG Qeh QajH.
Theorem Ydbj input ctxt s0 k sys en last lower bs pl rows n bo arr tx log builder msg fence first buf rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read en ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->Yam en bs pl rows n bo arr tx log builder msg fence first ->Yb2 en bs tx ->Ygb en tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->Yam last bs pl rows n bo arr tx log builder msg fence first/\Ygb last tx buf/\Yb2 last bs tx.
Proof.
intros D start Sys Site U P G Idx Cache Bbuf Floor Run Time;pose proof(reached_trans _ _ _ _ _ _ Sys Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(Yac _ _ _ D)as Base;pose proof(YJ _ _(proj1 M)_ _ At)as C.
pose proof G as(hp&old&fresh&warm&Hp&Al&Hi&BsFit&TxFit&F0&F1&F2&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds).
destruct(YcvV input ctxt s0 k sys after_block_read en D Sys Site)as(owner&nib&B&Nib&Nlo);rewrite Bs in B;injection B as<-.
assert(Old:forall x,w2n bs<=w2n x ->w2n x+8<=w2n hp ->memory last x=memory en x).
{ intros x L H;apply(YkG en last x rv C);[|exact Run].
apply(initialized_witness_word input ctxt s0 k en last hp nib x lower rv D At Hp Hi H Nib);try assumption;lia. }
destruct(Yh2 after_block_read en last(w2n hp)rv C eq_refl eq_refl eq_refl(ex_intro _ hp(conj Hp(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
assert(Range:YgH en).
{ exists hp;split;[exact Hp|unfold Yus;change(w2n hp<=scratchStart)in Hi;assert(sourceBase<=w2n YG)by(vm_compute;discriminate);split;[lia|exact(conj Hi Al)]]. }
destruct(Yw8 QG.entry_call start 0(proj1 M)Base(Ywo start M Base)(after_block_read,en)At eq_refl _ _ Run Logic.I(N.le_0_l _)Range)as(other&Ptr&_&_&Align).
unfold Yn in H;rewrite H in Ptr;injection Ptr as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Gl:Y41 en last).
{ intros g In;pose proof witness_withdrawal_globals as All;rewrite forallb_forall in All;specialize(All g In);apply andb_true_iff in All as(OK&Check);exact(Yap _ _ OK(_,en)C Check _ _ Run). }
split.
- apply(Y4M en last bs pl rows n bo arr tx log builder msg fence first hp next G Hp H Align Span);try assumption;apply Gl;unfold YxH;cbn[List.map List.In];tauto.
- split;[exact(Ydbg en last hp next bs tx buf Cache Hp H(proj1 Span)ltac:(lia)Bbuf ltac:(lia)Dom Byte Old)|exact(Ydbi en last bs pl rows n bo arr tx log builder msg fence first hp next G Idx Hp H(proj1 Span)Dom Byte Old)].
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
Import QN QT QJ QQ QaT Qae Qab QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import QqS.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QgT QaK Qg7 Qau Qa8 QZt QcN Q8z QtD Qxx Qbl QqS QRg QTC Qg2 QR0.
Theorem Ydbk {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key ret:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->YZR s bs key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->R t/\YcO t bs.
Proof.
intros R Tables(hp&item&Ptr&Slot&Row&Size&Pos)M K Run.
pose proof Tables as(h&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Rest).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(YpW s t bs(Yq item)ret(proj1 M)BG Slot Run)as(en&fin&rv&key' &Entry&Exit&Input&T&Key&V&Body).
unfold Ya in Input,K;rewrite K in Input;injection Input as<-.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Pe:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact Ptr).
assert(Field:Yl en bs 72=Word(Yq item))by(change(Yl(Yj en)bs 72=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
assert(Member:List.In YaJ(block_rows++[YaJ]))by(apply in_or_app;right;left;reflexivity).
destruct(YdEp en fin bs pl rows n bo arr tx log builder msg fence first block_fields YaJ item hp key(n2w 1)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)Member Field(YiL s en hp item Entry Row)Pe Al Limit Pos Me T Key V Body)as(stop&target&Hp&Span&Addr&Sz&Done&Rt&Keep).
split;[eapply Ycs;[exact Exit|exact Rt]|].
apply(Yoa fin t bs Exit);exists stop,target;split;[exact Hp|split;[|exact(conj Done(eq_trans Sz Size))]].
destruct Slot as(D&Slot);split;[rewrite(proj1(evaluate_invariants _ _ _ _ Body));change(memaddrs(Yj en)(bs+n2w 72)%w);rewrite Entry;exact D|].
rewrite Addr;unfold Yl in*;rewrite(Keep bs 80 _ ltac:(left;left;left;auto)).
- change(memory(Yj en)(bs+n2w 72)%w=Word(Yq item));rewrite Entry;exact Slot.
- unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
Qed.
Lemma Ydbl {F}initial(s:state 64 F)tx key:Ydae initial s tx key ->Y1V s tx.
Proof. intros(h&q&H&S&R&Sz&_);exists h,q;auto 7. Qed.
Lemma Ydbm {F}(s:state 64 F)bs key:YZR s bs key ->YcO s bs.
Proof. intros(h&q&H&S&R&Sz&_);exists h,q;auto 7. Qed.
End QajJ.
Module QajK.
Import QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qau Qfw Qa8.
Import alignment.
Import QcX.
Import alignment.
Import Qj9 QaK Qxx QtD QgT QTC Qeh QajF QajI QRg QajJ.
Theorem Ydbn input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R st ->Y1V st tx ->YZR st bs target ->Ygb st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->R last/\Ygb last tx buf/\Yb2 last bs tx.
Proof.
intros D start Sys Site U P R Tables Acc Block Cache Low Floor Addr Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqn _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycs;[exact Eq|exact Tables]|exact(conj(YjJ st last _ _ Eq Cache)(Yd1 st last _ _ Eq(conj Acc(Ydbm st bs target Block))))].
- pose proof(Ycs st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Ydbk en fin bs pl rows n bo arr tx log builder msg fence first target v Re(YE0 st en bs target Entry Block)Me Key Mark)as(Rf&Bf).
pose proof(Ydbf en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y47 st en tx Entry Acc)Me Mark)as Af.
pose proof(Yda0 en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(YjJ st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Ydbj input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P(Ycs fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(Yd1 fin before _ _ Next(conj Af Bf))(YjJ fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycs;[exact Exit|exact Rw]|exact(conj(YjJ done_ last _ _ Exit Cw)(Yd1 done_ last _ _ Exit Iw))].
Qed.
End QajK.
Module QajL.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau QbC Qbi Qa8 QaC Q8z QtD Qcy QsM QrE Qbh Qbl QR0 QTC Qg2 Qeh.
Theorem Ydbo {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb2 s bs tx ->Yl s tx 40=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yb2 t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Mem:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh code_row Tx Mem)as(pre&r&post&Ef& ((_&Cell) &Size&_)).
change(Yl s tx 40=Word(Yq r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite Ef;apply in_elt).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YpY s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yla s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yl t base off=Yl s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yl.
apply(W base len _ L Le End(proj1(YfK _ _)Away base len Own));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
apply(Yda3 s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i((old++fresh)++warm)) ->List.Forall2(YaV s base)rs items ->List.In rw rs ->Yao s base(record_offset rw)(Yq q) ->List.In q((old++fresh)++warm) /\Yau q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybq s owner rs items rw Bind Member)as(p&actual&z&Eq& ((_&Sc) &Wi&_)).
assert(I:List.In actual((old++fresh)++warm))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual I)));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q((old++fresh)++warm) /\Yau q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaJ _ old bs ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;left;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq&Width).
assert(Ne:Yq r<>Yq q)by(intro Eq;pose proof(Ya9 s hp hp r q Ready(proj1 Row)Eq)as ->;change(Yau q=52)in Size;lia).
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfK _ _)(proj2 Group r q Ir Iq Ne)b len Seg)C).
Qed.
End QajL.
Module QajM.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qab QU QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QgT QaK Qg7 Qau QbC Qa8 Q8z QtD Qbh QR0 QTC Qg2 Qeh QajL.
Lemma Ydbp {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb2 s bs tx ->mapped s ->Ya s(strlit "k")key ->evaluate(Yec 40 "k",s)=(None,t) ->Yb2 t bs tx.
Proof.
intros G I M Key Run.
pose proof G as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybq s tx tx_rows fresh code_row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yl4 s t 40 "k" tx(Yq item)key(proj1 M)TG Slot Key Run)as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Field:Yl en tx 40=Word(Yq item))by(change(Yl(Yj en)tx 40=Word(Yq item));rewrite Entry;exact(proj2 Slot)).
apply(Yd1 fin t bs tx Exit).
exact(Ydbo en fin bs pl rows n bo arr tx log builder msg fence first _ key(n2w 1)rv(Ycs s en _ _ _ _ _ _ _ _ _ _ _ _ Entry G)(Yd1 s en _ _ Entry I)Field Me T K V Body).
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
Import QN QT QJ QQ QeF QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Qyo Q9V Qay QDn Qbi Qaiq QgT Qaiu QaK QajM Qeh QajH.
Theorem Ydbq {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->Yb2 s bs tx ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->Yb2 t bs tx.
Proof.
intros buf R Tables Idx Lo Floor M Buf Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- pose proof(evaluate_invariants _ _ _ _ Run)as(D&_&B&_);exact(YFG s t _ _ Idx(f_equal snd Data)D B(f_equal fst Data)).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YXt s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yn;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
assert(Ie:Yb2 en bs tx)by(apply(YFG s en _ _ Idx Ge);[rewrite(proj2 Me);exact(eq_sym(proj2 M))|exact(reached_byte_order _ _ _ _ At)|exact(f_equal fst Before)]).
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around);assert(Rentry:R entry)by(eapply(Ycs en entry);[reflexivity|exact Re]);pose proof(YdZw entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz;pose proof(Ydbh entry z bs pl rows n bo arr tx log builder msg fence first Rentry(Yd1 en entry _ _ eq_refl Ie)Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Iz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycs z u);[unfold u;reflexivity|exact Rz]).
pose proof(Ydbp u mid bs pl rows n bo arr tx log builder msg fence first buf Ru(Yd1 z u _ _ eq_refl Iz)Mu Key Write)as Iend.
apply(YFG mid t _ _ Iend Gl);[rewrite(proj2 Mt);exact(eq_sym(proj2 Mm))| |exact Mem].
rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run)))),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write)))).
change(be s=be z);rewrite(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))));exact(eq_sym(reached_byte_order _ _ _ _ At)).
Qed.
End QajN.
Module QajO.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaw QU Qdh Qac Qhf Qgr Qag QbY Qab Qay Qau Qcg Qfw Qa8.
Import alignment.
Import QeF.
Import alignment.
Import Qa9 Qcg QBo QacQ Qao QaK Qbi Qay Q7s Q3H Qxx QtD QgT Qeh QajH QajN.
Theorem Ydbr input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let buf:=YD bs in R ex ->Ygb ex tx buf ->Yal bs tx ->Ya ex(strlit "addr")target -> (forall mark after result rv,Yj mark=Yj ex ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->Ygb after tx buf ->reached(Yh guestFn_ext_code_of)ex(YnI(Yh guestFn_get_account_optional))after ->evaluate(YnI(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->R result/\Ygb result tx buf/\Yb2 result bs tx) ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\Ygb ef tx buf/\Yb2 ef bs tx.
Proof.
intros D start Sys Site R buf Tables C Order Key Prefix Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct(Yd7h _ _ ex ef target value(reached_root _ _) (proj1 Me)Key Run)as(mark&after&result&rv&lookup&codefin&cv&Addr&Entry&Mark&After&Tail&Visit&Code&CodeAddr&Exit&Matched&_&_&Memory&_).
assert(Rm:R mark)by(eapply Ycs;[exact Entry|exact Tables]).
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
pose proof(Y46 mark after bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ ex mark _ _ Entry C) (or_introl eq_refl)eq_refl Mm Addr Mark)as Ca.
destruct(Prefix mark after result rv Entry Addr Mark Ca After Tail)as(Rr&Cr&Ir).
pose proof Rr as(hp&old&fresh&warm&H&Al&Hi&BsFit&TxFit&Fence&Msg&First&BG&_).
destruct(Memory hp Me H Hi)as(next&Hn&Span&Ts&Dom&Byte&Old).
pose proof(reached_trans _ _ _ _ _ _ Site Visit)as Lookup;pose proof(reached_trans _ _ _ _ _ _ Sys Lookup)as Root.
pose proof(Y0g start lookup next M(Yac _ _ _ D)Root Hn)as An.
destruct(Ym4 input ctxt s0 k sys _ lookup D Sys Lookup)as(owner&BsL&Buf).
pose proof Tables as(h&o&f&w&_&_&_&_&_&_&_&_&B0&_).
assert(B:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals ex)(strlit "bs"))by(exact(proj2(Yai _ _(proj1 Qdh.block_pointer_after_init) (Yh guestFn_ext_code_of)ex _ lookup(proj1 Me)eq_refl Visit))).
rewrite B,B0 in BsL;injection BsL as<-.
assert(Rk:R lookup)by(eapply(YXt result lookup _ _ _ _ _ _ _ _ _ _ _ _ hp next Rr H Hn An Span);try assumption;now rewrite B,B0,BG).
pose proof(Yda4 result lookup hp next tx buf Cr H Hn(proj1 Span)ltac:(lia)Dom Byte Old)as Ck.
destruct(YdaB lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ck(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code)as(Rf&Cf).
pose proof(Ydbi result lookup bs pl rows n bo arr tx log builder msg fence first hp next Rr Ir H Hn(proj1 Span)Dom Byte(fun a _=>Old a))as Ik.
pose proof(Ydbq lookup codefin bs pl rows n bo arr tx log builder msg fence first cv Rk Ik(proj1 Order)(proj2 Order)(path_mapped _ _ _ _ M Root)Buf Code)as Ifin.
split;[eapply Ycs;[exact Exit|exact Rf]|exact(conj(YjJ codefin ef _ _ Exit Cf)(Yd1 codefin ef _ _ Exit Ifin))].
Qed.
End QajO.
Module QajP.
Import QaV Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qau Qfw Qa8.
Import alignment.
Import QcX.
Import alignment.
Import Qj9 QaK Qg2 Qxx QtD QgT QTC Qeh QajF QajI.
Theorem Ydbs input ctxt s0 k sys st last lower bs pl rows n bo arr tx log builder msg fence first buf target rv:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R st ->Yb2 st bs tx ->Ygb st tx buf ->w2n bs<=w2n buf ->w2n YG<=w2n bs ->Ya st(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->R last/\Ygb last tx buf/\Yb2 last bs tx.
Proof.
intros D start Sys Site U P R Tables Idx Cache Low Floor Addr High Fit Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
destruct(Yqn _ _ st last target rv Site(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- split;[eapply Ycs;[exact Eq|exact Tables]|exact(conj(YjJ st last _ _ Eq Cache)(Yd1 st last _ _ Eq Idx))].
- pose proof(Ycs st en _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)as Re.
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact Ms).
destruct(Yda1 en fin bs pl rows n bo arr tx log builder msg fence first target v Re(Yoa st en bs Entry(proj2 Idx))High Fit Me Key Mark)as(Rf&Bf).
pose proof(Ydbf en fin bs pl rows n bo arr tx log builder msg fence first v Re(Y47 st en tx Entry(proj1 Idx))Me Mark)as Af.
pose proof(Yda0 en fin bs pl rows n bo arr tx log builder msg fence first buf v Re(YjJ st en _ _ Entry Cache)Me Mark)as Cf.
pose proof(YaP _ _ _ _ AtW)as End;rewrite Read in End;cbn[snd]in End.
destruct(Ydbj input ctxt s0 k sys before done_ lower bs pl rows n bo arr tx log builder msg fence first buf rv D Sys AtW U P(Ycs fin before _ _ _ _ _ _ _ _ _ _ _ _ Next Rf)(Yd1 fin before _ _ Next(conj Af Bf))(YjJ fin before _ _ Next Cf)Low Floor Read ltac:(lia))as(Rw&Cw&Iw).
split;[eapply Ycs;[exact Exit|exact Rw]|exact(conj(YjJ done_ last _ _ Exit Cw)(Yd1 done_ last _ _ Exit Iw))].
Qed.
End QajP.
Module QajQ.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qbk Qao QaK Qay Qxx QtD QgT QTC QQf Qg2 Q3Y Qeh QajP QajO.
Theorem Ydbt input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let buf:=YD bs in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->R ex ->YcO ex bs ->Y1V ex tx ->Ygb ex tx buf ->Yal bs tx ->Ya ex(strlit "addr")target ->w2n Yy<=w2n target ->w2n target+20<=dimword 64 ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\Ygb ef tx buf/\Yb2 ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
apply(Ydbr input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(Yda2 mark after bs pl rows n bo arr tx log builder msg fence first target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y47 ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Y9j mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Yoa ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycs;[exact Hit|exact Ra]|exact(conj(YjJ after result _ _ Hit Ca)(Yd1 after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yda2 m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y47 after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y46 m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y9j m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Yoa after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Ydbs input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycs;[exact Final|exact Rf]|exact(conj(YjJ last result _ _ Final Cf)(Yd1 last result _ _ Final Ifin))].
Qed.
End QajQ.
Module QajR.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qbk Qao QaK Qay Qxx QtD QgT QQf QRg Q1u QR0 QajK Qeh QajJ QajO.
Theorem Ydbu input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in let buf:=YD bs in YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->R ex ->YZR ex bs target ->Ydae true ex tx target ->Ygb ex tx buf ->Yal bs tx ->Ya ex(strlit "addr")target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->R ef/\Ygb ef tx buf/\Yb2 ef bs tx.
Proof.
intros D start Sys Site R buf U P Time Floor Tables B A C Order Key Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
apply(Ydbr input ctxt s0 k sys ex ef target value bs pl rows n bo arr tx log builder msg fence first D Sys Site Tables C Order Key);[|exact Run].
intros mark after result rv Entry Addr Mark Ca After Tail.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(Ydaf true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YLM true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(Ydab mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YE0 ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycs;[exact Hit|exact Ra]|exact(conj(YjJ after result _ _ Hit Ca)(Yd1 after result _ _ Hit(conj(Ydbl false after tx target Aa)(Ydbm after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Ydaf false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YLM false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y46 m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ydab m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YE0 after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Ydbn input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycs;[exact Final|exact Rf]|exact(conj(YjJ last result _ _ Final Cf)(Yd1 last result _ _ Final Ifin))].
Qed.
End QajR.
Module Qgo.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaj Qgy Qg4 QaX QG Qad.
Import SourceSemantics.
Import QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qaj Qhf Qan QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qao QaK Qay QtD QRg QR0 Qeh QajQ QajR Q3H.
Definition Yd7 {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:=Yam s bs pl rows n bo arr tx log builder msg fence first/\ Ygb s tx(YD bs) /\Yb2 s bs tx.
Definition Yem {F}(s:state 64 F)bs tx(addr:word 64):= (w2n Yy<=w2n addr/\w2n addr+20<=dimword 64) \/(Ydae true s tx addr/\YZR s bs addr).
Lemma Yi1 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first:Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yd7 t bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R&C&I)G D B;split;[eapply YTs;eassumption|].
split;[eapply Yxa;[exact C|exact(f_equal snd G)|exact D|exact B|exact(f_equal fst G)]|exact(YFG s t _ _ I(f_equal snd G)D B(f_equal fst G))].
Qed.
Theorem Ydbv input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Ya ex(strlit "addr")target ->Yem ex bs tx target ->evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return value),ef) ->Yd7 ef bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start Sys Site U P Time Floor(R&C&A&B)Order Key[(High&Fit)|(Ap&Bp)]Run.
- exact(Ydbt input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R B A C Order Key High Fit Run).
- exact(Ydbu input ctxt s0 k sys ex ef lower target value bs pl rows n bo arr tx log builder msg fence first D Sys Site U P Time Floor R Bp Ap C Order Key Run).
Qed.
End Qgo.
Module QajS.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX Qae.
Import SourceSemantics.
Import QaT QaL Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaa Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qao Qgo Qaj4 QcN Q7s QajH Qfk Qbi.
Theorem Ydbw {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp addr:Yd7 s bs pl rows n bo arr tx log builder msg fence first ->Yem s bs tx addr ->Yn s hp ->globals t=globals s ->memaddrs t=memaddrs s ->be t=be s -> (forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Yd7 t bs pl rows n bo arr tx log builder msg fence first/\Yem t bs tx addr.
Proof.
intros(R&Cache&Idx)Key Ptr G Dom Byte Keep.
pose proof R as(h&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&_).
unfold Yn in H;rewrite Ptr in H;injection H as<-.
assert(Pt:Yn t hp)by(unfold Yn;now rewrite G).
split.
- split;[apply(YXt s t bs pl rows n bo arr tx log builder msg fence first hp hp R Ptr Pt Al(conj(N.le_refl _)Lim));try assumption;now rewrite G|].
split;[exact(Yda4 s t hp hp tx _ Cache Ptr Pt(N.le_refl _)ltac:(lia)Dom Byte Keep)|exact(Ydbi s t bs pl rows n bo arr tx log builder msg fence first hp hp R Idx Ptr Pt(N.le_refl _)Dom Byte(fun a _=>Keep a))].
- destruct Key as[High|(A&B)];[now left|right].
assert(Carry:forall base off,w2n base+off+8<=w2n hp -> (exists h item,Yn s h/\Yao s base off(Yq item) /\YaS s h item/\Yau item=20/\Y96 h item addr) ->exists h item,Yn t h/\Yao t base off(Yq item) /\YaS t h item/\Yau item=20/\Y96 h item addr).
{ intros base off End(h&item&P& (D&Cell) &Row&Size&Pos);unfold Yn in P;rewrite Ptr in P;injection P as<-.
exists hp,item;split;[exact Pt|split;[split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]|]].
split;[apply(YeU s t _ _ Row Dom Byte)|exact(conj Size Pos)].
intros b len a Seg[_ Top];pose proof Row as((Base&Wi&Str&Rep) &_).
destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&EndB);apply Keep;lia. }
exact(conj(Carry tx 8 ltac:(lia)A)(Carry bs 72 ltac:(lia)B)).
Qed.
End QajS.
Module QajT.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau QbC QrE.
Theorem Ydbx {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->forall k,List.In k YxW ->FLOOKUP(globals t)k=FLOOKUP(globals s)k.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
intros k InK;change(FLOOKUP(globals(Yj t))k=FLOOKUP(globals(Yj s))k);rewrite Exit,<-Entry.
exact(proj1(YpY en fin hp ret Me Ptr Al Limit Body)k InK).
Qed.
End QajT.
Module Q9a.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX Qad.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import QeF.
Import alignment.
Import Qao QaK QTC QR0.
Local Opaque guestAst Yi evaluate.
Definition account_key_phase {F}(initial:bool)(s:state 64 F)tx key:= (Y1V s tx/\w2n Yy<=w2n key/\w2n key+20<=dimword 64) \/Ydae initial s tx key.
Lemma account_key_phase_frame {F} phase(s t:state 64 F)tx key:Yj t=Yj s ->account_key_phase phase s tx key ->account_key_phase phase t tx key.
Proof. intros E[(A&Hi&Fit)|H];[left;exact(conj(Y47 s t tx E A)(conj Hi Fit))|right;exact(YLM phase s t tx key E H)]. Qed.
Theorem account_mark_step {F} phase(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first key:let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->account_key_phase phase s tx key ->mapped s ->Ya s(strlit "addr")key ->evaluate(Yec 8 "addr",s)=(None,t) ->R t/\(phase=true ->account_key_phase false t tx key).
Proof.
intros R Tables[(A&Hi&Fit)|H]M Key Run.
- destruct(Yda2 s t bs pl rows n bo arr tx log builder msg fence first key Tables A Hi Fit M Key Run)as(Rt&At).
split;[exact Rt|intros _;left;auto].
- destruct(Ydaf phase s t bs pl rows n bo arr tx log builder msg fence first key Tables H M Key Run)as(Rt&Post).
split;[exact Rt|intros ->;right;exact Post].
Qed.
End Q9a.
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
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy Qg4 QaX QG.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qay Qau Qfw Qa8.
Import alignment.
Import QeF.
Import alignment.
Import Qa9 Qbk Qao Qay Qxx QtD QgT QTC QQf Qg2 Q3Y QRg Q1u QR0 QajK Qeh QajJ Qgo.
Local Opaque guestAst Yi evaluate.
Import QajP QajK QajJ.
Theorem Ydby input ctxt s0 k sys ex mark after result rv target lower bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in let main:=Yh guestFn_process_unchecked_system_transaction in reached QG.entry_call start main sys ->reached main sys(Yh guestFn_ext_code_of)ex ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(main,sys))) ->w2n YG<=w2n bs ->let buf:=YD bs in Yd7 ex bs pl rows n bo arr tx log builder msg fence first ->Yal bs tx ->Yem ex bs tx target ->Yj mark=Yj ex ->Ya mark(strlit "addr")target ->evaluate(Yec 8 "addr",mark)=(None,after) ->Ygb after tx buf ->reached(Yh guestFn_ext_code_of)ex(YnI(Yh guestFn_get_account_optional))after ->evaluate(YnI(Yh guestFn_get_account_optional),after)=(Some(panSem.Return rv),result) ->Yd7 result bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros D start main Sys Site U P Time Floor buf(Tables&C&Tx&Bx)Order Mode Entry Addr Mark Ca After Tail.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions(set_structs ctxt(sourceInitialState input))guestAst s0 D)|exact(Qah.YQ guestAst(set_structs ctxt(sourceInitialState input))s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Me.
destruct Mode as[(High&Fit)|(A&B)].
{ rename Tx into A,Bx into B.
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(Yda2 mark after bs pl rows n bo arr tx log builder msg fence first target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Y47 ex mark tx Entry A)High Fit Mm Addr Mark)as(Ra&Aa).
pose proof(Y9j mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(Yoa ex mark _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycs;[exact Hit|exact Ra]|exact(conj(YjJ after result _ _ Hit Ca)(Yd1 after result _ _ Hit(conj Aa Ba)))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Yda2 m z bs pl rows n bo arr tx log builder msg fence first target Rm(Y47 after m tx Fm Aa)High Fit M2 K2 Write)as(Rz&Az).
pose proof(Y46 m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Y9j m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(Yoa after m _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Ydbs input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz(conj Az Bz)Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 High Fit Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycs;[exact Final|exact Rf]|exact(conj(YjJ last result _ _ Final Cf)(Yd1 last result _ _ Final Ifin))].
}
{
assert(Mm:mapped mark)by(change(mapped(Yj mark));rewrite Entry;exact Me).
destruct(Ydaf true mark after bs pl rows n bo arr tx log builder msg fence first target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YLM true ex mark tx target Entry A)Mm Addr Mark)as(Ra&Aa).
pose proof(Ydab mark after bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target(Ycs ex mark _ _ _ _ _ _ _ _ _ _ _ _ Entry Tables)(YE0 ex mark _ _ Entry B)(or_introl eq_refl)Mm Addr Mark)as Ba.
pose proof(path_mapped _ _ _ _ Me After)as Ma.
assert(Ka:Ya after(strlit "addr")target)by(destruct(Ydi mark after None _ _ Mark)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr).
destruct(Yze _ _ after result target rv After(proj1 Ma)Ka Tail)as[Hit|(m&z&last&v&K2&Fm&Write&Where&Read&Final)].
- split;[eapply Ycs;[exact Hit|exact Ra]|exact(conj(YjJ after result _ _ Hit Ca)(Yd1 after result _ _ Hit(conj(Ydbl false after tx target Aa)(Ydbm after bs target Ba))))].
- assert(M2:mapped m)by(change(mapped(Yj m));rewrite Fm;exact Ma).
pose proof(Ycs after m _ _ _ _ _ _ _ _ _ _ _ _ Fm Ra)as Rm.
destruct(Ydaf false m z bs pl rows n bo arr tx log builder msg fence first target Rm(YLM false after m tx target Fm Aa)M2 K2 Write)as(Rz&Az).
pose proof(Y46 m z bs pl rows n bo arr tx log builder msg fence first buf(Build_record_table 8 20 24 32) "addr" target Rm(YjJ after m _ _ Fm Ca) (or_introl eq_refl)eq_refl M2 K2 Write)as Cz.
assert(K3:Ya z(strlit "addr")target)by(destruct(Ydi m z None _ _ Write)as(pc&ls&sh&w&fin&En&Ev&Eq&Names);unfold Ya;rewrite Names;exact K2).
pose proof(Ydab m z bs pl rows n bo arr tx log builder msg fence first(Build_record_table 8 20 24 32) "addr" target Rm(YE0 after m _ _ Fm Ba)(or_introl eq_refl)M2 K2 Write)as Bz.
destruct(Ydbn input ctxt s0 k sys z last lower bs pl rows n bo arr tx log builder msg fence first buf target v D Sys(reached_trans _ _ _ _ _ _ Site Where)U P Rz Az Bz Cz ltac:(unfold buf;pose proof(proj1 Order);lia)Floor K3 Read Time)as(Rf&Cf&Ifin).
split;[eapply Ycs;[exact Final|exact Rf]|exact(conj(YjJ last result _ _ Final Cf)(Yd1 last result _ _ Final Ifin))].
}
Qed.
End QajU.
Module QdS.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qb9 Qa2 QbA QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import QmZ Qbs QQ ProtectedGlobal.
Import Qam Qe8 QlM QaU QmL QmY QZ Qaa QgP QadF Qty Qej Qao Qa6 Qaj Qc2 Qbm QbE Qnb Qbu.
Definition YnG(i:N):=i=24 \/i=32 \/i=40.
Lemma Yjs {F}(s t:state 64 F)ev:FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr") -> (forall i,YnG i ->Yl t ev i=Yl s ev i) ->Yae s ev ->Yae t ev.
Proof.
intros Key Cells(fp&Ptr&Low&Len&Fit);exists fp;unfold Y8;unfold Yl in Cells;rewrite Key,!Cells by(unfold YnG;auto);exact(conj Ptr(conj Low(conj Len Fit))).
Qed.
Lemma Yee {F}(s t:state 64 F)ev:Yx t=Yx s ->Yae s ev ->Yae t ev.
Proof. intro E;apply Yjs;[rewrite(f_equal snd E:globals t=globals s)|intros;unfold Yl;rewrite(f_equal fst E:memory t=memory s)];reflexivity. Qed.
Lemma Ydbz {F}(s t:state 64 F)f args p ls rt ev r:YdB Yd3Y f=true ->mapped s ->YF s ev ->QJ.entry_call s f args p ls rt ->evaluate(p,set_locals ls(dec_clock s))=(r,t) ->Yae s ev ->Yae t ev.
Proof.
intros Name M Ev Enter Run P.
destruct mark_slot_programs as(Calls&Globals);pose proof Enter as(vs&_&L&_);rewrite(proj1 M)in L.
set(en:=set_locals ls(dec_clock s))in*;pose proof(Yxj _ _ Calls f vs p ls rt Name L)as Check.
assert(Keep:forall i,List.In i[24;32;40] ->Yl t ev i=Yl s ev i).
{ intros i In;assert(Away:forall j,List.In j Y8l ->(ev+n2w i)%w<>(ev+n2w j)%w).
{ intros j J Eq;apply YdC in Eq;destruct In as[<-|[<-|[<-|[]]]],J as[<-|[<-|[<-|[<-|[]]]]];try discriminate Eq;try reflexivity. }
pose proof(YCY p en ev _ _ _(proj1 M)Ev(Yz6 _ _ Globals) (Yxj _ _ Calls)Check Away)as Safe.
exact(YhE p en _(proj1 M)Safe(p,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)r t Run). }
assert(Keys:forall k,List.In k(List.map strlit["scratch_ptr";"frame_mem_ptr"]) ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k K;pose proof((proj1(forallb_forall _ _))placed_slot_keys k K)as Q;exact(YbK k 5 f((proj1(forallb_forall _ _))Q f(Ym0 _ _ Name))vs p ls rt L en t r(proj1 M)Run). }
apply(Yjs s t ev);[apply Keys;cbn;auto|intros i I;apply Keep;destruct I as[->|[->| ->]];cbn;auto|exact P].
Qed.
Lemma Ydc0 {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->evaluate(Yh guestFn_stack_pop,s)=(r,t) ->Yah r ->Yae s ev ->Yae t ev.
Proof.
intros M Fr Ev Run Flow P;destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Flow.
- destruct(Yl s ev 16)as[sp]eqn:Sp.
assert(Read:eval s(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye4 s ev 16 sp Ev);[apply(Ycn s ev 16 M Fr);[lia|reflexivity]|exact Sp]).
destruct(YFR s t ev sp rv Ev Read Run)as(Gl&_&Rest).
apply(Yjs s t ev);[now rewrite Gl| |exact P].
intros i I;unfold Yl;apply Rest;intro Eq;apply YdC in Eq;unfold YnG in I;change(dimword 64)with 18446744073709551616 in*;intuition lia.
- exact(Yee s t ev(YQ0 s t tag ex(proj1 M)Run)P).
Qed.
Lemma Ydc1 {F}(s t:state 64 F)ev r:mapped s ->YH ev ->YF s ev ->Yg8 s ev -> (forall v,FLOOKUP(locals s)(strlit "v")=Some v ->N.of_nat(List.length(flatten v))<=4) ->evaluate(Yh guestFn_stack_push,s)=(r,t) ->Yah r ->Yae s ev ->Yae t ev.
Proof.
intros M Fr Ev Stack Width Run Flow P.
destruct Stack as(base&sp&cap&fp&top&B&Sp&Cap&Size&Limit&Low&Gap&High&Bottom&Floor&Ordered&Top).
assert(Off:forall i,YnG i ->w2n(ev+n2w i)%w=w2n ev+i).
{ intros i I;unfold YnG in I;rewrite Yo by(pose proof(proj1(proj2 Fr))as EndFr;change(w2n ev+280<=2965299200)in EndFr;change(dimword 64)with 18446744073709551616;lia);reflexivity. }
assert(Free:forall i,YnG i ->YdBi ev(ev+n2w i)%w).
{ intros i I j[<-|[<-|[<-|[]]]]E;unfold YnG in I;apply YdC in E;try reflexivity;try(change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Yjs s t ev);[| |exact P].
{ refine(YbN _ _(YbK _ 6) (Yh guestFn_stack_push)_ s t _(proj1 M)Run);vm_compute;reflexivity. }
destruct r as[[| | | |rv|tag exn|evt]|];try contradiction Flow.
- intros i I;unfold Yl;destruct(N.lt_ge_cases(w2n sp)(w2n cap))as[Room|Full].
+apply(Y0z s t ev base cap sp rv M Fr Ev B Sp Cap Room(proj2 Limit)ltac:(pose proof(w2n_lt ev);lia)Width Run);[right;rewrite Off by exact I;lia|apply(Free i I);cbn;auto].
+destruct(N.lt_ge_cases(w2n cap)1024)as[Grow|Max].
*exact(proj1(YdBn s t ev sp cap fp top rv M Fr Ev Sp Cap High Bottom Floor Ordered ltac:(lia)ltac:(lia)Width Run)_ ltac:(rewrite Off by exact I;lia) (Free i I)).
*destruct(YbV5 s t ev sp cap _ M Fr Ev Sp Cap Max Full Run)as([Bad|Bad] &_);discriminate Bad.
- change(tag=strlit "EvmErr")in Flow;subst tag;intros;destruct(YRt s t ev sp cap exn M Fr Ev Sp Cap Size(proj2 Limit)Run)as(_&_&Eq);unfold Yl;now rewrite(f_equal fst Eq:memory t=memory s).
Qed.
End QdS.
Module QajV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qad Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Qyo Q9V Qay QDn Qbi Qaiq QgT Qaiu QaK.
Theorem Ydc2 {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret:let buf:=YD bs in let R:=fun u=>Yam u bs pl rows n bo arr tx log builder msg fence first in R s ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->mapped s ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->forall a,w2n Yy<=w2n a ->memory t a=memory s a.
Proof.
intros buf R Tables Lo Floor M Buf Run a High.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Lim&BsFit&TxFit&Fence&Msg&First&_).
assert(Bound:w2n buf+64<=w2n Yy)by lia.
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exact(f_equal(fun pair=>fst pair a)Data).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(Ge:globals en=globals s)by exact(f_equal snd Before).
assert(Re:R en).
{ refine(YXt s en _ _ _ _ _ _ _ _ _ _ _ _ hp hp Tables Ptr _ Al(conj(N.le_refl _)Lim)_ _ _ _ _).
- unfold Yn;now rewrite Ge.
- now rewrite Ge.
- now rewrite Ge.
- rewrite(proj2 Me);exact(eq_sym(proj2 M)).
- exact(reached_byte_order _ _ _ _ At).
- intros x _;exact(f_equal(fun pair=>fst pair x)Before). }
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt Yy);lia)Make)as(Gz&Around);assert(Rentry:R entry)by(eapply(Ycs en entry);[reflexivity|exact Re]);pose proof(YdZw entry z bs pl rows n bo arr tx log builder msg fence first Rentry Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Rz end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
assert(Ru:R u)by(eapply(Ycs z u);[unfold u;reflexivity|exact Rz]).
assert(Member:List.In code_row tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
rewrite Mem,(Yda9 u mid bs pl rows n bo arr tx log builder msg fence first code_row "k" buf Ru Member Mu Key Write a High).
change(memory z a=memory s a);rewrite(Around a ltac:(right;lia));exact(f_equal(fun pair=>fst pair a)Before).
Qed.
Import Qao.
End QajV.
Module QajW.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qao.
Local Opaque guestAst Yi evaluate.
Import Qao QkZ.
Example ext_keeps_frame_pointer:keeps_key YZL Yb6f(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
End QajW.
Module QajX.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qhz Qa1 Qax QU.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition normal_or_return(r:option(result 64)) :=match r with None|Some(panSem.Return _)=>True|_=>False end.
Import QaA.
Theorem Ydc3 {F}(s t:state 64 F)sp v:code s=Yi ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->evaluate(Yh guestFn_rlp_validate_items,s)=(Some(panSem.Return v),t) ->FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord sp).
Proof.
intros C Ptr E.
unfold Yh in E;cbn[guestFn_rlp_validate_items body]in E.
destruct(Ybc _ _ _ _ _ _ _ _ E)as(args&pc&ls&rt&mark&z&u& [= <-] &L&Call&Rest& ->).
rewrite C in L.
destruct(mark_result pc ls rt s z sp mark L Ptr Call)as[-> ->].
destruct(returned_decl _ _ _ _ _ _ _ Rest)as(zero&y& [= <-] &Body& ->).
match type of Body with evaluate(Seq ?handler _,?entry)=_=>set(start:=entry)in*;set(h:=handler)in*end.
assert(No:forall(a b:state 64 F)v,evaluate(h,a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YaCs _ _ _ _ _ _ a b _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdA _ _ _ _ _ No Body)as(middle&Hand&Tail).
destruct(YaCs _ _ _ _ _ _ start middle _ Hand I)as(vs&body0&ls0&sh&result0&parsed&A&L0&Run&_& ->).
assert(Cp:code parsed=Yi)by(rewrite(evaluate_code_invariant _ _ _ _ Run);exact C).
assert(NoR:forall(a b:state 64 F)v,evaluate(panLang.Call(Some(None,None)) (strlit "scratch_release") [Var Local(strlit "mark")],a)<>(Some(panSem.Return v),b)).
{ intros a b w H;destruct(YbM _ _ _ _ _ H I)as(? & ? & ? & ? & ? & ? &_&_&_&Bad&_);discriminate. }
destruct(YdA _ _ _ _ _ NoR Tail)as(released&Rel&Finish).
destruct(YbM _ _ _ _ _ Rel I)as(args' &pc' &ls' &rt' &v' &done0&Args&Look&Ran&_& ->).
assert(Va:Ya start(strlit "mark")sp).
{ unfold start,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. }
cbn[extra.OPT_MMAP eval set_locals locals]in Args;rewrite Va in Args;injection Args as<-.
cbn[set_locals code]in Look;rewrite Cp in Look.
destruct(YaCt _ _ _ _ _ _ _ Look Ran)as[G Mem].
pose proof(Yp5 _ _ _ Finish)as Final. subst y.
change(FLOOKUP(globals done0)(strlit "scratch_ptr")=Some(ValWord sp));rewrite G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QajX.
Module QEv.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbr QT Qag Qda QajX QN.
Local Opaque evaluate Yi.
Definition scratch_key:=strlit "scratch_ptr".
Definition YmG(sp:word 64)(g:fmap mlstring(panSem.v 64)):=FLOOKUP g scratch_key=Some(ValWord sp).
Lemma YWb sp g k v:YaD4 Global k=true ->YmG sp g ->YmG sp(g|+ (k,v)).
Proof. intros Ok V;apply bool_decide_spec in Ok;unfold YmG,scratch_key in*;rewrite FLOOKUP_UPDATE;destruct(decide _);congruence||tauto. Qed.
Definition Ydc4:=List.map strlit["acct_empty";"acct_new";"alloc";"get_code";"heap_mark";"heap_release";"htab_find_leaf";"htab_first_diff";"htab_get";"htab_grow";"htab_new_internal";"htab_new_leaf";"htab_new_node";"htab_set";"keccak256";"keccak_absorb_block";"keccak_f1600";"key_to_nibbles";"memcpy";"memeq";"memzero";"mpt_fail";"nodedb_lookup";"record_pre_state_read";"rlp_fail";"rlp_item_header";"rlp_item_total_unchecked";"rlp_read_length";"scratch_mark";"sk_make";"trap_with";"trie_lookup";"trie_walk";"ws_account_leaf";"ws_get_code"].
Definition Ydc5 f:=existsb(fun g=>bool_decide(f=g))Ydc4.
Example scratch_pure_closed:forallb(Qag.entry_ok scratch_key Ydc5)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition Ydc6 f:=bool_decide(f=strlit "rlp_validate_items") ||Ydc5 f.
Lemma Ydc7 {F} sp:@YsZ(YmG sp)F Ydc6.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold Ydc6 in Q;apply orb_true_iff in Q as[V|Pure].
- apply bool_decide_spec in V;subst f.
assert(Fn:FLOOKUP Yi(strlit "rlp_validate_items")=Some([(strlit "p",One);(strlit "len",One)],(Yh guestFn_rlp_validate_items,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(Ydc3(set_locals ls s)t sp v(proj1 M)S E).
- destruct(FLOOKUP Yi f)as[[args[b shape]]|]eqn:Decl;unfold lookup_code in L;rewrite Decl in L;[|discriminate L].
destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
unfold YmG in*;rewrite(Yap _ _ scratch_pure_closed(_,set_locals ls s)(proj1 M)(YazW _ _ _ _ _ _ scratch_pure_closed Decl Pure)_ _ E);exact S.
Qed.
Definition Ydc8:=List.map strlit["rlp_item_total";"rlp_list_count";"rlp_item";"rlp_decode_fully";"rlp_list_to_slices"].
Definition Ydc9:=Eval vm_compute in fold_left YqW Ydc8 Ydc6.
Lemma YdcA {F} sp:@YsZ(YmG sp)F Ydc9.
Proof. exact(Ypn YqW(@YsZ(YmG sp)F) (@YDr(YmG sp)(YWb sp)F)Ydc8 Ydc6(Ydc7 sp)). Qed.
End QEv.
Module QajY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QN QQ QJ QhS QT QkC.
Open Scope N_scope.
Local Opaque evaluate.
Import QDL QBr Qa1 QaP.
Import asm.
Import lemmas.
Import panLang.
Import QDL QCp QaMj QtJ QaMi Qbn QaP.
Example mpt_fail_safe:safe_caught_callee 4(strlit "mpt_fail")=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi.
Import QEv QaMk Qda Qbr Qa1.
Lemma YdcB {F}(s t:state 64 F)sp r:mapped s ->YmG sp(globals s) ->evaluate(YcOU,s)=(r,t) ->YaZ r ->r=None/\YmG sp(globals t).
Proof.
intros M Ptr E Flow;pose proof(proj1 M)as C.
unfold YcOU,YagO in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A;[|injection E as<- <-;contradiction].
destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock s=?0)eqn:Zero;[injection E as<- <-;contradiction|apply N.eqb_neq in Zero];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,set_locals ls(dec_clock s)))as[[res|]z]eqn:Body;[destruct res as[| | | |v|tag ex|evt]|];try solve[injection E as<- <-;contradiction].
- destruct(negb _)in E;[injection E as<- <-;contradiction|];destruct(is_valid_value _ _ _ _)in E;injection E as<- <-;[|contradiction].
split;[reflexivity|rewrite C in L;exact(YdcA sp(strlit "rlp_decode_fully")eq_refl vs b ls sh L(dec_clock s)z v M Ptr Body)].
- destruct(bool_decide _)in E.
+destruct(FLOOKUP _ _)in E;[|injection E as<- <-;contradiction].
destruct(_&&_)%bool in E;[|injection E as<- <-;contradiction].
exfalso;eapply YcOd;[|exact E|exact Flow];exact(eq_trans(evaluate_code_invariant _ _ _ _ Body)C).
+injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;rewrite C in L;exact(YcOa 15 _((proj1(forallb_forall _ _))decoder_rlp_errors _(or_introl eq_refl))_ _ _ _ L(set_locals ls(dec_clock s))z _ C Body).
Qed.
Example decoder_tail_scratch_check:arena_check Ydc9 account_tail=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdcC {F}(s t:state 64 F)sp v:mapped s ->YmG sp(globals s) ->evaluate(decoder_body,s)=(Some(panSem.Return v),t) ->YmG sp(globals t).
Proof.
intros M Ptr E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(x&u&_&E1& ->).
destruct(returned_decl _ _ _ _ _ _ _ E1)as(y&z&_&E2& ->).
lazymatch type of E2 with evaluate(_,?st)=_=>set(en:=st)in*end.
change(evaluate(Seq YcOU account_tail,en)=(Some(panSem.Return v),z))in E2.
rewrite evaluate_eqn in E2;cbn[evaluate_body]in E2;rewrite fix_clock_evaluate in E2.
destruct(evaluate(YcOU,en))as[[r|]mid]eqn:Call.
- injection E2 as -> <-;destruct(YdcB en mid sp _ M Ptr Call Logic.I)as[Bad _];discriminate Bad.
- destruct(YdcB en mid sp _ M Ptr Call Logic.I)as[_ V].
exact(Yps _(YWb sp)_(YdcA sp)_ decoder_tail_scratch_check mid z _(YI _ _ _ _ Call M)V E2 Logic.I).
Qed.
End QajY.
Module QMm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import Qbr QT QCp QajY Qda QQ QEv QN.
Local Opaque evaluate Yi.
Definition YdcD f:=bool_decide(f=strlit "decode_account_from_leaf") ||Ydc5 f.
Lemma YdcE {F} sp:@YsZ(YmG sp)F YdcD.
Proof.
intros f Q vs pc ls sh L s t v M S E;unfold YdcD in Q;apply orb_true_iff in Q as[D|Pure].
- apply bool_decide_spec in D;subst f.
assert(Fn:FLOOKUP Yi(strlit "decode_account_from_leaf")=Some([(strlit "p",One);(strlit "n",One);(strlit "acct_out",One)],(decoder_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite Fn in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate L].
exact(YdcC(set_locals ls s)t sp v M S E).
- exact(Ydc7 sp f(proj2(orb_true_iff _ _)(or_intror Pure))vs pc ls sh L s t v M S E).
Qed.
Definition YdcF:=List.map strlit["ws_get_account_optional";"get_pre_state_account_optional";"get_account_optional";"get_account"].
Definition YdcG:=Eval vm_compute in fold_left YqW YdcF YdcD.
Example ext_scratch_check:arena_check YdcG(Yh guestFn_ext_code_of)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdcH {F}(s t:state 64 F)sp v:mapped s ->YmG sp(globals s) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->YmG sp(globals t).
Proof.
intros M Sp Run.
pose proof(Ypn YqW(@YsZ(YmG sp)F) (@YDr(YmG sp)(YWb sp)F)YdcF YdcD(YdcE sp))as Env.
exact(Yps _(YWb sp)_ Env _ ext_scratch_check s t _ M Sp Run Logic.I).
Qed.
End QMm.
Module QajZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qag Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qhf Qag QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qao.
Local Opaque guestAst Yi evaluate.
Import Qao QMm QEv Qcn QaG Ql3.
Definition YdcI f:=Ydc5 f||existsb(fun g=>bool_decide(f=g))(List.map strlit["_rlp_validate_items_body";"decode_account_from_leaf";"ext_code_of";"get_account";"get_account_optional";"get_pre_state_account_optional";"rlp_decode_fully";"rlp_item";"rlp_item_total";"rlp_list_count";"rlp_list_to_slices";"rlp_validate_items";"scratch_alloc";"scratch_release";"ws_get_account_optional"]).
Definition live_keys:=List.map strlit["ev";"cur_cont";"evm_empty";"frame_mem_ptr"].
Example ext_live_keys:forallb(fun k=>forallb(Qag.entry_ok k YdcI)(functions guestAst) &&keeps_key k YdcI(Yh guestFn_ext_code_of))live_keys=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YdcJ {F}(s t:state 64 F)ev rec v:mapped s ->Ya7 s ev rec ->child_arena s rec -> (forall i,i<280 ->Yl t ev i=Yl s ev i) ->evaluate(Yh guestFn_ext_code_of,s)=(Some(panSem.Return v),t) ->Ya7 t ev rec/\child_arena t rec.
Proof.
intros M(Active&Cont& (w&Empty) &base&height&cap&fp&top&B&H&C&Hc&Cf&Bl&Br&Top&Fp&Low&Ord&Bound) (fp' &sp' &Fp' &Sp' &Fit)Fields Run.
assert(G:forall k,List.In k live_keys ->FLOOKUP(globals t)k=FLOOKUP(globals s)k).
{ intros k In;pose proof((proj1(forallb_forall _ _))ext_live_keys k In)as Checks;apply andb_true_iff in Checks as[Closed Check];exact(Yap _ _ Closed(_,s)(proj1 M)Check _ _ Run). }
assert(Pt:FLOOKUP(globals t)(strlit "scratch_ptr")=Some(ValWord top))by(exact(YdcH s t top v M Top Run)).
rewrite Top in Sp';injection Sp' as<-.
assert(Ft:FLOOKUP(globals t)(strlit "frame_mem_ptr")=Some(ValWord fp))by(rewrite G;[exact Fp|unfold live_keys;cbn[List.In List.map];tauto]).
rewrite Fp in Fp';injection Fp' as<-.
split;[|exists fp,top;auto].
unfold Ya7,YF;split;[rewrite G;[exact Active|left;reflexivity]|split;[rewrite G;[exact Cont|right;left;reflexivity]|split]].
- exists w;rewrite G;[exact Empty|right;right;left;reflexivity].
- exists base,height,cap,fp,top;rewrite !Fields by lia;repeat split;tauto.
Qed.
End QajZ.
Module Qaja.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qab QU.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import QaD Qax.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qbe Qak Q6t QPV Qbc Qaj Qac Qec QcU QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Q9V Qay Qjm QxH QgT QAs QIR Qb0 Qao QaK Qaiq Q3H.
Theorem YdcK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first ret floor child account storage:let buf:=YD bs in mapped s ->Yam s bs pl rows n bo arr tx log builder msg fence first ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord buf) ->w2n bs+80<=w2n buf ->w2n buf+64<=w2n tx ->YH child ->Yfs s floor child account storage ->Ybh s child msg ->evaluate(getcode,s)=(Some(panSem.Return ret),t) ->exists top,Yfs t top child account storage.
Proof.
intros buf M G Buf Lo Floor Fr Rows Links Run.
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Run))))as Byte.
destruct(YPZ _(Yb3 8)_ _ _(proj1 get_code_read_prefix)s t ret(proj1 M)Run)as[Data|(en&last&At&Body&Before&Final)].
- exists floor;exact(child_rows_data s t floor child account storage(f_equal fst Data)Dom Byte Rows).
- pose proof(path_mapped _ _ _ _ M At)as Me.
assert(De:memaddrs en=memaddrs s)by(rewrite(proj2 Me);exact(eq_sym(proj2 M))).
assert(Be:be en=be s).
{ clear -At;induction At;[reflexivity|];rewrite<-IHAt;destruct H;try reflexivity;try match goal with E:evaluate(_,_) = (_,_) |- _=>exact(proj1(proj2(proj2(evaluate_invariants _ _ _ _ E))))end. }
pose proof(YTs s en bs pl rows n bo arr tx log builder msg fence first G Before De Be)as Ge0.
pose proof(child_rows_data s en floor child account storage(f_equal fst Before)De Be Rows)as Re.
pose proof(Yox s en child msg(f_equal fst Before)Links)as Le.
rewrite(proj1 code_insert_suffix)in Body.
destruct(Ybc _ _ _ _ _ _ _ _ Body)as(vs&b&ls&rt&val&z&last' &A&L&Make&Tail&Close).
destruct(YfD val(YpH _ _ _ _ _ _ _ _ _ _ _ _ _ Body A L Make))as[key ->].
assert(Fn:FLOOKUP Yi(strlit "sk_make")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_sk_make,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Me)Fn L)as ->.
pose proof(f_equal snd Before:globals en=globals s)as Ge.
lazymatch type of Make with evaluate(_,?entry)=_=>assert(Sk:FLOOKUP(globals entry)(strlit "sk_buf")=Some(ValWord buf))by(change(FLOOKUP(globals en)(strlit "sk_buf")=Some(ValWord buf));rewrite Ge;exact Buf);pose proof(YRf entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as Id;assert(EqualKey:key=buf)by(now injection Id);destruct(YjT entry z buf(ValWord key)(proj1 Me)Sk ltac:(pose proof(w2n_lt tx);lia)Make)as(Gz&Around);destruct(YdBf entry z bs pl rows n bo arr tx log builder msg fence first child floor account storage(Ycs en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0)(Yi2 en entry _ _ _ _ eq_refl Re)Le Fr(conj Lo Floor)(proj1(evaluate_invariants _ _ _ _ Make))(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as(Rz&Lz);pose proof(YdZw entry z bs pl rows n bo arr tx log builder msg fence first(Ycs en entry _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ge0)Lo Floor Gz(proj1(evaluate_invariants _ _ _ _ Make)) (proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))Around)as Gz0 end.
lazymatch type of Tail with evaluate(_,?bound)=_=>set(u:=bound)in*end.
destruct(YaE(Yec 40 "k")_ _ _ _ eq_refl Tail)as(mid&Write&Last).
assert(Mu:mapped u)by exact(YI _ _ _ _ Make Me).
assert(Key:Ya u(strlit "k")buf)by(rewrite<-EqualKey;unfold u;apply YaT).
pose proof(Ycs z u bs pl rows n bo arr tx log builder msg fence first eq_refl Gz0)as Runtime.
pose proof(Yi2 z u _ _ _ _ eq_refl Rz)as Ru.
destruct(YFI u bs pl rows n bo arr tx log builder msg fence first child floor account storage Runtime Ru(proj1 Lz)(proj2 Lz))as(h&H&Al&Lim&R).
pose proof(YdBW u mid bs pl rows n bo arr tx log builder msg fence first h child account storage(Build_record_table 40 52 56 8)buf "k" Mu Runtime H Fr R(proj1 Lz)(proj2 Lz)ltac:(cbn;tauto)Key Write)as Rm.
pose proof(YI _ _ _ _ Write Mu)as Mm;pose proof(YI _ _ _ _ Run M)as Mt.
pose proof(YdD _(Yb3 8)YI0(proj2 code_insert_suffix)_ _ _(proj1 Mm)Last)as LastData.
assert(All:Yx t=Yx mid)by(rewrite Final,Close;exact LastData).
pose proof(f_equal fst All:memory t=memory mid)as Mem;pose proof(f_equal snd All:globals t=globals mid)as Gl.
exists h;apply(child_rows_data mid t h child account storage Mem);[now rewrite(proj2 Mt),(proj2 Mm)| |exact Rm].
pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Write))))as Bm;pose proof(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Make))))as Bz.
rewrite Byte,Bm;change(be s=be z);rewrite Bz;exact(eq_sym Be).
Qed.
End Qaja.
Module Qajb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qae Qab QU Qat.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau QbC Qbi QsM QaC.
Theorem YdcL {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->forall b len a,YS bs pl rows n bo arr tx log builder fence first b len ->YC b len a ->memory t a=memory s a.
Proof.
intros Tables Member M K Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Limit&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bound).
destruct(Ybq s tx tx_rows fresh row Tx Member)as(pre&item&post&ListEq& (Slot&_)).
assert(In:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Yl4 s t _ name tx(Yq item)key(proj1 M)TG Slot K Run)as(en&fin&ret&T&Key&V&Entry&Body&Exit).
assert(Me:mapped en)by(change(mapped(Yj en));rewrite Entry;exact M).
assert(Ptr:Yn en hp)by(change(Yn(Yj en)hp);rewrite Entry;exact H).
destruct(proj1 Group item In)as(Ready&Apart).
assert(Re:Ybi en hp item).
{ pose proof(Yly s en hp hp _ _ Group(N.le_refl _) (f_equal(@memaddrs 64 F)Entry) (f_equal(@be 64 F)Entry) (fun r b n a _ _ _=>f_equal(fun st:state 64 F=>memory st a)Entry))as Eg.
exact(proj1(proj1 Eg item In)). }
intros b len a Own Cell;destruct(Bound b len Own)as(Low&Size&End).
change(memory(Yj t)a=memory(Yj s)a);rewrite Exit,<-Entry.
exact(Yla en fin hp item key(n2w 1)ret Re Ptr Limit Me T Key V Body b len a Low Size End(proj1(YfK _ _)Apart b len Own)Cell).
Qed.
End Qajb.
Module Qajc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QeF QaT Qab QU Qat Qaa.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG Qat Qjm Qb0 Qao Qbu QaK Q3H Qau QoL QcN Qa8 Qgm Qaiu Qajb.
Lemma YY9 {F}(s:state 64 F)hp next r:YaS s hp r ->w2n hp<=w2n next ->YaS s next r.
Proof.
intros((Base&Wi&Str&Rep) &Shape)Le;split;[|exact Shape].
split;[exact Base|split;[exact Wi|split;[exact Str|]]].
exact(Yma s s hp next _ _ _(table_lanes r)_ Rep Le Wi eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
Qed.
Lemma YdcM {F}(s:state 64 F)hp next child a b:Yfs s hp child a b ->w2n hp<=w2n next ->Yfs s next child a b.
Proof.
intros(A&B&Wa&Wb&Ra&Rb&Sep)Le.
exact(conj A(conj B(conj Wa(conj Wb(conj(YY9 s hp next a Ra Le)(conj(YY9 s hp next b Rb Le)Sep)))))).
Qed.
Lemma YdcN {F}(s t:state 64 F)child msg(fence first:word 64):YH child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first -> (forall a,scratchStart<=w2n a ->memory t a=memory s a) -> (forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->Ybh s child msg ->Ybh t child msg.
Proof.
intros(Hi&Fit&Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->Y8(memory t)child i=Y8(memory s)child i).
{ intros i Small;unfold Y8;f_equal;apply Above;rewrite Yo by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Small;unfold Y8;f_equal;apply Below;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
unfold Ybh in*;rewrite !C,!B by lia;exact Links.
Qed.
Theorem YdcO {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first row name key child:Yam s bs pl rows n bo arr tx log builder msg fence first ->List.In row tx_rows ->mapped s ->Ya s(strlit name)key ->evaluate(Yec(record_offset row)name,s)=(None,t) ->YH child ->Ybh s child msg ->Ybh t child msg.
Proof.
intros R Member M Key Run Fr Links;pose proof R as(h&old&fresh&warm&H&Al&Lim&Bs&Tx&Fence&Msg&First&_).
apply(YdcN s t child msg fence first Fr Fence Msg);[| |exact Links].
- exact(Yda9 s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run).
- intros a Lo End;exact(YdcL s t bs pl rows n bo arr tx log builder msg fence first row name key R Member M Key Run fence(w2n first-w2n fence)a(or_intror(conj eq_refl eq_refl))ltac:(unfold YC;lia)).
Qed.
End Qajc.
Module Qajd.
Import Qaa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT Qaa.
Local Opaque guestAst Yi.
Import lemmas.
Import Qaa Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qao Qb0.
Local Opaque guestAst Yi evaluate.
Import Qb0 Qbu Qao.
Lemma ordered_region_links {F}(s t:state 64 F)child msg(fence first:word 64):YH child ->w2n fence<=w2n msg ->w2n msg+176<=w2n first -> (forall a,w2n child<=w2n a ->memory t a=memory s a) -> (forall a,w2n fence<=w2n a ->w2n a+8<=w2n first ->memory t a=memory s a) ->Ybh s child msg ->Ybh t child msg.
Proof.
intros(Hi&Fit&Al)Lo End Above Below Links.
assert(C:forall i,i<280 ->Y8(memory t)child i=Y8(memory s)child i).
{ intros i Small;unfold Y8;f_equal;apply Above;rewrite Yo by(change(w2n child+280<=2965299200)in Fit;change(dimword 64)with 18446744073709551616;lia);lia. }
assert(B:forall i,i+8<=176 ->Y8(memory t)msg i=Y8(memory s)msg i).
{ intros i Small;unfold Y8;f_equal;apply Below;rewrite Yo by(pose proof(w2n_lt first);lia);lia. }
unfold Ybh in*;rewrite !C,!B by lia;exact Links.
Qed.
End Qajd.
Module Qaje.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QaX.
Import SourceSemantics.
Import QaT.
Local Opaque guestAst Yi.
Import lemmas.
Import Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qao.
Local Opaque guestAst Yi evaluate.
Import Qbu Qao.
Definition ordered_message_handles {F}(s:state 64 F)(bs msg:word 64):=w2n bs<=w2n(Y8(memory s)msg 152) /\w2n bs<=w2n(Y8(memory s)msg 160).
End Qaje.
Module Qajf.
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
Import QT QN QU QQ QZ Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import Qbu Qcl QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QAs ProtectedGlobal.
Import Qab QLu QaM QIL Qp6 QZV Qg7 QaT Qdj Qau Qat Qadn Qad8 QgJ Q6E Qad Qbi Qa8 Qx7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qadw Qadx.
Theorem YdcP {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first value ret:YH ev ->YH root ->mapped s ->let tab:=Y8(memory s)ev 168 in Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yep s tab ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top&Ptr&Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Zero Tab Val Run.
destruct(YFI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yq a=tab)by(unfold tab;congruence).
assert(Field:Yl s msg 152=panSem.Word tab)by(unfold tab;rewrite Av;apply Ybt).
pose proof(YdEL s t bs pl rows n bo arr tx log builder msg fence first warm_fields(Build_record_table 152 20 24 4)tab value ret Tables(or_introl eq_refl)Field M Tab Zero Val Run)as(New&Regions&High).
exact High.
Qed.
Theorem YdcQ {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=Y8(memory s)ev 168 in Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->YdEN s tab ->YdEs s tab key ->w2n key+20<=dimword 64 ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B))Space HighKey Fit Tab K V Run.
destruct(YFI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yq a=tab)by(unfold tab;congruence).
assert(Field:Yl s msg 152=panSem.Word(Yq a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybt).
rewrite<-Addr in Space,Tab.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
assert(Sep:YAZ(Yq a)(array_order(table_arrays_at a))(Yc5(table_arrays_at a))key(Yau a)).
{ destruct HighKey as[HighKey|Rel].
2:{ rewrite<-Addr in Rel. destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
destruct Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Y8 in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia). now rewrite Wa. }
left;unfold YbZV;change(w2n(array_order(table_arrays_at a))+(Yc5(table_arrays_at a)+1)*8<=w2n hp)in End;change(w2n hp<=scratchStart)in Limit;lia. }
rewrite<-Wa in Fit;pose proof(YdBR s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YC;lia].
apply(proj1(YfK(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcI s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
exact High.
Qed.
Theorem YdcR {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key value ret:YH ev ->YH root ->mapped s ->let tab:=Y8(memory s)ev 168 in Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->Yx5 s tab key ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros EvFr Fr M tab((hp0&fp&top& (Hp0&Fp&Top) &Ord) &Ar& (Ev&Cur&Empty&Stack) & (Av&Sv) &a&b&Tables& (floor&Rows) & (A&B)) (start&Start&Rel)Tab K V Run.
destruct(YFI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(hp&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&Rb&Apart&Ca&Cb).
assert(Addr:Yq a=tab)by(unfold tab;congruence).
assert(Field:Yl s msg 152=panSem.Word(Yq a))by(rewrite Addr;unfold tab;rewrite Av;apply Ybt).
rewrite<-Addr in Tab,Rel;unfold Yn in Start,H;rewrite H in Start;injection Start as<-.
pose proof(proj1 Ra)as Ready;pose proof Ready as(Base&Width&Wide&Contents);pose proof Contents as(_&_&_&_&End&_).
destruct Contents as(_&_&_&_&_&pos&next&live&slots&Lay&Header&_).
pose proof Lay as(_&_&_&_&_&_&_&_&_&_&_&Order).
destruct(Header 80 _(or_intror(or_intror(or_introl eq_refl))))as(_&Cap).
unfold Y8 in Rel;unfold Yl in Order,Cap;rewrite Order,Cap in Rel;cbn[theWord]in Rel.
rewrite w2n_n2w,N.mod_small in Rel by(pose proof(w2n_lt hp);lia);rewrite<-Wa in Rel.
destruct(YdEm s _ hp _ _ _ pos _ key _ _ Lay End Al Limit Rel)as(Sep&Fit).
pose proof(YdBR s t hp a key value ret Ra H Limit Sep Fit M Tab K V Run)as Keep.
pose proof(proj2(proj2(proj2 Ready)))as Contents.
assert(High:forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr).
{ intros addr Big;apply(Keep addr 8 addr(or_introl Big));[|unfold YC;lia].
apply(proj1(YfK(fun base len=>base=addr/\len=8)a));[|exact(conj eq_refl eq_refl)].
intros base len c width[-> ->]Seg;right;destruct(YcI s hp _ _ _ _ Contents Base Wide c width Seg)as(_&_&Roof);lia. }
exact High.
Qed.
End Qajf.
Module Qajg.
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
Import QU QQ QiF Qc2 Qao Qa3 Qoa Qa6 QJ QaM Qbm.
Import alignment.
Import Qbu Qcl QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa8.
Import Qab QLu QaM QIL Qp6 Qg7 QaT Qau Qbk QaD QCb Qady Qajf Qad.
Theorem YdcS {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:YH child ->YH root ->mapped s ->Ygh s child rec root bs pl rows n bo arr tx log builder msg fence first ->YdEu s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall addr,w2n Yy<=w2n addr ->memory t addr=memory s addr.
Proof.
intros Fr Root M Live Empty Run.
set(tab:=Y8(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycn s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybt s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Ygh en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Yo0 s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
assert(Post:forall addr,w2n Yy<=w2n addr ->memory fin addr=memory en addr).
{ destruct Empty as[Z|[(Space&addr&Addr&High&Fit)|(addr&Addr&Relative)]].
- exact(YdcP en fin child rec root bs pl rows n bo arr tx log builder msg fence first(Word(n2w 1))rv Fr Root M At Z eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(YdcQ en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Space High Fit eq_refl eq_refl eq_refl SetCall).
- unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
exact(YdcR en fin child rec root bs pl rows n bo arr tx log builder msg fence first addr(n2w 1)rv Fr Root M At Relative eq_refl eq_refl eq_refl SetCall). }
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
intros addr High;rewrite(f_equal(@memory _ _)FrT:memory t=memory fin);exact(Post addr High).
Qed.
End Qajg.
Module Qajh.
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
Import QQ QZ Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import Qaa QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa8.
Import Qab QLu QaM QIL Qp6 Qg7 QaT Qau Qady QbE QdS Qajg QkZ.
Theorem YdcT {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first ret:YH child ->YH root ->mapped s ->Ygh s child rec root bs pl rows n bo arr tx log builder msg fence first ->YdEu s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Yae s child ->Yae t child.
Proof.
intros Fr Root M Live Key Run;apply(Yjs s t child).
- exact(Yb6g(Yh guestFn_warm_address)s t _(proj1 M)ltac:(vm_compute;reflexivity)Run).
- intros j I;unfold Yl;apply(YdcS s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Key Run).
destruct Fr as(Low&Roof&_);change(scratchStart<=w2n(child+n2w j)%w);change(w2n child+280<=2965299200)in Roof;unfold YnG in I;rewrite Yo by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Qajh.
Module Qaji.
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
Import QU QQ Qao Qa3 Qoa Qa6 QJ QaM Qaj Qak.
Import alignment.
Import Qbu QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM Qp6 QIL QCI Q0h QF6 Qbk Q3X Qadw Qa6 Q52 Q0w Qajh QdS QbE.
Lemma YdcU {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->Ya s(strlit "code_address")key ->Yx5 s(Y8(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->Yae s ev ->Yae t ev.
Proof.
intros M Fr Root P Live Word Key E Buf;destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y9o s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
apply(Yee z t ev(f_equal(@Yx _)Frame)).
apply(YdcT en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Fr Root M);[exact(Yo0 s en ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)|right;right;exists key;auto|exact Run|exact Buf].
Qed.
Theorem YdcV {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->let P:=fun u=>Ygh u ev rec root bs pl rows n bo arr tx log builder msg fence first in P s ->YdFI s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YVj,s)=(None,t) ->Yae s ev ->Yae t ev.
Proof.
intros M Fr Root Geo P Live Priced Dl Project E Buf.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;exact Buf.
- pose proof(Project key fee R)as Word;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdFK s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
assert(Bm:Yae mid ev).
{ destruct(Ydi s mid None _ _ C)as(p&ls&rt&rv&z&Enter&Call&Frame&_).
apply(Yee z mid ev(f_equal(@Yx _)Frame)).
exact(Ydbz s z(strlit "charge_gas")_ p ls rt ev _ eq_refl M(proj1(proj1(proj2(proj2 Live))))Enter Call Buf). }
refine(YdcU mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm _ At E Bm).
unfold Ya;now rewrite L.
Qed.
End Qaji.
Module Qsa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qa2 Qbd QaP Qao QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qff QfX Qak Qac QeU Qmr QbK Qbn Qaj Qmn Qnb Qej Qk1.
Local Opaque Yi guestAst evaluate dispatcher.
Import QdS QbE Qcn.
Definition Yjo {F}(s:state 64 F)ev rec:=Ya7 s ev rec/\Yae s ev.
Lemma Ytt {F}(s t:state 64 F)ev rec:Yx t=Yx s ->Yjo s ev rec ->Yjo t ev rec.
Proof. intros E(S&B);split;[exact(YiI s t ev rec E S)|exact(Yee s t ev E B)]. Qed.
Theorem Ys7 {F}p(s t:state 64 F)ev rec fuel r:Yeh(effect_function YcP fuel)p=true ->mapped s ->YH ev ->Yjo s ev rec ->evaluate(p,s)=(r,t) ->YaZ r ->Yjo t ev rec.
Proof.
intros Static M Fr Live Run Flow;set(P:=fun x:state 64 F=>Yjo x ev rec).
assert(Transport:forall x y,Yx y=Yx x ->memaddrs y=memaddrs x ->be y=be x ->P x ->P y)by(intros x y E _ _;exact(Ytt x y ev rec E)).
refine(Yvj p s P Transport _(Yp0 p s P Transport YcP _ M fuel)M p Static s r t(reached_root _ _)Live Run Flow).
- intros site f args Check Here x body ls rt o z Visit((Ex&Cur&Empty&Sx) &Gx)Enter Body Good;pose proof(path_mapped _ _ _ _ M Visit)as Mx.
pose proof Enter as(vs&_&L&_);rewrite(proj1 Mx)in L.
assert(Keys:forall key,List.In key Yd8t ->FLOOKUP(globals z)key=FLOOKUP(globals x)key).
{ intros key I;pose proof((proj1(forallb_forall _ _))effect_handler_keys key I)as A.
pose proof((proj1(forallb_forall _ _))A f(YCt f Check))as K.
exact(YbK key 7 f K vs body ls rt L(set_locals ls(dec_clock x))z o(proj1 Mx)Body). }
assert(Global:YF z ev/\FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) /\empty_word z).
{ split;[unfold YF;rewrite Keys by(left;reflexivity);exact Ex|split;[rewrite Keys by(right;left;reflexivity);exact Cur|destruct Empty as(w&Val);exists w;rewrite Keys by(right;right;left;reflexivity);exact Val]]. }
assert(Finish:Yg8 z ev ->Yae z ev ->P z)by(intros St Buf;split;[unfold Ya7;tauto|exact Buf]).
unfold YcP in Check;repeat rewrite orb_true_iff in Check;destruct Check as[[Slot|Pop]|Push].
+apply Finish;[exact(Yd9D x z f args body ls rt ev o Slot Mx Ex Sx Enter Body)|exact(Ydbz x z f args body ls rt ev o Slot Mx Ex Enter Body Gx)].
+apply bool_decide_spec in Pop;subst f.
assert(D:FLOOKUP Yi(strlit "stack_pop")=Some([],(Yh guestFn_stack_pop,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof Enter as(_vs&_&Look&_);pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 Mx)D Look)as ->.
apply Finish;[exact(Yd9C(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Body Good)|exact(Ydc0(set_locals ls(dec_clock x))z ev o Mx Fr Ex Body Good(Yee x _ ev eq_refl Gx))].
+apply bool_decide_spec in Push;subst f;destruct(YEj x args body ls rt(proj1 Mx)Enter)as(-> &Width).
apply Finish;[exact(Yd9B(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good)|].
exact(Ydc1(set_locals ls(dec_clock x))z ev o Mx Fr Ex Sx Width Body Good(Yee x _ ev eq_refl Gx)).
Qed.
End Qsa.
Module Qn6.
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
Import Qzk.
Open Scope N_scope.
Import QN QT.
Import FrameIterationWork Qex.
Import QvO Qa6 Qa3 Qa4 QJ.
Import Qa2 ProtectedGlobal.
Import Qhy QQ QbK Qaa QCj QAb Qf6 Qaj Qab Qao.
Local Opaque guestAst Yi evaluate.
Import Qd7 ProtectedGlobal QQ.
Import Parameters.
Import QfN QbE Qbu Qa5B Qd7.
Lemma YdcW {F}(s t:state 64 F)child rec ret:mapped s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->Ykt s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->FLOOKUP(globals t)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr").
Proof.
intros M Ev Cur Quiet Run.
destruct(YazO _ _ _(proj1 M)Run)as(en&z&before&last&Entry&C&Path&Tail&End).
assert(Pre:FLOOKUP(globals before)(strlit "cur_cont")=Some(ValWord rec) /\FLOOKUP(globals before)(strlit "frame_mem_ptr")=FLOOKUP(globals s)(strlit "frame_mem_ptr")).
{ destruct Path as[(v&Body&Eq)|(v&handler&Body&Err&Eq&Hcode&Catch)].
- pose proof(eq_trans Eq(Yd8k s en z child(Some(panSem.Return v))M Ev Quiet Entry ltac:(discriminate)Body))as Same;injection Same as Mt Gt;rewrite Gt;split;[exact Cur|reflexivity].
- pose proof(Yd8k s en z child(Some(panSem.Exception(strlit "EvmErr")v))M Ev Quiet Entry ltac:(discriminate)Body)as Same.
destruct(Yie handler before v Hcode Err Catch)as(err&ls&u&rv&_&Loc&Hand&Res).
set(st:=set_locals ls(dec_clock handler))in Hand.
assert(Hst:Yj st=Yj z)by exact Eq.
pose proof(eq_trans(f_equal(@Yx F)Hst)Same)as St;pose proof(f_equal snd St:globals st=globals s)as G.
assert(Cs:code st=Yi)by exact Hcode.
assert(V:FLOOKUP(globals st)(strlit "ev")=Some(ValWord child))by now rewrite G.
assert(R:FLOOKUP(globals st)(strlit "cur_cont")=Some(ValWord rec))by now rewrite G.
destruct(YMF st u child rec rv Cs V R Hand)as(_&Cu&_).
assert(Key:FLOOKUP(globals u)(strlit "frame_mem_ptr")=FLOOKUP(globals st)(strlit "frame_mem_ptr")).
{ refine(YbN _ _(YbK _ 5)Yns _ st u _ Cs Hand);vm_compute;reflexivity. }
pose proof(f_equal(@Yx F)Res)as Fin;change(Yx before=Yx u)in Fin;injection Fin as Bm Bg;rewrite Bg;split;[exact Cu|rewrite Key,G;reflexivity]. }
destruct Pre as[R P];destruct(YLn _ _ _ _ R Tail)as(Gl&_);injection End as _ G;now rewrite G,Gl.
Qed.
Lemma YdcX {F}(s t:state 64 F)child rec ret:mapped s ->empty_word s ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord child) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH child ->w2n rec+104<=w2n child ->Ykt s child ->evaluate(Yh guestFn_frame_start,s)=(Some(panSem.Return ret),t) ->Yae s child ->Yae t child.
Proof.
intros M Em Ev Cur Fr Gap Quiet Run P;destruct(Yd8m s t child rec ret M Em Ev Cur Fr Gap Quiet Run)as(_&Keep).
assert(Fields:forall i,i=24 \/i=32 \/i=40 ->memory t(child+n2w i)%w=memory s(child+n2w i)%w).
{ intros i I;apply Keep;pose proof(proj1(proj2 Fr))as Roof;change(w2n child+280<=2965299200)in Roof.
split;[intros off O E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in O;intuition lia);cbn in O;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia]. }
unfold Yae,Y8 in*;rewrite !Fields by auto.
rewrite(YdcW s t child rec ret M Ev Cur Quiet Run);exact P.
Qed.
End Qn6.
Module QGK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qaa QZ QaG Qex QaH QaF FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qhy QZ Qaa Qff QaU QeU Qf6 QbK QaF Qn5 Qaz Qap Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QE8.
Import lemmas.
Import Qsa QdS QfN QbE.
Lemma YdcY {F}(s t:state 64 F)ev rec err rv:mapped s ->empty_word s ->YF s ev ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YH ev ->w2n rec+104<=w2n ev ->Ya s(strlit "err")err ->evaluate(Yns,s)=(Some(panSem.Return rv),t) ->Yae s ev ->Yae t ev.
Proof.
intros M Empty Ev Cur Fr Gap Arg Run Buf.
destruct(exception_table_frame s t ev rec err rv M Empty Ev Cur Fr Gap Arg Run)as(_&Keep).
apply(Yjs s t ev);[| |exact Buf].
- refine(YbN _ _(YbK _ 5)Yns _ s t _(proj1 M)Run);vm_compute;reflexivity.
- intros i I;unfold Yl;apply Keep;unfold YnG in I;pose proof(proj1(proj2 Fr))as Roof;change(w2n ev+280<=2965299200)in Roof.
split;[intros j J E;apply WORD_EQ_ADD_LCANCEL in E;apply(f_equal w2n)in E;rewrite !w2n_n2w,!N.mod_small in E by(change(dimword 64)with 18446744073709551616;cbn in J;intuition lia);cbn in J;intuition lia|intro E;apply(f_equal w2n)in E;rewrite !Yo in E by(change(dimword 64)with 18446744073709551616;lia);lia].
Qed.
Lemma YPs {F}(s t:state 64 F)ev rec:Yj t=Yj s ->Yjo s ev rec ->Yjo t ev rec.
Proof. intro E;apply Ytt;exact(f_equal(@Yx F)E). Qed.
Theorem YdcZ {F}(s t:state 64 F)ev rec op:eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjo s ev rec -> (forall z r,evaluate(dispatcher,YaY s op)=(r,z) ->Yah r ->Yjo z ev rec) ->evaluate(Yz,s)=(None,t) ->Yjo t ev rec.
Proof.
intros Fetch M Fr Gap G Transfer Call;set(en:=YaY s op)in*.
destruct(YaB YE Yz s)as(k&W).
destruct(Yg2 s t op k(proj1 M)Fetch Call W)as(z&j&J& [(rv&Run& -> &_)|(exn&h&Run&Handler&H&_)]).
- exact(YPs z(set_locals(locals s)z)ev rec eq_refl(Transfer z _ Run Logic.I)).
- pose proof(Transfer z _ Run eq_refl)as Pre.
pose proof(YI _ en _ _ Run M)as Mz.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in*end.
destruct(Yie caught t exn(proj1 Mz)eq_refl Handler)as(err&ls&u&v&_&Arg&Body&End).
set(entry:=set_locals ls(dec_clock caught))in*.
destruct(YPs z entry ev rec eq_refl Pre)as((Ez&Cz&Bz&Sz) &Gz).
destruct(YYh entry u ev rec err v Mz Bz Ez Fr Cz Gap Sz Arg Body)as(Et&Ct&Bt&St).
apply(YPs u t ev rec End);split;[exact(conj Et(conj Ct(conj Bt St)))|].
exact(YdcY entry u ev rec err v Mz Bz Ez Cz Fr Gap Arg Body Gz).
Qed.
Theorem Ydca {F}(s t:state 64 F)ev rec op fuel:Yxy YcP fuel op=true ->eval s Yaq=Some(ValWord op) ->mapped s ->YH ev ->w2n rec+104<=w2n ev ->Yjo s ev rec ->evaluate(Yz,s)=(None,t) ->Yjo t ev rec.
Proof.
intros Check Fetch M Fr Gap L Call;apply(YdcZ s t ev rec op Fetch M Fr Gap L);[|exact Call].
intros z r Run Flow;unfold Yxy in Check;destruct(Yge op dispatcher)as[[cost[leaf|]]|]eqn:Path;try discriminate Check.
destruct(YlE _ _ _ Path(YaY s op)eq_refl)as(_&Eq&_);rewrite Eq in Run.
eapply(Ys7 leaf(YaY s op)z ev rec fuel r Check M Fr(YPs s(YaY s op)ev rec eq_refl L)Run).
destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction.
Qed.
End QGK.
Module QHZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QQ Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QaF Qff Qao FrameIterationWork QeU.
Import Parameters.
Import Qbq QGK Qsa QUL Qam.
Definition YHb {F}(s:state 64 F):=exists ev rec,YH ev/\w2n rec+104<=w2n ev/\Yjo s ev rec.
Definition Ydcb {F}(s:state 64 F)(op:word 8):=Yxy YcP 3(w2w op)=true \/(Yd99(w2w op)=true/\eval s(Ybb(strlit "ev")16)=Some(ValWord(n2w 0))).
Lemma Ydcc {F}(s t:state 64 F):Yj t=Yj s ->YHb s ->YHb t.
Proof. intros Eq(ev&rec&Fr&Gap&Stack);exists ev,rec;split;[exact Fr|split;[exact Gap|exact(YPs s t ev rec Eq Stack)]]. Qed.
Lemma Ydcd {F}(s t:state 64 F)(op:word 8):Ydcb s op ->eval s Yaq=Some(ValWord(w2w op)) ->mapped s ->YHb s ->evaluate(Yz,s)=(None,t) ->YHb t.
Proof.
intros Check Fetch M(ev&rec&Fr&Gap&Stack)Run;exists ev,rec;split;[exact Fr|split;[exact Gap|]].
destruct Check as[Static|(Pop&Empty)].
- exact(Ydca s t ev rec(w2w op)3 Static Fetch M Fr Gap Stack Run).
- apply(YdcZ s t ev rec(w2w op)Fetch M Fr Gap Stack);[|exact Run].
intros z r Body Flow;pose proof(proj2(Yd9A(YaY s(w2w op))z _ r Pop eq_refl(proj1 M)Empty Body))as Eq.
exact(YPs s z ev rec Eq Stack).
Qed.
End QHZ.
Module Qajj.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QdM QZ Qaa QbK.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 QdM Qmk Qj4 QaN Qbb.
Import asm.
Import lemmas.
Import Qad0 QaNU Qa1 Qbe Qc2 Qbm QGK Qsa QdS.
Lemma Ydce {F}(s t:state 64 F)ev rec a e dst r:YH ev ->scratchStart<=w2n dst ->w2n dst+32<=w2n ev ->eval s a=Some(ValWord dst) -> (forall v,eval s e=Some v ->N.of_nat(List.length(flatten v))<=4) ->Yjo s ev rec ->evaluate(panLang.Store a e,s)=(r,t) ->Yjo t ev rec.
Proof.
intros Fr Low High A Width((V&C&B&Stack) &G)E.
destruct(YNp a e s t r dst 32 A ltac:(pose proof(w2n_lt ev);lia)ltac:(intros v Read;pose proof(Width v Read);lia)E)as(Gl&Keep).
split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Fields);exists base,h,cap,fp,top;unfold Yl in*;rewrite Gl,!Keep;try exact Fields.
all:right;rewrite Yo by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia. }
apply(Yjs s t ev);[now rewrite Gl| |exact G].
intros off I;unfold Yl;apply Keep;right;unfold YnG in I;rewrite Yo by(destruct Fr as(_&Bound&_);change(w2n ev+280<=2965299200)in Bound;change(dimword 64)with 18446744073709551616;lia);lia.
Qed.
Lemma Ydcf {F}(s t:state 64 F)ev rec i j sp rv:mapped s ->YH ev ->Ya s(strlit "i")i ->Ya s(strlit "j")j ->Yl s ev 16=panSem.Word sp ->w2n i<w2n sp ->w2n j<w2n sp ->Yjo s ev rec ->evaluate(Yh guestFn_stack_swap_positions,s)=(Some(panSem.Return rv),t) ->Yjo t ev rec.
Proof.
intros M Fr I J Height Li Lj Live Run;pose proof Live as((Ev&_&_&St) &_);pose proof St as(base&h&cap&fp&top&Ptr&Ht&Cap&Size&Limit&Floor&Gap&Rest).
rewrite Height in Ht;injection Ht as<-.
assert(Rd:forall k v,List.In k[8;16] ->Yl s ev k=panSem.Word v ->eval s(Ybb(strlit "ev")k)=Some(ValWord v)).
{ intros k v K Cell;apply(Ye4 s ev k v Ev);[apply(Ycn s ev k M Fr);destruct K as[<-|[<-|[]]];vm_compute;congruence|exact Cell]. }
destruct(returned_decl _ _ _ _ _ _ _ Run)as(v1&u1&A1&B1& ->).
change(eval s(Ybb(strlit "ev")16)=Some v1)in A1;rewrite(Rd 16 sp ltac:(cbn;auto)Height)in A1;injection A1 as<-.
set(s1:=set_var(strlit "sp")(ValWord sp)s)in B1.
destruct(returned_decl _ _ _ _ _ _ _ B1)as(v2&u2&A2&B2& ->).
change(eval s1(Ybb(strlit "ev")8)=Some v2)in A2.
assert(D:eval s1(Ybb(strlit "ev")8)=Some(ValWord base))by exact(Rd 8 base ltac:(cbn;auto)Ptr).
rewrite D in A2;injection A2 as<-;set(s2:=set_var(strlit "stk")(ValWord base)s1)in B2.
destruct(returned_decl _ _ _ _ _ _ _ B2)as(v3&u3&A3&B3& ->).
change(eval s2(YdB3(strlit "i"))=Some v3)in A3.
assert(Sa:Ya s2(strlit "stk")base)by(apply YaT).
assert(Sh:Ya s2(strlit "sp")sp)by(apply Yat;[discriminate|apply YaT]).
assert(Si:Ya s2(strlit "i")i)by(unfold s2,s1;repeat apply Yat;try discriminate;exact I).
rewrite(YdB5 s2 _ _ _ _ Sa Sh Si Li)in A3;injection A3 as<-.
set(pa:=YdB4 base sp i);set(pb:=YdB4 base sp j);set(s3:=set_var(strlit "pa")(ValWord pa)s2)in B3.
destruct(returned_decl _ _ _ _ _ _ _ B3)as(v4&u4&A4&B4& ->).
change(eval s3(YdB3(strlit "j"))=Some v4)in A4.
assert(Sj:Ya s3(strlit "j")j)by(unfold s3,s2,s1;repeat apply Yat;try discriminate;exact J).
assert(Sa3:Ya s3(strlit "stk")base)by(apply Yat;[discriminate|exact Sa]).
assert(Sh3:Ya s3(strlit "sp")sp)by(apply Yat;[discriminate|exact Sh]).
rewrite(YdB5 s3 _ _ _ _ Sa3 Sh3 Sj Lj)in A4;injection A4 as<-.
set(s4:=set_var(strlit "pb")(ValWord pb)s3)in B4.
destruct(returned_decl _ _ _ _ _ _ _ B4)as(va&u5&ReadA&B5& ->).
pose proof(YcS8 _ _ _ ReadA)as WidthA.
set(s5:=set_var(strlit "a")va s4)in B5.
destruct(returned_decl _ _ _ _ _ _ _ B5)as(vb&u6&ReadB&B6& ->).
pose proof(YcS8 _ _ _ ReadB)as WidthB.
set(s6:=set_var(strlit "b")vb s5)in B6.
destruct(YcV _ _ _ _ _ _ B6)as(u&WriteA&After);destruct(YcV _ _ _ _ _ _ After)as(z&WriteB&End).
assert(A:eval s6(Var Local(strlit "pa"))=Some(ValWord pa))by(unfold s6,s5,s4,s3;cbn[eval set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VB:eval s6(Var Local(strlit "b"))=Some vb)by(unfold s6;cbn[eval set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YdB6 base sp i cap ev Gap Size Li)as(LoA&HiA);destruct(YdB6 base sp j cap ev Gap Size Lj)as(LoB&HiB).
pose proof(Ydce s6 u ev rec _ _ pa None Fr ltac:(unfold pa;lia)HiA A ltac:(intros v H;rewrite VB in H;injection H as<-;exact WidthB) (YPs s s6 ev rec eq_refl Live)WriteA)as Lu.
destruct(Ybm _ _ _ _ WriteA)as(Loc&_).
assert(B:eval u(Var Local(strlit "pb"))=Some(ValWord pb))by(cbn[eval];rewrite Loc;unfold s6,s5,s4;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
assert(VA:eval u(Var Local(strlit "a"))=Some va)by(cbn[eval];rewrite Loc;unfold s6,s5;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
pose proof(Ydce u z ev rec _ _ pb None Fr ltac:(unfold pb;lia)HiB B ltac:(intros v H;rewrite VA in H;injection H as<-;exact WidthA)Lu WriteB)as Lz.
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-;eapply(YPs z);[reflexivity|exact Lz]|discriminate End].
Qed.
End Qajj.
Module Q3I.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao QZ Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal.
Import Qam QZ QaU Qbn Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import Qa6 Qmk Qj4 Qbb.
Import asm.
Import lemmas.
Import QlW QK7 QaY Qc2 Qbm.
Import asm.
Import lemmas.
Import QadK QGK Qsa Qajj QTY.
Lemma Ydcg {F}(s t:state 64 F)ev rec item sp r:mapped s ->YH ev ->Ya s(strlit "item")item ->Yl s ev 16=panSem.Word sp ->w2n item<w2n sp ->Yjo s ev rec ->evaluate(swap_call,s)=(r,t) ->YaZ r ->Yjo t ev rec.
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
apply(YPs u(set_locals(locals s)u)ev rec eq_refl);exact(Ydcf en u ev rec(n2w 0)item sp _ M Fr eq_refl eq_refl Height ltac:(change(0<w2n sp);lia)Fits(YPs s en ev rec eq_refl Live)Body).
- injection E as<- <-;change(tag=strlit "EvmErr")in Flow;subst tag.
exfalso;exact(YBb(fun _=>false)(fun _ Bad=>False_rect _ ltac:(discriminate Bad)) (Yh guestFn_stack_swap_positions)eq_refl en u _(proj1 M)Body).
Qed.
Theorem Ydch {F}(s t:state 64 F)ev rec item r:mapped s ->YH ev ->Ya s(strlit "item")item ->Yjo s ev rec ->evaluate(Yh guestFn_op_swap,s)=(r,t) ->Yah r ->Yjo t ev rec.
Proof.
intros M Fr Item Live Run Flow;rewrite swap_shape,evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge(n2w 1),s))as[[err|]x]eqn:Charge in Run.
- injection Run as<- <-;exact(Ys7 _ s x ev rec 1 _(push_charge_checked _)M Fr Live Charge Flow).
- pose proof(Ys7 _ s x ev rec 1 _(push_charge_checked _)M Fr Live Charge Logic.I)as Lx.
pose proof(YI _ _ _ _ Charge M)as Mx.
pose proof Lx as((V&_&_& (_base&sp&_cap&_fp&_top&_&Height&_)) &_).
assert(It:Ya x(strlit "item")item)by(unfold Ya;rewrite(Yig _ _ _ _ Charge);exact Item).
assert(H:eval x(Ybb(strlit "ev")16)=Some(ValWord sp))by(apply(Ye4 x ev _ _ V);[apply(Ycn x ev _ Mx Fr);[lia|reflexivity]|exact Height]).
assert(Guard:eval x swap_guard=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
{ unfold swap_guard;change(match FLOOKUP(locals x)(strlit "item")with Some(Val(panSem.Word a))=>match eval x(Ybb(strlit "ev")16)with Some(Val(panSem.Word b))=>Some(@ValWord 64(if word_cmp NotLower a b then n2w 1 else n2w 0))|_=>None end|_=>None end=Some(@ValWord 64(if w2n sp<=?w2n item then n2w 1 else n2w 0))).
rewrite It,H;cbn[ValWord word_cmp];rewrite word_lo_w2n;destruct(w2n item<?w2n sp)eqn:L, (w2n sp<=?w2n item)eqn:R;try reflexivity;apply N.ltb_lt in L||apply N.ltb_ge in L;apply N.leb_le in R||apply N.leb_gt in R;lia. }
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in Run;cbn[evaluate_body]in Run;rewrite Guard in Run.
destruct(w2n sp<=?w2n item)eqn:Test;cbn[ValWord]in Run.
+change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(FLOOKUP(eshapes x)(strlit "EvmErr"))in Run;[destruct(_&&_)%bool in Run|];injection Run as<- <-;first[exact Lx|exact(YPs x(empty_locals x)ev rec eq_refl Lx)].
+change(negb(bool_decide(n2w 0=n2w 0:>word 64)))with false in Run;cbn iota in Run;rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
apply N.leb_gt in Test;destruct(evaluate(swap_call,x))as[[err|]u]eqn:Swap in Run.
*injection Run as<- <-;exact(Ydcg x u ev rec item sp _ Mx Fr It Height Test Lx Swap Flow).
*pose proof(Ydcg x u ev rec item sp _ Mx Fr It Height Test Lx Swap Logic.I)as Lu.
exact(Ys7 swap_end u t ev rec 1 r eq_refl(YI _ _ _ _ Swap Mx)Fr Lu Run ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Flow||contradiction)).
Qed.
Theorem Ydci {F} b(s t:state 64 F)ev rec r:144<=b<=159 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->Yjo s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Yjo t ev rec.
Proof.
intros Range O M Fr Live Run Good;pose proof(YdBA b Range)as L.
unfold QTY.routed_leaf in L;destruct(Yge _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YlE _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(YdBC(n2w(b-143)))(dec_clock s)).
assert(A:Ya en(strlit "item")(n2w(b-143)))by(unfold Ya,en,YdBC;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Exit:exists result u,evaluate(Yh guestFn_op_swap,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(YdBE b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YdBF b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Ydch en u ev rec _ result M Fr A Live Body G)as Lu.
exact(Ytt u t ev rec End Lu).
Qed.
End Q3I.
Module Qajk.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qbd QaP Qao Qaa QZ QaG Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qad.
Import QZ Qaa QaU QbK Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QM2 QM9 QME Qbb QOI Qa6 Qom.
Import QdS Qsa.
Theorem Ydcj {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yjo s ev rec ->evaluate(YRP,s)=(r,t) ->Yah r ->Yjo t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;pose proof Live as((V&C&B&Stack) &G).
assert(Buf:exists(x last:state 64 F),be x=be s/\mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yab hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")nbytes/\ w2n hp+32<=w2n Yy/\evaluate(Y5L,x)=(r,last) /\Yx t=Yx last).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdAz s t hp nbytes v M Hp Hi Arg Run)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdB1 s t hp nbytes ex M Hp Hi Arg Run)]. }
destruct Buf as(x&last&Bx&Mx&Mem&Gx&Mk&Tmp&Nbytes&Fit&Buf&End).
assert(Tail:exists u z,be u=be x/\mapped u/\globals u=globals x|+ (strlit "heap_ptr",ValWord hp) /\YdV x u(w2n hp)(w2n nbytes) /\evaluate(YSV,u)=(r,z) /\Yx last=Yx z).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction;[exact(YdB0 x last hp nbytes hp v Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)|change(tag=strlit "EvmErr")in Good;subst tag;exact(YdB2 x last hp nbytes hp ex Mx Tmp Nbytes Mk Size ltac:(pose proof(w2n_lt Yy);lia)Buf)]. }
destruct Tail as(u&z&Bu&Mu&Gu&Outside&Tail&Last).
assert(Gl:globals u=globals s)by(rewrite Gu,Gx,FUPDATE_EQ;apply fmap_eq_flookup;intro key;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst key;symmetry;exact Hp|reflexivity]).
assert(Upper:forall i,i<=232 ->Yl u ev i=Yl s ev i).
{ intros i I;unfold Yl;rewrite Outside;[rewrite Mem;reflexivity|right].
destruct Fr as(Low&Top&_);change(w2n ev+280<=2965299200)in Top;rewrite Yo by(change(dimword 64)with 18446744073709551616;lia);change(w2n Yy)with scratchStart in Fit;lia. }
assert(Lu:Yjo u ev rec).
{ split.
{ split;[unfold YF;now rewrite Gl|split;[now rewrite Gl|split;[unfold empty_word in*;now rewrite Gl|]]].
destruct Stack as(base&h&cap&fp&top&Facts);exists base,h,cap,fp,top;rewrite !Upper by lia;rewrite Gl;exact Facts. }
apply(Yjs s u ev);[now rewrite Gl|intros i I;apply Upper;unfold YnG in I;intuition lia|exact G]. }
pose proof(Ys7 YSV u z ev rec 2 r immediate_tail_checked Mu Fr Lu Tail ltac:(destruct r as[[| | | |v|tag ex|evt]|];exact Good||contradiction))as Lz.
exact(Ytt z t ev rec(eq_trans End Last)Lz).
Qed.
End Qajk.
Module Q3L.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qa2 Qbd QaP Qao Qex QaH FrameIterationWork QJ Qab.
Open Scope N_scope.
Import Parameters.
Import Qbs QQ ProtectedGlobal Qad.
Import QaU Qaj.
Local Opaque Yi guestAst evaluate dispatcher.
Import QME Qbb Qa6 QaY Q0W Q23 Q3a QK7 Qajk QGK Qsa.
Lemma Ydck {F}(s t:state 64 F)ev rec hp nbytes r:mapped s ->YH ev ->Ya s(strlit "nbytes")nbytes ->w2n nbytes<=32 ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yjo s ev rec ->evaluate(Yh guestFn_op_push,s)=(r,t) ->Yah r ->Yjo t ev rec.
Proof.
intros M Fr Arg Size Hp Hi Live Run Good;rewrite(YbVh s nbytes Arg)in Run.
change(evaluate(Seq(push_charge nbytes)YRP,s)=(r,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
destruct(evaluate(push_charge nbytes,s))as[[ex|]u]eqn:E in Run.
- injection Run as<- <-;exact(Ys7(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Good).
- pose proof(Ys7(push_charge nbytes)s u ev rec 1 _(push_charge_checked nbytes)M Fr Live E Logic.I)as Lu.
assert(A:Ya u(strlit "nbytes")nbytes)by(unfold Ya;rewrite(Yig s u _ _ E);exact Arg).
assert(Hu:FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord hp)).
{ rewrite(YbN(strlit "heap_ptr")_(YbK _ 4) (push_charge nbytes)eq_refl s u None(proj1 M)E);exact Hp. }
exact(Ydcj u t ev rec hp nbytes r(YI _ _ _ _ E M)Fr A Size Hu Hi Lu Run Good).
Qed.
Theorem Ydcl {F} b(s t:state 64 F)ev rec hp r:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YH ev ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Yjo s ev rec ->evaluate(dispatcher,s)=(r,t) ->Yah r ->Yjo t ev rec.
Proof.
intros Range O M Fr Hp Hi Live Run Good;pose proof(Ybto b Range)as L.
unfold routed_leaf in L;destruct(Yge _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(YlE _ _ _ R s O)as(_&Path&_);rewrite Path in Run.
set(en:=set_locals(push_locals(n2w(b-95)))(dec_clock s)).
assert(A:Ya en(strlit "nbytes")(n2w(b-95)))by(unfold Ya,en,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w,N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
assert(Exit:exists result u,evaluate(Yh guestFn_op_push,en)=(result,u) /\Yah result/\Yx t=Yx u).
{ destruct r as[[| | | |v|tag ex|evt]|];try contradiction.
- destruct(Ybtr b s t v Range(proj1 M)O Run)as(value&u&Body&End);exists(Some(panSem.Return value)),u;auto.
- change(tag=strlit "EvmErr")in Good;subst tag;destruct(YbuA b s t ex Range(proj1 M)O Run)as(u&Body&End);exists(Some(Exception(strlit "EvmErr")ex)),u;exact(conj Body(conj eq_refl End)). }
destruct Exit as(result&u&Body&G&End).
pose proof(Ydck en u ev rec hp _ result M Fr A Size Hp Hi(YPs s en ev rec eq_refl Live)Body G)as Lu.
exact(Ytt u t ev rec End Lu).
Qed.
End Q3L.
Module QYb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN Qao QfG QaH QJ Qa4 FrameIterationWork QaR Qab.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qao FrameIterationWork.
Import Parameters.
Import Qbq Qad.
Definition Ydcm {F}(s:state 64 F):=exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy.
End QYb.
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
Import QU QQ Qao Qa3 Qoa Qa6 QJ QaM Qax QeA.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QLu QaM QIL Qg7 QaT Qau Qad Qa8 Qbs Qbe QaD Qrl Qbb Qao Qae2 QYb.
Lemma Ydcn {F}(s t:state 64 F)name src rest ret:mapped s ->Ydcm s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists u last,mapped u/\(forall addr,w2n Yy<=w2n addr ->memory u addr=memory s addr) /\ (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k) /\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros M(hp&Ptr&Ceiling)Run.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdX en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaE(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaT.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
assert(Keys:forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals u)k=FLOOKUP(globals s)k).
{ intros k Ne;rewrite BG,FLOOKUP_UPDATE;destruct(decide _);congruence. }
exists u,last;split;[exact(YI _ _ _ _ Copy Mb)|split;[|split;[exact Keys|split;[exact Tail|now rewrite Exit]]]].
intros addr Above;rewrite(Kept addr);[exact(f_equal(fun m=>m addr)Mem)|right].
change(w2n stop<=scratchStart)in Limit;change(scratchStart<=w2n addr)in Above;lia.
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
Import QT.
Open Scope N_scope.
Import QQ Qao Qa3 Qoa Qa6 QJ QaM Qaj Qax QeA.
Import alignment.
Import QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab Qaj QLu QaM Qg7 QaT Qau Qad Qa8 Qbs Qrl Qbb Qao Qbc QIL QDd QYb Qajl.
Theorem Ydco {F}(s t:state 64 F)(P:state 64 F->Prop)ret: (forall x y, (forall a,w2n Yy<=w2n a ->memory y a=memory x a) -> (forall k,k<>strlit "heap_ptr" ->FLOOKUP(globals y)k=FLOOKUP(globals x)k) ->P x ->P y) ->mapped s ->evaluate(Yjt,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z/\Ydcm z) ->P t.
Proof.
intros Frame M Run Code.
assert(Same:forall x y:state 64 F,Yx y=Yx x ->P x ->P y)by(intros x y Eq;apply Frame;[intros;now rewrite(f_equal fst Eq:memory y=memory x)|intros;now rewrite(f_equal snd Eq:globals y=globals x)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdF7,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yaod _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
destruct(Code b ls rt val z ltac:(exists vs;auto)Call)as(Bz&Hz).
apply(Same last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdF8,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
apply(Same fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Bg:P gate)by exact(Same z gate Ec Bz).
assert(Hg:Ydcm gate)by(destruct Hz as(h&Hp&Hi);exists h;split;[change(FLOOKUP(globals y)(strlit "heap_ptr")=Some(ValWord h));rewrite(f_equal snd Ec:globals y=globals mid);exact Hp|exact Hi]).
change(evaluate(Seq YTZ YdF9,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YTZ,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-;exact(Same gate after(YdD _(Yb3 12)YTZ(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)Bg).
- pose proof(YdD _(Yb3 12)YTZ(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
assert(Ha:Ydcm after)by(destruct Hg as(h&Hp&Hi);exists h;split;[rewrite(f_equal snd Data:globals after=globals gate);exact Hp|exact Hi]).
rewrite cost_buffer_shape in Decision;destruct(Ydcn after fin(strlit "da")YdFB YdFA ret(YI _ _ _ _ Guard Mg)Ha Decision)as(u&out&Mu&High&Keys&Q&Eq).
assert(Bu:P u)by(exact(Frame after u High Keys(Same gate after Data Bg))).
apply(Same out fin(f_equal(@Yx _)Eq)).
exact(Same u out(YdD _(Yb3 12)YdFA(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)Bu).
Qed.
End Qajm.
Module Qajn.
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
Import QQ QZ Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import Qaa QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab QLu QaM Qg7 QaT Qau Qa8 Qbs Qrl Qbb Qao QIL QDd QYb QbE QdS Qajm.
Theorem Ydcp {F}(s t:state 64 F)ev ret:mapped s ->YH ev ->evaluate(Yjt,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->Yae z ev/\Ydcm z) ->Yae t ev.
Proof.
intros M Fr Run Code;apply(Ydco s t(fun u=>Yae u ev)ret);[|exact M|exact Run|exact Code].
intros x y High Keys;apply(Yjs x y ev).
- apply Keys;discriminate.
- intros i I;unfold Yl;apply High;destruct Fr as(Low&Roof&_).
change(w2n ev+280<=2965299200)in Roof;unfold YnG in I;change(scratchStart<=w2n(ev+n2w i)%w);rewrite Yo by(change(dimword 64)with 18446744073709551616;intuition lia);intuition lia.
Qed.
End Qajn.
Module QEa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import Qaj QaX Qae.
Import SourceSemantics.
Import QaT QaL.
Local Opaque guestAst Yi.
Import lemmas.
Import QZ Qaj Qhf QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qao Qgo Qaj4 QcN.
Lemma YB4 {F}(s t:state 64 F)bs tx addr:Yem s bs tx addr ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Yem t bs tx addr.
Proof.
intros[High|(A&B)]Eq Dom Byte;[now left|right].
pose proof(f_equal fst Eq:memory t=memory s)as Mem;pose proof(f_equal snd Eq:globals t=globals s)as G.
assert(Carry:forall base off,(exists hp item,Yn s hp/\Yao s base off(Yq item) /\YaS s hp item/\Yau item=20/\Y96 hp item addr) ->exists hp item,Yn t hp/\Yao t base off(Yq item) /\YaS t hp item/\Yau item=20/\Y96 hp item addr).
{ intros base off(h&item&P& (D&Cell) &R&Sz&Pos);exists h,item;split;[unfold Yn;now rewrite G|].
split;[split;[now rewrite Dom|unfold Yl in*;now rewrite Mem]|exact(conj(Yij s t _ _ Mem Dom Byte R)(conj Sz Pos))]. }
exact(conj(Carry tx 8 A)(Carry bs 72 B)).
Qed.
Definition Ydcq {F}(s:state 64 F)bs tx ret:=exists flag addr fee,ret=panSem.RStruct[ValWord(n2w flag);ValWord addr;ValWord(n2w fee)] /\Yem s bs tx addr.
Lemma Ydcr {F}(s t:state 64 F)bs tx ret:Ydcq s bs tx ret ->Yx t=Yx s ->memaddrs t=memaddrs s ->be t=be s ->Ydcq t bs tx ret.
Proof. intros(flag&addr&fee&Val&Key)E D B;exists flag,addr,fee;exact(conj Val(YB4 s t _ _ _ Key E D B)). Qed.
End QEa.
Module Qajo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaT Qae Qab QaL Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau Qbi Qa8 QcN Q8z QtD Qxx QTC Qaj6 Qaj4 QR0 QRg Qg2 Qlc Qfk.
Lemma Ydcs {F}(s t:state 64 F)base off hp stop: (exists h item,Yn s h/\Yao s base off(Yq item) /\YaS s h item/\Yau item=20) ->Yn s hp ->Yn t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->w2n base+off+8<=w2n hp ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->exists item,Yao t base off(Yq item) /\YaS t stop item/\Yau item=20/\Y96 stop item hp.
Proof.
intros(h&item&H& (D&Cell) &R&Width)Ptr Next Al End Room Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
pose proof R as((Base&W&Str&Rep) &_);pose proof Rep as(_&_&_&_&Roof&_).
exists item;split;[split;[now rewrite Dom|unfold Yl in*;rewrite Keep;[exact Cell|rewrite Yo by(pose proof(w2n_lt hp);lia);lia]]|].
split;[apply(Yrw t hp stop item ltac:(lia));apply(YeU s t _ _ R Dom Byte)|].
- intros b len a Seg[L E];destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(_&_&Cap);apply Keep;lia.
- split;[exact Width|right;split;[exact Roof|split;[exact Al|now rewrite Width]]].
Qed.
Lemma Ydct {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first hp stop:Yam s bs pl rows n bo arr tx log builder msg fence first ->Y1V s tx ->YcO s bs ->Yn s hp ->Yn t stop ->aligned 3 hp ->w2n hp+20<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->(forall a,w2n a+8<=w2n hp ->memory t a=memory s a) ->Ydae true t tx hp/\YZR t bs hp.
Proof.
intros(h&old&fresh&warm&H&A&Lim&BsLo&TxLo&Fence&Msg&Hi&_)Acc Block Ptr Next Al End Dom Byte Keep.
unfold Yn in H;rewrite Ptr in H;injection H as<-.
destruct(Ydcs s t tx 8 hp stop Acc Ptr Next Al End ltac:(lia)Dom Byte Keep)as(i&S&R&W&P).
destruct(Ydcs s t bs 72 hp stop Block Ptr Next Al End ltac:(lia)Dom Byte Keep)as(j&Sj&Rj&Wj&Pj).
split;[exists stop,i;auto 8|exists stop,j;auto 8].
Qed.
End Qajo.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ Qao Qa3 Qoa Qa6 QJ QaM Qax QeA.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import Qae.
Import ProtectedGlobal.
Import Qab QLu QaM QIL Qg7 QaT Qau QaK Qad Qbi Qa8 Qbs Qbe QaD Qrl Qbb Qec Qbk Qao.
Definition copy_twenty name(src:exp 64):prog 64:=panLang.Call(Some(None,None))(strlit "memcpy")[Var Local name;src;panLang.Const(n2w 20)].
Definition alloc_copy_twenty name src rest:prog 64:=DecCall name One(strlit "alloc")[panLang.Const(n2w 24)](Seq(copy_twenty name src)rest).
Lemma copy_twenty_frame {F}(s t:state 64 F)name src dst:mapped s ->Ya s name dst ->w2n dst+20<=dimword 64 ->evaluate(copy_twenty name src,s)=(None,t) ->locals t=locals s/\globals t=globals s/\YdV s t(w2n dst)20.
Proof.
intros M Key Room Run;destruct(Ydi s t None _ _ Run)as(b&ls&rt&ret&z& (vs&Args&Look&_) &Body&Frame&Loc).
cbn[extra.OPT_MMAP]in Args;change(eval s(Var Local name))with(FLOOKUP(locals s)name)in Args;rewrite Key in Args;destruct(eval s src)as[v|]in Args;[injection Args as<-|discriminate Args].
unfold lookup_code in Look;rewrite(proj1 M),(proj2 scan_code_lookup)in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?en)=_=>pose proof(YX7 en z dst 20 ret eq_refl eq_refl ltac:(reflexivity)Room Body)as Cells;pose proof(YOF en z _(proj1 M)Body)as Globals end.
split;[exact Loc|split;[change(globals(Yj t)=globals s);rewrite Frame;exact Globals|]].
intros q Away;change(memory(Yj t)q=memory s q);rewrite Frame;exact(Cells q Away).
Qed.
Import Qae2 Qajo Qgo Qay Q7s QajJ Qbi.
Theorem Ydcu {F}(s t:state 64 F)name src rest bs pl rows n bo arr tx log builder msg fence first ret:Yd7 s bs pl rows n bo arr tx log builder msg fence first ->mapped s ->evaluate(alloc_copy_twenty name src rest,s)=(Some(panSem.Return ret),t) ->exists hp u last,Yn s hp/\Ya u name hp/\Yd7 u bs pl rows n bo arr tx log builder msg fence first/\Yem u bs tx hp/\ reached(alloc_copy_twenty name src rest)s rest u/\evaluate(rest,u)=(Some(panSem.Return ret),last) /\Yj t=Yj last.
Proof.
intros(Tables&Cache&Acc&Block)M Run.
pose proof Tables as(hp&old&fresh&warm&Ptr&Al&Ceiling&BsFit&TxFit&Fence&Msg&First&Rest).
unfold Yn in Ptr.
pose proof(reached_root(alloc_copy_twenty name src rest)s)as Site;unfold alloc_copy_twenty in Run.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Alloc&Body&Exit).
pose proof(YUJ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Site Run Args Look Alloc)as At.
injection Args as<-;unfold lookup_code in Look;rewrite(proj1 M),YeA in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?en)=_=>destruct(YdX en z(n2w 24)val(proj1 M)eq_refl Alloc)as(p&H&Room&Limit& -> &Mem&Gl)end.
change(Yn s p)in H;unfold Yn in H;rewrite Ptr in H;injection H as<-.
specialize(Room Ceiling);change(w2n hp+24<=w2n(Yab hp(n2w 24)))in Room.
lazymatch type of Body with evaluate(_,?st)=_=>set(before:=st)in*end.
destruct(YaE(copy_twenty name src)rest before last ret eq_refl Body)as(u&Copy&Tail).
assert(Mb:mapped before)by exact(YI _ _ _ _ Alloc M).
assert(K:Ya before name hp)by apply YaT.
destruct(copy_twenty_frame before u name src hp Mb K ltac:(pose proof(w2n_lt(Yab hp(n2w 24)));lia)Copy)as(Names&Globals&Kept).
set(stop:=Yab hp(n2w 24))in*.
assert(BG:globals u=globals s|+(strlit "heap_ptr",ValWord stop))by exact(eq_trans Globals Gl).
assert(S:Yn u stop)by(unfold Yn;rewrite BG,FLOOKUP_UPDATE;reflexivity).
pose proof(evaluate_invariants _ _ _ _ Alloc)as(D1&_&B1&_);pose proof(evaluate_invariants _ _ _ _ Copy)as(D2&_&B2&_).
destruct(Ydct s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Acc Block Ptr S Al ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1)ltac:(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)))as(Au&Bu).
assert(Old:forall a,w2n a+8<=w2n hp ->memory u a=memory s a)by(intros q Bound;rewrite(Kept q)by(left;exact Bound);exact(f_equal(fun m=>m q)Mem)).
assert(Ru:Yam u bs pl rows n bo arr tx log builder msg fence first).
{ apply(YXt s u bs pl rows n bo arr tx log builder msg fence first hp stop Tables Ptr S);[apply aligned_align| | | |exact(eq_trans D2 D1)|exact(eq_trans B2 B1)|exact Old].
- split;[lia|exact Limit].
- rewrite BG,FLOOKUP_UPDATE;reflexivity.
- rewrite BG,FLOOKUP_UPDATE;reflexivity. }
pose proof(Yda4 s u hp stop tx(YD bs)Cache Ptr S ltac:(lia)ltac:(lia) (eq_trans D2 D1)(eq_trans B2 B1)Old)as Cu.
exists hp,u,last;split;[exact Ptr|split;[unfold Ya;rewrite Names;exact K|split;[exact(conj Ru(conj Cu(conj(Ydbl true u tx hp Au)(Ydbm u bs hp Bu))))|split;[right;exact(conj Au Bu)|split;[eapply reached_child;[exact At|apply seq_right_run;exact Copy]|split;[exact Tail|now rewrite Exit]]]]]].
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
Import QU QQ Qao Qa3 Qoa Qa6 QJ QaM Qaj Qax QeA.
Import alignment.
Import Qac QG QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal.
Import Qab Qaj QLu QaM Qg7 QaT Qau Qad Qa8 Qbs Qrl Qbb Qao Qbc QIL QDd Qae3 Qgo QEa Qajp.
Theorem Ydcv {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first orig ret:let P:=fun u=>Yd7 u bs pl rows n bo arr tx log builder msg fence first in mapped s ->Ya s(strlit "addr")orig ->w2n Yy<=w2n orig ->w2n orig+20<=dimword 64 ->evaluate(Yjt,s)=(Some(panSem.Return ret),t) -> (forall b ls rt val z,QJ.entry_call s(strlit "ext_code_of")[Var Local(strlit "addr")]b ls rt ->evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->P z) ->P t/\Ydcq t bs tx ret.
Proof.
intros P M Original High Fit Run Code.
assert(Transfer:forall x y:state 64 F,Yj y=Yj x ->P x/\Ydcq x bs tx ret ->P y/\Ydcq y bs tx ret).
{ intros x y E(Px&Key);split;[eapply Yi1;[exact Px|exact(f_equal(@Yx _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]|exact(Ydcr x y _ _ _ Key(f_equal(@Yx _)E)(f_equal(@memaddrs _ _)E)(f_equal(@be _ _)E))]. }
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdF7,s)=(Some(panSem.Return ret),t))in Run.
pose proof(Yaod _ _ _ _ _ _ _ _ Run)as Tick.
destruct(Ybc _ _ _ _ _ _ _ _ Run)as(vs&b&ls&rt&val&z&last&Args&Look&Call&Tail&Exit).
assert(Pz:P z)by(eapply(Code b ls rt val);[exists vs;auto|exact Call]).
apply(Transfer last t);[now rewrite Exit|].
lazymatch type of Tail with evaluate(_,?st)=_=>set(mid:=st)in*end.
assert(Mm:mapped mid)by exact(YI _ _ _ _ Call M).
change(evaluate(DecCall(strlit "v")One(strlit "is_valid_delegation")[RField 0(Var Local(strlit "code"));RField 1(Var Local(strlit "code"))]YdF8,mid)=(Some(panSem.Return ret),last))in Tail.
destruct(Ybc _ _ _ _ _ _ _ _ Tail)as(ws&pc&l&ty&v&y&fin&A&L&Validate&Decision&End).
rewrite(proj1 Mm)in L.
pose proof(Yb3 12 _(proj1 delegation_readers)ws pc l ty L(set_locals l(dec_clock mid))y _(proj1 Mm)Validate)as Ec.
destruct(evaluate_invariants _ _ _ _ Validate)as(D&_&B&_).
assert(Py:P y)by(exact(Yi1 z y _ _ _ _ _ _ _ _ _ _ _ _ Pz Ec D B)).
apply(Transfer fin last);[now rewrite End|].
lazymatch type of Decision with evaluate(_,?st)=_=>set(gate:=st)in*end.
assert(Mg:mapped gate)by exact(YI _ _ _ _ Validate Mm).
assert(Pg:P gate)by(exact(Yi1 y gate _ _ _ _ _ _ _ _ _ _ _ _ Py eq_refl eq_refl eq_refl)).
change(evaluate(Seq YTZ YdF9,gate)=(Some(panSem.Return ret),fin))in Decision.
rewrite evaluate_eqn in Decision;cbn[evaluate_body]in Decision;rewrite fix_clock_evaluate in Decision.
destruct(evaluate(YTZ,gate))as[[r|]after]eqn:Guard in Decision.
- injection Decision as -> <-.
pose proof(YdD _(Yb3 12)YTZ(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg&_&Bg&_).
split;[exact(Yi1 gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)|].
assert(Kg:Ya gate(strlit "addr")orig)by(unfold gate,mid,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Original).
change(evaluate(If(Cmp Equal(Var Local(strlit "v"))(panLang.Const(n2w 0)))(panLang.Return(YdFD 0(strlit "addr")0))panLang.Skip,gate)=(Some(panSem.Return ret),after))in Guard.
destruct(proj2(YdFF _ _ _ _ _ _ _ Guard)ret eq_refl)as(w&W&E).
unfold Ya in Kg;rewrite Kg in W;injection W as<-;exists 0,orig,0;split;[exact E|left;auto].
- pose proof(YdD _(Yb3 12)YTZ(proj1(proj2 delegation_readers))gate after _(proj1 Mg)Guard)as Data.
pose proof(evaluate_invariants _ _ _ _ Guard)as(Dg&_&Bg&_).
pose proof(Yi1 gate after _ _ _ _ _ _ _ _ _ _ _ _ Pg Data Dg Bg)as Pa.
pose proof(YI _ _ _ _ Guard Mg)as Ma.
rewrite cost_buffer_shape in Decision.
destruct(Ydcu after fin(strlit "da")YdFB YdFA bs pl rows n bo arr tx log builder msg fence first ret Pa Ma Decision)as(hp&u&out&Hp&Key&Pu&Ku&Site&Q&Eq).
apply(Transfer out fin Eq);pose proof(path_mapped _ _ _ _ Ma Site)as Mu.
pose proof(YdD _(Yb3 12)YdFA(proj2(proj2 delegation_readers))u out _(proj1 Mu)Q)as EndData.
pose proof(evaluate_invariants _ _ _ _ Q)as(Dq&_&Bq&_).
split;[exact(Yi1 u out _ _ _ _ _ _ _ _ _ _ _ _ Pu EndData Dq Bq)|].
destruct(YdFH u out hp ret Key Q)as(fee&E);exists 1,hp,fee;exact(conj E(YB4 u out _ _ _ Ku EndData Dq Bq)).
Qed.
End Qajq.
Module Qajr.
Import Qai.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaM Qc7 QU ProtectedGlobal.
Open Scope N_scope.
Import Parameters.
Import QQ QY Qgy QaX QG Qad.
Import SourceSemantics.
Import Qac Qah QaT QG.
Local Opaque guestAst Yi.
Import lemmas.
Import QU Qac Qhf Qan QbY Qab Qau Qfw Qa8.
Import alignment.
Import alignment.
Import Qa9 Qao Qajq QEa Qgo QDd.
Theorem Ydcw input ctxt s0 k sys s t lower addr ret bs pl rows n bo arr tx log builder msg fence first:evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->reached(Yh guestFn_process_unchecked_system_transaction)sys Yjt s ->YB QG.entry_call start lower ->YA QG.entry_call start lower ->lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->w2n YG<=w2n bs ->let P:=fun u=>Yd7 u bs pl rows n bo arr tx log builder msg fence first in P s ->Yal bs tx ->Ya s(strlit "addr")addr ->w2n Yy<=w2n addr ->w2n addr+20<=dimword 64 ->evaluate(Yjt,s)=(Some(panSem.Return ret),t) ->P t/\Ydcq t bs tx ret.
Proof.
intros D start Sys Site U P Time Floor Ready Rs Order Arg High Fit Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YQ guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(reached_trans _ _ _ _ _ _ Sys Site))as Ms.
apply(Ydcv s t bs pl rows n bo arr tx log builder msg fence first addr ret Ms Arg High Fit Run).
intros b ls rt val z Enter Call.
pose proof Enter as(vs&Args&Look&Tick);cbn[extra.OPT_MMAP eval]in Args;rewrite Arg in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Ms),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?en)=_=>set(u:=en)in*end.
assert(Reach:reached Yjt s(Yh guestFn_ext_code_of)u).
{ change Yjt with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "addr")]YdF7).
eapply reached_child;[constructor|eapply bound_run;exact Enter]. }
apply(Ydbv input ctxt s0 k sys u z lower addr val bs pl rows n bo arr tx log builder msg fence first D Sys(reached_trans _ _ _ _ _ _ Site Reach)U P Time Floor).
- exact(Yi1 s u _ _ _ _ _ _ _ _ _ _ _ _ Rs eq_refl eq_refl eq_refl).
- exact Order.
- reflexivity.
- left;auto.
- exact Call.
Qed.
End Qajr.
Module Qajs.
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
Import QQ Qao Qa3 Qoa Qa6 QJ QaM Qak.
Import alignment.
Import Qbu Qaa QJ.
Import SourceSemantics Parameters.
Import Qae.
Import QAs ProtectedGlobal Qau Qa8.
Import Qab QLu QaM Qp6 Qcs Qadk QbA Qb9 QIL QCI Q0h Qbk Qjh Qadw Qa6.
Lemma gas_keeps_warm_key {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:YH ev ->Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->globals t=globals s -> (forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr) ->Yx5 s(Y8(memory s)ev 168)key ->Yx5 t(Y8(memory t)ev 168)key.
Proof.
intros Fr(_&_&_& (Av&Sv) &a&b&Tables& (floor&Rows) &A&B)Gl Mem(hp&Hp&Rel).
destruct(YFI s bs pl rows n bo arr tx log builder msg fence first root floor a b Tables Rows A B)as(h&H&Al&Limit&Pa&Pb&Wa&Wb&Ra&_).
unfold Yn in H,Hp;rewrite Hp in H;injection H as<-.
pose proof(proj1 Ra)as(_&_&_&_&_&_&_&End&pos&next&live&slots& ((HL&NR&_) &_) &_).
assert(Tab:Y8(memory s)ev 168=Yq a)by congruence.
assert(Hd:Y8(memory t)ev 168=Y8(memory s)ev 168).
{ unfold Y8;rewrite Mem;[reflexivity|]. intros i[<-|[<-|[]]]E;apply Qa6.YdC in E;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Word:forall i,i<=80 ->Y8(memory t)(Yq a)i=Y8(memory s)(Yq a)i).
{ intros i Small;unfold Y8;rewrite Mem;[reflexivity|]. intros j J;apply Yq3;[exact Fr|cbn in J;intuition lia|rewrite Yo by(pose proof(w2n_lt hp);lia);change(w2n hp<=scratchStart)in Limit;lia]. }
exists hp;split;[unfold Yn;now rewrite Gl|]. rewrite Hd,Tab in*;now rewrite !Word by lia.
Qed.
Definition delegation_charge:prog 64:=panLang.Call(Some(None,None))(strlit "charge_gas")[RField 2(Var Local(strlit "dl"))].
Import QajS Qgo.
Theorem Ydcx {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd7 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Yem s bs tx key ->evaluate(delegation_charge,s)=(None,t) ->Ready t/\Yem t bs tx key.
Proof.
intros M Fr Live Ready Ix Key E;destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "charge_gas")=Some([(strlit "amount",One)],(Yh guestFn_charge_gas,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
assert(Gl:globals t=globals s)by(change(globals(Yj t)=globals s);rewrite Frame;exact(YdEJ en z _ _(or_intror eq_refl)(proj1 M)Run)).
assert(Mem:forall addr,(forall i,List.In i[64;184] ->addr<>(ev+n2w i)%w) ->memory t addr=memory s addr).
{ intros addr Away;change(memory(Yj t)addr=memory s addr);rewrite Frame.
assert(Safe:Yft(Yh guestFn_charge_gas)en addr).
{ apply(YCY(Yh guestFn_charge_gas)en ev(YdB[]) [64;184]addr(proj1 M) (proj1(proj1(proj2(proj2 Live)))) (Yz6[]0 eq_refl) (Yxj[]_ eq_refl)eq_refl Away). }
exact(YhE(Yh guestFn_charge_gas)en addr(proj1 M)Safe(_,en)(reached_root _ _) (QbA.checked_callee _ _ _ _ _ _(proj1 M)Enter)_ z Run). }
pose proof Ix as((hp&old&fresh&warm&H&Al&Lim&Rest) &_).
destruct(evaluate_invariants _ _ _ _ E)as(D&_&B&_).
apply(Ydbw s t bs pl rows n bo arr tx log builder msg fence first hp key Ix Key H Gl D B).
intros addr Bound;apply Mem;intros i In Eq;rewrite Eq in Bound.
destruct Fr as(Low&Roof&_);change(w2n ev+280<=2965299200)in Roof.
destruct In as[<-|[<-|[]]];rewrite Yo in Bound by(change(dimword 64)with 18446744073709551616;lia);change(w2n hp<=scratchStart)in Lim;lia.
Qed.
End Qajs.
Module Qajt.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qae Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX QcX Qa0.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau QbC Qbi Qa8 QcN QaC Q8z QtD Qlc Qcy QsM QrE Qfk Qbh Qg2 Qbl Qaj4 QRg QR0 QTC.
Theorem Ydcy {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab addr key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Ydae true s tx addr ->YZR s bs addr ->Yl s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Ydae true t tx addr/\YZR t bs addr.
Proof.
intros Tables Acc Block Slot M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&BsRows&TxRows&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Field) &_);change(Yl s msg 152=Word(Yq r))in Field;rewrite Slot in Field;injection Field as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YpY s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yla s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Carry:forall base bytes off q,YS bs pl rows n bo arr tx log builder fence first base bytes ->off+8<=bytes ->List.In q(old++fresh) ->Yao s base off(Yq q) ->YaS s hp q ->Y96 hp q addr ->Yao t base off(Yq q) /\YaS t stop q/\Y96 stop q addr).
{ intros base bytes off q Own Fit Iq(D&Cell)Row Pos;split.
- destruct(Bounds base bytes Own)as(L&N&End);split;[now rewrite Dom|unfold Yl in*].
rewrite(W base bytes _ L N End(proj1(YfK _ _)Away _ _ Own));[exact Cell|].
unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia.
- split;[|exact(YdaX _ _ _ _(proj1 Span)Pos)].
apply(Yrw t hp stop q(proj1 Span));apply(YeU s t _ _ Row Dom Byte).
assert(Ne:Yq r<>Yq q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq.
apply(List.NoDup_remove_2(map Yq(old++fresh))(map Yq siblings)(Yq r)ND).
apply in_or_app;left;rewrite Eq;now apply in_map. }
pose proof(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)as Sep.
intros base' len a Seg C;pose proof Row as((Lo&Wi&Str&Rep) &_).
destruct(YcI s hp _ _ _ _ Rep Lo Str base' len Seg)as(L&N&End).
exact(W base' len a L N End(proj1(YfK _ _)Sep _ _ Seg)C). }
assert(Find:forall base rs items row q, (forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(YaV s base)rs items ->List.In row rs ->YaS s hp q ->Yao s base(record_offset row)(Yq q) ->List.In q(old++fresh)).
{ intros base rs items row q Side Bind Member Row QS.
destruct(Ybq s base rs items row Bind Member)as(pre&actual&post&Eq& ((_&Sc) &_)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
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
End Qajt.
Module QSK.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QN QT QJ QQ QaT Qab QaL QU Qat Qaa QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qh7 Qhx.
Import lemmas.
Import panLang.
Import Parameters.
Import alignment.
Import QaX.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Import Qfq Qat QPV QbL.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QQu Qmu Qbb QaYU QTG QDn QaK Qg7 Qau QbC Qbi Qa8 QaC Q8z QtD Qcy QsM QrE Qbh Qbl QR0 QTC Qg2 Qeh.
Theorem Ydcz {F}(s t:state 64 F)bs pl rows n bo arr tx log builder msg fence first tab key value ret:Yam s bs pl rows n bo arr tx log builder msg fence first ->Yb2 s bs tx ->Yl s msg 152=Word tab ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->Yb2 t bs tx.
Proof.
intros Tables Idx Field M T K V Run.
pose proof Tables as(hp&old&fresh&warm&H&Al&Lim&BsLo&TxLo&Fence&Msg&Hi&BG&TG&Block&Tx&Warm&Group&ND&Bounds).
inversion Warm as[|rw r tail siblings Bind Rest];subst.
destruct Bind as((_&Cell) &_);change(Yl s msg 152=Word(Yq r))in Cell;rewrite Field in Cell;injection Cell as ->.
assert(Ir:List.In r((old++fresh)++r::siblings))by(apply in_or_app;right;cbn;auto).
destruct(proj1 Group r Ir)as(Ready&Away).
destruct(YpY s t hp ret M H Al Lim Run)as(_&stop&Hp&Ast&Span).
pose proof(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
pose proof(Yla s t hp r key value ret Ready H Lim M T K V Run)as W.
assert(Record:forall base len off,YS bs pl rows n bo arr tx log builder fence first base len ->off+8<=len ->Yl t base off=Yl s base off).
{ intros base len off Own Fit;destruct(Bounds base len Own)as(L&Le&End);unfold Yl.
apply(W base len _ L Le End(proj1(YfK _ _)Away base len Own));unfold YC;rewrite Yo by(pose proof(w2n_lt hp);lia);lia. }
apply(Yda3 s t bs pl rows n bo arr tx log builder msg fence first hp stop Tables Idx H Hp(proj1 Span)Dom Byte).
- apply(Record tx 72);[left;right;auto|lia].
- apply(Record bs 80);[left;left;left;auto|lia].
- intros base off q Which Slot Row _ b len a Seg C.
assert(Find:forall rw rs items base, (forall i,List.In i items ->List.In i(old++fresh)) ->List.Forall2(YaV s base)rs items ->List.In rw rs ->Yao s base(record_offset rw)(Yq q) ->List.In q(old++fresh) /\Yau q=record_key_size rw).
{ intros rw rs items owner Side Bind Member QS.
destruct(Ybq s owner rs items rw Bind Member)as(p&actual&z&Eq& ((_&Sc) &Wi&_)).
assert(I:List.In actual(old++fresh))by(apply Side;rewrite Eq;apply in_elt).
assert(q=actual)by(apply(Ya9 s hp hp q actual(proj1 Row)(proj1(proj1 Group actual(in_or_app _ _ _(or_introl I)))));pose proof(proj2 QS);congruence).
subst actual;auto. }
assert(Q:List.In q(old++fresh) /\Yau q=20).
{ destruct Which as[(-> & ->)|(-> & ->)].
- apply(Find YaJ _ old bs ltac:(intros;apply in_or_app;auto)Block);[apply in_or_app;right;left;reflexivity|exact Slot].
- apply(Find(Build_record_table 8 20 24 32)_ fresh tx ltac:(intros;apply in_or_app;auto)Tx);[left;reflexivity|exact Slot]. }
destruct Q as(Iq&Width).
assert(Ne:Yq r<>Yq q).
{ rewrite map_app in ND;cbn[map]in ND;intro Eq;apply(List.NoDup_remove_2(map Yq(old++fresh))(map Yq siblings)(Yq r)ND);apply in_or_app;left;rewrite Eq;apply in_map;exact Iq. }
pose proof Row as((Base&Wi&Str&Rep) &_);destruct(YcI s hp _ _ _ _ Rep Base Str b len Seg)as(L&N&End).
exact(W b len a L N End(proj1(YfK _ _)(proj2 Group r q Ir(in_or_app _ _ _(or_introl Iq))Ne)b len Seg)C).
Qed.
End QSK.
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
Import QT QN.
Open Scope N_scope.
Import QU QQ QZ QiF Qc2 Qao Qa3 Qoa Qa6 QJ QaM Qbm.
Import alignment.
Import Qbu Qcl QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qa8.
Import Qab QLu QaM QIL Qp6 Qg7 QaT Qau Qbk QaD QCb Qady QRg QR0 Qay Qgo QSK QSt QtD Qeh Qajt.
Theorem Ydd0 {F}(s t:state 64 F)child rec root bs pl rows n bo arr tx log builder msg fence first addr ret:YH child ->YH root ->mapped s ->Ygh s child rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd7 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Yem s bs tx addr ->Ya s(strlit "addr")addr ->YdEu s child ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->Ready t/\Yem t bs tx addr.
Proof.
intros Fr Root M Live Ready(R&Cache&Idx)Mode Addr Supported Run.
pose proof(YdEv s t child rec root bs pl rows n bo arr tx log builder msg fence first ret Fr Root M Live Supported Run)as(_&_&_&_&a0&b0&Rt&_).
set(tab:=Y8(memory s)child 168)in*;pose proof(proj1(proj1(proj2(proj2 Live))))as Ev.
assert(D:memaddrs s(child+n2w 168)%w)by(apply(Ycn s child 168 M Fr);[lia|reflexivity]).
pose proof(Ybt s child 168)as Slot.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaE warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yj t=Yj mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Ydi s mid None _ _ Write)as(pc&l&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[YgZ 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(Ye4 s child 168 tab Ev D Slot)in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;destruct(FLOOKUP(locals s)(strlit "addr"))as[key|]eqn:K in Read;[|discriminate];injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(At:Ygh en child rec root bs pl rows n bo arr tx log builder msg fence first)by(exact(Yo0 s en child rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)).
destruct At as(_&_&_& (Av&Sv) &a&b&Tables&Rest).
assert(Field:Yl en msg 152=Word tab)by(change(Yl s msg 152=Word tab);change(Y8(memory s)child 168=Y8(memory s)msg 152)in Av;unfold tab;rewrite Av;apply Ybt).
unfold Ya in Addr;rewrite K in Addr;injection Addr as ->.
assert(FrT:Yj t=Yj fin)by(now rewrite EndFrame,Inner).
pose proof(YdZz en fin bs pl rows n bo arr tx log builder msg fence first(YD bs)warm_fields(Build_record_table 152 20 24 4)tab addr(n2w 1)rv Tables(Yxa s en _ _ Cache eq_refl eq_refl eq_refl eq_refl) (or_introl eq_refl)eq_refl Field M eq_refl eq_refl eq_refl SetCall)as Cf.
pose proof(Ydcz en fin bs pl rows n bo arr tx log builder msg fence first tab addr(n2w 1)rv Tables(Yd1 s en _ _ eq_refl Idx)Field M eq_refl eq_refl eq_refl SetCall)as Ifin.
split;[exact(conj Rt(conj(Yxa fin t _ _ Cf(f_equal(@globals 64 F)FrT)(f_equal(@memaddrs 64 F)FrT)(f_equal(@be 64 F)FrT)(f_equal(@memory 64 F)FrT))(Yd1 fin t _ _ FrT Ifin)))|].
destruct Mode as[High|(Acc&Block)];[now left|right].
destruct(Ydcy en fin bs pl rows n bo arr tx log builder msg fence first tab addr addr(n2w 1)rv Tables(YLM true s en _ _ eq_refl Acc) (YE0 s en _ _ eq_refl Block)Field M eq_refl eq_refl eq_refl SetCall)as(Af&Bf).
exact(conj(YLM true fin t _ _ FrT Af)(YE0 fin t _ _ FrT Bf)).
Qed.
End Qaju.
Module Q8R.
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
Import QU QQ Qao Qa3 Qoa Qa6 QJ QaM Qaj Qak.
Import alignment.
Import Qbu QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab Qaj QLu QaM Qp6 QIL QCI Q0h QF6 Qbk Q3X Qadw Qa6 Q52 Q0w Qgo QEa Qajs Qaju.
Lemma Ydd1 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first key:mapped s ->YH ev ->YH root ->Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd7 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Yem s bs tx key ->Ya s(strlit "code_address")key ->Yx5 s(Y8(memory s)ev 168)key ->evaluate(delegated_warm,s)=(None,t) ->Ready t/\Yem t bs tx key.
Proof.
intros M Fr Root Live Ready Ix Mode Word Key E;destruct(Ydi s t None _ _ E)as(p&ls&rt&rv&z&Enter&Run&Frame&Loc).
pose proof(Y9o s _ _ _ _ _ M Word Enter)as Addr.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yak _ _ _ _ _ _ _ _ _(proj1 M)Fn Look)as ->.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Ydd0 en z ev rec root bs pl rows n bo arr tx log builder msg fence first key rv Fr Root M(Yo0 s en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Live) (Yi1 s en _ _ _ _ _ _ _ _ _ _ _ _ Ix eq_refl eq_refl eq_refl)(YB4 s en _ _ _ Mode eq_refl eq_refl eq_refl)Addr ltac:(right;right;exists key;auto)Run)as(Iz&Kz).
split;[eapply Yi1;[exact Iz|exact(f_equal(@Yx _)Frame)|exact(f_equal(@memaddrs 64 F)Frame)|exact(f_equal(@be 64 F)Frame)]|exact(YB4 z t _ _ _ Kz(f_equal(@Yx _)Frame)(f_equal(@memaddrs 64 F)Frame)(f_equal(@be 64 F)Frame))].
Qed.
Theorem Ydd2 {F}(s t:state 64 F)ev rec root bs pl rows n bo arr tx log builder msg fence first ret:mapped s ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->Ygh s ev rec root bs pl rows n bo arr tx log builder msg fence first ->let Ready:=fun u=>Yd7 u bs pl rows n bo arr tx log builder msg fence first in Ready s ->Ydcq s bs tx ret ->YdFI s ev ret ->FLOOKUP(locals s)(strlit "dl")=Some ret -> (forall key fee,ret=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya s(strlit "code_address")key) ->evaluate(YVj,s)=(None,t) ->Ready t/\Ydcq t bs tx ret/\locals t=locals s.
Proof.
intros M Fr Root Geo Live Ready Ix(flag&addr&num&Shape&Mode)Priced Dl Project E.
change(evaluate(If(Cmp NotEqual(RField 0(Var Local(strlit "dl")))(panLang.Const(n2w 0))) (Seq delegation_charge delegated_warm)panLang.Skip,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;rewrite Dl in E.
destruct Priced as[(other& ->)|(key&fee&R&Placed)].
- change(evaluate(panLang.Skip,s)=(None,t))in E;rewrite evaluate_eqn in E;injection E as<-;split;[exact Ix|split;[exists flag,addr,num;auto|reflexivity]].
- pose proof(Project key fee R)as Word;rewrite R in Shape;injection Shape as _ Addr _;subst addr;subst ret.
change(evaluate(Seq delegation_charge delegated_warm,s)=(None,t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E;destruct(evaluate(delegation_charge,s))as[[r|]mid]eqn:C in E;[discriminate|].
destruct(YdFK s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Placed C)as(Pm&At&L).
destruct(Ydcx s mid ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Live Ix Mode C)as(Im&Km).
assert(Wm:Ya mid(strlit "code_address")key)by(unfold Ya;now rewrite L).
destruct(Ydd1 mid t ev rec root bs pl rows n bo arr tx log builder msg fence first key(YI _ _ _ _ C M)Fr Root Pm Im Km Wm At E)as(It&Kt).
split;[exact It|split;[exists 1,key,fee;auto|]].
destruct(Ydi mid t None _ _ E)as(pc&ls&sh&v&fin&En&Ev&Eq&Names);exact(eq_trans Names L).
Qed.
End Q8R.
Module Qajv.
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
Import Qao Qa3 Qoa Qa6 QJ QaM.
Import alignment.
Import QJ.
Import SourceSemantics Parameters.
Import ProtectedGlobal Qau Qa8.
Import Qab QLu QaM QIL QCI Q0h Qa6 Q0w.
Definition after_price rest:=Dec(strlit "code_address")One(RField 1(Var Local(strlit "dl")))(Seq YVj rest).
Definition price_and_warm name rest:=DecCall(strlit "dl")(Comb[One;One;One])(strlit "calculate_delegation_cost")[Var Local name](after_price rest).
End Qajv.
