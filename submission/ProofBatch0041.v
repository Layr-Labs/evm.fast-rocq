From Candidate Require Import ProofBatch0000 ProofBatch0003 ProofBatch0002 ProofBatch0001 ProofBatch0021 ProofBatch0005 ProofBatch0006 ProofBatch0029 ProofBatch0012 ProofBatch0023 ProofBatch0007 ProofBatch0036 ProofBatch0013 ProofBatch0025 ProofBatch0040 ProofBatch0038 ProofBatch0009 ProofBatch0037 ProofBatch0028 ProofBatch0026 ProofBatch0035 ProofBatch0022 ProofBatch0034 ProofBatch0024 ProofBatch0018 ProofBatch0004 ProofBatch0008 ProofBatch0014 ProofBatch0030 ProofBatch0031 ProofBatch0033 ProofBatch0032 ProofBatch0010 ProofBatch0039 ProofBatch0019 ProofBatch0020 ProofBatch0017 ProofBatch0011 ProofBatch0027 ProofBatch0015.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps.
From InitE.Guest Require Ast HostMemory GasLimit.
From InitE.InitE Require SourceSemantics Parameters Challenge NatE SubmissionModel Observations.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.list.src Require list.
From Galette.HOL.src.list.src.list Require extra.
From Galette.cakeml.semantics.ffi Require ffi.
From InitE.Baseline Require Submission.
From Stdlib Require List FunctionalExtensionality.
Module QaEx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qf0 QgI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL QbB QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import Qad Qaa.
Import SourceSemantics.
Import HostMemory.
Lemma Ybqn(out frame:word 64) :w2n out+96<=w2n Yy ->w2n Yy<=w2n frame ->w2n frame+280<=dimword 64 ->forall i j,List.In i[208;224] ->j<=72 ->(frame+n2w i)%w<>(out+n2w j)%w.
Proof.
intros Out Low End i j I J E;pose proof(w2n_lt Yy);apply(f_equal w2n)in E.
cbn[List.In]in I;rewrite !Yq in E by lia;lia.
Qed.
End QaEx.
Module QaEy.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qf0 QgI Qa7 QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QnL Qk8 QbB QyQ QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QC3 QHu.
Local Opaque create_branch YDO Yt7 evaluate Yi.
Import Qad.
Definition Ybqo {F} (s t:state 64 F)out ret body:=exists entry mid frame,reached Yd9 s body entry/\evaluate(body,entry)=(Some(panSem.Return(ValWord frame)),mid) /\ forall scratch saved,w2n Yy<=w2n frame ->w2n frame+280<=dimword 64 ->Yl mid frame 208=panSem.Word scratch ->Yl mid frame 224=panSem.Word saved ->alignment.aligned 3 scratch ->Y0K scratch saved ->YbSF t out scratch ret.
End QaEy.
Module QBz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import asm.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qf0 QgI Qa7.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qa5 QnL QbB QaM QaH QJ QgM.
Local Opaque Ybk Yd9 Ylp evaluate Yi guestAst.
Import QfF QbX Qap QcZ.
Definition Yf3:=Yh guestFn_frame_open.
Example process_open_site:prefix_target(Ypy(strlit "frame_open"))[]Ycq=Some(DecCall(strlit "child")One(strlit "frame_open")[Var Local(strlit "msg");Const(n2w 0)]YaA).
Proof. reflexivity. Qed.
Example Ybqp:FLOOKUP Yi(strlit "frame_open")=Some([(strlit "msg",One);(strlit "kind",One)],(Yf3,One)).
Proof. vm_compute;reflexivity. Qed.
Example process_decl:FLOOKUP Yi(strlit "process_message")=Some([(strlit "msg",One)],(Ycq,One)).
Proof. vm_compute;reflexivity. Qed.
Definition Ybqq {F} root(start s t:state 64 F)tail ret:=exists body_start last,reached root start tail body_start/\memory body_start=memory s/\ evaluate(tail,body_start)=(Some(panSem.Return ret),last) /\memory t=memory last.
Definition Ybqr {F} root(start mid:state 64 F)frame:=exists entry opened,reached root start Yf3 entry/\ evaluate(Yf3,entry)=(Some(panSem.Return(ValWord frame)),opened) /\ Ybqq root start opened mid YaA(ValWord frame).
Lemma Ybqs {F} root(start s t:state 64 F)frame:code start=Yi ->reached root start Ycq s ->evaluate(Ycq,s)=(Some(panSem.Return(ValWord frame)),t) ->Ybqr root start t frame.
Proof.
intros C Site Run;destruct(YbSN root start s t _ _ _ _ _ _ _(eq_trans(YlT _ _ _ _ Site)C)Site process_open_site Ybqp(proj2 child_return_checks)Run)as(child&entry&mid&b&z&Ret&Visit&Body&At&M&Q&T);injection Ret as<-.
exists entry,mid;split;[exact Visit|split;[exact Body|exists b,z;auto]].
Qed.
Theorem Ybqt {F} root(start s t:state 64 F)frame:code start=Yi ->reached root start creation_body s ->evaluate(creation_body,s)=(Some(panSem.Return(ValWord frame)),t) ->exists mid,Ybqr root start mid frame/\Ybqq root start mid t Yjy(ValWord frame).
Proof.
intros C Site Run;destruct(YbSN root start s t _ _ _ _ _ _ _(eq_trans(YlT _ _ _ _ Site)C)Site creation_child_site process_decl creation_returns_child Run)as(child&entry&mid&b&z&Ret&Visit&Body&At&M&Q&T);injection Ret as<-.
exists mid;split;[exact(Ybqs root start entry mid frame C Visit Body)|exists b,z;auto].
Qed.
End QBz.
Module QaEz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ QG Qdg Qrr Qdk QbW QcT QaEv Qaf Qaq QaW QgE QaH Qak QBz.
Definition Ybqu(p:prog 64):=match p with|Seq Skip(Dec k One _(Dec l One _ _))=>bool_decide(k=strlit "msg") &&bool_decide(l=strlit "te") |_=>false end.
Definition Ybqv(f:funname):=bool_decide(f=strlit "depth0_prepare").
Definition Ybqw(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>Ybqv f|_=>false end.
Example depth_origins:YBi Ybqu Ymx Ybqv/\ Ye1 Ybqw QG.entry_call=[YLZ].
Proof. vm_compute;repeat split;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Lemma Ybqx {F}(s t:state 64 F)v:evaluate(YbAV,s)=(Some(panSem.Return v),t) ->globals t=globals s.
Proof.
intro E;change(evaluate(panLang.Return(Var Global(strlit "journal_n")),s)=(Some(panSem.Return v),t))in E.
rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(FLOOKUP _ _)in E;[|discriminate E].
destruct(_<=?_)in E;[injection E as _<-;reflexivity|discriminate E].
Qed.
Theorem YHk {F}(start en:state 64 F):code start=Yi ->reached QG.entry_call start Ya4 en ->YbqW en/\ YbqY(globals en).
Proof.
intros C Site;destruct depth_origins as((D&P) &Only).
destruct(Ygm _ _ _ D P QG.entry_call start en Ya4 C eq_refl eq_refl Site eq_refl)as(p&s&Seen&Edge& [Bad|(f&xs&ls&rt&Name&Here&Enter& ->)]);[discriminate Bad|].
assert(Inv:Ybqw p=true)by(destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];exact Name).
pose proof(Yc7 _ _ _ _ _ C Seen Inv)as In;rewrite Only in In;destruct In as[<-|[]].
destruct checked_child_restore_parents as(_&_&_&_&A&B&D1&E&G).
destruct(YkM _ _ _ _ _ A C Seen eq_refl)as(u5&P5&X5).
destruct(YkM _ _ _ _ _ B C P5 eq_refl)as(u6&P6&X6).
destruct(YkM _ _ _ _ _ D1 C P6 eq_refl)as(u7&P7&X7).
destruct(YkM _ _ _ _ _ E C P7 eq_refl)as(u8&P8&X8).
destruct(YkM _ _ _ _ _ G C P8 eq_refl)as(u9&P9&X9).
destruct preparation_origins as(_&Prep&Cont).
destruct(YkM _ _ _ _ _ Prep C P9 eq_refl)as(u10&P10&X10).
destruct(YkM _ _ _ _ _ Cont C P10 eq_refl)as(u11&P11&X11).
assert(G5:globals s=globals u5)by(unfold YbAa in X5;inversion X5;subst;reflexivity).
assert(G6:globals u5=globals u6)by(unfold YbAb in X6;inversion X6;subst;reflexivity).
assert(G7:globals u6=globals u7).
{ pose proof(YN _ _ C _ _ P7)as Cu.
assert(Fn:FLOOKUP Yi(strlit "state_snapshot")=Some([],(YbAV,One)))by(vm_compute;reflexivity).
unfold YbAc in X7;inversion X7;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|- _=>destruct En as(vs&Args&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Fn L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,_)=(Some(panSem.Return _),_)|-_=>exact(Ybqx _ _ _ H)end. }
assert(G8:globals u7=globals u8)by(inversion X8;subst;reflexivity).
assert(G9:globals u8=globals u9)by(inversion X9;subst;reflexivity).
assert(G10:globals u9=globals u10).
{ unfold YQY in X10;inversion X10;subst;match goal with H:evaluate(Skip,_)=(None,_)|-_=>rewrite evaluate_eqn in H;injection H as<-;reflexivity end. }
change(YbqW s/\ YbqY(globals s));unfold YbqW;rewrite G5,G6,G7,G8,G9,G10.
pose proof(YN _ _ C _ _ P11)as Cu.
unfold root_open in X11;inversion X11;subst;match goal with En:QJ.entry_call _ _ _ _ _ _|-_=>destruct En as(vs&Args&L&_);pose proof(Yal _ _ _ _ _ _ _ _ _ Cu Ybqp L)as Eq end.
- discriminate Eq.
- subst;match goal with H:evaluate(_,?st)=(Some(panSem.Return ?v),?t)|-_=>exact(YbqZ st t v Cu H)end.
Qed.
End QaEz.
Module QaF0.
Import Base Classical.
Import words.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaq Qav Ql1 Qdg QnH.
Open Scope N_scope.
Definition Ybqy f(args:list(exp 64)):=bool_decide(f=strlit "scratch_release") &&negb(YbM7 args).
Definition Ybqz(p:prog 64):=match p with|Call _ f args|DecCall _ _ f args _=>Ybqy f args||bool_decide(f=strlit "frame_mem_release" \/f=strlit "mem_init") |_=>false end.
Example depth_release_check:forallb(YaD Ybqz YbRN)(functions guestAst)=true/\ excludes_site Ybqz YbRN Ya4=true/\check_live false Ya4=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybr0 {F}(en s:state 64 F)p args:code en=Yi ->reached Ya4 en p s ->YJ p(strlit "scratch_release")args ->args=[Var Local mark_key].
Proof.
intros C At Here;destruct depth_release_check as(Table&Body&_).
pose proof(YaR _ _ Table _ en _ _ C Body At)as Good.
destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[-> ->];change((true&&negb(YbM7 args)) ||false=false)in Good;destruct args as[|x[|y tail]];try discriminate Good;destruct x;try discriminate Good;match goal with k:varkind|-_=>destruct k end;try discriminate Good;unfold YbM7 in Good;destruct(bool_decide _)eqn:Eq in Good;try discriminate Good;apply bool_decide_spec in Eq;subst;reflexivity.
Qed.
End QaF0.
Module QZz.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaq Qaf QmR Qwg QaF0 Ql1 Qdg QwL ProtectedGlobal Qsb QcS QkU QaA Qbt QnH QBW Qk0 Qav.
Open Scope N_scope.
Local Opaque evaluate Yi.
Definition Ybr1(p:prog 64):=match p with Call _ f _|DecCall _ _ f _ _=>bool_decide(f=strlit "mem_init" \/f=strlit "frame_mem_alloc" \/f=strlit "frame_mem_release")|_=>false end.
Example no_frame_reset:forallb(YaD Ybr1 YbRN)(functions guestAst)=true/\ excludes_site Ybr1 YbRN Ya4=true.
Proof. vm_compute;split;reflexivity. Qed.
Definition cursor_keys:=map strlit["frame_mem_ptr";"scratch_ptr"].
Lemma Ybr2 cap g h:(forall k,List.In k cursor_keys ->FLOOKUP h k=FLOOKUP g k) ->YeK cap g ->YeK cap h.
Proof. intros Eq(fp&sp&Fp&Sp&O);exists fp,sp;rewrite !Eq by(cbn[cursor_keys List.map List.In];auto);auto. Qed.
Definition Ybr3 {F}(en:state 64 F)cap lower:=forall st shape tail,reached Ya4 en(DecCall mark_key shape(strlit "scratch_mark")[]tail)st ->lower<clock st ->YeK cap(globals st).
Lemma Ybr4 {F}(en:state 64 F)cap lower p s q u:code en=Yi ->Ybr3 en cap lower ->reached Ya4 en p s ->YbLx p s q u ->Y1y(YeK cap)lower q u.
Proof.
intros C Prior Site(f&args&ls&sh&In&Here&Enter& ->)r t Run Ok Low Ord.
pose proof(YN _ _ C _ _ Site)as Cs;pose proof Enter as(vs&Args&Look&Tick);rewrite Cs in Look.
pose proof Look as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[b rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as Ex;apply forallb_forall with(x:=f)in Ex;[|exact In].
unfold YbLy in Ex;rewrite D in Ex;pose proof(Yb2r _ false Ex _ _ _ Run)as Exit.
destruct r as[[| | | |v|tag x|evt]|];try contradiction;try discriminate Exit.
2:{ apply(Ybr2 cap(globals s));[|exact Ord].
pose proof writer_exceptions_checked as All;apply forallb_forall with(x:=f)in All;[|exact In].
unfold Yaze in All;rewrite D in All;rewrite forallb_forall in All.
intros k K;assert(A:List.In k YKZ)by(right;exact K).
exact(Yazc 8 k _(All k A) (set_locals ls(dec_clock s))t tag x Cs Run). }
assert(No:f<>strlit "mem_init" /\ f<>strlit "frame_mem_alloc" /\ f<>strlit "frame_mem_release").
{ destruct no_frame_reset as(Table&Root);pose proof(YaR _ _ Table _ en _ _ C Root Site)as Clean.
clear - Here Clean. destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];cbn[Ybr1]in Clean;assert(Bad:~(f=strlit "mem_init" \/f=strlit "frame_mem_alloc" \/f=strlit "frame_mem_release"))by(intro Yes;apply(proj2(bool_decide_spec _))in Yes;congruence);tauto. }
destruct In as[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]];try solve[exfalso;destruct No as(A&B&D0);first[exact(A eq_refl)|exact(B eq_refl)|exact(D0 eq_refl)]].
1,2:apply(Ybr2 cap(globals s));try exact Ord;intros k[<-|[<-|[]]];refine(Yuj _ 6 _ _ vs _ ls sh Look(set_locals ls(dec_clock s))t _ Cs Run);vm_compute;reflexivity.
- destruct(Yed _ _ _ _ _ _ _ _ YAx Look)as(n&_&N& ->).
destruct(YzG n(set_locals ls(dec_clock s))t v Cs N Run)as(old&low&S&Fp&Above&Room&_&_&G).
destruct Ord as(fp&sp&Fg&Sg&O);change(FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord old))in S;change(FLOOKUP(globals s)(strlit "frame_mem_ptr")=Some(ValWord low))in Fp.
cbn[globals set_locals dec_clock set_clock]in Sg,Fg;rewrite Sg in S;injection S as<-;rewrite Fg in Fp;injection Fp as<-;specialize(Room(proj1 O)).
exists fp,(Yp9 n sp);rewrite G,!FLOOKUP_UPDATE;repeat split;try assumption;try reflexivity;lia.
- destruct(Yed _ _ _ _ _ _ _ _ QaA.release_lookup Look)as(w& -> &W& ->).
pose proof(Ybr0 en s p args C Site Here)as ->.
destruct(YbMO Ya4 en s p _ ls sh w C(proj2(proj2 depth_release_check))Site Here Enter W)as(st&shape&tail&Mark&Earlier&Frame&Saved).
pose proof(evaluate_clock _ _ _ _ Run)as Time;change(clock t<=clock s-1)in Time.
destruct(Prior st shape tail Mark ltac:(lia))as(fp&sp&Fg&Sg&O);rewrite Sg in Saved;injection Saved as<-.
destruct(YaCq _ _ _ s t sp v Look Run)as(G&_).
exists fp,sp;rewrite G,!FLOOKUP_UPDATE;split;[change(FLOOKUP(globals s)Y1x=Some(ValWord fp));rewrite Frame;exact Fg|auto].
Qed.
End QZz.
Module QZC.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QbI QN QJ Qaf QaI Qwg QmR QZz QcS QwL Qdg Qav Qlc QiZ.
Open Scope N_scope.
Definition Ybr5(p:prog 64):=match p with|DecCall _ _ f _ _|Call _ f _=>existsb(fun g=>bool_decide(f=g))(map strlit["scratch_mark";"compute_jumpdests";"decode_account_from_leaf"]) |_=>false end.
Example depth_observer_excluded:forallb(YaD Ybr5 Ynx)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example depth_locally_safe:YrL Ya4.
Proof. intros k[<-|[<-|[<-|[]]]];vm_compute;reflexivity. Qed.
Local Opaque evaluate Yi guestAst.
Section Within.
Context {F:Type}(en:state 64 F)(cap lower:N).
Hypothesis Code:code en=Yi.
Hypothesis Prior:Ybr3 en cap lower.
Lemma Ybr6 x:reached Ya4 en(fst x)(snd x) ->YrL(fst x) ->Y1y(YeK cap)lower(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd];intros Site Safe.
refine(YbLn YKZ(YeK cap)_ lower p s(YN _ _ Code _ _ Site)Safe _).
- intros g h Eq;apply Ybr2;intros k In;apply Eq;right;exact In.
- intros q u Edge;destruct(YbM0 p s q u Edge(YN _ _ Code _ _ Site)Safe)as[Child|Writer].
+exact(IH(q,u)(YPw _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Child).
+exact(Ybr4 en cap lower _ _ _ _ Code Prior Site Writer).
Qed.
Lemma Ybr7 p s q u:reached Ya4 en p s ->YrL p ->child_run p s q u ->Y1y(YeK cap)lower q u.
Proof.
intros Site Safe Edge;destruct(YbM0 p s q u Edge(YN _ _ Code _ _ Site)Safe)as[Child|W].
- exact(Ybr6(q,u)(reached_child _ _ _ _ _ _ Site Edge)Child).
- exact(Ybr4 en cap lower _ _ _ _ Code Prior Site W).
Qed.
Lemma Ybr8 p s q u:reached Ya4 en p s ->YrL p ->YeK cap(globals s) ->child_run p s q u ->lower<=clock u ->YeK cap(globals u).
Proof.
intros Site Safe Range Edge Low;destruct Edge;try exact Range.
- exact(Ybr7 _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(Ybr7 _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(Ybr7 _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(Ybr7 _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
Theorem Ybr9:YeK cap(globals en) ->forall p s,reached Ya4 en p s ->Ybr5 p=true ->lower<=clock s ->YeK cap(globals s).
Proof.
intros Init p s Path Mark Low.
assert(Track:(YrL p/\(lower<=clock s ->YeK cap(globals s))) \/excludes_site Ybr5 Ynx p=true).
{ clear Mark Low;induction Path.
- left;split;[exact depth_locally_safe|auto].
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[(Safe&Range)|Closed].
+destruct(YbM0 _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|intro L;apply(Ybr8 _ _ _ _ Path Safe(Range ltac:(pose proof(YBG _ _ _ _ H);lia))H L)].
*right;destruct Writer as(f&args&ls&sh&In&_&Enter&_).
exact(YeI Ybr5 Ynx depth_observer_excluded _ _ _ _ _ _ C Enter(YbM2 f In)).
+right;exact(Yy5 Ybr5 Ynx depth_observer_excluded _ _ _ _ C H Closed). }
destruct Track as[(_&V)|X];[exact(V Low)|].
pose proof(YaR _ _ depth_observer_excluded p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Within.
Theorem YbrA {F}(en s:state 64 F)cap p:code en=Yi ->YeK cap(globals en) ->reached Ya4 en p s ->Ybr5 p=true ->YeK cap(globals s).
Proof.
intros C Init Path Mark;remember(clock en-clock s)as n eqn:N;revert s p Path Mark N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(Ybr9 en cap(clock s)C _ Init p s At Seen(N.le_refl _)).
intros st sh tail Visit Earlier;refine(IH(clock en-clock st)_ st _ Visit eq_refl eq_refl).
pose proof(Yas _ _ _ _ Visit);lia.
Qed.
End QZC.
Module QaF1.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import ProtectedGlobal.
Import QaM Qar Qwt Qav Qlc Qaq Qwg QmR QiZ QCF Quj QwL QAR QaI.
Import Qaf FrameIterationWork Qa3.
Import Base Classical.
Import words.
Import list.
Import extra.
Import finite_map alist.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QJ Qaf QbI ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import QaI Qwg Qaq Qsb Qa98 Qar QwL QmR Qlc QiZ Qav.
Local Opaque Yi guestAst evaluate.
Import QAR Qow.
Section Post.
Context {F:Type} (root:prog 64) (start:state 64 F).
Variable lower:N.
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Release:YbM4 root start lower.
Lemma YbrB p s q u:reached root start p s ->YbLx p s q u ->Y1y YbLv(lower-1)q u.
Proof.
intros Site(f&args&ls&sh&In&Here&Enter& ->)r t E Ok Low Arena.
pose proof(YN _ _ Code _ _ Site)as C;destruct Enter as(vs&A&L&Time);pose proof L as Lookup;rewrite C in Lookup.
pose proof Lookup as Raw;unfold lookup_code in Raw;destruct(FLOOKUP Yi f)as[[ps[body rt]]|]eqn:D;[|discriminate].
destruct(_&&_)%bool in Raw;[injection Raw as<- _ _|discriminate].
pose proof checked_writer_exits as X;apply forallb_forall with(x:=f)in X;[|exact In];unfold YbLy in X;rewrite D in X.
pose proof(Yb2r _ false X _ _ _ E)as Exit.
pose proof(evaluate_clock _ _ _ _ E)as TimeAfter;change(clock t<=clock s-1)in TimeAfter.
refine(YbLp f vs body ls sh(dec_clock s)t r In Lookup C(eq_trans(YR6 _ _ _ _ Site)Base)Arena(Release p s f args body ls sh Site Here(ex_intro _ vs(conj A(conj L Time)))ltac:(lia)Arena)E _).
destruct r as[[| | | |v|tag val|ev]|];try contradiction;try discriminate Exit;exact I.
Qed.
Theorem YbrC x:reached root start(fst x)(snd x) ->YrL(fst x) ->Y1y YbLv(lower-1)(fst x)(snd x).
Proof.
induction x as[[p s]IH]using(well_founded_induction eval_lt_wf);cbn[fst snd].
intros Site Normal;pose proof(YN _ _ Code _ _ Site)as C.
apply(YbLn YKZ YbLv YbLw(lower-1)p s C Normal).
intros q u Edge;destruct(YbM0 p s q u Edge C Normal)as[Safe|W].
- exact(IH(q,u)(YPw _ _ _ _ Edge)(reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(YbrB _ _ _ _ Site W).
Qed.
End Post.
Section Reach.
Context {F:Type} (root:prog 64) (start:state 64 F) (lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbM4 root start lower.
Let Valid p(s:state 64 F):=YrL p/\(lower-1<=clock s ->YZ s).
Let Closed p:=excludes_site heap_observer Ynx p=true.
Lemma YbrD p s q u:reached root start p s ->YrL p ->child_run p s q u ->Y1y YbLv(lower-1)q u.
Proof.
intros Site Pure Edge;destruct(YbM0 p s q u Edge(YN _ _ Code _ _ Site)Pure)as[Safe|Writer].
- exact(YbrC root start lower Code Base Releases(q,u) (reached_child _ _ _ _ _ _ Site Edge)Safe).
- exact(YbrB root start lower Code Base Releases p s q u Site Writer).
Qed.
Lemma YbrE p s q u:reached root start p s ->Valid p s ->child_run p s q u -> (lower-1<=clock u ->YZ u).
Proof.
intros Site(Safe&Range)Edge Low;specialize(Range(N.le_trans _ _ _ Low(YBG _ _ _ _ Edge))).
destruct Edge;try exact Range.
- exact(YbrD _ _ _ _ Site Safe(seq_left_run _ _ _)_ _ H I Low Range).
- exact(YbrD _ _ _ _ Site Safe(while_body_run _ _ _ _ H H0 H1)_ _ H2 ltac:(destruct H3 as[->| ->];exact I)Low Range).
- exact(YbrD _ _ _ _ Site Safe(called_run _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
- exact(YbrD _ _ _ _ Site Safe(bound_run _ _ _ _ _ _ _ _ _ H)_ _ H0 I Low Range).
Qed.
End Reach.
Section Observed.
Variable observer:prog 64->bool.
Hypothesis Excluded:forallb(YaD observer Ynx)(functions guestAst)=true.
Context {F:Type}(root:prog 64)(start:state 64 F)(lower:N).
Hypothesis Code:code start=Yi.
Hypothesis Base:base_addr start=n2w sourceBase.
Hypothesis Releases:YbM4 root start lower.
Let Valid p(s:state 64 F):=YrL p/\(lower-1<=clock s ->YZ s).
Let Closed p:=excludes_site observer Ynx p=true.
Theorem YbrF:YZ start ->YrL root ->forall p s,reached root start p s ->observer p=true ->lower-1<=clock s ->YZ s.
Proof.
intros Init Pure p s Path Mark Low.
assert(Track:Valid p s \/Closed p).
{ clear Mark Low;induction Path.
- left;split;auto.
- pose proof(YN _ _ Code _ _ Path)as C.
destruct IHPath as[[Safe Range]|Disjoint].
+destruct(YbM0 _ _ _ _ H C Safe)as[Child|Writer].
*left;split;[exact Child|exact(YbrE root start lower Code Base Releases _ _ _ _ Path(conj Safe Range)H)].
*right;destruct Writer as(f&args&ls&sh&W&_&Enter&_).
exact(YeI observer Ynx Excluded _ _ _ _ _ _ C Enter(YbM2 f W)).
+right;exact(Yy5 observer Ynx Excluded _ _ _ _ C H Disjoint). }
destruct Track as[[_ V]|X];[exact(V Low)|].
pose proof(YaR observer Ynx Excluded p s p s(YN _ _ Code _ _ Path)X(reached_root _ _));congruence.
Qed.
End Observed.
Local Opaque guestAst Yi evaluate.
End QaF1.
Module QaF2.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Parameters.
Import QY QN QZC QZz QaF0 QaF1 QAR QhB QJ Qaq Qaf QaI QG QQ Qar Qdg QBW Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Theorem YbrG {F}(start en s:state 64 F)p:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start Ya4 en ->YZ en ->reached Ya4 en p s ->Ybr5 p=true ->YZ s.
Proof.
intros M B Root Init At Seen;pose proof(YN _ _(proj1 M)_ _ Root)as C.
remember(clock en-clock s)as n eqn:N;revert s p At Seen N.
induction n as[n IH]using(well_founded_induction N.lt_wf_0);intros s p At Seen N.
refine(YbrF Ybr5 depth_observer_excluded Ya4 en(clock s+1)C(eq_trans(YR6 _ _ _ _ Root)B)_ Init depth_locally_safe p s At Seen ltac:(lia)).
intros q u f args b ls sh Visit Here Enter Later Arena hp fp sp w Ptr Word;split.
- intros ->;refine(Yxd start M B q u args b ls sh w(reached_trans _ _ _ _ _ _ Root Visit)_(N.le_0_l _)Enter Word);destruct q;exact Here.
- split;intros ->.
+destruct no_frame_reset as(Table&H);pose proof(YaR _ _ Table _ en _ _ C H Visit)as Bad.
clear -Here Bad;destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Bad.
+pose proof(Ybr0 en u q args C Visit Here)as ->.
refine(YbMP Ya4 en u q b ls sh w hp fp sp C(proj2(proj2 depth_release_check))Visit Here Enter Word Ptr _).
intros st shape tail Mark Earlier;refine(IH(clock en-clock st)_ st _ Mark eq_refl eq_refl).
pose proof(Yas _ _ _ _ Mark);lia.
Qed.
End QaF2.
Module Qln.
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
Import QAw.
Open Scope N_scope.
Import QT.
Import FrameIterationWork QeG.
Import Qww Qa7 Qa2 Qa3 QJ.
Import ProtectedGlobal.
Import QQ Qab.
Local Opaque evaluate.
Import QaH.
Import SourceSemantics.
Import QbK Qaq QiB Qac Qdx Qap.
Import asm.
Import panLang.
Import Qig.
Import Parameters.
Import SourceSemantics Parameters.
Import QHK QyN Q0u QaEt QZJ QZC QcS Qar QaAM Qa5r Qmx.
Definition YgY {F}(en:state 64 F)(addr:word 64):=forall p s,reached YaN en p s ->Ybr5 p=true ->YeK(w2n addr)(globals s) /\ YZ s.
Lemma YbrH p f args:YJ p f args ->(f=strlit "compute_jumpdests" \/f=strlit "decode_account_from_leaf") ->Ybr5 p=true.
Proof. intros Here N;destruct p;cbn[YJ]in Here;try contradiction;destruct Here as[->_];destruct N as[->| ->];reflexivity. Qed.
Lemma YbrI {F}(en:state 64 F)addr initial:mapped en ->YgY en addr ->forall site args,YJ site(strlit "compute_jumpdests")args ->YcR YaN en(YnW addr initial)site(strlit "compute_jumpdests")args.
Proof.
intros Map Ord site args Here s b ls rt r t At Prior Enter Run Flow.
pose proof(path_mapped _ en _ _ Map At)as M.
destruct r as[[| | | |v|tag x|evt]|];try contradiction.
2:{ change(tag=strlit "EvmErr")in Flow;subst tag;destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
exfalso;exact(Yn9 6 _ bitmap_no_error _ _ _ _ Look(set_locals ls(dec_clock s))t x(proj1 M)Run). }
destruct(YbVY s t args b ls rt v M Enter Run)as(len& -> &Len&Fit).
destruct(Ord _ _ At(YbrH _ _ _ Here(or_introl eq_refl)))as[(fp&sp&Fp&Sp&Range)_].
destruct(Y44(set_locals ls(dec_clock s))t len fp sp v(proj1 M)Len Fit Fp Sp(proj1 Range)Run)as(bm&_&_&Ext&_&Keep).
unfold YnW in*;rewrite Keep;[exact Prior|right;lia].
Qed.
End Qln.
Module QaF3.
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
Import QdH QT.
Open Scope N_scope.
Import Qa6C QJ Qao QjE Qa8.
Definition row_cost parts price cap:=YA(YBt parts)+(YA(YBt parts)+price)*cap.
Definition YbrJ:=Yda Yuq.
Lemma YbrK {F} root(start:state 64 F):Yhi root start Yuq.
Proof. intros f ps p sh n D P;apply Ydr;exact(Yaub _ _ _ _ _ D P). Qed.
End QaF3.
Module Qxv.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem.
Definition YbrL:=132929320797970262577678941402512095582802719571570566222120353650213929670336130.
End Qxv.
Module Qxg.
Import Base.
Import string.
Import finite_map.
Import mlstring.
Import panLang.
Import Ast.
Import Qa8 QT QN.
Open Scope N_scope.
Import panSem.
Import QPr QTS QJ.
Definition YbrM(builder merge:N)f:=if decide(f=strlit "update_builder_from_tx")then Some builder else if decide(f=strlit "merge_tx_into_block")then Some merge else None.
Definition YbrN a b:=Yda(YbrM a b) (Yh guestFn_incorporate_tx_into_block).
Definition YbrO:=6+builder_work+YauO.
Example checked_incorporation_quote:YbrN builder_work YauO=Some YbrO.
Proof. vm_compute;reflexivity. Qed.
Local Opaque Yi builder_work YauO.
End Qxg.
Module QNr.
Import Base Classical.
Import words.
Import finite_map.
Import extra.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QbM QT QN.
Open Scope N_scope.
Import Ast.
Import Qsy.
Local Opaque Yi.
Import QbY QJ QaP.
Lemma YbrP {F} root(start s u:state 64 F):reached root start Yeb s ->Yam tx_guard s=true ->evaluate(YdC,dec_clock s)=(None,u) ->reached root start YdC(dec_clock s) /\ reached root start Yeb u.
Proof.
intros R G B;unfold Yam in G;destruct(eval s tx_guard)as[[[w]|xs|name xs]|]eqn:E;try discriminate.
apply Bool.andb_true_iff in G as[W C];apply Bool.negb_true_iff in W,C.
assert(NZ:w<>n2w 0)by(intro Z;assert(K:bool_decide(w=n2w 0)=true)by(apply bool_decide_spec;exact Z);congruence).
apply N.eqb_neq in C;split;eapply reached_child;[exact R|eapply while_body_run;eassumption|exact R|eapply while_next_run;[exact E|exact NZ|exact C|exact B|auto]].
Qed.
End QNr.
Module QaF4.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem Q6j Q5f Q6e QSF.
Definition YbrQ:N:=10^84.
Import QaP.
Definition YbrR:=1000112028846695001929367370082075473716311182235668055207327392641676291952559524081.
Local Opaque YbrR YauR YbrQ Yau3 Yatz Y3p.
End QaF4.
Module Qmd.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem QSF QVD QYa Qm3.
Definition YbrS:N:=124210561694904738394287987533624904424673504085473053728019226858.
Definition YbrT:N:=10^83.
Definition YbrU(driver:N):=YavR|+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",YbrS) |+ (strlit "run_frames",driver).
Definition YbrV:=List.map strlit["ws_storage_root_of";"ws_account_has_storage";"account_has_storage";"account_deployable";"sk_make";"destroy_storage";"mark_account_created";"set_code";"create_finish";"process_message";"process_create_message";"process_message_call"].
Definition YbrW driver:=fold_left YQm YbrV(YbrU driver).
Import alignment.
Example startup_budget_checked:entry_quote Yas7=Some YbrS.
Proof. vm_compute;reflexivity. Qed.
Definition YbrX:=100000000000006633708566941265225960334252841913512099404139368265464129407674541329.
Local Opaque YavR YbrS YbrT Yi Yh.
End Qmd.
Module Qxn.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem Qh3 QSF QVD.
Import Qmd FrameIterationWork Qa3 QpE Qa4z.
Definition YbrY:=List.map strlit[
"ws_storage_trie";"ws_get_storage";"get_storage";"op_sload";"get_storage_original";"op_sstore";
"start_child";"generic_create";"op_create";"generic_call";"op_call";"op_callcode";"op_delegatecall";
"op_create2";"op_staticcall";"op_dispatch";"rollback_child_access";"finish_child";"frame_epilogue"].
Definition YbrZ:=89571714699644032633136825656356630775826095516828596769357053642407980.
Local Opaque YavR YbrS Yi Yh Yasi Yaa3.
End Qxn.
Module QaF5.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ QgM QcV Qns.
Definition Ybra p ticks cap:=(4+YnH p ticks)*cap.
Definition Ybrb:=635392250123051364570218746521627260942264.
Definition Ybrc:=1759453929110314608297175695559076690031691968793.
Local Opaque Yb0u YnH Yi evaluate.
Definition Ybrd:=4621034552770935630870110555890394588754577.
Definition Ybre:=1759453929110314609384625226431293441707975661135.
End QaF5.
Module QaF6.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem Qhn Qh3 Q6j Qxv Qmd.
Import HostMemory.
Import FrameIterationWork.
Section Prices.
Variables YbrX Ybrf:N.
Definition Ybrg:=YasQ YbrX YauR YbrL Yasn.
Local Opaque YbrL Yi.
End Prices.
End QaF6.
Module QmS.
Import words.
Import lemmas.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem Qh3 QSF Qbx QVD Qm3.
Import Qmd FrameIterationWork Qa3 QpE Qa8.
Import Qxn Qsy Qa4z.
Definition Ybrh decoder:=(YavR|+ (strlit "frame_open",5856480364847) |+ (strlit "frame_start",YbrS)) |+ (strlit "decode_witness_to_mpt",decoder) |+ (strlit "htab_truncate",8+Yaa3(2^64)).
Definition Ybri decoder:=fold_left YQm YbrY(Ybrh decoder).
Definition Ybrj decoder:=Yda(YaI(Ybri decoder))YR.
Definition Ybrk:=119469884980701789605477632950083535237207400645992190756097592688675.
Example ordered_row_checked:Ybrj Yafj=Some Ybrk.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YavR YbrS Yi Yh Yasi Yaa3.
End QmS.
Module QaF7.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QQ QN QT QbT Qa38.
Open Scope N_scope.
Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import QjN Qao QkL QxK Qo4 Qsg Qn0.
Local Opaque Yi evaluate.
Lemma Ybrl:FLOOKUP Yi(strlit "decode_host_input")=Some([], (Yh guestFn_decode_host_input,One)).
Proof. vm_compute;reflexivity. Qed.
Lemma Ybrm input(s t:state 64 HostMemory):mapped s ->Y5Z input s ->evaluate(Yf4,s)<>(None,t).
Proof.
intros M Big E;unfold Yf4 in E;rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try lazymatch type of E with(Some _,_)=(None,_)=>discriminate E end.
- unfold lookup_code in L;rewrite Ybrl in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
eapply(YadE input(set_locals ls(dec_clock s)));[exact M|exact Big|exact B].
- destruct(bool_decide _);[|discriminate];destruct(FLOOKUP _ _);[|discriminate];destruct(_&&_)%bool;[|discriminate].
eapply(Y7w Ya1b);[reflexivity|exact E].
Qed.
Definition Ybrn:=1+(YA Yf4+(YadB+Yaic)+0).
Lemma Ybro input(s:state 64 HostMemory)tail:mapped s ->Y5Z input s ->Ybq s(Seq Yf4 tail)Ybrn.
Proof.
intros M Big;apply Yr1.
- apply YaKe;[exact M| |exact Yaid].
intros ps p ret ls Fn;rewrite Ybrl in Fn;injection Fn as _<- _.
exact(YadC input(set_locals ls(dec_clock s))M Big).
- intros mid E;exact(False_rect _(Ybrm input s mid M Big E)).
Qed.
End QaF7.
Module QaF8.
Import Base Classical.
Import words.
Import mlstring.
Import panLang.
Import panSem panProps.
Import QN QQ Qg2.
Open Scope N_scope.
Local Opaque Yi evaluate.
Definition Ybrp {F} (initial:ffi.ffi_state F)p:=forall(s t:state 64 F)r,mapped s ->panSem.ffi s=initial ->evaluate(p,s)=(r,t) ->successful r ->panSem.ffi t=initial.
Definition Ybrq {F} (initial:ffi.ffi_state F)f:=forall(vs:list(panSem.v 64))p ls sh,lookup_code Yi f vs=Some(p,(ls,sh)) ->forall(s t:state 64 F)v,mapped s ->panSem.ffi s=initial ->evaluate(p,set_locals ls s)=(Some(panSem.Return v),t) ->panSem.ffi t=initial.
Definition Ybrr {F} initial allow:=forall f,allow f=true -> @Ybrq F initial f.
Import finite_map.
Import string.
Definition inert_primitive(p:prog 64) :=match p with|Assign _ _ _|panLang.Skip|panLang.Primitive _ _ _|panLang.Store _ _|panLang.Store32 _ _|panLang.StoreByte _ _|panLang.Return _|Raise _ _|panLang.Break|panLang.Continue=>true|_=>false end.
Fixpoint host_check(allow:mlstring->bool) (p:prog 64) :=match p with|Seq a b|If _ a b=>host_check allow a&&host_check allow b|Dec _ _ _ b|While _ b=>host_check allow b|DecCall _ _ f _ b=>allow f&&host_check allow b|panLang.Call(Some(None,None))f _|panLang.Call None f _=>allow f|panLang.Call(Some(Some(k,key),None))f _=>allow f|_=>inert_primitive p end.
Lemma Ybrs {F} initial p:inert_primitive p=true -> @Ybrp F initial p.
Proof.
destruct p;cbn[inert_primitive];try discriminate;intros H s t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;repeat first[solve[injection E as<- <-;exact A]|match type of E with context[match ?x with _=>_ end]=>destruct x end].
all:injection E as<- <-;destruct v;exact A.
Qed.
Lemma Ybrt {F} initial g b: @Ybrp F initial b -> @Ybrp F initial(While g b).
Proof.
intros P s;remember(clock s)as fuel eqn:K;revert s K;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(bool_decide _);[injection E as<- <-;exact A|].
destruct(clock s=?0)eqn:Z;[injection E as<- <-;exact A|apply N.eqb_neq in Z].
destruct(evaluate(b,dec_clock s))as[o u]eqn:B;pose proof(evaluate_clock _ _ _ _ B)as Le;cbn[dec_clock clock set_clock]in Le.
destruct o as[exit|];[destruct exit|];try solve[injection E as<- <-;eapply(P(dec_clock s)_ _ M A B);exact Ok||exact I];try solve[injection E as<- <-;contradiction].
all:exact(IH(clock u)ltac:(lia)u eq_refl t r(YI _ _ _ _ B M) (P(dec_clock s)_ _ M A B I)E Ok).
Qed.
Lemma Ybru {F} initial allow: @Ybrr F initial allow ->forall p,host_check allow p=true -> @Ybrp F initial p.
Proof.
intros Env p;induction p;cbn[host_check];try apply Ybrs;try apply IHp;try(intros Check;apply Ybrt,IHp,Check).
all:intros Check st t r M A E Ok;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite ?fix_clock_evaluate in E.
- destruct(eval st e);[|injection E as<- <-;exact A];destruct(bool_decide _);[|injection E as<- <-;exact A].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-;match type of B with evaluate(_,?u0)=_=>exact(IHp Check u0 _ _ M A B Ok)end.
- apply Bool.andb_true_iff in Check as[CL CR];destruct(evaluate(p1,st))as[[r1|]u]eqn:B;[injection E as<- <-;exact(IHp1 CL _ _ _ M A B Ok)|].
exact(IHp2 CR _ _ _(YI _ _ _ _ B M) (IHp1 CL _ _ _ M A B I)E Ok).
- apply Bool.andb_true_iff in Check as[CL CR];destruct(eval st e)as[[[w]| | ]|];try solve[injection E as<- <-;exact A].
destruct(negb _);[exact(IHp1 CL _ _ _ M A E Ok)|exact(IHp2 CR _ _ _ M A E Ok)].
- destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A];rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct o as[[[[kind key]|] [handler|]]|];try destruct handler as[tag[slot handler]];cbn[inert_primitive]in Check;try discriminate Check.
all:destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
all:pose proof(Env _ Check _ _ _ _ L(dec_clock st)u _ M A B)as Post;destruct(negb _);try destruct(is_valid_value _ _ _ _);injection E as<- <-;first[exact Post|destruct kind;exact Post].
- apply Bool.andb_true_iff in Check as[C1 C2];destruct(extra.OPT_MMAP _ _);[|injection E as<- <-;exact A].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[pc[ls sh]]|]eqn:L;[|injection E as<- <-;exact A].
destruct(clock st=?0);[injection E as<- <-;exact A|];rewrite fix_clock_evaluate in E.
destruct(evaluate(pc,_))as[[exit|]u]eqn:B;[destruct exit|];try solve[injection E as<- <-;contradiction].
destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[o z]eqn:Tail;injection E as<- <-.
match type of Tail with evaluate(_,?tail_state)=_=>exact(IHp C2 tail_state _ _(YI _ _ _ _ B M) (Env _ C1 _ _ _ _ L(dec_clock st)_ _ M A B)Tail Ok)end.
Qed.
Import finite_map.
Import string.
Definition Ybrv(allow:mlstring->bool)f:=match FLOOKUP Yi f with|Some(_,(p,_))=>if host_check allow p then fun name=>if decide(name=f)then true else allow name else allow|None=>allow end.
Lemma Ybrw {F} initial allow f: @Ybrr F initial allow -> @Ybrr F initial(Ybrv allow f).
Proof.
intros Env;unfold Ybrv;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Decl;[|exact Env].
destruct(host_check allow body)eqn:Check;[|exact Env].
intros name;destruct(decide(name=f))as[->|];[|apply Env].
intros _ vs p ls rt L s t v M A Run;unfold lookup_code in L;rewrite Decl in L;destruct(_&&_)%bool;[injection L as<- <- <-|discriminate L].
match type of Run with evaluate(_,?st)=_=>exact(Ybru initial allow Env body Check st t _ M A Run I)end.
Qed.
End QaF8.
Module QaF9.
Import Base Classical.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaF8 Qbq Qqb QdA QjN QT.
Open Scope N_scope.
Definition Ybrx:=fold_left Ybrv Yaig(fun f=>bool_decide(f=strlit "trap_with")).
Lemma Ybry {F} initial:@Ybrr F initial Ybrx.
Proof.
apply(Yp4 Ybrv(@Ybrr F initial) (Ybrw initial)).
intros f T;apply bool_decide_spec in T;subst f;intros vs p ls sh L s t v M H R.
unfold lookup_code in L;rewrite YPi in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate].
exfalso;exact(YRb _ _ _ R).
Qed.
Fixpoint prefix_host_check fuel(p:prog 64):=match fuel,p with|S n,Seq a b=>host_check Ybrx a&&prefix_host_check n b|_,_=>true end.
Example startup_host_checked:prefix_host_check 14(Yh guestFn_main)=true.
Proof. vm_compute;reflexivity. Qed.
Example clear_host_checked:host_check Ybrx Ya1n=true.
Proof. vm_compute;reflexivity. Qed.
End QaF9.
Module QaFA.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QQ QN QT QbT QfC Qa38.
Open Scope N_scope.
Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import QdA QjN Qao Qn0.
Local Opaque Yi evaluate.
Import QaF7 QaF9 QaF8 QdA Qa8 Qbx Qg2 QQ QaY Qlw QnS Qj4 QfC Qax Qd1.
Lemma Ybrz input(s t:state 64 HostMemory):Y5Z input s ->panSem.ffi t=panSem.ffi s ->sh_memaddrs t=sh_memaddrs s ->Y5Z input t.
Proof. intros(O&H&D&B)E S;unfold Y5Z;rewrite E,S;auto. Qed.
Definition Ybs0 input p n:=forall s,mapped s ->Y5Z input s ->Ybq s p n.
Lemma Ybs1 input fuel p tail a b:prefix_host_check fuel p=true ->fine_prefix fuel(YaI Yaih)p=(Some a,tail) ->Ybs0 input tail b ->Ybs0 input p(a+b).
Proof.
revert p tail a b;induction fuel as[|n IH];intros p tail a b Safe Q Right.
- injection Q as<- <-;exact Right.
- destruct p;try(injection Q as<- <-;exact Right).
cbn[prefix_host_check]in Safe;apply Bool.andb_true_iff in Safe as[Left Rest].
cbn[fine_prefix]in Q;destruct(fine_prefix n(YaI Yaih)p2)as[[v|]q]eqn:T;destruct(Yda(YaI Yaih)p1)as[w|]eqn:V;try discriminate Q;injection Q as<- <-.
change(Ybs0 input(Seq p1 p2) (1+(w+v)+b)).
replace(1+(w+v)+b)with(1+(w+(v+b)))by lia.
intros s M Big;apply Yr1.
+intros r t k;exact(YdY _ Yaii _ _ V s r t k M).
+intros u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
apply(IH _ _ _ _ Rest T Right u(YI _ _ _ _ E M)).
apply(Ybrz _ s u Big);[exact(Ybru _ _(Ybry(panSem.ffi s))p1 Left s u None M eq_refl E I)|exact Sh].
Qed.
Lemma Ybs2 input key args tail n:Ybs0 input tail n ->Ybs0 input(DecCall key One(strlit "alloc")args tail) (YA(DecCall key One(strlit "alloc")args tail)+(84+n)).
Proof.
intros Tail s M H;apply YaKk with(post:=Y5Z input);[exact M| |].
- intros ps p ret ls D;rewrite Yey in D;injection D as<- <- <-;split.
+intros r t k;exact(YdY _ YaaR(Yh guestFn_alloc)84 eq_refl(set_locals ls(dec_clock s))r t k M).
+intros v u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
apply(Ybrz input s u H);[exact(YaMq(set_locals ls(dec_clock s))u v(proj1 M)E)|exact Sh].
- intros u ls Mu Hu;exact(Tail(set_locals ls u)Mu Hu).
Qed.
Lemma Ybs3 input key tail n:Ybs0 input tail n ->Ybs0 input(Dec key One(panLang.Const(words.n2w 0))tail) (2+n).
Proof. intros Tail s M H r t k E G W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E G W);intros v _ u o j;exact(Tail(set_var key v s)M H o u j). Qed.
Lemma Ybs4 input:Ybs0 input(Yh guestFn_main) (Yail+1845).
Proof.
apply(Ybs1 input 14 _ _ _ _ startup_host_checked checked_startup_prefix).
change(Ybs0 input Ya1o(2+(84+(2+(84+(1+(299+(2+(2+Ybrn))))))))).
unfold Ya1o;apply Ybs2,Ybs2.
intros s M Big;apply(Yr1 _ _ _ 299(2+(2+Ybrn))).
- exact(YaX8 s(local_arg "z32") (panLang.Const(words.n2w 32))32 M eq_refl ltac:(vm_compute;reflexivity)).
- intros u E;destruct(evaluate_invariants _ _ _ _ E)as(_&Sh&_).
pose proof(Ybrz input s u Big(Ybru _ _(Ybry(panSem.ffi s))_ clear_host_checked s u None M eq_refl E I)Sh)as Hu.
exact(Ybs3 input _ _ _(Ybs3 input _ _ _(fun st Map B=>Ybro input st Ynw Map B))u(YI _ _ _ _ E M)Hu).
Qed.
End QaFA.
Module Qty.
Import Base.
Import panSem.
Import ffi.
Import Ast HostMemory.
Import Parameters SourceSemantics.
Import QQ QN QT QbT QfC Qa38.
Open Scope N_scope.
Import Classical.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panProps.
Import extra.
Import QdA Qao Qva.
Local Opaque Yi evaluate.
Import QdA Qg2 QQ QfC QaFA Qog QG Qj3 QbM Qay Qah.
Definition Ybs5:=1+(Yail+1845).
Lemma Ybs6 {F} ds(s t:state 64 F):evaluate_decls s ds=Some t ->panSem.ffi t=panSem.ffi s.
Proof.
revert s t;induction ds as[|d ds IH];intros s t E;[injection E as<-;reflexivity|].
destruct d;rewrite evaluate_decls_cons_cases in E;repeat match type of E with context[match ?x with _=>_ end]=>destruct x eqn:?;cbn beta iota zeta in E end;try discriminate E;apply IH in E;exact E.
Qed.
Import list.
Local Opaque YpZ guestAst Yail.
Lemma Ybs7 input(s:state 64 HostMemory):mapped s ->Y5Z input s ->QbT.Ybq s QG.entry_call Ybs5.
Proof.
intros M Big r t k E Good W;unfold QG.entry_call in E,W.
rewrite YaO in W;cbn[work_layer]in W;unfold YgK in W.
rewrite evaluate_eqn in E;cbn[evaluate_body extra.OPT_MMAP]in E;cbn[extra.OPT_MMAP]in W.
unfold lookup_code in E,W;rewrite(proj1 M),entry_declaration in E,W.
cbn[LENGTH MAP ZIP List.map]in E,W.
lazymatch type of W with context[if ?test then Some(YpZ,_)else None]=>destruct test eqn:Valid end;[|injection W as<-;change(1<=1+(Yail+1845));lia].
destruct(clock s=?0);[injection W as<-;change(1<=1+(Yail+1845));lia|].
rewrite fix_clock_evaluate in E.
lazymatch type of E with context[evaluate(YpZ,?st)]=>set(callee:=st)in*end.
destruct(evaluate(YpZ,callee))as[res u]eqn:Run.
destruct(Yaz YA YpZ callee)as[j J];rewrite J in W.
assert(NT:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
pose proof(Ybs4 input callee M Big res u j Run NT J)as B.
destruct res as[exit|];[destruct exit|];injection W as<-;change(1+(j+0)<=1+(Yail+1845));lia.
Qed.
Theorem Ybs8 input out:1073741808<Yy6 input ->Yajn input out Ybs5.
Proof.
intros Big ctxt s0 k res t j C D E O W.
assert(M:mapped(set_clock k s0))by(split;[exact(evaluate_decls_functions _ _ _ D)|exact(YQ _ _ _ D)]).
pose proof(Ybs6 _ _ _ D)as Ffi.
assert(H:Y5Z input(set_clock k s0)).
{ unfold Y5Z;change(panSem.ffi(set_clock k s0))with(panSem.ffi s0);rewrite Ffi;repeat split;[exact(YamC _ _ _ D)|exact Big]. }
exact(Ybs7 input _ M H res t j E ltac:(intros ->;exact O)W).
Qed.
End Qty.
Module QaFB.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY.
Definition Ybs9:N:=18446744073709551615.
Definition counted_rows processing:=(row_fixed+processing)*Ybs9.
End QaFB.
Module QaFC.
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
Import QU QdH QT Qlm QaC QaZ.
Open Scope N_scope.
Import Qa6C.
Section MergeCursors.
Variables(i j:mlstring).
Definition YbsA {F} (s:state 64 F)a b:=Ya s i a/\ Ya s j b.
Definition YbsB {F} p:=forall(s t:state 64 F)a b,YbsA s a b ->evaluate(p,s)=(None,t) ->YbsA t(a+n2w 1)%w b \/YbsA t a(b+n2w 1)%w.
Lemma YbsC {F} p x y(s t:state 64 F)a b:framed_stride i p=Some x ->framed_stride j p=Some y ->YbsA s a b ->evaluate(p,s)=(None,t) ->YbsA t(a+n2w x)%w(b+n2w y)%w.
Proof.
intros X Y(A&B)E;pose proof(YasS i p x X s a A)as I;pose proof(YasS j p y Y s b B)as J;rewrite E in I,J;split;assumption.
Qed.
Lemma YbsD {F} p:(framed_stride i p=Some 1/\ framed_stride j p=Some 0) \/ (framed_stride i p=Some 0/\ framed_stride j p=Some 1) ->@YbsB F p.
Proof.
intros[(X&Y)|(X&Y)]s t a b Slots E;pose proof(YbsC p _ _ s t a b X Y Slots E)as D;rewrite(proj1 WORD_ADD_0)in D;auto.
Qed.
Lemma YbsE {F} g p q:@YbsB F p ->@YbsB F q ->@YbsB F(If g p q).
Proof.
intros P Q s t a b Slots E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| | ]|];try discriminate;destruct(negb _);[eapply P|eapply Q];eassumption.
Qed.
Lemma YbsF {F} p q:@YbsB F p ->framed_stride i q=Some 0 ->framed_stride j q=Some 0 -> @YbsB F(Seq p q).
Proof.
intros P X Y s t a b Slots E;destruct(Ya5 _ _ _ _ E)as(u&Head&Tail).
destruct(P _ _ _ _ Slots Head)as[Step|Step];pose proof(YbsC q 0 0 u t _ _ X Y Step Tail)as D;rewrite !(proj1 WORD_ADD_0)in D;auto.
Qed.
Lemma YbsG {F} (s t:state 64 F)k v a b:k<>i ->k<>j ->YbsA s a b ->YbsA(set_var k v(set_locals(locals s)t))a b.
Proof.
intros I J(A&B);unfold YbsA,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Lemma YbsH {F} (s t:state 64 F)k a b:k<>i ->k<>j ->YbsA t a b ->YbsA(YcX s t k)a b.
Proof. intros I J(A&B);split;apply YcJ;assumption. Qed.
Lemma YbsI {F} k sh e p:k<>i ->k<>j ->@YbsB F p ->@YbsB F(Dec k sh e p).
Proof.
intros I J P s t a b Slots E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&V&Tail& ->).
assert(Inside:YbsA(set_var k v s)a b)by exact(YbsG s s k v a b I J Slots).
destruct(P _ _ _ _ Inside Tail);[left|right];apply YbsH;assumption.
Qed.
Lemma YbsJ {F} k sh fn args p:k<>i ->k<>j ->@YbsB F p ->@YbsB F(DecCall k sh fn args p).
Proof.
intros I J P s t a b Slots E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&z&u&_&_&_&Tail& ->).
destruct(P _ _ _ _(YbsG s z k val a b I J Slots)Tail);[left|right];apply YbsH;assumption.
Qed.
End MergeCursors.
Theorem YbsK {F}:@YbsB(strlit "i")(strlit "j")F(snd Y5P).
Proof.
do 2(apply YbsI;[discriminate|discriminate|]).
apply YbsJ;[discriminate|discriminate|].
apply YbsF;[|reflexivity|reflexivity].
apply YbsE;apply YbsD;[left|right];split;reflexivity.
Qed.
End QaFC.
Module QaFD.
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
Import QdH QT.
Open Scope N_scope.
Import Qa6C QcQ QaFC Qlv QaF3 Qbn QJ QQ Qao QaP.
Definition YbsL a b:exp 64:=Cmp Less(Var Local(strlit a))(Var Local(strlit b)).
Definition YbsM(e:exp 64):=Cmp NotEqual(Const(n2w 0))e.
Definition YbsN(p q:exp 64):=Op And[YbsM p;YbsM q].
Lemma YbsO {F} (s:state 64 F)p q w:eval s(YbsN p q)=Some(ValWord w) ->w<>n2w 0 ->exists a b,eval s p=Some(ValWord a) /\ eval s q=Some(ValWord b) /\ a<>n2w 0/\ b<>n2w 0.
Proof.
cbn[YbsN YbsM eval extra.OPT_MMAP].
destruct(eval s p)as[[[a]| | ]|]eqn:P;try discriminate.
destruct(eval s q)as[[[b]| | ]|]eqn:Q;try discriminate.
intros E W;exists a,b;split;[reflexivity|split;[reflexivity|]].
split;intro Z;subst;apply W;clear W.
- cbn[ValWord word_cmp]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
destruct(bool_decide(n2w 0=b))in E;change(Some(ValWord(n2w 0))=Some(ValWord w))in E;injection E as<-;reflexivity.
- cbn[ValWord word_cmp]in E;change(bool_decide(n2w 0=n2w 0:>word 64))with true in E.
destruct(bool_decide(n2w 0=a))in E;change(Some(ValWord(n2w 0))=Some(ValWord w))in E;injection E as<-;reflexivity.
Qed.
Definition YbsP {F} (s:state 64 F):=YvP YeS s(strlit "i")+YvP YeS s(strlit "j").
Definition YbsQ:=2*(dimword 64-1).
Lemma YbsR {F} (s:state 64 F)w:eval s(fst Y5P)=Some(ValWord w) ->w<>n2w 0 ->exists a b,YbsA(strlit "i")(strlit "j")s a b/\ YeS a<dimword 64-1/\ YeS b<dimword 64-1.
Proof.
intros G Nz;destruct(YbsO s(YbsL "i" "mid")(YbsL "j" "right")w G Nz)as(x&y&X&Y&Nx&Ny).
destruct(Ya0T _ _ _ _ X Nx)as(a&A&I).
destruct(Ya0T _ _ _ _ Y Ny)as(b&B&J).
exists a,b;exact(conj(conj A B)(conj I J)).
Qed.
Lemma YbsS {F} (s:state 64 F)a b:YbsA(strlit "i")(strlit "j")s a b ->YbsP s=YeS a+YeS b.
Proof.
intros(A&B);unfold YbsP;rewrite(YxL _ _ _ _ A),(YxL _ _ _ _ B);reflexivity.
Qed.
Theorem YbsT {F} root(start:state 64 F)price:YbZ root start(snd Y5P)price ->YbZ root start(YBt Y5P) (row_cost Y5P price YbsQ).
Proof.
intros Cost s r t k Site M E Good W;set(rank:=fun st:state 64 F=>YbsQ-YbsP st).
eapply N.le_trans with(m:=row_cost Y5P price(rank s));[|unfold row_cost,rank;nia].
eapply(Yos YA(fst Y5P)(snd Y5P) (fun st n=>reached root start(YBt Y5P)st/\ mapped st/\ n=rank st)price); [|exact(conj Site(conj M eq_refl))|exact E|exact Good|exact W].
intros st n v res u(Here&Map& ->)G NZ Fuel B Nt.
destruct(YbsR st v G NZ)as(a&b&Slots&I&J).
assert(Room:YbsP st<YbsQ)by(rewrite(YbsS _ _ _ Slots);unfold YbsQ;lia).
split.
- intros h H;refine(Cost(dec_clock st)res u h _ Map B Nt H);eapply reached_child;[exact Here|eapply while_body_run;eauto;lia].
- destruct res as[exit|];[destruct exit|];try solve[unfold rank;lia|exfalso;exact(YD6(snd Y5P)eq_refl _ _ B)].
pose proof(YbsK(dec_clock st)u a b Slots B)as Step.
assert(Grow:YbsP u=YbsP st+1).
{ rewrite(YbsS _ _ _ Slots);destruct Step as[Step|Step];rewrite(YbsS _ _ _ Step).
- rewrite(YO9 a 1(dimword 64-1)I ltac:(vm_compute;reflexivity));lia.
- rewrite(YO9 b 1(dimword 64-1)J ltac:(vm_compute;reflexivity));lia. }
exists(rank u);split;[unfold rank;lia|].
split;[eapply reached_child;[exact Here|eapply while_next_run;[exact G|exact NZ|lia|exact B|auto]]|].
exact(conj(YI _ _ _ _ B Map)eq_refl).
Qed.
End QaFD.
Module QaFE.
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
Import QdH QT Qnm.
Open Scope N_scope.
Import Qa6C QVi QaFC QaF3 Qbn QJ Qao QaP QaFD QjE Qa8 Qnm.
Definition YbsU g p:=match YbrJ p with|Some k=>match g with Cmp Less _ _=>YasT g p k|_=>Some((YA(While g p)+k)*YbsQ)end|None=>None end.
Definition YbsV:=normal_quote_using YbsU Yuq(snd YQJ).
Lemma leaf_budget {F} root(start:state 64 F)p n:YbrJ p=Some n ->YbZ root start p n.
Proof. intro C;exact(YMu root start _ _(YbrK _ _)p n(YSG _)C). Qed.
Local Opaque Yuq YbrJ.
Lemma YbsW {F} root(start:state 64 F)parts: (parts=Yb0Y \/parts=Yb0Z) ->forall e,YbsU(fst parts)(snd parts)=Some e ->YbZ root start(YBt parts)(YA(YBt parts)+e).
Proof.
intros[Ei|Ej]e Q;subst parts;unfold YbsU in Q;destruct(YbrJ _)as[n|]eqn:C;[|discriminate| |discriminate].
all:lazymatch type of C with YbrJ(snd ?parts)=Some ?num=>eapply(YasW(reached root start) (fst parts)(snd parts)num e)end;[intros;eapply reached_child;eassumption|exact Q|];exact(leaf_budget root start _ _ C).
Qed.
Lemma YbsX {F} root(start:state 64 F):forall e,YbsU(fst Y5P)(snd Y5P)=Some e ->YbZ root start(YBt Y5P)(YA(YBt Y5P)+e).
Proof.
intros e Q;unfold YbsU in Q;destruct(YbrJ(snd Y5P))as[n|]eqn:C;[|discriminate].
change(Some((YA(YBt Y5P)+n)*YbsQ)=Some e)in Q;injection Q as<-.
apply YbsT;exact(leaf_budget root start _ _ C).
Qed.
Theorem YbsY {F} n:YbsV=Some n -> @Yb1 F YA(snd YQJ)n.
Proof.
intros Q s r t k M;refine(YUL(snd YQJ)s _ _(YbrK _ _)_ _ _ Q _ r t k(reached_root _ _)M).
cbn[snd YQJ Yb0X Yum outer_loops List.nth Yh guestFn_sort_elems body reached_loops List.app].
repeat split;try exact I.
- exact(YbsX(snd YQJ)s).
- exact(YbsW(snd YQJ)s Yb0Y(or_introl eq_refl)).
- exact(YbsW(snd YQJ)s Yb0Z(or_intror eq_refl)).
Qed.
Definition YbsZ:=21778071765242379273892757087213689503233.
Example merge_pass_checked:YbsV=Some YbsZ.
Proof. vm_compute;reflexivity. Qed.
End QaFE.
Module QaFF.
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
Import QU QdH QT.
Open Scope N_scope.
Import QaFC QJ QaP.
Lemma Ybsa {F} (s:state 64 F)k1 k2(x y v:word 64):Ya s k1 x ->Ya s k2 y ->w2n x<INT_MIN 64 ->w2n y<INT_MIN 64 ->eval s(Cmp Less(Var Local k1)(Var Local k2))=Some(ValWord v) ->v<>n2w 0 ->w2n x<w2n y.
Proof.
intros X Y S T E Nz;cbn[eval]in E;rewrite X,Y in E;cbn[ValWord word_cmp]in E.
rewrite word_lt_Zs in E;unfold Zs in E;destruct(N.leb_spec(INT_MIN 64)(w2n x));[lia|];destruct(N.leb_spec(INT_MIN 64)(w2n y));[lia|];destruct(Z.ltb_spec(Z.of_N(w2n x))(Z.of_N(w2n y)));[lia|].
injection E as<-;contradiction.
Qed.
End QaFF.
Module QaFG.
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
Import QdH QT.
Open Scope N_scope.
Import QaFC QaF3 QJ QaP Qa6C QbM.
Definition Ybsb:=match YbrJ Yb0c with Some cost=>cost|None=>0 end.
Example swap_checked:YbrJ Yb0c=Some Ybsb.
Proof. vm_compute;reflexivity. Qed.
End QaFG.
Module Qxh.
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
Import QU QdH QT QaN.
Open Scope N_scope.
Import QaFC QaF3 QJ QQ Qao Qay QaP Qa6C QaFE Qlw QbT Qn0 QbM.
Definition Ybsc:=Yh guestFn_sort_elems.
Definition Ybsd:=match Ybsc with Seq _(DecCall _ _ _ _(DecCall _ _ _ _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq _ q))))))=>q|_=>Skip end.
Definition Ybse:=Seq(YBt Yum)Ybsd.
Definition Ybsf {F} p cost:=forall(s:state 64 F)n,mapped s ->Ya s(strlit "n")n ->w2n n<=4294967296 ->Ybq s p cost.
Lemma input_decl {F} key sh e p price:key<>strlit "n" ->@Ybsf F p price -> @Ybsf F(Dec key sh e p) ((1+operand_steps e)+price).
Proof.
intros Diff P s n M Nn Size r t k E Nt W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;apply(P(set_var key v s)n M);[unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence|exact Size].
Qed.
Definition Ybsg:=match Ybsc with Seq a _=>a|_=>Skip end.
Definition Ybsh(o:option N):=match o with Some n=>n|None=>0 end.
Lemma Ybsi:YbrJ Ybsg=Some(Ybsh(YbrJ Ybsg)).
Proof. vm_compute;reflexivity. Qed.
Lemma input_prefix {F} a b k rest:YbrJ a=Some k ->framed(strlit "n")a=true -> @Ybsf F b rest ->@Ybsf F(Seq a b)(1+(k+rest)).
Proof.
intros Quote Frame Tail s n M Nn Size;apply Yr1.
- intros r t h;exact(leaf_budget a s a k Quote s r t h(reached_root _ _)M).
- intros u Run;apply(Tail u n(YI a s u None Run M));[exact(kept_word _ _ _ _ _ Frame Run Nn)|exact Size].
Qed.
End Qxh.
Module QkA.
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
Import QT QN QbM.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import extra.
Import SourceSemantics Parameters.
Import list.
Import Qsx QoT Qhj Qem QVi QJ Qzm.
Definition Ybsj u d w:=YasU(Yasd u d w)3(Yh guestFn_compute_state_root).
Lemma Ybsk {F} root(start:state 64 F)u d w n:YbZ root start(Yh guestFn_mpt_set)u ->YbZ root start(Yh guestFn_mpt_root)d ->YbZ root start(Yh guestFn_mpt_from_witness)w ->Ybsj u d w=Some n ->YbZ root start(Yh guestFn_compute_state_root)n.
Proof.
intros U D W Q;refine(YasX root start(Yasd u d w)3 _ _ _ Q).
intros f ps p sh n0 Decl;unfold Yasd;destruct(bool_decide(f=strlit "mpt_set"))eqn:S.
{ apply bool_decide_spec in S;subst;intros[= <-];YaoS Decl "mpt_set" guestFn_mpt_set[(strlit "m",One);(strlit "key",One);(strlit "klen",One);(strlit "vptr",One);(strlit "vlen",One)]One U. }
destruct(bool_decide(f=strlit "mpt_root"))eqn:T.
{ apply bool_decide_spec in T;subst;intros[= <-];YaoS Decl "mpt_root" guestFn_mpt_root[(strlit "m",One);(strlit "out",One)]One D. }
destruct(bool_decide(f=strlit "mpt_from_witness"))eqn:E.
{ apply bool_decide_spec in E;subst;intros[= <-];YaoS Decl "mpt_from_witness" guestFn_mpt_from_witness[(strlit "db",One);(strlit "root_hash",One);(strlit "secured",One)]One W. }
intros V;apply Ydr;exact(Yasg _ _ _ _ _ Decl V).
Qed.
Definition Ybsl:=29006704011031018528665040110193145794765065317987071726534049814805143798427842450804086466637041602.
End QkA.
Module Qj0.
Import Base Classical.
Import panLang.
Import panSem.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY QN Qem Qfk QjE Q5f Q6e QSF QVi Qak.
Definition Ybsm msg incorporation f:=if bool_decide(f=strlit "process_message_call")then Some msg else if bool_decide(f=strlit "incorporate_tx_into_block")then Some incorporation else Yau3 Yatz Y3p f.
Definition Ybsn msg inc:=YasU(Ybsm msg inc)2 Yae.
Local Opaque Yi Yid Yae Yau3 Yatz Y3p Yh YasU.
Theorem Ybso {F} root(start:state 64 F)msg inc price:Ybsn msg inc=Some price ->YbZ root start(Yh guestFn_process_message_call)msg ->YbZ root start Yid inc ->YbZ root start Yae price.
Proof.
intros Q Msg Build;apply(YasX root start(Ybsm msg inc)2);[|exact Q].
assert(Helpers:Yhi root start(Yau3 Yatz Y3p)).
{ intros f ps p sh n D P;apply Ydr;exact(Yau7 _ _ _ _ _ D P). }
set(merge_calls:=fun f=>if bool_decide(f=strlit "incorporate_tx_into_block")then Some inc else Yau3 Yatz Y3p f).
assert(Merge:Yhi root start merge_calls).
{ unfold merge_calls;refine(Yauc root start _(strlit "incorporate_tx_into_block") []Yid One _ Helpers _ _).
- vm_compute;reflexivity.
- intros n[= <-];exact Build. }
change(Yhi root start(fun f=>if bool_decide(f=strlit "process_message_call")then Some msg else merge_calls f)).
refine(Yauc root start _(strlit "process_message_call") [(strlit "msg",One)] (Yh guestFn_process_message_call)One _ Merge _ _).
- vm_compute;reflexivity.
- intros n[= <-];exact Msg.
Qed.
End Qj0.
Module QaFH.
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
Import QU QdH QT Qda.
Open Scope N_scope.
Import Qa6C Qda.
Definition normal_finish {F} p(s:state 64 F):=exists t,evaluate(p,s)=(None,t).
Lemma Ybsp {F} key e body(s:state 64 F)w:eval s e=Some(ValWord w) ->normal_finish body(set_var key(ValWord w)s) ->normal_finish(Dec key One e body)s.
Proof.
intros V(u&B);unfold normal_finish;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
match goal with|-context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C end;unfold set_var in B;rewrite B;eexists;reflexivity.
Qed.
Lemma skip_prefix {F} p q(s:state 64 F):evaluate(p,s)=(None,s) ->normal_finish q s ->normal_finish(Seq p q)s.
Proof. intros A(u&B);exists u;rewrite evaluate_eqn;cbn[evaluate_body];rewrite fix_clock_evaluate,A;exact B. Qed.
Lemma Ybsq {F} g p(s:state 64 F):eval s g=Some(ValWord(n2w 0)) ->evaluate(While g p,s)=(None,s).
Proof. intro G;rewrite evaluate_eqn;cbn[evaluate_body];rewrite G;reflexivity. Qed.
Lemma Ybsr {F} key(s:state 64 F)n:Ya s(strlit "n")n ->Ya s key(n2w 0) ->evaluate(Yb0f key,s)=(None,s).
Proof.
intros Nn Zero;rewrite evaluate_eqn;cbn[Yb0f evaluate_body eval loc];rewrite Nn,Zero;cbn[ValWord word_cmp];rewrite word_lo_w2n;change(w2n(n2w 0:word 64))with 0;replace(w2n n<?0)with false by(symmetry;apply N.ltb_ge;lia).
rewrite evaluate_eqn;reflexivity.
Qed.
Lemma Ybss {F} k e(s:state 64 F)old w:Ya s k old ->eval s e=Some(ValWord w) ->normal_finish(Assign Local k e)s.
Proof.
intros L V;unfold normal_finish;rewrite evaluate_eqn;cbn[evaluate_body];rewrite V.
unfold is_valid_value,lookup_kvar;rewrite L;match goal with|-context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C end;eexists;reflexivity.
Qed.
Ltac zero_slot:=unfold Ya in*;cbn[locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;first[assumption|reflexivity].
Lemma Ybst {F} (s:state 64 F)i j:Ya s i(n2w 0) ->Ya s j(n2w 0) ->eval s(Cmp Less(Var Local i)(Var Local j))=Some(ValWord(n2w 0)).
Proof. intros A B;cbn[eval];rewrite A,B;reflexivity. Qed.
Lemma Ybsu {F} (s:state 64 F):Ya s(strlit "i")(n2w 0) ->Ya s(strlit "mid")(n2w 0) ->Ya s(strlit "j")(n2w 0) ->Ya s(strlit "right")(n2w 0) ->eval s(fst Y5P)=Some(ValWord(n2w 0)).
Proof.
intros A B C D;change(fst Y5P)with(Op And[Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "i")(loc "mid"));Cmp NotEqual(Const(n2w 0))(Cmp Less(loc "j")(loc "right"))]).
cbn[eval loc extra.OPT_MMAP];rewrite A,B,C,D;reflexivity.
Qed.
Lemma Ybsv {F} (s:state 64 F)n:Ya s(strlit "n")n ->Ya s(strlit "left")(n2w 0) ->Ya s(strlit "width")(n2w 0) ->normal_finish(snd YQJ)s.
Proof.
intros Nn Left Width;rewrite Yb0k;unfold Yb0g.
Ltac Ybsw:=apply(Ybsp _ _ _ _(n2w 0));[cbn[eval extra.OPT_MMAP];unfold Ya in*;cbn[locals set_locals set_var];rewrite ?FLOOKUP_UPDATE;repeat rewrite FLOOKUP_UPDATE;repeat match goal with H:FLOOKUP _ _=_|- _=>rewrite H end;reflexivity|].
Ybsw;apply skip_prefix;[eapply(Ybsr _ _ n);[zero_slot|zero_slot]|].
Ybsw;apply skip_prefix;[eapply(Ybsr _ _ n);[zero_slot|zero_slot]|].
lazymatch goal with|-normal_finish _ ?st=>change(normal_finish(Dec(strlit "i")One(loc "left")(Dec(strlit "j")One(loc "mid")(Dec(strlit "k")One(loc "left") (Seq(YBt Y5P)(Seq(YBt Yb0Y)(Seq(YBt Yb0Z)Yb0l))))))st)end.
do 3(apply(Ybsp _ _ _ _(n2w 0));[cbn[eval loc];zero_slot|]).
apply skip_prefix;[apply Ybsq;apply Ybsu;zero_slot|].
do 2(apply skip_prefix;[apply Ybsq;apply Ybst;zero_slot|]).
apply(Ybss _ _ _(n2w 0)(n2w 0));[zero_slot|cbn[eval loc];zero_slot].
Qed.
End QaFH.
Module QaFI.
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
Import QU QdH QT Qda.
Open Scope N_scope.
Import Qa6C Qda QaFH.
Lemma Ybsx n:clipped n(n2w 0)(n2w 0)=n2w 0.
Proof. unfold clipped;rewrite(proj1 WORD_ADD_0);change(w2n(n2w 0:word 64))with 0;replace(w2n n<?0)with false by(symmetry;apply N.ltb_ge;lia);reflexivity. Qed.
Lemma Ybsy {F} (s:state 64 F)n:Ya s(strlit "left")(n2w 0) ->Ya s(strlit "n")n ->eval s(fst YQJ)=Some(ValWord(if(n2w 0<n)%w then n2w 1 else n2w 0)).
Proof.
intros L Nn;change(fst YQJ)with(Cmp Less(loc "left")(loc "n"));cbn[eval loc];rewrite L,Nn;reflexivity.
Qed.
Theorem Ybsz {F} (s:state 64 F)n r t:Ya s(strlit "left")(n2w 0) ->Ya s(strlit "width")(n2w 0) ->Ya s(strlit "n")n -> (n2w 0<n)%w=true ->evaluate(YBt YQJ,s)=(r,t) ->r=Some TimeOut.
Proof.
remember(clock s)as fuel;revert s r t Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s r t ->L Width Nn Pos E;unfold YBt in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Ybsy s n L Nn),Pos in E;change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E.
destruct(clock s=?0)eqn:C;[injection E as<- _;reflexivity|apply N.eqb_neq in C].
rewrite fix_clock_evaluate in E;destruct(Ybsv(dec_clock s)n Nn L Width)as(u&B);rewrite B in E.
pose proof(evaluate_clock _ _ _ _ B)as Fuel;change(clock u<=clock s-1)in Fuel.
apply(IH(clock u)ltac:(lia)u r t eq_refl);try assumption.
- pose proof(Yb0n(dec_clock s)u _ _ _ L Width Nn B)as Next;rewrite !Ybsx in Next;exact Next.
- exact(kept_word(strlit "width")(snd YQJ)(dec_clock s)u _ eq_refl B Width).
- exact(kept_word(strlit "n")(snd YQJ)(dec_clock s)u _ eq_refl B Nn).
Qed.
End QaFI.
Module QaFJ.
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
Import QU QdH QT Qlm.
Open Scope N_scope.
Import QaFC QaF3 Qbn QJ QQ Qao Qay QaP Qa6C Qa6B Qlv QaFE QaFF QbT.
Definition halfword:N:=9223372036854775808.
Definition Ybt0 {F} (s:state 64 F)n w l:=Ya s(strlit "n")n/\Ya s(strlit "width")w/\Ya s(strlit "left")l/\ w2n n<halfword/\0<w2n w<=halfword/\w2n l<=w2n n.
Lemma Ybt1 {F} (s t:state 64 F)n w l bit:Ybt0 s n w l ->eval s(fst YQJ)=Some(ValWord bit) ->bit<>n2w 0 ->evaluate(snd YQJ,dec_clock s)=(None,t) ->exists next,Ybt0 t n w next/\w2n l<w2n next.
Proof.
intros(Nn&W&L&Size&Width&Range)G Nz Run.
assert(Less:w2n l<w2n n)by(apply(Ybsa s _ _ l n bit L Nn);try assumption;change(INT_MIN 64)with halfword;lia).
set(mid:=clipped n l w);set(next:=clipped n mid w).
assert(Mid:w2n mid=N.min(w2n n)(w2n l+w2n w))by(apply Yb0o;unfold halfword in*;lia).
assert(Next:w2n next=N.min(w2n n)(w2n mid+w2n w))by(apply Yb0o;unfold halfword in*;lia).
exists next;split;[|lia];unfold Ybt0;split;[exact(kept_word(strlit "n")(snd YQJ)(dec_clock s)t n eq_refl Run Nn)|].
split;[exact(kept_word(strlit "width")(snd YQJ)(dec_clock s)t w eq_refl Run W)|].
split;[exact(Yb0n(dec_clock s)t l w n L W Nn Run)|lia].
Qed.
Definition Ybt2:=row_cost YQJ YbsZ halfword.
Lemma Ybt3 {F} (s:state 64 F)n w l:mapped s ->Ybt0 s n w l ->Ybq s(YBt YQJ)Ybt2.
Proof.
intros M H r t k E NT W;set(inv:=fun(st:state 64 F)d=>mapped st/\ exists left,Ybt0 st n w left/\ d=halfword-w2n left).
eapply N.le_trans with(m:=row_cost YQJ YbsZ(halfword-w2n l));[|unfold Ybt2,row_cost;nia].
eapply(Yos YA(fst YQJ)(snd YQJ)inv YbsZ); [|split;[exact M|exists l;auto]|exact E|exact NT|exact W].
intros st j bit result u(Map&old&Inputs& ->)G NZ Fuel Run Good.
split.
- intros h Grade;exact(YbsY YbsZ merge_pass_checked(dec_clock st)result u h Map Run Good Grade).
- destruct Inputs as(Nn&Wh&L&Size&Width&Range).
assert(Less:w2n old<w2n n)by(eapply Ybsa;[exact L|exact Nn|change(INT_MIN 64)with halfword;lia|change(INT_MIN 64)with halfword;lia|exact G|exact NZ]).
destruct result as[exit|];[destruct exit|];try solve[lia].
+exfalso;assert(Free:Yb0S(snd YQJ))by(rewrite Yb0k;unfold Yb0g;repeat first[apply Yb0U|apply Yb0V|solve[intros F0;apply YasR]|solve[intros F0;apply YD6;reflexivity]]).
exact(Free F _ _ Run).
+destruct(Ybt1 st u n w old bit ltac:(repeat first[assumption|split])G NZ Run)as(next&Inputs&Grow).
exists(halfword-w2n next);split;[lia|split;[exact(YI _ _ _ _ Run Map)|exists next;auto]].
Qed.
End QaFJ.
Module QaFK.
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
Import QU QdH QT Qda.
Open Scope N_scope.
Import QaFC QJ QQ Qay QaP Qa6C QaFE Qlw QbT Qn0 QaFI QaFJ QaFG QaFH.
Definition YYe(e:N):word 64:=n2w(2^e).
Lemma Ybt4 e:e<=63 ->0<w2n(YYe e)<=halfword.
Proof.
intro Le;unfold YYe;rewrite w2n_n2w.
assert(B:2^e<=2^63)by(apply N.pow_le_mono_r;lia).
rewrite N.mod_small by(change(dimword 64)with 18446744073709551616;change(2^63)with 9223372036854775808 in B;lia).
split;[apply N.neq_0_lt_0,N.pow_nonzero;discriminate|exact B].
Qed.
Lemma Ybt5 e:(YYe e*n2w 2)%w=YYe(N.succ e).
Proof. unfold YYe;rewrite N.pow_succ_r' ,N.mul_comm;apply word_mul_n2w. Qed.
Definition Ybt6:=2+(1+(Ybt2+Ybsb)).
Lemma Ybt7 {F} (s:state 64 F)n e:mapped s ->Ya s(strlit "width")(YYe e) ->Ya s(strlit "n")n ->w2n n<halfword ->e<=63 ->Ybq s(snd Yum)Ybt6.
Proof.
intros M Wh Nn Size Exp;rewrite Yb0d;intros r t k E NT W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E NT W);intros v V u o h;injection V as<-.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
apply(Yr1 st Yb0a Yb0c Ybt2 Ybsb).
- apply(Ybt3 st n(YYe e)(n2w 0)M);unfold Ybt0,Ya,st;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
repeat first[assumption|reflexivity|apply Ybt4;assumption|apply N.le_0_l|split].
- intros z Run res fin cost;refine(leaf_budget Yb0c z Yb0c Ybsb swap_checked z res fin cost(reached_root _ _)_);exact(YI _ st _ _ Run M).
Qed.
Lemma Ybt8 {F} (s:state 64 F)n w:Ya s(strlit "width")w ->Ya s(strlit "n")n ->eval s(fst Yum)=Some(ValWord(if(w<n)%w then n2w 1 else n2w 0)).
Proof. intros W Nn;change(fst Yum)with(Cmp Less(loc "width")(loc "n"));cbn[eval loc];rewrite W,Nn;reflexivity. Qed.
Lemma Ybt9 {F} (s t:state 64 F)n bit r:Ya s(strlit "width")(n2w 0) ->Ya s(strlit "n")n ->eval s(fst Yum)=Some(ValWord bit) ->bit<>n2w 0 ->evaluate(snd Yum,s)=(r,t) ->r=Some TimeOut.
Proof.
intros W Nn G Nz E;rewrite(Ybt8 s n _ W Nn)in G;destruct((n2w 0<n)%w)eqn:Pos;[|injection G as<-;contradiction].
rewrite Yb0d in E;rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E.
match type of E with context[if ?c then _ else _]=>assert(C:c=true)by(apply bool_decide_spec;reflexivity);rewrite C in E end.
set(st:=set_var(strlit "left")(ValWord(n2w 0))s).
change(set_locals(locals s|+ (strlit "left",ValWord(n2w 0)))s)with st in E.
destruct(evaluate(Seq Yb0a Yb0c,st))as[res mid]eqn:Seq;injection E as<- _.
rewrite evaluate_eqn in Seq;cbn[evaluate_body]in Seq;rewrite fix_clock_evaluate in Seq.
destruct(evaluate(Yb0a,st))as[out fin]eqn:Pass.
assert(Stop:out=Some TimeOut).
{ eapply(Ybsz st n out fin);[| | |exact Pos|exact Pass];unfold st,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;assumption||reflexivity. }
subst;injection Seq as<- _;reflexivity.
Qed.
End QaFK.
Module QaFL.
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
Import QU QdH QT Qlm.
Open Scope N_scope.
Import QaFC QaF3 Qbn QJ QQ Qao Qay QaP Qa6C Qa6B Qlv QbT QaFJ QaFH QaFK QbM.
Definition YbtA:=row_cost Yum Ybt6 65.
Theorem YbtB {F} (s:state 64 F)n e:mapped s ->Ya s(strlit "n")n ->Ya s(strlit "width")(YYe e) ->w2n n<halfword ->e<=64 ->Ybq s(YBt Yum)YbtA.
Proof.
intros M Nn Wh Size Ex r t k E NT W.
set(inv:=fun(st:state 64 F)d=>mapped st/\ Ya st(strlit "n")n/\ exists exp,exp<=64/\Ya st(strlit "width")(YYe exp) /\d=65-exp).
eapply N.le_trans with(m:=row_cost Yum Ybt6(65-e));[|unfold YbtA,row_cost;nia].
eapply(Yos YA(fst Yum)(snd Yum)inv Ybt6); [|split;[exact M|split;[exact Nn|exists e;auto]]|exact E|exact NT|exact W].
intros st d bit res u(Map&Nslot&exp&Bound&Width& ->)G Nz Fuel Run Good.
destruct(N.eq_dec exp 64)as[->|Ne].
{ change(YYe 64)with(n2w 0:word 64)in Width.
exfalso;apply Good;exact(Ybt9(dec_clock st)u n bit res Width Nslot G Nz Run). }
split.
- intros h Grade;exact(Ybt7(dec_clock st)n exp Map Width Nslot Size ltac:(lia)res u h Run Good Grade).
- destruct res as[exit|];[destruct exit|];try solve[lia].
+exfalso;assert(Free:Yb0S(snd Yum))by(rewrite Yb0d;repeat first[apply Yb0U|apply Yb0V|solve[intros F0;apply YasR]|solve[intros F0;apply YD6;reflexivity]]).
exact(Free F _ _ Run).
+exists(65-N.succ exp);split;[lia|split;[exact(YI _ _ _ _ Run Map)|]].
split;[exact(kept_word(strlit "n")(snd Yum)(dec_clock st)u n eq_refl Run Nslot)|].
exists(N.succ exp);split;[lia|split;[rewrite<-Ybt5;exact(Yb0e(dec_clock st)u(YYe exp)Width Run)|reflexivity]].
Qed.
Lemma YbtC n:halfword<=w2n n ->((n2w 1:word 64)<n)%w=false.
Proof.
intro High;rewrite word_lt_Zs;change(Zs(n2w 1:word 64))with 1%Z;unfold Zs.
destruct(N.leb_spec(INT_MIN 64)(w2n n))as[On|Off];[|change(INT_MIN 64)with halfword in Off;lia].
apply Z.ltb_ge;pose proof(w2n_lt n);lia.
Qed.
Theorem YbtD {F} (s:state 64 F)n:mapped s ->Ya s(strlit "n")n ->Ya s(strlit "width")(n2w 1) ->Ybq s(YBt Yum)YbtA.
Proof.
intros M Nn Wh;destruct(N.lt_ge_cases(w2n n)halfword)as[Small|Large].
- exact(YbtB s n 0 M Nn Wh Small ltac:(discriminate)).
- intros r t k E NT W;unfold YBt in W;rewrite YaO in W;cbn[work_layer]in W.
unfold Yam in W;rewrite(Ybt8 s n _ Wh Nn),(YbtC n Large)in W.
change(Some(YA(YBt Yum)+0)=Some k)in W;injection W as<-;unfold YbtA,row_cost;lia.
Qed.
End QaFL.
Module Qxl.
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
Import QU QdH QT Qda.
Open Scope N_scope.
Import QaFC QaF3 Qbn QJ QQ Qao Qay QaP Qa6C QaFE Qlw QbT Qn0 QjE Qa8 QaFH QaFK QbM QaFL Qxh QxK.
Lemma YbtE {F} (s:state 64 F):mapped s ->Ya s(strlit "width")(n2w 1) ->Ybq s(YBt Yum)YbtA.
Proof.
intros M Wh;destruct(FLOOKUP(locals s)(strlit "n"))as[v|]eqn:Nn;[destruct v as[a|fs|nm fs];[destruct a as[n];exact(YbtD s n M Nn Wh)| |]|].
all:assert(G:eval s(fst Yum)=None)by(change(fst Yum)with(Cmp Less(loc "width")(loc "n"));cbn[eval loc];rewrite Wh,Nn;reflexivity).
all:intros r t k E Nt W;unfold YBt in W;rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W;rewrite G in W;change(Some(YA(YBt Yum)+0)=Some k)in W;injection W as<-;unfold YbtA,row_cost;lia.
Qed.
Definition YbtF {F} p k:=@Yb1 F YA p k.
Lemma YbtG {F}:@YbtF F(Dec(strlit "width")One(Const(n2w 1))Ybse) (2+(1+(YbtA+3825909825659))).
Proof.
intros s r t k M E Nt W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V z o h;injection V as<-;set(st:=set_var(strlit "width")(ValWord(n2w 1))s).
apply(Yr1 st(YBt Yum)Ybsd YbtA 3825909825659).
- apply YbtE;[exact M|unfold st,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity].
- intros u Run out fin cost;refine(leaf_budget Ybsd u Ybsd 3825909825659 _ u out fin cost(reached_root _ _)_).
+vm_compute;reflexivity.
+exact(YI _ st _ _ Run M).
Qed.
Lemma YbtH {F} key sh e p cost:@YbtF F p cost -> @YbtF F(Dec key sh e p)((1+operand_steps e)+cost).
Proof.
intros P s r t k M E Nt W;refine(Ypt _ _ _ _ _ _ _ _ _ _ E Nt W).
intros v V u o h;exact(P(set_var key v s)o u h M).
Qed.
Lemma YbtI {F} key sh f args p a b:Yuq f=Some a ->@YbtF F p b -> @YbtF F(DecCall key sh f args p)(YA(DecCall key sh f args p)+(a+b)).
Proof.
intros Price P s r t k M;apply(YaiT _ _ _ _ _ _ _ s(fun _ _=>True)M).
- intros ps pc rt ls D entry;split;[intros rr tt kk;exact(Yaub _ _ _ _ _ D Price entry rr tt kk M)|auto].
- intros u v Map _ rr tt kk;exact(P(set_var key v(set_locals(locals s)u))rr tt kk Map).
Qed.
Lemma YbtJ {F} a b k rest:YbrJ a=Some k ->@YbtF F b rest ->@YbtF F(Seq a b)(1+(k+rest)).
Proof.
intros Quote P s r t h M;apply Yr1.
- intros rr tt kk;exact(leaf_budget a s a k Quote s rr tt kk(reached_root _ _)M).
- intros u Run rr tt kk;exact(P u rr tt kk(YI a s u None Run M)).
Qed.
Definition YbtK:=normal_quote_using(fun(_:exp 64) (_:prog 64)=>Some((YA(YBt Yum)+Ybt6)*65))Yuq Ybsc.
Definition YbtL:=Ybsh YbtK.
Lemma YbtM {F} p x y:@YbtF F p x ->x=y ->@YbtF F p y.
Proof. intros S<-;exact S. Qed.
Theorem YbtN {F}:@YbtF F Ybsc YbtL.
Proof.
eapply YbtM.
- unfold Ybsc,Yh;cbn[guestFn_sort_elems body].
eapply YbtJ;[exact Ybsi|].
eapply YbtI;[exact(ltac:(vm_compute;reflexivity):Yuq(strlit "heap_mark")=Some 2)|].
eapply YbtI;[exact(ltac:(vm_compute;reflexivity):Yuq(strlit "alloc")=Some 84)|].
do 2 eapply YbtH;exact(@YbtG F).
- vm_compute;reflexivity.
Qed.
End Qxl.
Module QaFM.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import QT QN QJ QVD Qsy Qm3 Qpq Qbx Qbq.
Open Scope N_scope.
Definition YbtO:=map strlit["ws_storage_trie";"ws_get_storage";"get_pre_tx_storage";"idx_start_storage"].
Definition storage_seed:=YavR|+ (strlit "decode_witness_to_mpt",Yafj).
Definition YbtP:=fold_left YQm YbtO storage_seed.
Definition YbtQ:=YaI YbtP(strlit "idx_start_storage").
Definition YbtR:=39574808182400116173612634384024733706045890666462087397481211332285.
Local Opaque Yi YavR Yafj.
Lemma YbtS {F} root(s:state 64 F):YbZ root s(Yh guestFn_decode_witness_to_mpt)Yafj ->Yhi root s(YaI YbtP).
Proof.
intro Paid;unfold YbtP;apply(Yp4 YQm(fun m=>Yhi root s(YaI m)) (Yary root s)).
unfold storage_seed;apply(YXE root s YavR(strlit "decode_witness_to_mpt") [(strlit "db",One);(strlit "root_hash",One)] (Yh guestFn_decode_witness_to_mpt)One Yafj).
- intros f ps p sh n D Q;apply Ydr;exact(YavS _ _ _ _ _ D Q).
- vm_compute;reflexivity.
- exact Paid.
Qed.
Example shared_index_checked:YbtQ=Some YbtR.
Proof. vm_compute;reflexivity. Qed.
Lemma YbtT {F} root(s:state 64 F):YbZ root s(Yh guestFn_decode_witness_to_mpt)Yafj ->YbZ root s(Yh guestFn_idx_start_storage)YbtR.
Proof.
intro H;refine(YbtS root s H(strlit "idx_start_storage") [(strlit "addr",One);(strlit "key",One)]_(Comb[One;One;One;One])_ _ shared_index_checked).
vm_compute;reflexivity.
Qed.
End QaFM.
Module Qxz.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import finite_map.
Import string.
Import mlstring.
Import QT QN QJ Qsy Qbx Qa8.
Open Scope N_scope.
Import Qao Qkn QaFM Qa5a QTS Qxg QPr Quq.
Example shared_index_matches:YbtR=YatK.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YaI Yh YatK builder_table builder_work YauO Yi YbrO.
Lemma YbtU {F} root(s:state 64 F):YbZ root s(Yh guestFn_decode_witness_to_mpt)Yafj ->YbZ root s(Yh guestFn_update_builder_from_tx)builder_work.
Proof.
intro W;apply(@YWd F root s Yatp 2);[|exact checked_builder_work].
intros f ps p sh n D Q;unfold Yatp in Q;destruct(decide _)as[->|Diff].
- apply(f_equal(fun x:option N=>match x with Some j=>j|None=>0 end))in Q;cbn beta iota in Q;subst n.
assert(L:FLOOKUP Yi(strlit "idx_start_storage")=Some([(strlit "addr",One);(strlit "key",One)],(Yh guestFn_idx_start_storage,Comb[One;One;One;One])))by(vm_compute;reflexivity).
rewrite L in D;injection D as _<- _;rewrite<-shared_index_matches;exact(YbtT root s W).
- apply Ydr;exact(Yatr _ _ _ _ _ D Q).
Qed.
Lemma YbtV {F} root(s:state 64 F):YbZ root s(Yh guestFn_decode_witness_to_mpt)Yafj ->YbZ root s(Yh guestFn_incorporate_tx_into_block)YbrO.
Proof.
intro H;apply(@YMu F root s(YaE9 YA) (YbrM builder_work YauO));[|apply YSG|exact checked_incorporation_quote].
intros f ps p sh n L Q;unfold YbrM in Q;destruct(decide _)as[->|other].
- injection Q as<-.
assert(D:FLOOKUP Yi(strlit "update_builder_from_tx")=Some([],(Yh guestFn_update_builder_from_tx,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;exact(YbtU root s H).
- destruct(decide _)as[->|];[injection Q as<-|discriminate].
assert(D:FLOOKUP Yi(strlit "merge_tx_into_block")=Some([],(Yh guestFn_merge_tx_into_block,One)))by(vm_compute;reflexivity).
rewrite D in L;injection L as _<- _;apply Ydr,YauQ.
Qed.
End Qxz.
Module QaFN.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem.
Import HostMemory.
Import FrameIterationWork.
Definition YbtW:N:=23893983868788694823764331761306225789522062703017378811469364179338659918696.
Definition YbtX:N:=112052740678870718062193846407235022536971757730758224706204111040471291219442777.
End QaFN.
Module QaFO.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem.
Import HostMemory.
Import FrameIterationWork.
Import Qsy.
Definition YbtY:N:=13466609398749234128129069342038318287457158846968368070622204846900532091749893852604045863598566883857167.
End QaFO.
Module Qxw.
Import Base Classical.
Import panLang.
Import panSem panProps.
Import ffi.
Import Challenge SourceSemantics NatE SubmissionModel Observations.
Import Ast GasLimit.
Import words.
Import Submission.
Import QmN QT QJ Qsx.
Open Scope N_scope.
Import string.
Import mlstring.
Import finite_map.
Import Qhj QbY Qem QjE Qxv.
Import HostMemory.
Import FrameIterationWork.
Import Qxh QkA Qj0 Qxg Qxl Qsy QaFN QaFO.
Definition YbtZ:=Ybsh(YauZ YbtL).
Example counted_access_checked:YauZ YbtL=Some YbtZ.
Proof. vm_compute;reflexivity. Qed.
Local Opaque YbrL YbtY Ybsl YbtZ Ybsj Ybsn YbrO YbtW.
End Qxw.
Module QaFP.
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
Import QT QN QU QkO QbX QfQ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR QfQ.
Import QaAC QRX QeG FrameIterationWork Qa3 Qxi QJ.
Definition Ybta(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=match YaT4 leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>paid_body p|_=>None end|_=>None end.
Definition Ybtb(b:word 8):=match Ygr(w2w b)dispatcher with Some(_,Some leaf)=>Ybta Yi leaf|_=>None end.
Lemma Ybtc tab leaf w:Ybta tab leaf=Some w ->exists f p,leaf=Ykv f/\lookup_code tab f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\paid_body p=Some w.
Proof.
unfold Ybta;destruct(YaT4 leaf)as[[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f)as[[args[p sh]]|]eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with|-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Ybtd {F} (s t:state 64 F)b w j n:mapped s ->Yaz4 s ->Ybtb b=Some w ->Yfx s n ->Ytx(dec_clock s)t(opcode_returned b j) ->exists m,Yfx t m/\m+w2n w<=n.
Proof.
intros M Layout Q Pot(pc&z&rv&Fetch&Byte&Grade&Run&End).
destruct(Yayk s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaC s ev rec tail)by(repeat split;assumption).
unfold Ybtb in Q;destruct(Ygr(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(Ybtc _ _ _ Q)as(f&p&Leaf&L&Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Op:Ya entry(strlit "op")(w2w b))by reflexivity.
destruct(Yl2 _ _ _ R entry Op)as[_[route _]];rewrite route,Leaf in Run.
destruct(YaSz _ _ entry z rv(proj1 M)L Run)as(v&u&Body&Mem&G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(YtL s st _ _ _ eq_refl Ch)as(Cs&Before);destruct(YbUk p w Paid st u ev rec tail v M Cs(Layout _ _ _ Ch)Body)as(Cu&Debit)end.
assert(Eq:Yx z=Yx u)by(unfold Yx;rewrite Mem,G;reflexivity).
destruct(YtL u t _ _ _(eq_trans(f_equal(@Yx F)End)Eq)Cu)as((Et&Ct&Next) &After).
exists(Yhk t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QaFP.
Module QMW.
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
Import QT QN QU QkO QbX QfQ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ QbQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR QfQ.
Import QRX QeG FrameIterationWork Qa3 QJ.
Import QaAI QaFP QMV QbP QgH Qa60.
Lemma Ybte {F} f b(s t:state 64 F)tag val:lookup_code(code s)f(@nil(panSem.v 64))=Some(b,(FEMPTY,One)) ->evaluate(Ykv f,s)=(Some(Exception tag val),t) ->exists u,evaluate(b,set_locals FEMPTY(dec_clock s))=(Some(Exception tag val),u) /\Yx t=Yx u.
Proof.
intros L E;rewrite evaluate_eqn in E;cbn[Ykv evaluate_body]in E;rewrite fix_clock_evaluate,(evaluate_eqn(Call _ _ _))in E;cbn[evaluate_body extra.OPT_MMAP]in E.
rewrite L in E;destruct(clock s=?0)in E;[discriminate E|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[[res|]u]eqn:Run;[destruct res|];try discriminate E.
- destruct(negb _)in E;[discriminate E|];rewrite evaluate_eqn in E;cbn[evaluate_body eval]in E;destruct(_<=?_)in E;discriminate E.
- injection E as -> -> <-;exists u;auto.
Qed.
Lemma Ybtf {F} (s t:state 64 F)ev rec tail b w tag err:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->Ya s(strlit "op")(w2w b) ->Ybtb b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception tag err),t) ->YbVL s t ev rec tail.
Proof.
intros M Ch Place Op Q Pos Run;unfold Ybtb in Q.
destruct(Ygr(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(Ybtc _ _ _ Q)as(f&p&Leaf&L&Paid).
destruct(Yl2 _ _ _ R s Op)as(_&Route&_);rewrite Route,Leaf in Run.
rewrite<-(proj1 M)in L;destruct(Ybte _ _ _ _ _ _ L Run)as(u&Body&Same).
set(en:=set_locals FEMPTY(dec_clock s))in Body.
destruct(YtL s en _ _ _ eq_refl Ch)as(Ce&W).
destruct(YbVN p w Paid Pos en u ev rec tail tag err M Ce Place Body)as(Cu&Debit).
destruct(YbVM u t ev rec tail Same Cu)as(Ct&End).
change(YgL en ev rec)with(YgL s ev rec)in Debit;split;[exact Ct|lia].
Qed.
Theorem Ybtg {F} (s t:state 64 F)b w n:mapped s ->empty_word s ->Yaz4 s -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgL s ev rec=1) ->Ybtb b=Some w ->0<w2n w ->Yfx s n ->Yayn(dec_clock s)t b ->exists m,Yfx t m/\m<n.
Proof.
intros M Em Layout Ready Q Pos Pot(pc&u&z&exn&Run&Handler&End).
destruct(Yayk s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaC s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YtL s en _ _ _ eq_refl Ch)as(Ce&Initial).
destruct(Ybtf en z ev rec tail b w _ exn M Ce Layout eq_refl Q Pos Run)as(Cz&Debit).
change(YgL en ev rec)with(YgL s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run(M:mapped en)).
assert(Emz:empty_word z)by exact(Yuv _ _ _ _(strlit "evm_empty") (Em:empty_word en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yiv caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv&_&Slot&Body&Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(YtL z inner _ _ _ eq_refl Cz)as(Ci&Eq).
destruct(Yaz8 inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf&Pay).
change(YgL inner ev rec)with(YgL z ev rec)in Pay.
destruct(YtL fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et&Ct&Next) &Final).
exists(Yhk t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QMW.
Module QxL.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qab Qa2 Qa2i QaA8 QaA7 QxR.
Import QeG FrameIterationWork Qa3 Qx0 QJ.
Import QaFP.
Import SourceSemantics.
Definition Ybth b:=match Ybtb b with Some w=>0<? w2n w|None=>false end.
Definition YRX e:=match e with frame_cleanup _=>True|opcode_failed b _ _|opcode_returned b _=>Ybth b=false end/\Yayv e.
End QxL.
Module QaFQ.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR Qbe QGQ QGE Qap.
Definition Ybti {F} (s t:state 64 F)ev rec tail(r:option(result 64)):Prop:=match r with|None=>YaC t ev rec tail/\Yhk t((ev,rec)::tail)<=Yhk s((ev,rec)::tail) |Some(Exception tag err)=>tag=strlit "EvmErr" ->Yx t=Yx s|_=>True end.
Theorem Ybtj {F} (s t:state 64 F)ev rec tail es r:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->evaluate(Call(Some(None,None))(strlit "stack_push_word")es,s)=(r,t) ->Ybti s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP Yi(strlit "stack_push_word")=Some([(strlit "w",One)],(Yh guestFn_stack_push_word,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn[evaluate_body]in Outer;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection Outer as<- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_&&_)%bool in Outer;[|injection Outer as<- <-;exact I].
destruct(clock s=?0)in Outer;[injection Outer as<- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st)in Outer end.
rewrite(evaluate_eqn(Yh guestFn_stack_push_word))in Outer;cbn[Yh guestFn_stack_push_word body evaluate_body]in Outer;rewrite fix_clock_evaluate in Outer.
destruct(YtL s x ev rec tail eq_refl Ch)as(Cx&W).
lazymatch type of Outer with context[evaluate(Call _ _ ?args,x)]=>destruct(evaluate(Call(Some(None,None))(strlit "stack_push")args,x))as[[out|]u]eqn:Push;pose proof(YbVj x u ev rec tail args _ M Cx Place(YbVl s x _ _ _ eq_refl Layout)Push)as Eff end.
- destruct out;try solve[injection Outer as<- <-;exact I].
+exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(YnG p eq_refl _ _ _ Push)end.
+injection Outer as<- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _))in Outer;cbn[evaluate_body eval]in Outer;destruct(_<=?_)in Outer;[|injection Outer as<- <-;exact I].
destruct(negb _)in Outer;[injection Outer as<- <-;exact I|];injection Outer as<- <-;destruct Eff as(Cu&Bound).
split;[exact(proj1(YtL u(set_locals(locals s)(empty_locals u))ev rec tail eq_refl Cu))|change(Yhk u((ev,rec)::tail)<=Yhk s((ev,rec)::tail));lia].
Qed.
End QaFQ.
Module QaFR.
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
Import QT QN QkO QbX QcL.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR Qbe QcL QGQ QGE Qap QaFQ.
Definition Ybtk cond lhs rhs:prog 64:=If cond(Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs).
Lemma Ybtl {F} (s t:state 64 F)ev rec tail cond lhs rhs r:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->evaluate(Ybtk cond lhs rhs,s)=(r,t) ->Ybti s t ev rec tail r.
Proof.
intros M Ch P Lay R;rewrite evaluate_eqn in R;cbn[Ybtk evaluate_body]in R.
destruct(eval s cond)as[[[w]| | ]|];try solve[injection R as<- <-;exact I].
destruct(negb _)in R;[exact(YbVj s t ev rec tail lhs r M Ch P Lay R)|exact(YbVj s t ev rec tail rhs r M Ch P Lay R)].
Qed.
Theorem Ybtm {F} (s t:state 64 F)ev rec tail es r:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->evaluate(Call(Some(None,None))(strlit "stack_push_bool")es,s)=(r,t) ->Ybti s t ev rec tail r.
Proof.
intros M Ch Place Layout Outer.
assert(Fn:FLOOKUP Yi(strlit "stack_push_bool")=Some([(strlit "b",One)],(Yh guestFn_stack_push_bool,One)))by(vm_compute;reflexivity).
rewrite evaluate_eqn in Outer;cbn[evaluate_body]in Outer;destruct(extra.OPT_MMAP _ _)as[vs|];[|injection Outer as<- <-;exact I].
unfold lookup_code in Outer;rewrite(proj1 M),Fn in Outer;destruct(_&&_)%bool in Outer;[|injection Outer as<- <-;exact I].
destruct(clock s=?0)in Outer;[injection Outer as<- <-;exact I|];rewrite fix_clock_evaluate in Outer.
lazymatch type of Outer with context[evaluate(_,?st)]=>set(x:=st)in Outer end.
rewrite(evaluate_eqn(Yh guestFn_stack_push_bool))in Outer;cbn[Yh guestFn_stack_push_bool body evaluate_body]in Outer;rewrite fix_clock_evaluate in Outer.
destruct(YtL s x ev rec tail eq_refl Ch)as(Cx&W).
lazymatch type of Outer with context[evaluate(If ?g(Call _ _ ?lhs) (Call _ _ ?rhs),x)]=>destruct(evaluate(Ybtk g lhs rhs,x))as[[out|]u]eqn:Push;change(evaluate(Ybtk g lhs rhs,x))with(evaluate(If g(Call(Some(None,None))(strlit "stack_push")lhs) (Call(Some(None,None))(strlit "stack_push")rhs),x))in Push;rewrite Push in Outer;pose proof(Ybtl x u ev rec tail g lhs rhs _ M Cx Place(YbVl s x _ _ _ eq_refl Layout)Push)as Eff end.
- destruct out;try solve[injection Outer as<- <-;exact I].
+exfalso;lazymatch type of Push with evaluate(?p,_)=_=>exact(YiM p eq_refl _ _ _ Push)end.
+injection Outer as<- <-;intros Eq;exact(Eff Eq).
- rewrite(evaluate_eqn(panLang.Return _))in Outer;cbn[evaluate_body eval]in Outer;destruct(_<=?_)in Outer;[|injection Outer as<- <-;exact I].
destruct(negb _)in Outer;[injection Outer as<- <-;exact I|];injection Outer as<- <-;destruct Eff as(Cu&Bound).
split;[exact(proj1(YtL u(set_locals(locals s)(empty_locals u))ev rec tail eq_refl Cu))|change(Yhk u((ev,rec)::tail)<=Yhk s((ev,rec)::tail));lia].
Qed.
End QaFR.
Module QaFS.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR QaAC Qbe QaFR QGQ QaFQ.
Definition Ybtn f args q:=Seq(Call(Some(None,None))f args)q:prog 64.
Definition Ybto(p:prog 64):option {v:mlstring*(list(exp 64)*prog 64) |p=Ybtn(fst v)(fst(snd v))(snd(snd v))}:=match p as z return option {v|z=Ybtn(fst v)(fst(snd v))(snd(snd v))} with|Seq(Call(Some(None,None))f args)q=>Some(exist _(f,(args,q))eq_refl) |_=>None end.
Definition Ybtp f:=(bool_decide(f=strlit "stack_push") ||(bool_decide(f=strlit "stack_push_word") ||bool_decide(f=strlit "stack_push_bool")))%bool.
Definition Ybtq p:=match Ybto p with|Some(exist _(f,(_,q))_)=>Ybtp f&&cap_check YbUg[]YbUe q|None=>false end.
Definition Ybtr(r:option(result 64)):=match r with|Some(panSem.Return _)=>True|Some(Exception tag _)=>tag=strlit "EvmErr"|_=>False end.
Lemma Ybts {F} p(s t:state 64 F)ev rec tail r:Ybtq p=true ->mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->evaluate(p,s)=(r,t) ->Ybtr r ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)<=Yhk s((ev,rec)::tail).
Proof.
unfold Ybtq;destruct(Ybto p)as[[[f[args q]]Eq]|];[|discriminate].
intros OK M Ch Place Layout Run Seen;apply Bool.andb_true_iff in OK as[PushOK Finish].
rewrite Eq in Run;rewrite evaluate_eqn in Run;cbn[Ybtn evaluate_body fst snd]in Run;rewrite fix_clock_evaluate in Run.
set(c:=Call(Some(None,None))f args:prog 64)in*;destruct(evaluate(c,s))as[[out|]u]eqn:P.
- injection Run as<- <-;destruct out;cbn[Ybtr]in Seen;try contradiction.
+exfalso;exact(YnG c eq_refl _ _ _ P).
+assert(Same:Yx u=Yx s).
{ unfold Ybtp in PushOK;apply Bool.orb_true_iff in PushOK as[A|A];[|apply Bool.orb_true_iff in A as[A|A]];apply bool_decide_spec in A;subst f.
- exact(YbVj s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(Ybtj s u ev rec tail args _ M Ch Place Layout P Seen).
- exact(Ybtm s u ev rec tail args _ M Ch Place Layout P Seen). }
destruct(YtL _ _ _ _ _ Same Ch);split;[assumption|lia].
- assert(Bound:YaC u ev rec tail/\Yhk u((ev,rec)::tail)<=Yhk s((ev,rec)::tail)).
{ unfold Ybtp in PushOK;apply Bool.orb_true_iff in PushOK as[A|A];[|apply Bool.orb_true_iff in A as[A|A]];apply bool_decide_spec in A;subst f.
- exact(YbVj s u ev rec tail args _ M Ch Place Layout P).
- exact(Ybtj s u ev rec tail args _ M Ch Place Layout P).
- exact(Ybtm s u ev rec tail args _ M Ch Place Layout P). }
exact(YbTS ev rec tail _ YbUg YbUe Place YbUf(YbUh _ _ _ _ Place)q[]Finish u t r(YI _ _ _ _ P M) (fun k In=>False_rect _ In)Bound Run).
Qed.
End QaFS.
Module QaFT.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR Qbe QGQ QGE QaFS Qbf.
Fixpoint computed_push_suffix(p:prog 64):bool:=match p with|Dec _ _ _ q=>computed_push_suffix q|DecCall _ _ f _ q=>arithmetic_reader 5 f&&computed_push_suffix q|_=>Ybtq p end.
Lemma Ybtt {F} p:computed_push_suffix p=true ->forall(s t:state 64 F)ev rec tail r,mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->evaluate(p,s)=(r,t) ->Ybtr r ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)<=Yhk s((ev,rec)::tail).
Proof.
induction p;cbn[computed_push_suffix];try solve[intros;eapply Ybts;eassumption].
- intros Q st t ev rec tail r M Ch Place Layout E Seen;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e);[destruct(bool_decide _)|];try solve[injection E as<- <-;contradiction].
destruct(evaluate(p,_))as[o u]eqn:B;injection E as<- <-.
lazymatch type of B with evaluate(_,?x)=_=>destruct(YtL st x _ _ _ eq_refl Ch)as(Cx&Before);destruct(IHp Q x u ev rec tail _ M Cx Place(YbVl st x _ _ _ eq_refl Layout)B Seen)as(Cu&Bound)end.
lazymatch goal with|-YaC ?last _ _ _/\ _=>destruct(YtL u last _ _ _ eq_refl Cu)as[Ct Eq];split;[exact Ct|lia]end.
- intros Q st t ev rec tail r M Ch Place Layout E Seen;apply Bool.andb_true_iff in Q as[Read Next].
rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(extra.OPT_MMAP _ _)as[vs|];[|injection E as<- <-;contradiction].
rewrite(proj1 M)in E;destruct(lookup_code _ _ _)as[[b[ls sh]]|]eqn:L;[|injection E as<- <-;contradiction].
destruct(clock st=?0);[injection E as<- <-;contradiction|];rewrite fix_clock_evaluate in E.
destruct(evaluate(b,_))as[o u]eqn:B.
assert(Mem:Yx u=Yx st)by(exact(Yb3 5 _ Read _ _ _ _ L _ _ o(proj1 M:code(set_locals ls(dec_clock st))=Yi)B)).
destruct(YtL st u _ _ _ Mem Ch)as(Cu&Before).
destruct o as[res|];[destruct res|];try solve[injection E as<- <-;contradiction].
+destruct(_&&_)%bool;[|injection E as<- <-;contradiction];destruct(evaluate(p,_))as[z y]eqn:Y;injection E as<- <-.
lazymatch type of Y with evaluate(_,?x)=_=>destruct(YtL u x _ _ _ eq_refl Cu)as(Cx&Enter);destruct(IHp Next x y ev rec tail _(YI _ _ _ _ B M:mapped x)Cx Place(YbVl st x _ _ _ Mem Layout)Y Seen)as(Cy&Bound)end.
lazymatch goal with|-YaC ?last _ _ _/\ _=>destruct(YtL y last _ _ _ eq_refl Cy)as(Ct&Eq);split;[exact Ct|lia]end.
+injection E as<- <-;lazymatch goal with|-YaC ?last _ _ _/\ _=>destruct(YtL u last _ _ _ eq_refl Cu)as(Ct&Eq);split;[exact Ct|lia]end.
Qed.
End QaFT.
Module QaFU.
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
Import QT QN QkO QbX QfQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Q4e Qbr QCv QxR QfQ Qbe QaFT QaFS QGE QGQ QaAH QaAI.
Definition Ybtu p:=match YaT6 p with|Some(exist _(w,q)_)=>if computed_push_suffix q then Some w else None|None=>None end.
Lemma Ybtv {F} q w(s paid t:state 64 F)ev rec tail rv r:computed_push_suffix q=true ->mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->evaluate(Yh guestFn_charge_gas,set_locals(FEMPTY|+ (strlit "amount",ValWord w))(dec_clock s))=(Some(panSem.Return rv),paid) ->evaluate(q,set_locals(locals s)paid)=(r,t) ->Ybtr r ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)+w2n w<=Yhk s((ev,rec)::tail).
Proof.
intros Q M Ch Place Layout Pay Rest Seen.
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YtL s entry _ _ _ eq_refl Ch)as(Ce&Before).
destruct(YbNm entry paid ev rec tail w rv M Ce Place eq_refl Pay)as(Cp&Debit).
pose proof(YbVm entry paid ev rec tail rv(proj1 Ce) (YbVl s entry _ _ _ eq_refl Layout)Pay)as Lp.
set(x:=set_locals(locals s)paid)in*.
destruct(YtL paid x _ _ _ eq_refl Cp)as(Cx&Wx).
destruct(Ybtt q Q x t ev rec tail r(YI _ _ _ _ Pay M:mapped x)Cx Place(YbVl paid x _ _ _ eq_refl Lp)Rest Seen)as(Ct&Bound);split;[exact Ct|lia].
Qed.
Theorem Ybtw {F} p w(s t:state 64 F)ev rec tail ret:Ybtu p=Some w ->mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)+w2n w<=Yhk s((ev,rec)::tail).
Proof.
unfold Ybtu;destruct(YaT6 p)as[[[amount q]Eq]|];[|discriminate].
destruct(computed_push_suffix q)eqn:Q;[|discriminate];intros[= ->]M Ch Place Layout R;rewrite Eq in R.
destruct(YaSq _ _ _ _ _ q s t ret(proj1 M) (Y73 w)R)as(v&paid&Pay&Rest).
exact(Ybtv q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest I).
Qed.
Theorem Ybtx {F} p w(s t:state 64 F)ev rec tail err:Ybtu p=Some w ->0<w2n w ->mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->YbVL s t ev rec tail.
Proof.
unfold Ybtu;destruct(YaT6 p)as[[[amount q]Eq]|];[|discriminate].
destruct(computed_push_suffix q)eqn:Q;[|discriminate];intros[= ->]Pos M Ch Place Layout R;rewrite Eq in R.
assert(L:=Y73 w);rewrite<-(proj1 M)in L.
destruct(YbVJ _ _ _ _ _ _ s t _ err L R)as[(u&Failed&End)|(v&paid&Pay&Rest)].
- lazymatch type of Failed with evaluate(_,?st)=_=>exact(YbVM s t _ _ _(eq_trans End(YbNo st u _ err(proj1 M)Failed))Ch)end.
- destruct(Ybtv q w s paid t ev rec tail v _ Q M Ch Place Layout Pay Rest eq_refl)as(Ct&Bound).
assert(B:YgL s ev rec<=1)by(unfold YgL;destruct(_&&_)%bool;lia);split;[exact Ct|lia].
Qed.
End QaFU.
Module QaFV.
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
Import QT QN Qa1 Qam QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QQ Qab QbJ Qa2 Qa2i QaA8 QaA7 Qfh Qbr QxR Qc9 Qbe QGQ QmC.
Lemma Ybty {F} (s t:state 64 F)sp ret:eval s(Ybc(strlit "ev")16)=Some(ValWord sp) ->evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return ret),t) ->0<w2n sp.
Proof.
intros Stack Run;destruct(returned_decl _ _ _ _ _ _ _ Run)as(v&fin&Read&Body&_).
change(eval s(Ybc(strlit "ev")16)=Some v)in Read;rewrite Stack in Read;injection Read as<-.
destruct(YPm _ _ _ _ _ _ _ Body)as(Guard&_).
destruct(N.eq_dec(w2n sp)0)as[Zero|Pos];[|lia];apply lemmas.w2n_eq_0 in Zero;subst sp.
change(Some(ValWord(n2w 1))=Some(ValWord(n2w 0):panSem.v 64))in Guard;discriminate Guard.
Qed.
Theorem Ybtz {F} (s t:state 64 F)ev rec tail v:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->evaluate(Yh guestFn_stack_pop,s)=(Some(panSem.Return v),t) ->YV5 t ev rec tail.
Proof.
intros M Ch Place(base&sp&cap&Region&B&S&C&Height&Range&Arena)Run.
assert(D:memaddrs s(ev+n2w 16)%w)by(apply(Ycr _ _ _ M(proj1 Place));vm_compute;congruence).
pose proof(Yfl _ ev 16 sp(proj1 Ch)D S)as Read.
pose proof(Ybty s t sp v Read Run)as Pos.
destruct(YGT s t ev sp v(proj1 Ch)Read Run)as(Gl&New&Other).
exists base,(sp-n2w 1)%w,cap;split;[exact Region|split;[|split;[exact New|split]]].
- unfold Yl;rewrite Other;[exact B|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- unfold Yl;rewrite Other;[exact C|intro Eq;apply WORD_EQ_ADD_LCANCEL in Eq;discriminate Eq].
- split;[rewrite word_sub_w2n by(apply WORD_LS;change(1<=w2n sp);lia);change(w2n sp-1<=w2n cap);lia|split;[exact Range|]].
unfold child_arena in*;rewrite Gl;exact Arena.
Qed.
End QaFV.
Module QaFW.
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
Import QT QN Qax QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 QJU Qbr QxR QaAC Qbe QGQ.
Import QaFU QaFV QGE QaAH Qmy QaAI.
Fixpoint pop_push_charge p:=match p with|DecCall _ _ f[]q=>if bool_decide(f=strlit "stack_pop")then pop_push_charge q else None|Seq _ _=>Ybtu p|_=>None end.
Theorem Ybu0 {F} p w:pop_push_charge p=Some w ->forall(s t:state 64 F)ev rec tail ret,mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->evaluate(p,s)=(Some(panSem.Return ret),t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)+w2n w<=Yhk s((ev,rec)::tail).
Proof.
induction p;intros Q start fin ev rec tail ret M Ch Place Layout Run;try discriminate Q.
- exact(Ybtw _ _ _ _ _ _ _ _ Q M Ch Place Layout Run).
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then pop_push_charge p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&b&ls&sh&v&z&u&_&L&Pop&End& ->).
rewrite(proj1 M)in L;rewrite(lookup_body _ _ _ _ _ _ _ _ YHu L)in Pop.
lazymatch type of Pop with evaluate(_,?st)=_=>destruct(YtL start st _ _ _ eq_refl Ch)as(Cs&Initial);destruct(YbUi st z ev rec tail _ M Cs Place Pop)as(Cz&After);pose proof(Ybtz st z ev rec tail _ M Cs Place(YbVl start st _ _ _ eq_refl Layout)Pop)as Lz end.
lazymatch type of End with evaluate(_,?st)=_=>destruct(YtL z st _ _ _ eq_refl Cz)as(Ce&Enter);destruct(IHp Q st u ev rec tail _(YI _ _ _ _ Pop M)Ce Place(YbVl z st _ _ _ eq_refl Lz)End)as(Cu&Paid)end.
lazymatch goal with|-YaC ?last _ _ _/\ _=>destruct(YtL u last _ _ _ eq_refl Cu)as(Cf&Final);split;[exact Cf|lia]end.
Qed.
Theorem Ybu1 {F} p w:pop_push_charge p=Some w ->0<w2n w ->forall(s t:state 64 F)ev rec tail err,mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->evaluate(p,s)=(Some(Exception(strlit "EvmErr")err),t) ->YbVL s t ev rec tail.
Proof.
induction p;intros Q Pos start fin ev rec tail err M Ch Place Layout Run;try discriminate Q.
- exact(Ybtx _ _ _ _ _ _ _ _ Q Pos M Ch Place Layout Run).
- destruct l as[|arg args];[|discriminate Q];change((if bool_decide(m0=strlit "stack_pop")then pop_push_charge p else None)=Some w)in Q.
destruct(bool_decide _)eqn:Name in Q;[apply bool_decide_spec in Name;subst|discriminate Q].
assert(L:lookup_code(code start)(strlit "stack_pop")(@nil(panSem.v 64))=Some(Yh guestFn_stack_pop,(FEMPTY,YbUX))).
{ unfold lookup_code;rewrite(proj1 M),YHu;match goal with|-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity. }
destruct(YbVI _ _ _[]_ _ _ _ start fin[] (strlit "EvmErr")err eq_refl L Run)as[(u&Bad&End)|(v&u&z&Pop&Body&End)].
+lazymatch type of Bad with evaluate(_,?st)=_=>pose proof(YR8 st u(strlit "EvmErr")err(proj1 M)Bad)as Same end.
exact(YbVM start fin ev rec tail(eq_trans End Same)Ch).
+lazymatch type of Pop with evaluate(_,?st)=_=>destruct(YtL start st _ _ _ eq_refl Ch)as(Cs&W);destruct(YbUi st u ev rec tail v M Cs Place Pop)as(Cu&EqW);pose proof(YbVK st u ev rec tail v M Cs Place Pop)as Bit;pose proof(Ybtz st u ev rec tail v M Cs Place(YbVl start st _ _ _ eq_refl Layout)Pop)as Lu;change(YgL st ev rec)with(YgL start ev rec)in Bit end.
lazymatch type of Body with evaluate(_,?st)=_=>destruct(YtL u st _ _ _ eq_refl Cu)as(Ce&Enter);destruct(IHp Q Pos st z ev rec tail err(YI _ _ _ _ Pop M)Ce Place(YbVl u st _ _ _ eq_refl Lu)Body)as(Cz&Paid);change(YgL st ev rec)with(YgL u ev rec)in Paid end.
destruct(YbVM z fin ev rec tail End Cz)as(Cf&Final).
split;[exact Cf|lia].
Qed.
End QaFW.
Module Q87.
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
Import QT QN QU QkO QbX QfQ Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ QbQ Qab Qym QbJ Qa2 QgH Qa2i QaA8 QaA7 Qbr QxR QfQ.
Import QRX QeG FrameIterationWork Qa3 Qxi QJ.
Import QaFW QGE QGQ.
Definition Ybu2 {F} (s:state 64 F):=forall ev rec tail,YaC s ev rec tail ->YV5 s ev rec tail.
Definition push_leaf(tab:fmap mlstring(list(mlstring*shape)*(prog 64*shape))) (leaf:prog 64):=match YaT4 leaf with Some(exist _ f _)=>match FLOOKUP tab f with Some([],(p,One))=>pop_push_charge p|_=>None end|_=>None end.
Definition Ybu3(b:word 8):=match Ygr(w2w b)dispatcher with Some(_,Some leaf)=>push_leaf Yi leaf|_=>None end.
Lemma Ybu4 tab leaf w:push_leaf tab leaf=Some w ->exists f p,leaf=Ykv f/\lookup_code tab f(@nil(panSem.v 64))=Some(p,(FEMPTY,One)) /\pop_push_charge p=Some w.
Proof.
unfold push_leaf;destruct(YaT4 leaf)as[[f Eq]|];[|discriminate].
destruct(FLOOKUP tab f)as[[args[p sh]]|]eqn:L;[|discriminate];destruct args,sh;try discriminate;intro Q.
exists f,p;split;[exact Eq|split;[|exact Q]];unfold lookup_code;rewrite L.
match goal with|-context[bool_decide ?T]=>assert(B:bool_decide T=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Theorem Ybu5 {F} (s t:state 64 F)b w j n:mapped s ->Yaz4 s ->Ybu2 s ->Ybu3 b=Some w ->Yfx s n ->Ytx(dec_clock s)t(opcode_returned b j) ->exists m,Yfx t m/\m+w2n w<=n.
Proof.
intros M Layout Operands Q Pot(pc&z&rv&Fetch&Byte&Grade&Run&End).
destruct(Yayk s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaC s ev rec tail)by(repeat split;assumption).
unfold Ybu3 in Q;destruct(Ygr(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(Ybu4 _ _ _ Q)as(f&p&Leaf&L&Paid).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Op:Ya entry(strlit "op")(w2w b))by reflexivity.
destruct(Yl2 _ _ _ R entry Op)as[_[route _]];rewrite route,Leaf in Run.
destruct(YaSz _ _ entry z rv(proj1 M)L Run)as(v&u&Body&Mem&G).
lazymatch type of Body with evaluate(_,?st)=_=>destruct(YtL s st _ _ _ eq_refl Ch)as(Cs&Before);destruct(Ybu0 p w Paid st u ev rec tail v M Cs(Layout _ _ _ Ch) (YbVl s st _ _ _ eq_refl(Operands _ _ _ Ch))Body)as(Cu&Debit)end.
assert(Eq:Yx z=Yx u)by(unfold Yx;rewrite Mem,G;reflexivity).
destruct(YtL u t _ _ _(eq_trans(f_equal(@Yx F)End)Eq)Cu)as((Et&Ct&Next) &After).
exists(Yhk t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
Import QMW Qa60 QaAI QbP QMV.
Lemma Ybu6 {F} (s t:state 64 F)ev rec tail b w err:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->Ya s(strlit "op")(w2w b) ->Ybu3 b=Some w ->0<w2n w ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")err),t) ->YbVL s t ev rec tail.
Proof.
intros M Ch Place Operands Op Q Pos Run;unfold Ybu3 in Q.
destruct(Ygr(w2w b)dispatcher)as[[steps[leaf|]]|]eqn:R in Q;try discriminate Q.
destruct(Ybu4 _ _ _ Q)as(f&p&Leaf&L&Paid).
destruct(Yl2 _ _ _ R s Op)as(_&Route&_);rewrite Route,Leaf in Run.
rewrite<-(proj1 M)in L;destruct(Ybte _ _ _ _ _ _ L Run)as(u&Body&Same).
set(en:=set_locals FEMPTY(dec_clock s))in Body.
destruct(YtL s en _ _ _ eq_refl Ch)as(Ce&W).
destruct(Ybu1 p w Paid Pos en u ev rec tail err M Ce Place(YbVl s en _ _ _ eq_refl Operands)Body)as(Cu&Debit).
destruct(YbVM u t ev rec tail Same Cu)as(Ct&End).
change(YgL en ev rec)with(YgL s ev rec)in Debit;split;[exact Ct|lia].
Qed.
Theorem Ybu7 {F} (s t:state 64 F)b w n:mapped s ->empty_word s ->Yaz4 s ->Ybu2 s -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgL s ev rec=1) ->Ybu3 b=Some w ->0<w2n w ->Yfx s n ->Yayn(dec_clock s)t b ->exists m,Yfx t m/\m<n.
Proof.
intros M Em Layout Operands Ready Q Pos Pot(pc&u&z&exn&Run&Handler&End).
destruct(Yayk s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaC s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YtL s en _ _ _ eq_refl Ch)as(Ce&Initial).
destruct(Ybu6 en z ev rec tail b w exn M Ce Layout(YbVl s en _ _ _ eq_refl(Operands _ _ _ Ch))eq_refl Q Pos Run)as(Cz&Debit).
change(YgL en ev rec)with(YgL s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run(M:mapped en)).
assert(Emz:empty_word z)by exact(Yuv _ _ _ _(strlit "evm_empty") (Em:empty_word en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yiv caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv&_&Slot&Body&Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(YtL z inner _ _ _ eq_refl Cz)as(Ci&Eq).
destruct(Yaz8 inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf&Pay).
change(YgL inner ev rec)with(YgL z ev rec)in Pay.
destruct(YtL fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et&Ct&Next) &Final).
exists(Yhk t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End Q87.
Module QxN.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qab Qa2 Qa2i QaA8 QaA7 QxR.
Import QeG FrameIterationWork Qa3 QJ.
Import SourceSemantics.
Import Q87.
Definition Ybu8 b:=match Ybu3 b with Some w=>0<? w2n w|None=>false end.
Definition YSa e:=match e with opcode_failed b _ _|opcode_returned b _=>Ybu8 b|_=>false end.
End QxN.
Module QaFX.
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
Import QT QN QU QkO QbX QZ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields Qaa.
Import alignment.
Import QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 QjK Qbr QxR Qbe QGQ QNm Qad QpL QNX Qo2 QaFS QGE.
Lemma Ybu9 {F} (s t:state 64 F)ev rec tail:globals t=globals s ->(forall a,w2n rec<=w2n a ->memory t a=memory s a) ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)=Yhk s((ev,rec)::tail) /\YV5 t ev rec tail.
Proof.
intros G W Ch Place Layout.
pose proof(YbUa ev rec tail(w2n rec)Place(N.le_refl _))as Cells.
destruct Ch as(Ev&Cur&Chain);split;[split;[rewrite G;exact Ev|split;[rewrite G;exact Cur|]]|].
- exact(Yay4 s t ev rec _ _ Chain(fun f I=>proj2(Cells f I))W).
- split;[exact(Y83 s t _ _ Cells W)|apply(YbVk s t _ _ _ G);[|exact Layout]].
pose proof(proj1(Yaz6 _ _ _ Place))as Room;destruct Place as(_&Low&_);intros i In;unfold Yl;apply W;destruct In as[<-|[<-|[<-|[]]]];rewrite Yq by lia;lia.
Qed.
Theorem YbuA {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(YSY,s)=(Some(panSem.Return ret),t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)<=Yhk s((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(YbVw s t hp n ret M Hp Cap N Run)as(x&last&Mx&Mem&G&Mk&Tmp&Len&Fit&R&End).
destruct(YbVy x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt Yy);lia)R)as(u&z&Mu&Gu&Outside&Push&Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a)by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(Ybu9 s u ev rec tail Globals Keep Ch Place Layout)as(Cu&Eq&Lu).
destruct(Ybts YUk u z ev rec tail _ ltac:(vm_compute;reflexivity)Mu Cu Place Lu Push I)as(Cz&Bound).
destruct(YtL z t _ _ _(eq_trans End Last)Cz)as(Ct&Final);split;[exact Ct|lia].
Qed.
End QaFX.
Module QaFY.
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
Import QT QN QU QkO QbX QfQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Q4e Qbr QCv QxR QfQ Qbe Qkr QGQ QNm Qad QGE QaFX.
Theorem YbuB {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(Yh guestFn_op_push,s)=(Some(panSem.Return ret),t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)+w2n(YbVn n)<=Yhk s((ev,rec)::tail).
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(YbVo s n N)in Run.
destruct(YaSq _ _ _ _ _ _ s t ret(proj1 M) (Y73(YbVn n))Run)as(v&paid&Pay&Tail).
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in Pay end.
destruct(YtL s entry _ _ _ eq_refl Ch)as(Ce&W).
destruct(YbNm entry paid ev rec tail _ v M Ce Place eq_refl Pay)as(Cp&Debit).
pose proof(YbVm entry paid _ _ _ _(proj1 Ce)(YbVl s entry _ _ _ eq_refl Lay)Pay)as Lp.
destruct(YKq entry paid ev v(proj1 Ce)Pay)as(G&_).
set(x:=set_locals(locals s)paid)in Tail.
destruct(YtL paid x _ _ _ eq_refl Cp)as(Cx&Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(YbuA x t ev rec tail hp n ret(YI _ _ _ _ Pay M)Cx Place(YbVl paid x _ _ _ eq_refl Lp)Hx Cap Low N Size Tail)as(Ct&Bound);split;[exact Ct|lia].
Qed.
End QaFY.
Module Q1t.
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
Import QT QN QU QkO QbX Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qab Qa2 Qa2i QaA8 QaA7 QxR Qbe.
Definition YbuC(b:N):exp 64:=if b=?95 then Const(n2w 0)else Op Sub[Var Local(strlit "op");Const(n2w 95)].
Definition push_leaf b:prog 64:=Seq(panLang.Call(Some(None,None))(strlit "op_push")[YbuC b])(panLang.Return(Const(n2w 0))).
Definition routed_leaf b:option(prog 64) :=match Ygr(n2w b)dispatcher with Some(_,leaf)=>leaf|None=>None end.
Definition YbuD:=List.map N.of_nat(List.seq 95 33).
Example reflected_push_routes:List.map routed_leaf YbuD=List.map(fun b=>Some(push_leaf b))YbuD.
Proof. vm_compute;reflexivity. Qed.
Lemma YbuE {A B} (f g:A->B)xs x:List.map f xs=List.map g xs ->List.In x xs ->f x=g x.
Proof. induction xs as[|y ys IH];cbn;[tauto|];intros Eq[<-|In];injection Eq as H T;[exact H|exact(IH T In)]. Qed.
Lemma YbuF b:95<=b<=127 ->routed_leaf b=Some(push_leaf b).
Proof.
intros Range;apply(YbuE _ _ _ _ reflected_push_routes).
unfold YbuD;apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Lemma YbuG {F} (s:state 64 F)b:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->eval s(YbuC b)=Some(ValWord(n2w(b-95))).
Proof.
intros Range O;unfold YbuC;destruct(b=?95)eqn:E.
- apply N.eqb_eq in E;subst;reflexivity.
- cbn[eval extra.OPT_MMAP];rewrite O. change(Some(@ValWord 64(n2w b-n2w 95)%w)=Some(ValWord(n2w(b-95)))).
assert(Table:List.map(fun i:N=>w2n(n2w i-n2w 95:word 64)%w)YbuD=List.map(fun i:N=>w2n(n2w(i-95):word 64))YbuD)by(vm_compute;reflexivity).
assert(In:List.In b YbuD)by(apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia]).
f_equal;f_equal;apply word_eq_w2n;exact(YbuE _ _ _ _ Table In).
Qed.
End Q1t.
Module Q20.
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
Import QT QN QU QkO QbX Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR Qbe QGQ QNm Qad QGE QaFY Q1t.
Definition push_locals(n:word 64):=FEMPTY|+ (strlit "nbytes",ValWord n).
Lemma YbuH n:lookup_code Yi(strlit "op_push")[ValWord n]=Some(Yh guestFn_op_push,(push_locals n,One)).
Proof.
unfold lookup_code;assert(L:FLOOKUP Yi(strlit "op_push")=Some([(strlit "nbytes",One)],(Yh guestFn_op_push,One)))by(vm_compute;reflexivity).
rewrite L;match goal with|- context[bool_decide ?P]=>assert(B:bool_decide P=true)by(apply bool_decide_spec;repeat constructor);rewrite B end;reflexivity.
Qed.
Lemma YbuI {F} b(s t:state 64 F)rv:95<=b<=127 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->evaluate(push_leaf b,s)=(Some(panSem.Return rv),t) ->exists v u,evaluate(Yh guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(panSem.Return v),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YbuG s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YbuH in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_push,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run;destruct(negb _)in Run;[discriminate Run|].
rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;[injection Run as _<-|discriminate Run].
repeat eexists.
Qed.
Theorem YbuJ {F} b(s t:state 64 F)ev rec tail hp rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)+w2n(YbVn(n2w(b-95)))<=Yhk s((ev,rec)::tail).
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(YbuF b Range)as L.
unfold routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as[_[Path _]];rewrite Path in Run.
destruct(YbuI b s t rv Range(proj1 M)O Run)as(v&u&Call&End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(YtL s entry _ _ _ eq_refl Ch)as(Ce&We).
assert(N:Ya entry(strlit "nbytes")(n2w(b-95)))by(unfold Ya,entry,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(YbuB entry u ev rec tail hp _ v M Ce Place(YbVl s entry _ _ _ eq_refl Lay)Hp Cap Low N Size Call)as(Cu&D).
destruct(YtL u t _ _ _ End Cu)as(Ct&Wt);split;[exact Ct|lia].
Qed.
End Q20.
Module QaFZ.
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
Import QT QN QU QkO QbX Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QQ Qab QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR Qbe QGQ QNm Qad.
Import Parameters.
Import Q20 Qar.
Lemma YbuK {F} (s:state 64 F)ev rec tail:YZ s ->YV5 s ev rec tail ->exists hp,FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) /\w2n hp<=w2n Yy/\w2n Yy<=w2n rec.
Proof.
intros(hp&fp&sp& (Hp&Fp&Sp) &Base&Cap&Low&Frame&Scratch&Align) (_&_&_&_&_&_&_&_&_&fp' &sp' &Fp' &Sp' &Bound).
rewrite Fp in Fp';injection Fp' as<-;exists hp;split;[exact Hp|change(w2n hp<=scratchStart/\scratchStart<=w2n rec);lia].
Qed.
Theorem YbuL {F} b(s t:state 64 F)ev rec tail rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->YZ s ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)+w2n(YbVn(n2w(b-95)))<=Yhk s((ev,rec)::tail).
Proof.
intros Byte Op M Ch Place Layout Arenas Run;destruct(YbuK s ev rec tail Arenas Layout)as(hp&Hp&Cap&Low).
exact(YbuJ b s t ev rec tail hp rv Byte Op M Ch Place Layout Hp Cap Low Run).
Qed.
End QaFZ.
Module QaFa.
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
Import QT QN QU QkO QbX Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QQ Qab QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR Qbe QGQ QNm.
Import Parameters.
Import Qar QaFZ Q1t.
Definition YbuM(b:N):N:=if b=?95 then 2 else 3.
Lemma YbuN b:95<=b<=127 ->w2n(YbVn(n2w(b-95)))=YbuM b.
Proof.
intros Range.
assert(Table:List.map(fun i=>w2n(YbVn(n2w(i-95))))YbuD=List.map YbuM YbuD)by(vm_compute;reflexivity).
apply(YbuE _ _ _ _ Table);apply List.in_map_iff;exists(N.to_nat b);split;[apply N2Nat.id|apply List.in_seq;lia].
Qed.
Theorem YbuO {F} b(s t:state 64 F)ev rec tail rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->YZ s ->evaluate(dispatcher,s)=(Some(panSem.Return rv),t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)+YbuM b<=Yhk s((ev,rec)::tail).
Proof.
intros Range O M Ch Place Layout Arenas Run;rewrite<-(YbuN b Range).
exact(YbuL b s t ev rec tail rv Range O M Ch Place Layout Arenas Run).
Qed.
End QaFa.
Module QaFb.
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
Import QT QN QU QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR.
Import QRX QeG FrameIterationWork Qa3 QJ.
Import QGE Q87 QaFa Qar.
Theorem YbuP {F} (s t:state 64 F)b j n:mapped s ->Yaz4 s ->Ybu2 s ->YZ s ->95<=w2n b<=127 ->Yfx s n ->Ytx(dec_clock s)t(opcode_returned b j) ->exists m,Yfx t m/\m+YbuM(w2n b)<=n.
Proof.
intros M Layout Operands Arenas Range Pot(pc&z&rv&Fetch&Byte&Grade&Run&End).
destruct(Yayk s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaC s ev rec tail)by(repeat split;assumption).
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
destruct(YtL s entry _ _ _ eq_refl Ch)as(Ce&Before).
assert(Op:Ya entry(strlit "op")(n2w(w2n b)))by reflexivity.
destruct(YbuO(w2n b)entry z ev rec tail rv Range Op M Ce(Layout _ _ _ Ch) (YbVl s entry _ _ _ eq_refl(Operands _ _ _ Ch))Arenas Run)as(Cz&Pay).
destruct(YtL z t _ _ _(f_equal(@Yx F)End)Cz)as((Et&Ct&Next) &After).
exists(Yhk t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QaFb.
Module QaFc.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qab Qa2 Qa2i QaA8 QaA7 QxR.
Import QeG FrameIterationWork Qa3 QJ.
Import SourceSemantics.
Definition YbuQ(b:word 8):bool:=(95<=?w2n b) && (w2n b<=?127).
Lemma YbuR b:YbuQ b=true ->95<=w2n b<=127.
Proof. unfold YbuQ;rewrite Bool.andb_true_iff,!N.leb_le;auto. Qed.
End QaFc.
Module QaFd.
Import Base Classical.
Import string.
Import words.
Import finite_map.
Import mlstring.
Import panLang.
Import panSem panProps.
Import ffi.
Import Ast.
Import QN QT Qqb.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QaAF.
Fixpoint excludes_evm_call(depth:nat) (f:funname):bool:=match depth with O=>false|S d=>match FLOOKUP Yi f with Some(_,(p,_))=>avoids_exception(strlit "EvmErr")(excludes_evm_call d)p|None=>false end end.
Lemma YbuS {F} depth f(vs:list(panSem.v 64))b ls rt:excludes_evm_call depth f=true ->lookup_code Yi f vs=Some(b,(ls,rt)) -> @YAL(strlit "EvmErr")F b.
Proof.
revert F f vs b ls rt;induction depth as[|d IH];intros F f vs b ls rt A L;[discriminate A|].
cbn[excludes_evm_call]in A;unfold lookup_code in L;destruct(FLOOKUP Yi f)as[[args[body sh]]|]eqn:Lookup;[|discriminate A];destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
apply(YwT _(excludes_evm_call d));[intros;eapply IH;eassumption|exact A].
Qed.
Definition YbuT:=map strlit["heap_mark";"alloc";"buffer_read";"u256_from_be";"heap_release"].
Example reflected_push_helpers:List.forallb(excludes_evm_call 5)YbuT=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbuU {F} f(vs:list(panSem.v 64))b ls rt:List.In f YbuT ->lookup_code Yi f vs=Some(b,(ls,rt)) ->@YAL(strlit "EvmErr")F b.
Proof.
intros In L;apply(YbuS 5 f vs b ls rt);[exact(proj1(List.forallb_forall _ _)reflected_push_helpers f In)|exact L].
Qed.
End QaFd.
Module QaFe.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QaC QN QaFd QaAF.
Open Scope N_scope.
Local Opaque evaluate Yi.
Lemma YbuV {F} name sh f es p(s t:state 64 F)err:List.In f YbuT ->code s=Yi ->evaluate(DecCall name sh f es p,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists vs b ls rt val z u,extra.OPT_MMAP(eval s)es=Some vs/\lookup_code(code s)f vs=Some(b,(ls,rt)) /\ evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) /\ evaluate(p,set_var name val(set_locals(locals s)z))=(Some(Exception(strlit "EvmErr")err),u) /\t=YcX s u name.
Proof.
intros In C;rewrite evaluate_eqn;cbn[evaluate_body].
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:Args;[|discriminate].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:Look;[|discriminate].
destruct(clock s=?0);[discriminate|];rewrite fix_clock_evaluate.
destruct(evaluate(b,_))as[[r|]z]eqn:B;[destruct r|];try discriminate 1.
- destruct(_&&_)%bool;[|discriminate];destruct(evaluate(p,_))as[r u]eqn:U.
intros[= -> <-];exists vs,b,ls,rt,v,z,u;exact(conj eq_refl(conj Look(conj B(conj U eq_refl)))).
- intros[= -> -> <-];rewrite C in Look;exfalso;exact(YbuU f vs b ls rt In Look(set_locals ls(dec_clock s))z err C B).
Qed.
Lemma YbuW {F} f es p(s t:state 64 F)err:List.In f YbuT ->code s=Yi ->evaluate(Seq(Call(Some(None,None))f es)p,s)=(Some(Exception(strlit "EvmErr")err),t) ->exists u,evaluate(Call(Some(None,None))f es,s)=(None,u) /\evaluate(p,u)=(Some(Exception(strlit "EvmErr")err),t).
Proof.
intros In C;rewrite(evaluate_eqn(Seq _ _));cbn[evaluate_body];rewrite fix_clock_evaluate.
destruct(evaluate(Call _ _ _,s))as[[r|]u]eqn:R.
- intros[= -> <-];exfalso;refine(@YwT(strlit "EvmErr")(fun g=>bool_decide(g=f))_ F(Call(Some(None,None))f es)_ s u err C R).
+intros G g vs b ls rt A L;apply bool_decide_spec in A;subst;exact(YbuU _ _ _ _ _ In L).
+cbn[avoids_exception];apply bool_decide_spec;reflexivity.
- intros Run;exists u;auto.
Qed.
End QaFe.
Module QPF.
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
Import QT QN QU Qax QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR Qbe QGQ QNm Qex Qad QmC QpL QNX QaFS QaFX QaFe QaAT Qbf.
Lemma YbuX {F} (s t:state 64 F)hp n ret:mapped s ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->Ya s(strlit "nbytes")n ->evaluate(YSY,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x last:state 64 F),mapped x/\memory x=memory s/\globals x=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))) /\ Ya x(strlit "mark")hp/\Ya x(strlit "tmp")hp/\Ya x(strlit "nbytes")n/\ w2n hp+32<=w2n Yy/\evaluate(Y7O,x)=(Some(Exception(strlit "EvmErr")ret),last) /\Yx t=Yx last.
Proof.
intros M Hp Hcap N E;destruct(YbuV _ _(strlit "heap_mark")_ _ _ _ _ ltac:(cbn;tauto) (proj1 M)E)as(vs&pc&ls&sh&v&u&z&A&L&Mark&Rest& ->);injection A as<-.
assert(Fn:FLOOKUP(code s)(strlit "heap_mark")=Some([],(panLang.Return(Var Global(strlit "heap_ptr")),One)))by(rewrite(proj1 M);exact YPK).
pose proof(Yawq s u _ _ _ _ _ _ Fn L Mark)as Mu.
destruct(YaMW _ _ _ _ _ s u _ _ Fn Hp L Mark)as(Gu&Cu& ->).
destruct(YbuV _ _(strlit "alloc")_ _(set_var(strlit "mark")(ValWord hp)(set_locals(locals s)u))_ _ ltac:(cbn;tauto) (eq_trans Cu(proj1 M))Rest)as(vs&b&ls' &sh' &v&mid&last&Args&Look&Alloc&Tail& ->);injection Args as<-.
unfold lookup_code in Look;change(code(set_var _ _ _))with(code u)in Look;rewrite Cu,(proj1 M),Yey in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Alloc with evaluate(_,?st)=_=>set(entry:=st)in Alloc end.
destruct(Yd8 entry mid(n2w 32)v(eq_trans Cu(proj1 M))eq_refl Alloc)as(p&Ptr&Fits&Top& -> &Mm&Gm).
change(FLOOKUP(globals u)(strlit "heap_ptr")=Some(ValWord p))in Ptr;rewrite Gu,Hp in Ptr;injection Ptr as<-.
lazymatch type of Tail with evaluate(_,?st)=_=>exists st,last end.
assert(Map:mapped mid)by(exact(YI _ _ _ _ Alloc(YI _ _ _ _ Mark M):mapped mid)).
split;[exact Map|split;[exact(eq_trans Mm Mu)|split;[change(globals mid=globals s|+ (strlit "heap_ptr",ValWord(Yac hp(n2w 32))));rewrite Gm;change(globals entry)with(globals u);rewrite Gu;reflexivity|]]].
repeat first[exact Tail|reflexivity|split|unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact N|exact(N.le_trans _ _ _(Fits Hcap)Top)].
Qed.
Lemma YbuY {F} (s t:state 64 F)dst n mark ret:mapped s ->Ya s(strlit "tmp")dst ->Ya s(strlit "nbytes")n ->Ya s(strlit "mark")mark ->w2n n<=32 ->w2n dst+32<dimword 64 ->evaluate(Y7O,s)=(Some(Exception(strlit "EvmErr")ret),t) ->exists(x z:state 64 F),mapped x/\globals x=globals s|+ (strlit "heap_ptr",ValWord mark) /\Yeh s x(w2n dst)(w2n n) /\ evaluate(YUk,x)=(Some(Exception(strlit "EvmErr")ret),z) /\Yx t=Yx z.
Proof.
intros M D N Mk Size Room Run.
lazymatch eval hnf in Y7O with Seq ?p ?q=>destruct(YbuW(strlit "buffer_read")_ q s t ret ltac:(cbn;tauto) (proj1 M)Run)as(u&Read&Body)end.
lazymatch type of Read with evaluate(Call _ _[?a;?b;?c;?d;?e],_)=_=>destruct(YbVv s u a b c d e n dst(proj1 M)N D ltac:(change(dimword 64)with 18446744073709551616;lia)ltac:(lia)Read)as(Lu&Gu&W)end.
assert(Code:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
destruct(YbuV _ _(strlit "u256_from_be")_ _ _ _ _ ltac:(cbn;tauto)Code Body)as(vs&pc&ls&sh&v&y&z&_&Look&Decode&Rest& ->).
assert(Cu:code u=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Read)(proj1 M))).
rewrite Cu in Look;assert(Ok:arithmetic_reader 5(strlit "u256_from_be")=true)by(vm_compute;reflexivity).
pose proof(Yb3 5 _ Ok _ _ _ _ Look(set_locals ls(dec_clock u))y _ Cu Decode)as Same;injection Same as Mem Gy.
lazymatch type of Rest with evaluate(Seq ?p ?q,?st)=_=>set(entry:=st)in Rest;destruct(YbuW(strlit "heap_release")_ q entry z ret ltac:(cbn;tauto) (eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)Rest)as(x&Release&Tail)end.
assert(Ce:code entry=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Decode)Cu)).
assert(Me:Ya entry(strlit "mark")mark)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lu;exact Mk).
destruct(YbVx entry x mark Ce Me Release)as(_&Mx&Gx).
exists x,z;split;[exact(YI _ _ _ _ Release(YI _ _ _ _ Decode(YI _ _ _ _ Read M)):mapped x)|].
split;[rewrite Gx;change(globals entry)with(globals y);change(globals y=globals u)in Gy;rewrite Gy,Gu;reflexivity|split;[|auto]].
intros a H;rewrite Mx;change(memory y a=memory s a);rewrite Mem;exact(W a H).
Qed.
Theorem YbuZ {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(YSY,s)=(Some(Exception(strlit "EvmErr")ret),t) ->YaC t ev rec tail/\Yhk t((ev,rec)::tail)<=Yhk s((ev,rec)::tail).
Proof.
intros M Ch Place Layout Hp Cap Low N Size Run.
destruct(YbuX s t hp n ret M Hp Cap N Run)as(x&last&Mx&Mem&G&Mk&Tmp&Len&Fit&R&End).
destruct(YbuY x last hp n hp ret Mx Tmp Len Mk Size ltac:(pose proof(w2n_lt Yy);lia)R)as(u&z&Mu&Gu&Outside&Push&Last).
assert(Globals:globals u=globals s).
{ rewrite Gu,G,FUPDATE_EQ;apply fmap_eq_flookup;intro k;rewrite FLOOKUP_UPDATE;destruct(decide _)as[E|];[subst k;symmetry;exact Hp|reflexivity]. }
assert(Keep:forall a,w2n rec<=w2n a ->memory u a=memory s a)by(intros a H;rewrite Outside by(right;lia);rewrite Mem;reflexivity).
destruct(Ybu9 s u ev rec tail Globals Keep Ch Place Layout)as(Cu&Eq&Lu).
destruct(Ybts YUk u z ev rec tail _ ltac:(vm_compute;reflexivity)Mu Cu Place Lu Push eq_refl)as(Cz&Bound).
destruct(YtL z t _ _ _(eq_trans End Last)Cz)as(Ct&Final);split;[exact Ct|lia].
Qed.
End QPF.
Module QaFf.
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
Import QT QN QU QkO QbX QfQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Q4e Qbr QxR QfQ Qbe QaAI Qkr QGQ QNm Qad QGE QPF QaAH.
Theorem Ybua {F} (s t:state 64 F)ev rec tail hp n ret:mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->Ya s(strlit "nbytes")n ->w2n n<=32 ->evaluate(Yh guestFn_op_push,s)=(Some(Exception(strlit "EvmErr")ret),t) ->YbVL s t ev rec tail.
Proof.
intros M Ch Place Lay Hp Cap Low N Size Run;rewrite(YbVo s n N)in Run.
assert(L:=Y73(YbVn n));rewrite<-(proj1 M)in L.
destruct(YbVJ _ _ _ _ _ _ s t(strlit "EvmErr")ret L Run)as[(u&Failed&End)|(v&paid&Pay&Tail)].
{ lazymatch type of Failed with evaluate(_,?st)=_=>pose proof(YbNo st u _ ret(proj1 M)Failed)as Same end.
exact(YbVM s t ev rec tail(eq_trans End Same)Ch). }
lazymatch type of Pay with evaluate(_,?st)=_=>set(entry:=st)in Pay end.
destruct(YtL s entry _ _ _ eq_refl Ch)as(Ce&W).
destruct(YbNm entry paid ev rec tail _ v M Ce Place eq_refl Pay)as(Cp&Debit).
pose proof(YbVm entry paid _ _ _ _(proj1 Ce)(YbVl s entry _ _ _ eq_refl Lay)Pay)as Lp.
destruct(YKq entry paid ev v(proj1 Ce)Pay)as(G&_).
set(x:=set_locals(locals s)paid)in Tail.
destruct(YtL paid x _ _ _ eq_refl Cp)as(Cx&Wx).
assert(Hx:FLOOKUP(globals x)(strlit "heap_ptr")=Some(ValWord hp))by(change(FLOOKUP(globals paid)(strlit "heap_ptr")=Some(ValWord hp));rewrite G;exact Hp).
destruct(YbuZ x t ev rec tail hp n ret(YI _ _ _ _ Pay M)Cx Place(YbVl paid x _ _ _ eq_refl Lp)Hx Cap Low N Size Tail)as(Ct&Bound).
assert(Bit:YgL s ev rec<=1)by(unfold YgL;destruct(_&&_)%bool;lia).
assert(Pos:0<w2n(YbVn n))by(unfold YbVn;destruct(bool_decide _);[change(0<2)|change(0<3)];lia).
split;[exact Ct|lia].
Qed.
End QaFf.
Module Q28.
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
Import QT QN QU QkO QbX Qbc.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ Qab Qym QbJ Qa2 Qa2i QaA8 QaA7 Qbr QxR Qbe QaAI QGQ Qad QGE Q1t QaFf Q20.
Lemma Ybub {F} b(s t:state 64 F)rv:95<=b<=127 ->code s=Yi ->Ya s(strlit "op")(n2w b) ->evaluate(push_leaf b,s)=(Some(Exception(strlit "EvmErr")rv),t) ->exists u,evaluate(Yh guestFn_op_push,set_locals(push_locals(n2w(b-95)))(dec_clock s))=(Some(Exception(strlit "EvmErr")rv),u) /\Yx t=Yx u.
Proof.
intros Range C O Run;unfold push_leaf in Run;rewrite(evaluate_eqn(Seq _ _))in Run;cbn[evaluate_body]in Run;rewrite fix_clock_evaluate in Run.
rewrite(evaluate_eqn(panLang.Call _ _ _))in Run;cbn[evaluate_body extra.OPT_MMAP]in Run.
rewrite(YbuG s b Range O),C in Run;cbn[option.OPTION_BIND]in Run;rewrite YbuH in Run.
destruct(clock s=?0);[discriminate Run|];rewrite fix_clock_evaluate in Run.
destruct(evaluate(Yh guestFn_op_push,_))as[[r|]u]eqn:Body;try discriminate Run.
destruct r;try discriminate Run.
- destruct(negb _)in Run;[discriminate Run|];rewrite evaluate_eqn in Run;cbn[evaluate_body eval]in Run;destruct(_<=?_)in Run;discriminate Run.
- injection Run as -> -> <-;exists u;auto.
Qed.
Theorem Ybuc {F} b(s t:state 64 F)ev rec tail hp rv:95<=b<=127 ->Ya s(strlit "op")(n2w b) ->mapped s ->YaC s ev rec tail ->Ykn ev rec tail ->YV5 s ev rec tail ->FLOOKUP(globals s)(strlit "heap_ptr")=Some(ValWord hp) ->w2n hp<=w2n Yy ->w2n Yy<=w2n rec ->evaluate(dispatcher,s)=(Some(Exception(strlit "EvmErr")rv),t) ->YbVL s t ev rec tail.
Proof.
intros Range O M Ch Place Lay Hp Cap Low Run;pose proof(YbuF b Range)as L.
unfold routed_leaf in L;destruct(Ygr _ _)as[[cost[leaf|]]|]eqn:R;try discriminate L;injection L as ->.
destruct(Yl2 _ _ _ R s O)as[_[Path _]];rewrite Path in Run.
destruct(Ybub b s t rv Range(proj1 M)O Run)as(u&Call&End).
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in Call end.
destruct(YtL s entry _ _ _ eq_refl Ch)as(Ce&We).
assert(N:Ya entry(strlit "nbytes")(n2w(b-95)))by(unfold Ya,entry,push_locals;cbn[locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Size:w2n(n2w(b-95):word 64)<=32)by(rewrite w2n_n2w;rewrite N.mod_small;[lia|change(b-95<18446744073709551616);lia]).
destruct(Ybua entry u ev rec tail hp _ rv M Ce Place(YbVl s entry _ _ _ eq_refl Lay)Hp Cap Low N Size Call)as(Cu&D).
destruct(YbVM u t _ _ _ End Cu)as(Ct&Wt);change(YgL entry ev rec)with(YgL s ev rec)in D;split;[exact Ct|lia].
Qed.
End Q28.
Module QaFg.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qaj QQ QbQ Qab Qym QbJ Qa2 QgH Qa2i QaA8 QaA7 Qbr QxR.
Import QRX QeG FrameIterationWork Qa3 QJ.
Import QGE Q87 Q28 QaFZ Qar Qa60 QbP QMV.
Theorem Ybud {F} (s t:state 64 F)b n:mapped s ->empty_word s ->Yaz4 s ->Ybu2 s -> (forall ev rec,FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->FLOOKUP(globals s)(strlit "cur_cont")=Some(ValWord rec) ->YgL s ev rec=1) ->YZ s ->95<=w2n b<=127 ->Yfx s n ->Yayn(dec_clock s)t b ->exists m,Yfx t m/\m<n.
Proof.
intros M Em Layout Operands Ready Arenas Range Pot(pc&u&z&exn&Run&Handler&End).
destruct(Yayk s n Pot)as(ev&rec&tail&Ev&Cur&Chain& ->).
assert(Ch:YaC s ev rec tail)by(repeat split;assumption).
specialize(Ready _ _ Ev Cur);specialize(Layout _ _ _ Ch).
lazymatch type of Run with evaluate(_,?st)=_=>set(en:=st)in Run end.
destruct(YtL s en _ _ _ eq_refl Ch)as(Ce&Initial).
destruct(YbuK s ev rec tail Arenas(Operands _ _ _ Ch))as(hp&Hp&Cap&Low).
destruct(Ybuc(w2n b)en z ev rec tail hp exn Range eq_refl M Ce Layout(YbVl s en _ _ _ eq_refl(Operands _ _ _ Ch))Hp Cap Low Run)as(Cz&Debit).
change(YgL en ev rec)with(YgL s ev rec)in Debit;rewrite Ready in Debit.
lazymatch type of Handler with evaluate(_,?st)=_=>set(caught:=st)in Handler end.
assert(Mz:mapped z)by exact(YI _ _ _ _ Run(M:mapped en)).
assert(Emz:empty_word z)by exact(Yuv _ _ _ _(strlit "evm_empty") (Em:empty_word en)Run).
assert(Err:FLOOKUP(locals caught)(strlit "err")=Some exn)by(unfold caught;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Yiv caught u exn(proj1 Mz)Err Handler)as(err&ls&fin&rv&_&Slot&Body&Out).
set(inner:=set_locals ls(dec_clock caught))in Body.
destruct(YtL z inner _ _ _ eq_refl Cz)as(Ci&Eq).
destruct(Yaz8 inner fin ev rec tail err rv Mz Emz Ci Layout Slot Body)as(Cf&Pay).
change(YgL inner ev rec)with(YgL z ev rec)in Pay.
destruct(YtL fin t _ _ _(f_equal(@Yx F)(eq_trans End Out))Cf)as((Et&Ct&Next) &Final).
exists(Yhk t((ev,rec)::tail));split;[exists ev,rec,((ev,rec)::tail);auto|lia].
Qed.
End QaFg.
Module Qxo.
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
Import QT QN QkO QbX.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import QtK QmZ Qap Qa7.
Import MessageFields.
Import alignment.
Import Qab Qa2 Qa2i QaA8 QaA7 QxR.
Import QeG FrameIterationWork Qa3 QJ.
Import SourceSemantics.
Import QaFc.
Definition YRJ e:=match e with opcode_returned b _|opcode_failed b _ _=>YbuQ b|_=>false end.
End Qxo.
Module QaFh.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QN QU Qap Qab.
Open Scope N_scope.
Local Opaque Yi evaluate.
Import QdH.
Import asm.
Import QXr QmZ QXV QaP Qf0 QpE QJ QlA.
Definition Ybue {F} (s:state 64 F) (tab:word 64):bool:=match FLOOKUP(locals s)(strlit "nodes"),FLOOKUP(locals s)(strlit "leaf"),eval s YaXx with|Some(Val(Word nodes)),Some(Val(Word leaf)),Some(Val(Word test))=>YbXq s tab nodes leaf test|_,_,_=>true end.
Definition Ybug {F} root(start:state 64 F):=forall s tab,reached root start YaXt s ->Ya s(strlit "t")tab ->Ybue s tab=true.
End QaFh.
Module QaFi.
Import Base Classical.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import Ast.
Import QJ Qm3 QT Qns QaF5.
Open Scope N_scope.
Definition Ybuh insertion:=fold_left YQm Yb11(Yb0u|+ (strlit "_mpt_insert_node",insertion) |+ (strlit "_mpt_delete_node_body",Ybrb) |+ (strlit "_node_rlp_fill",Ybrc)).
Local Opaque Yb0u Ybrb Ybrc.
Local Transparent Yb0u Ybrb Ybrc.
End QaFi.
Module QaFj.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QJ.
Open Scope N_scope.
Import Qf6 QaK QaO Qa6F QgX.
Local Opaque evaluate.
Definition Y02:=If(Cmp asm.Equal(Var Local(strlit "slot"))(Const(n2w 0))) (Assign Local(strlit "result")(Var Local(strlit "r"))) (Store(Var Local(strlit "slot"))(Var Local(strlit "r"))):prog 64.
Definition Y6w:=Seq(Assign Local(strlit "node")(Var Local(strlit "next_node"))) (Seq(Assign Local(strlit "slot")(Var Local(strlit "next_slot")))Yb1H).
Example insertion_tail_shape:YUl=Seq Y02 Y6w.
Proof. reflexivity. Qed.
Lemma Ybui {F} (s t:state 64 F)slot r:Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->evaluate(Y02,s)=(None,t) ->forall a,memory t a=if bool_decide(slot<>n2w 0/\a=slot)then panSem.Word r else memory s a.
Proof.
intros S R E;unfold Y02 in E;pose proof(branch_guard s _ slot(n2w 0)S)as G.
destruct(bool_decide(slot=n2w 0))eqn:Test.
- apply bool_decide_spec in Test;subst slot;rewrite(Yrw _ _ _ _ G)in E.
rewrite(YMR _ _ _ _ _ R E);intro a;destruct(bool_decide _)eqn:A;[apply bool_decide_spec in A;tauto|reflexivity].
- assert(N:slot<>n2w 0)by(intro U;subst;discriminate Test).
rewrite(Ynk _ _ _ _ G)in E.
destruct(YbT s t(Var Local(strlit "slot"))(Var Local(strlit "r"))slot r S R E)as(_&Hit&Rest);intro a;destruct(bool_decide(slot<>n2w 0/\ a=slot))eqn:A.
+apply bool_decide_spec in A;destruct A as[_ ->];exact Hit.
+apply Rest;intro Eq;assert(T:bool_decide(slot<>n2w 0/\ a=slot)=true)by(apply bool_decide_spec;auto);congruence.
Qed.
Lemma Ybuj {F} (s t:state 64 F):evaluate(Y6w,s)=(None,t) ->memory t=memory s.
Proof.
intro E;destruct(Ypv _ _ _ _ E)as(u&A&Tail);destruct(Ypv _ _ _ _ Tail)as(v&B&C).
unfold Yb1H in C;repeat match goal with|H:evaluate(Assign Local _ _,_)=(None,_)|-_=>rewrite evaluate_eqn in H;cbn[evaluate_body]in H;destruct(eval _ _)in H;[|discriminate H];destruct(is_valid_value _ _ _ _)in H;[injection H as<-|discriminate H]end;reflexivity.
Qed.
Theorem Ybuk {F} (s t:state 64 F)slot r:Ya s(strlit "slot")slot ->Ya s(strlit "r")r ->evaluate(YUl,s)=(None,t) ->forall a,memory t a=if bool_decide(slot<>n2w 0/\ a=slot)then panSem.Word r else memory s a.
Proof.
intros S R E;rewrite insertion_tail_shape in E;destruct(Ypv _ _ _ _ E)as(u&A&B).
rewrite(Ybuj _ _ B);exact(Ybui s u slot r S R A).
Qed.
End QaFj.
Module QaFk.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QJ.
Open Scope N_scope.
Import Qf6 QaO Qa6E.
Import asm.
Import Qa6I.
Local Opaque evaluate.
Definition Ybul addr delta:prog 64:=Seq(Assign Local(strlit "r")(Var Local(strlit "node"))) (Seq(Assign Local(strlit "next_node")(panLang.Load One addr)) (Seq(Assign Local(strlit "next_slot")addr)(Yb1D delta))).
Definition child_address branch:exp 64:=if branch:bool then Op Add[Var Local(strlit "node");panLang.Const(n2w 32);Panop Mul[Var Local(strlit "idx");panLang.Const(n2w 8)]]else Op Add[Var Local(strlit "node");panLang.Const(n2w 48)].
Example checked_child_setups:Yb1U=Ybul(child_address false)(Var Local(strlit "pl")) /\ Yb1V=Ybul(child_address true)(panLang.Const(n2w 1)).
Proof. split;reflexivity. Qed.
Lemma Ybum {F} (s:state 64 F)addr v:eval s(panLang.Load One addr)=Some v ->exists p w,eval s addr=Some(ValWord p) /\memory s p=panSem.Word w/\v=ValWord w.
Proof.
cbn[eval];destruct(eval s addr)as[[[p]| |]|]eqn:A;destruct(is_wf_shape _ _)eqn:Sh;try discriminate.
cbn[ValWord mem_load mem_load_f];destruct(classical_dec _);[|discriminate].
destruct(memory s p)as[w]eqn:M;intros[= <-];exists p,w;auto.
Qed.
Lemma assigned_value {F} (s t:state 64 F)key e:evaluate(Assign Local key e,s)=(None,t) ->exists v,eval s e=Some v/\t=set_var key v s.
Proof.
rewrite evaluate_eqn;cbn[evaluate_body];destruct(eval s e)as[v|];[|discriminate];destruct(is_valid_value _ _ _ _);[intros[= <-];eauto|discriminate].
Qed.
Lemma Ybun {F} (s:state 64 F)branch v:eval(set_var(strlit "next_node")v s)(child_address branch)=eval s(child_address branch).
Proof. destruct branch;cbn[child_address eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity. Qed.
Definition Ybuo {F} (s:state 64 F):=exists slot child,Ya s(strlit "next_slot")slot/\Ya s(strlit "next_node")child/\memory s slot=panSem.Word child.
Theorem Ybup {F} branch delta(s t:state 64 F)node:Ya s(strlit "node")node ->evaluate(Ybul(child_address branch)delta,s)=(None,t) ->memory t=memory s/\Ya t(strlit "r")node/\Ybuo t.
Proof.
intros Node E;destruct(Ypv _ _ _ _ E)as(u&Save&Body).
destruct(Ypv _ _ _ _ Body)as(v&Fetch&Tail).
destruct(Ypv _ _ _ _ Tail)as(z&Slot&Advance).
destruct(Ypv _ _ _ _ Advance)as(y&Level&Go).
destruct(assigned_value _ _ _ _ Go)as(gv&_& ->);destruct(assigned_value _ _ _ _ Level)as(lv&_& ->).
destruct(assigned_value _ _ _ _ Slot)as(sv&Address& ->).
destruct(assigned_value _ _ _ _ Fetch)as(cv&Read& ->).
destruct(Ybum _ _ _ Read)as(p&w&At&M& ->).
rewrite Ybun,At in Address;injection Address as<-.
rewrite(YMR _ _ _ _ _ Node Save)in*.
split;[reflexivity|];split.
- unfold Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity.
- exists p,w;unfold Ya;cbn[set_var set_locals locals memory];rewrite !FLOOKUP_UPDATE;auto.
Qed.
End QaFk.
Module QaFl.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QJ.
Open Scope N_scope.
Import Qf6 QaO.
Import asm.
Import QaFj.
Local Opaque evaluate.
Import QaFk.
Definition cursor_link {F} (s:state 64 F):=exists slot node,Ya s(strlit "slot")slot/\ Ya s(strlit "node")node/\(slot<>n2w 0 ->memory s slot=panSem.Word node).
Lemma Ybuq {F} (s t:state 64 F)slot child:Ya s(strlit "next_slot")slot ->Ya s(strlit "next_node")child ->evaluate(Y6w,s)=(None,t) ->Ya t(strlit "slot")slot/\Ya t(strlit "node")child.
Proof.
intros S N E;destruct(Ypv _ _ _ _ E)as(u&A&Tail).
destruct(Ypv _ _ _ _ Tail)as(v&B&C).
destruct(assigned_value _ _ _ _ C)as(lv&_& ->).
rewrite(YMR _ _ _ _ _ N A)in*.
assert(Su:Ya(set_var(strlit "node")(ValWord child)s)(strlit "next_slot")slot)by(unfold Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S).
rewrite(YMR _ _ _ _ _ Su B).
unfold Ya;cbn[locals set_var set_locals];rewrite !FLOOKUP_UPDATE;split;reflexivity.
Qed.
End QaFl.
Module QaFm.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QJ.
Open Scope N_scope.
Import QaN.
Import asm.
Import Qa6I.
Local Opaque evaluate.
Import QaFk Qs0 QaC QoM.
Definition Ybur {F} (s t:state 64 F)node:=inactive(strlit "go")t \/ (memory t=memory s/\Ya t(strlit "r")node/\Ybuo t).
Definition Ybus {F} p:=forall(s t:state 64 F)node,code s=Yi ->Ya s(strlit "node")node ->inactive(strlit "go")s ->evaluate(p,s)=(None,t) ->Ybur s t node.
Definition Ybut k:=k<>strlit "node" /\k<>strlit "go" /\k<>strlit "r" /\k<>strlit "next_slot" /\k<>strlit "next_node".
Lemma Ybuu {F} p:framed(strlit "go")p=true ->@Ybus F p.
Proof.
intros Q s t node _ _ Off E;left;unfold inactive,Ya in*;rewrite(Ybg _ _ Q s t None E I);exact Off.
Qed.
Lemma Ybuv {F} g a b:@Ybus F a ->@Ybus F b ->@Ybus F(If g a b).
Proof.
intros A B s t node C N Off E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s g)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply A|eapply B];eassumption.
Qed.
Lemma Ybuw {F} k v(s z u:state 64 F)node:Ybut k ->memory z=memory s ->Ybur(set_var k v(set_locals(locals s)z))u node ->Ybur s(YcX s u k)node.
Proof.
intros(_&G&R&P&W)M[Off|(Heap&Saved&p&w&Ps&Ws&Cell)].
- left;eapply YcJ;[exact G|exact Off].
- right;split;[exact(eq_trans Heap M)|split;[exact(YcJ _ _ _ _ _ R Saved)|]].
exists p,w;split;[exact(YcJ _ _ _ _ _ P Ps)|split;[exact(YcJ _ _ _ _ _ W Ws)|exact Cell]].
Qed.
Lemma Ybux {F} k v p(s z u:state 64 F)node:Ybut k ->@Ybus F p ->code z=Yi ->memory z=memory s ->Ya s(strlit "node")node ->inactive(strlit "go")s ->evaluate(p,set_var k v(set_locals(locals s)z))=(None,u) ->Ybur s(YcX s u k)node.
Proof.
intros T P C M N Off E;apply(Ybuw k v s z u node T M);apply(P(set_var k v(set_locals(locals s)z))u node C);[| |exact E];destruct T as(D&G&_);unfold inactive,Ya in*;cbn[locals set_var set_locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma Ybuy {F} k sh e p:Ybut k ->@Ybus F p ->@Ybus F(Dec k sh e p).
Proof.
intros T B s t node C N Off E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&_&Run& ->).
apply(Ybux k v p s s u node T B C eq_refl N Off);destruct s;exact Run.
Qed.
Lemma Ybuz {F} k sh f args p:Ybut k ->YaEs f=true ->@Ybus F p -> @Ybus F(DecCall k sh f args p).
Proof.
intros T Read B s t node C N Off E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&_&L&Run&Body& ->).
rewrite C in L;pose proof(YPG _ Read vs pc ls rt L(set_locals ls(dec_clock s))z _ C Run)as M.
apply(Ybux k v p s z u node T B(eq_trans(evaluate_code_invariant _ _ _ _ Run)C) (f_equal fst M)N Off Body).
Qed.
Theorem Ybv0 {F}:@Ybus F Yb1S/\@Ybus F Yb1T.
Proof.
split.
all:repeat first[solve[apply Ybuu;reflexivity]|apply Ybuv|apply Ybuy;[repeat split;discriminate|]|apply Ybuz;[repeat split;discriminate|vm_compute;reflexivity|]|solve[intros s t node C N Off E;right;exact(Ybup false(Var Local(strlit "pl"))s t node N E)]|solve[intros s t node C N Off E;right;exact(Ybup true(panLang.Const(n2w 1))s t node N E)]].
Qed.
End QaFm.
Module QaFn.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import QaM QJ QU QN.
Open Scope N_scope.
Import Ast.
Import QT QaA Qa3C.
Import list.
Import Qam.
Local Opaque evaluate Yi.
Import QaP Qa7 QaK QI2.
Definition Ybv1(node a:word 64):Prop:=a=(node+n2w 8)%w \/a=(node+n2w 16)%w \/a=(node+n2w 24)%w.
Lemma Ybv2 {F} (s t:state 64 F)node i:Ya s(strlit "nd")node ->evaluate(panLang.Store(increment(strlit "nd")(n2w i))(panLang.Const(n2w 0)),s)=(None,t) ->forall a,memory t a=if bool_decide(a=(node+n2w i)%w)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Nd E;destruct(YbT s t _(panLang.Const(n2w 0))_(n2w 0) (Ybj _ _ _ _ Nd)eq_refl E)as(_&Hit&Miss).
intro a;destruct(bool_decide(a=(node+n2w i)%w))eqn:K;[apply bool_decide_spec in K;subst;exact Hit|].
apply Miss;intro Eq;subst a;assert(B:bool_decide((node+n2w i)%w=(node+n2w i)%w)=true)by(apply bool_decide_spec;reflexivity);congruence.
Qed.
Theorem Ybv3 {F} (s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->evaluate(Y0c,s)=(None,t) ->forall a,memory t a=if bool_decide(Ybv1 node a)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Code Node E;destruct(YbP _ _ _ _ _ E I)as(vs&pc&ls&rt&val&u&Args&L&Run&_& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite Node in Args;injection Args as<-.
unfold lookup_code in L;rewrite Code,invalidate_lookup in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Run with evaluate(_,?st)=_=>set(entry:=st)in Run end.
assert(Nd:Ya entry(strlit "nd")node)by(unfold entry,Ya;cbn[set_locals locals ZIP MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity).
destruct(Yc4 _ _ _ _ _ _ Run)as(x&A&Tail).
destruct(Yc4 _ _ _ _ _ _ Tail)as(y&B&Rest).
destruct(Yc4 _ _ _ _ _ _ Rest)as(z&C&End).
destruct(Ybit entry x node 8 Nd A)as(Nx&M1).
destruct(Ybit x y node 16 Nx B)as(Ny&M2).
destruct(Ybit y z node 24 Ny C)as(_&M3).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate].
intro a;change(memory z a=if bool_decide(Ybv1 node a)then panSem.Word(n2w 0)else memory s a);rewrite(Ybv2 y z node 24 Ny C a),(Ybv2 x y node 16 Nx B a),(Ybv2 entry x node 8 Nd A a).
unfold Ybv1;repeat match goal with|-context[if bool_decide ?P then _ else _]=>destruct(bool_decide P)eqn:? end;try reflexivity;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;repeat match goal with H:bool_decide ?P=false|-_=>assert(~P)by(intro V;apply(proj2(bool_decide_spec _))in V;congruence);clear H end;tauto.
Qed.
End QaFn.
Module QaFo.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QU QJ.
Open Scope N_scope.
Import Qf6 Qa6E QaN QgX.
Import asm.
Local Opaque evaluate.
Import QaFk QaC QoM QaFm QaFn QI2 QZH.
Definition Ybv4 {F} (s t:state 64 F)node:=inactive(strlit "go")t \/ ((forall a,memory t a=if bool_decide(Ybv1 node a)then panSem.Word(n2w 0)else memory s a) /\ Ya t(strlit "r")node/\Ybuo t).
Theorem Ybv5 {F} (s t:state 64 F)node:code s=Yi ->Ya s(strlit "node")node ->inactive(strlit "go")s ->evaluate(Yqt,s)=(None,t) ->Ybv4 s t node.
Proof.
intros Code N Off E;let p:=eval hnf in Yqt in change(evaluate(p,s)=(None,t))in E.
pose proof(branch_guard s _ node(n2w 0)N)as Guard;destruct(bool_decide(node=n2w 0))eqn:Null.
- rewrite(Yrw _ _ _ _ Guard)in E;left;unfold inactive,Ya in*;lazymatch type of E with evaluate(?cmd,s)=_=>rewrite(Ybg(strlit "go")cmd eq_refl s t None E I)end;exact Off.
- rewrite(Ynk _ _ _ _ Guard)in E;destruct(Yd3 _ _ _ _ _ _ E)as(val&fin&_&Run& ->).
set(entry:=set_var(strlit "k")val s)in*;destruct(Ypv _ _ _ _ Run)as(u&Check&Tail).
pose proof(YIy _ _ entry u Code Check)as ->;destruct(Ypv _ _ _ _ Tail)as(z&Inval&Choose).
assert(En:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybiu entry z node Code En Inval)as[Loc _].
assert(Nz:Ya z(strlit "node")node)by(unfold Ya;rewrite Loc;exact En).
assert(Offz:inactive(strlit "go")z)by(unfold inactive,Ya;rewrite Loc;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Off).
assert(Arm:Ybur z fin node).
{ lazymatch type of Choose with evaluate(?cmd,z)=_=>assert(B:@Ybus F cmd)end.
{ apply Ybuv;[apply Ybuu;reflexivity|apply Ybuv;[exact(proj1 Ybv0)|exact(proj2 Ybv0)]]. }
exact(B z fin node(eq_trans(evaluate_code_invariant _ _ _ _ Inval)Code)Nz Offz Choose). }
destruct Arm as[Stop|(Mem&R&p&w&P&W&Cell)].
+left;eapply YcJ;[discriminate|exact Stop].
+right;split.
*intro a;change(memory fin a=if bool_decide(Ybv1 node a)then panSem.Word(n2w 0)else memory s a);rewrite Mem;exact(Ybv3 entry z node Code En Inval a).
*split;[eapply YcJ;[discriminate|exact R]|exists p,w;split;[eapply YcJ;[discriminate|exact P]|split;[eapply YcJ;[discriminate|exact W]|exact Cell]]].
Qed.
End QaFo.
Module QaFp.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT QU QJ.
Open Scope N_scope.
Import Qf6 Qa6F QaN.
Import asm.
Import QaFj.
Local Opaque evaluate.
Import QaFk QaFl QaFn.
Definition Ybv6 {F} (s:state 64 F):=cursor_link s \/Ya s(strlit "node")(n2w 0).
Definition Ybv7(slot node a:word 64):=Ybv1 node a/\ ~(slot<>n2w 0/\ a=slot).
Lemma Ybv8 {F} (s v t:state 64 F)node slot: (slot<>n2w 0 ->memory s slot=panSem.Word node) -> (forall a,memory v a=if bool_decide(Ybv1 node a)then panSem.Word(n2w 0)else memory s a) ->Ya v(strlit "slot")slot ->Ya v(strlit "r")node ->Ybuo v ->evaluate(YUl,v)=(None,t) ->Ybv6 t/\ forall a,memory t a=if bool_decide(Ybv7 slot node a)then panSem.Word(n2w 0)else memory s a.
Proof.
intros Link Cached S R(p&child&Ps&Cs&Read)Tail.
pose proof(Ybuk v t slot node S R Tail)as Write.
assert(Final:forall a,memory t a=if bool_decide(Ybv7 slot node a)then panSem.Word(n2w 0)else memory s a).
{ intro a;rewrite Write,Cached;unfold Ybv7.
destruct(bool_decide(slot<>n2w 0/\a=slot))eqn:Hit;destruct(bool_decide(Ybv1 node a))eqn:Cache;destruct(bool_decide(Ybv1 node a/\ ~(slot<>n2w 0/\ a=slot)))eqn:Both;try reflexivity;repeat match goal with H:bool_decide _=true|-_=>apply bool_decide_spec in H end;repeat match goal with H:bool_decide ?P=false|-_=>assert(~P)by(intro V;apply(proj2(bool_decide_spec _))in V;congruence);clear H end;try tauto;destruct Hit as[N ->];symmetry;apply Link,N. }
split;[|exact Final].
rewrite insertion_tail_shape in Tail;destruct(Ypv _ _ _ _ Tail)as(u&Parent&Rotate).
assert(U:Ya u(strlit "next_slot")p/\Ya u(strlit "next_node")child).
{ unfold Ya;rewrite(Ybg(strlit "next_slot")Y02 eq_refl v u None Parent I),(Ybg(strlit "next_node")Y02 eq_refl v u None Parent I);auto. }
destruct(Ybuq u t p child(proj1 U)(proj2 U)Rotate)as[P C].
destruct(decide(child=n2w 0))as[->|Nonzero];[right;exact C|left].
exists p,child;split;[exact P|split;[exact C|intros Nz]].
rewrite(Cached p)in Read;destruct(bool_decide(Ybv1 node p))eqn:Cl;[injection Read as<-;contradiction|].
rewrite Final;destruct(bool_decide(Ybv7 slot node p))eqn:H;[|exact Read].
apply bool_decide_spec in H as[H _];apply(proj2(bool_decide_spec _))in H;congruence.
Qed.
End QaFp.
Module QaFq.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qns QU QJ.
Open Scope N_scope.
Import Qf6 Qa6F Qa6E QaN QgX.
Import asm.
Local Opaque evaluate.
Import QaFk QaC QoM QZH QaFo QaFp.
Definition Ybv9 {F} (s t:state 64 F):=inactive(strlit "go")t \/ (Ybv6 t/\exists node slot,Ya s(strlit "node")node/\Ya s(strlit "slot")slot/\ forall a,memory t a=if bool_decide(Ybv7 slot node a)then panSem.Word(n2w 0)else memory s a).
Definition YbvA {F} p:=forall(s t:state 64 F),code s=Yi ->Ybv6 s ->evaluate(p,s)=(None,t) ->Ybv9 s t.
Definition YbvB k:=k<>strlit "node" /\k<>strlit "slot" /\k<>strlit "go".
Lemma YbvC {F} k val(s:state 64 F):YbvB k ->Ybv6 s ->Ybv6(set_var k val s).
Proof.
intros(Dn&Ds&Dg) [(slot&node&S&N&Old)|Z];[left;exists slot,node|right];unfold Ya in*;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;repeat destruct(decide _);intuition congruence.
Qed.
Lemma YbvD {F} k(s t:state 64 F):YbvB k ->Ybv6 t ->Ybv6(YcX s t k).
Proof.
intros(Dn&Ds&_) [(slot&node&S&N&Old)|Z];[left;exists slot,node;split;[eapply YcJ;eassumption|split;[eapply YcJ;eassumption|exact Old]]|right;eapply YcJ;eassumption].
Qed.
Lemma YbvE {F} k sh e p:YbvB k ->@YbvA F p ->@YbvA F(Dec k sh e p).
Proof.
intros Temp B s t C Cur E;destruct(Yd3 _ _ _ _ _ _ E)as(v&z&_&Body& ->).
destruct(B(set_var k v s)z C(YbvC k v s Temp Cur)Body)as[Off|(Link&node&slot&N&S&Data)].
- left;eapply YcJ;[exact(proj2(proj2 Temp))|exact Off].
- right;split;[exact(YbvD k s z Temp Link)|exists node,slot].
destruct Temp as(Dn&Ds&_);unfold Ya in*;cbn[set_var set_locals locals]in N,S;rewrite FLOOKUP_UPDATE in N,S;repeat destruct(decide _)in*;intuition congruence.
Qed.
Lemma YbvF {F} (s t:state 64 F):Ya s(strlit "node")(n2w 0) ->inactive(strlit "go")s ->evaluate(Yqt,s)=(None,t) ->inactive(strlit "go")t.
Proof.
intros N Off E;let p:=eval hnf in Yqt in change(evaluate(p,s)=(None,t))in E.
rewrite(Yrw _ _ _ s(branch_guard s _ _(n2w 0)N))in E.
unfold inactive,Ya in*;lazymatch type of E with evaluate(?p,s)=_=>rewrite(Ybg(strlit "go")p eq_refl s t None E I)end;exact Off.
Qed.
Theorem YbvG {F}:@YbvA F Ydi.
Proof.
repeat(apply YbvE;[repeat split;discriminate|]).
intros s t C Cur E;destruct(Ypv _ _ _ _ E)as(u&Reset&Rest).
destruct(Ypv _ _ _ _ Rest)as(v&Choice&Tail).
destruct(assigned_value _ _ _ _ Reset)as(zero& [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s)in*.
assert(Off:inactive(strlit "go")entry)by(unfold inactive,Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
assert(Stop:inactive(strlit "go")v ->Ybv9 s t).
{ intro V;left;unfold inactive,Ya;rewrite(Ybg(strlit "go")YUl eq_refl v t None Tail I);exact V. }
destruct Cur as[(slot&node&S&N&Old)|Z].
- assert(Nu:Ya entry(strlit "node")node)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact N).
destruct(Ybv5 entry v node C Nu Off Choice)as[Done|(Mem&R&Child)];[apply Stop,Done|].
assert(Sv:Ya v(strlit "slot")slot).
{ unfold Ya;rewrite(Ybg(strlit "slot")Yqt eq_refl entry v None Choice I);unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact S. }
destruct(Ybv8 s v t node slot Old Mem Sv R Child Tail)as[Link Data].
right;split;[exact Link|exists node,slot;auto].
- apply Stop;apply(YbvF entry v);[unfold Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Z|exact Off|exact Choice].
Qed.
End QaFq.
Module QaFr.
Import Base Classical.
Import words.
Import lemmas.
Import panSem.
Import QaQ.
Open Scope N_scope.
Definition YbvH(m n:YxU):=forall a,n a=m a \/n a=Word(n2w 0).
Definition occupied(m:YxU)(a:word 64):N:=if bool_decide(m a=Word(n2w 0))then 0 else 1.
Lemma YbvI:bool_decide(Word(n2w 0:word 64)=Word(n2w 0))=true.
Proof. apply bool_decide_spec;reflexivity. Qed.
Lemma YbvJ m n a:YbvH m n ->occupied n a<=occupied m a.
Proof.
intros H;unfold occupied;destruct(H a)as[->|Z];[reflexivity|rewrite Z,YbvI;apply N.le_0_l].
Qed.
Lemma YbvK m n a:YbvH m n ->n a<>m a ->occupied n a<occupied m a.
Proof.
intros H Diff;destruct(H a)as[Eq|Z];[contradiction|].
unfold occupied;rewrite Z,YbvI;destruct(bool_decide(m a=Word(n2w 0)))eqn:E.
- apply bool_decide_spec in E;congruence.
- reflexivity.
Qed.
Fixpoint occupied_prefix(size:nat)(m:YxU):N:=match size with|O=>0|S k=>occupied_prefix k m+occupied m(n2w(N.of_nat k))end.
Lemma prefix_cap k m:occupied_prefix k m<=N.of_nat k.
Proof.
induction k;[reflexivity|];cbn[occupied_prefix];rewrite Nat2N.inj_succ;unfold occupied;destruct(bool_decide _);lia.
Qed.
Lemma YbvL k m n:YbvH m n ->occupied_prefix k n<=occupied_prefix k m.
Proof.
intros H;induction k;[reflexivity|];cbn[occupied_prefix];apply N.add_le_mono;[exact IHk|apply YbvJ,H].
Qed.
Lemma YbvM k m n:YbvH m n ->forall i,(i<k)%nat ->n(n2w(N.of_nat i))<>m(n2w(N.of_nat i)) ->occupied_prefix k n<occupied_prefix k m.
Proof.
intros H;induction k as[|k IH];intros i Bound Diff;[lia|];cbn[occupied_prefix].
destruct(Nat.eq_dec i k)as[->|Ne].
- pose proof(YbvL k m n H);pose proof(YbvK m n _ H Diff);lia.
- specialize(IH i ltac:(lia)Diff);pose proof(YbvJ m n(n2w(N.of_nat k))H);lia.
Qed.
Definition YbvN:=occupied_prefix(N.to_nat(dimword 64)).
Lemma YbvO a b:a<b ->(N.to_nat a<N.to_nat b)%nat.
Proof. lia. Qed.
End QaFr.
Module QaFs.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qns QJ.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import QoM QZH QaFp QaFq QaFr.
Local Opaque YbvN.
Definition YbvP {F} (s t:state 64 F):=exists a,memory t a<>memory s a.
Theorem YbvQ {F} (s t:state 64 F):code s=Yi ->Ybv6 s ->evaluate(Ydi,dec_clock s)=(None,t) -> ~inactive(strlit "go")t ->Ybv6 t/\YbvH(memory s)(memory t).
Proof.
intros Code Link E Active;destruct(YbvG(dec_clock s)t Code Link E)as[Stop|(Next&node&slot&_&_&Foot)].
- contradiction.
- split;[exact Next|];intro a;rewrite Foot;destruct(bool_decide(Ybv7 slot node a));auto.
Qed.
Inductive continuing_insert_prefix {F} (s:state 64 F):state 64 F->N->Prop:= |here_insert_prefix:continuing_insert_prefix s s 0|extend_insert_prefix u t k:continuing_insert_prefix s u k ->evaluate(Ydi,dec_clock u)=(None,t) ->~inactive(strlit "go")t ->continuing_insert_prefix s t(k+if bool_decide(YbvP u t)then 1 else 0).
End QaFs.
Module QaFt.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QT Qns QcQ QU QJ.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import Qt7.
Definition Y9A:=map strlit["node";"slot";"level";"result";"go"].
Definition YbvR {F} names(s:state 64 F):=forall key,List.In key names ->exists w,Ya s key w.
Fixpoint encode_slots {F} names(s:state 64 F):N:=match names with|[]=>0|key::tail=>YvP w2n s key+dimword 64*encode_slots tail s end.
Definition YbvS(names:list mlstring):=dimword 64^N.of_nat(List.length names).
Lemma YbvT {F} names(s:state 64 F):encode_slots names s<YbvS names.
Proof.
unfold YbvS;induction names as[|a xs IH];[reflexivity|];cbn[List.length encode_slots];rewrite Nat2N.inj_succ,N.pow_succ_r'.
assert(B:YvP w2n s a<dimword 64).
{ unfold YvP;destruct(FLOOKUP(locals s)a)as[[[w]| |]|];try reflexivity;apply w2n_lt. }
change(dimword 64)with 18446744073709551616 in*;lia.
Qed.
Lemma YbvU {F} names(s t:state 64 F):YbvR names s ->YbvR names t ->encode_slots names s=encode_slots names t ->forall k,List.In k names ->FLOOKUP(locals s)k=FLOOKUP(locals t)k.
Proof.
induction names as[|a xs IH];intros S T E k M;[inversion M|].
destruct(S a(or_introl eq_refl))as(v&V);destruct(T a(or_introl eq_refl))as(w&W).
cbn[encode_slots]in E;rewrite(YxL _ _ _ _ V),(YxL _ _ _ _ W)in E.
assert(C:encode_slots xs s=encode_slots xs t/\w2n v=w2n w).
{ pose proof(w2n_lt v);pose proof(w2n_lt w);change(dimword 64)with 18446744073709551616 in*;lia. }
destruct C as[Tail Word];destruct M as[<-|Inside].
- unfold Ya in V,W;rewrite V,W;apply(f_equal(@n2w 64))in Word;rewrite !n2w_w2n in Word;congruence.
- eapply IH;[intros y Y;exact(S y(or_intror Y))|intros y Y;exact(T y(or_intror Y))|exact Tail|exact Inside].
Qed.
Lemma YbvV {F} names(s t:state 64 F):YbvR names s ->evaluate(Ydi,s)=(None,t) ->YbvR names t.
Proof.
intros B E k H;destruct(B k H)as(w&W).
pose proof(YbG1 k Ydi eq_refl s t None E I)as Sh.
unfold YLC in Sh;unfold Ya in*;rewrite W in Sh.
destruct(FLOOKUP(locals t)k)as[[[v]| |]|];try discriminate Sh;exists v;reflexivity.
Qed.
End QaFt.
Module QaFu.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qns QJ.
Open Scope N_scope.
Import Qf6 QaN.
Import asm.
Local Opaque evaluate.
Import QaFt QaC QYC.
Definition writable(names:list mlstring)k:=existsb(fun x=>bool_decide(k=x))names.
Fixpoint writes_locals names(p:prog 64):bool:=match p with|Dec k _ _ b|DecCall k _ _ _ b=>writes_locals(k::names)b|Seq a b|If _ a b=>writes_locals names a&&writes_locals names b|Assign Local k _|panLang.Call(Some(Some(Local,k),None))_ _=>writable names k|panLang.Call(Some(None,None))_ _|panLang.Store _ _|panLang.Skip|panLang.Return _=>true|_=>false end.
Definition YbvW {F} names(s t:state 64 F):=forall k,~List.In k names ->FLOOKUP(locals t)k=FLOOKUP(locals s)k.
Lemma YbvX {F} names key(s z u:state 64 F)v:YbvW(key::names)(set_var key v(set_locals(locals s)z))u ->YbvW names s(YcX s u key).
Proof.
intros H k D;destruct(decide(k=key))as[->|Dif].
- unfold YcX;cbn[set_locals locals];rewrite FLOOKUP_pan_res_var_thm;destruct(decide _);congruence.
- rewrite(Yb18 s u key k ltac:(congruence)),H by(cbn;intuition congruence).
cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence.
Qed.
Lemma YbvY names k key:writable names key=true ->~List.In k names ->k<>key.
Proof.
intros H D ->;apply existsb_exists in H as(v&Inside&Eq);apply bool_decide_spec in Eq;congruence.
Qed.
Theorem YbvZ {F} p:forall names,writes_locals names p=true ->forall(s t:state 64 F),evaluate(p,s)=(None,t) ->YbvW names s t.
Proof.
induction p;intros names Q st fin E;cbn[writes_locals]in Q;try discriminate Q.
all:try solve[intros k D;lazymatch type of E with evaluate(?cmd,?initial)=(None,?last)=>exact(Ybg k cmd eq_refl initial last None E I)end].
- destruct(Yd3 _ _ _ _ _ _ E)as(v&u&_&Run& ->).
eapply(YbvX names m st st u v);destruct st;exact(IHp _ Q _ _ Run).
- destruct v;try discriminate Q;intros k D;refine(Ybg k(Assign Local m e)_ st fin None E I).
cbn[framed];apply Bool.negb_true_iff;destruct(bool_decide(k=m))eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(YbvY names k m Q D Eq).
- destruct(Ypv _ _ _ _ E)as(u&A&B);apply andb_true_iff in Q as[Qa Qb].
intros k D;rewrite(IHp2 _ Qb u fin B k D);apply(IHp1 _ Qa st u A k D).
- apply andb_true_iff in Q as[Qa Qb];rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval st e)as[[[w]| |]|];try discriminate E;destruct(negb _)in E;[eapply IHp1|eapply IHp2];eassumption.
- destruct o as[[[[kind key]|][handler|]]|];try destruct kind;try discriminate Q.
all:intros k D;lazymatch type of E with evaluate(?cmd,?a)=(None,?b)=>refine(Ybg k cmd _ a b None E I)end;cbn[framed];try reflexivity.
apply Bool.negb_true_iff;destruct(bool_decide(k=key))eqn:Eq;[|reflexivity].
apply bool_decide_spec in Eq;exfalso;exact(YbvY names k key Q D Eq).
- destruct(Yhn _ _ _ _ _ _ _ E)as(vs&b&ls&rt&val&z&u&_&_&_&Run& ->).
exact(YbvX names m st z u val(IHp _ Q _ _ Run)).
Qed.
Example row_writes_checked:writes_locals Y9A Ydi=true.
Proof. reflexivity. Qed.
Lemma Ybva {F} (s t:state 64 F):evaluate(Ydi,s)=(None,t) ->YbvW Y9A s t.
Proof. apply(YbvZ Ydi Y9A row_writes_checked). Qed.
End QaFu.
Module QaFv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ.
Open Scope N_scope.
Import Qf6 QaA.
Import asm.
Local Opaque evaluate.
Import QI2 QZH Qam Qab Qaj Qdb.
Definition Ybvb {F} (s:state 64 F):=set_memory(fun _=>panSem.Word(n2w 0))s.
Definition Ybvc {F} (s:state 64 F):=Ybvb(Qab.Yj s).
Definition Ybvd {F} p:=forall(s t:state 64 F),code s=Yi ->evaluate(p,s)=(None,t) ->Ybvc t=Ybvc s.
Local Opaque Yi.
Definition Ybve f:=bool_decide(f=strlit "min").
Lemma Ybvf {F} allow f ps p sh: @Ya8e F _(@Ybvb F)allow ->FLOOKUP Yi f=Some(ps,(p,sh)) ->Qaj.YmY allow p=true ->@Ya8d F _(@Ybvb F)f.
Proof.
intros Env D Q vs b ls rt L;unfold lookup_code in L;rewrite D in L.
lazymatch type of L with(if ?ok then _ else _)=_=>destruct ok in L end;[|discriminate L].
injection L as<- _ _;exact(YCM(@Ybvb F)allow Env p Q).
Qed.
Lemma Ybvg {F}:@Ya8e F _(@Ybvb F)Ybve.
Proof.
intros f H;apply bool_decide_spec in H;subst f.
refine(Ybvf no_reads _[(strlit "a",One);(strlit "b",One)] (Yh guestFn_min)One _ _ _).
- intros name X;discriminate X.
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma Ybvh {F}:@Ya8d F _(@Ybvb F)(strlit "common_prefix_length").
Proof.
refine(Ybvf Ybve _[(strlit "a",One);(strlit "al",One);(strlit "b",One);(strlit "bl",One)] (Yh guestFn_common_prefix_length)One Ybvg _ _).
- vm_compute;reflexivity.
- reflexivity.
Qed.
Lemma Ybvi {F} p:Qaj.YmY no_reads p=true ->@Ybvd F p.
Proof. intros Q s t Code E;exact(YCM(@Ybvb F)no_reads(fun _ X=>False_rect _(Bool.diff_false_true X))_ Q s t None Code E). Qed.
Lemma Ybvj {F} a b:@Ybvd F(panLang.Store a b).
Proof.
intros s t _ E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval s a)as[[[p]| |]|],(eval s b)as[v|];try discriminate E.
destruct(mem_stores _ _ _ _)in E;[injection E as<-;reflexivity|discriminate E].
Qed.
Lemma quiet_seq {F} p q:@Ybvd F p ->@Ybvd F q ->@Ybvd F(Seq p q).
Proof.
intros P Q s t C E;destruct(Ypv _ _ _ _ E)as(u&A&B).
exact(eq_trans(Q u t(eq_trans(evaluate_code_invariant _ _ _ _ A)C)B)(P s u C A)).
Qed.
Lemma Ybvk {F} g p q:@Ybvd F p ->@Ybvd F q ->@Ybvd F(If g p q).
Proof.
intros P Q s t C E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(P s t C E)|exact(Q s t C E)].
Qed.
Lemma Ybvl {F}:@Ybvd F Y0c.
Proof.
intros s t Code E;destruct(YbP _ _ _ _ _ E I)as(vs&b&ls&rt&val&u&_&Look&Run&_& ->).
unfold lookup_code in Look;rewrite Code,invalidate_lookup in Look.
lazymatch type of Look with(if ?ok then _ else _)=_=>destruct ok in Look end;[|discriminate Look].
injection Look as<- _ _;destruct(Yc4 _ _ _ _ _ _ Run)as(x&A&Tail).
destruct(Yc4 _ _ _ _ _ _ Tail)as(y&B&Rest).
destruct(Yc4 _ _ _ _ _ _ Rest)as(z&C&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as _<-|discriminate End].
change(Ybvc z=Ybvc s).
rewrite(Ybvj _ _ y z(eq_trans(evaluate_code_invariant _ _ _ _ B)(eq_trans(evaluate_code_invariant _ _ _ _ A)Code))C).
rewrite(Ybvj _ _ x y(eq_trans(evaluate_code_invariant _ _ _ _ A)Code)B).
exact(Ybvj _ _(set_locals ls(dec_clock s))x Code A).
Qed.
End QaFv.
Module QaFw.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT Qns QU QJ.
Open Scope N_scope.
Import Qf6 Qa6F Qa6E QaN.
Import asm.
Import QaFj.
Local Opaque evaluate.
Import QaFk QaC QoM QZH Qab QaFv.
Local Opaque Yi evaluate.
Definition Ybvm {F} p:=forall(s t:state 64 F),code s=Yi ->inactive(strlit "go")s ->evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/Ybvc t=Ybvc s.
Lemma Ybvn {F} p:@Ybvd F p ->@Ybvm F p.
Proof. intros Q s t C _ E;right;exact(Q s t C E). Qed.
Lemma Ybvo {F} p:framed(strlit "go")p=true ->@Ybvm F p.
Proof. intros Q s t C Off E;left;unfold inactive,Ya in*;rewrite(Ybg _ _ Q s t None E I);exact Off. Qed.
Lemma Ybvp {F} g p q:@Ybvm F p ->@Ybvm F q ->@Ybvm F(If g p q).
Proof.
intros P Q s t C Off E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E;destruct(eval s g)as[[[w]| |]|];try discriminate E.
destruct(negb _)in E;[exact(P s t C Off E)|exact(Q s t C Off E)].
Qed.
Lemma Ybvq {F} p q:framed(strlit "go")p=true ->@Ybvd F p ->@Ybvm F q ->@Ybvm F(Seq p q).
Proof.
intros G P Q s t C Off E;destruct(Ypv _ _ _ _ E)as(u&A&B).
assert(U:inactive(strlit "go")u)by(unfold inactive,Ya;rewrite(Ybg _ _ G s u None A I);exact Off).
destruct(Q u t(eq_trans(evaluate_code_invariant _ _ _ _ A)C)U B)as[Stop|Same];[auto|right;exact(eq_trans Same(P s u C A))].
Qed.
Lemma Ybvr {F} k sh e p:k<>strlit "go" ->@Ybvm F p ->@Ybvm F(Dec k sh e p).
Proof.
intros D P s t C Off E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&_&Run& ->).
assert(U:inactive(strlit "go")(set_var k v s))by(unfold inactive,Ya in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P(set_var k v s)u C U Run)as[Stop|Same];[left;eapply YcJ;eassumption|right;exact Same].
Qed.
Lemma Ybvs {F} k sh f args p:k<>strlit "go" ->@Ya8d F _(@Ybvb F)f -> @Ybvm F p ->@Ybvm F(DecCall k sh f args p).
Proof.
intros D Read P s t C Off E;destruct(Yhn _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&v&z&u&_&Look&Run&Body& ->).
rewrite C in Look;pose proof(Read vs pc ls rt Look(set_locals ls(dec_clock s))z _ C Run)as Same.
set(entry:=set_var k v(set_locals(locals s)z))in*.
assert(U:inactive(strlit "go")entry)by(unfold inactive,Ya,entry in*;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;destruct(decide _);congruence).
destruct(P entry u(eq_trans(evaluate_code_invariant _ _ _ _ Run)C)U Body)as[Z|Pass].
- left;eapply YcJ;eassumption.
- right;exact(eq_trans Pass Same).
Qed.
Lemma Ybvt {F} g args:@Ybvd F(If g(panLang.Call(Some(None,None))(strlit "mpt_fail")args)panLang.Skip).
Proof. intros s t C E;rewrite(YIy g args s t C E);reflexivity. Qed.
Theorem Ybvu {F}:@Ybvm F Yqt.
Proof.
repeat first[solve[apply Ybvo;reflexivity]|solve[apply Ybvn,Ybvi;reflexivity]|apply Ybvp|apply Ybvr;[discriminate|]|apply Ybvs;[discriminate|exact Ybvh|]|apply Ybvq;[reflexivity|first[apply Ybvt|apply Ybvl]|]].
Qed.
Lemma Ybvv {F}:@Ybvd F YUl.
Proof. rewrite insertion_tail_shape;apply quiet_seq;[apply Ybvk;[apply Ybvi;reflexivity|apply Ybvj]|apply Ybvi;reflexivity]. Qed.
Definition Ybvw {F} p:=forall(s t:state 64 F),code s=Yi ->evaluate(p,s)=(None,t) ->inactive(strlit "go")t \/Ybvc t=Ybvc s.
Lemma Ybvx {F} k sh e p:k<>strlit "go" ->@Ybvw F p ->@Ybvw F(Dec k sh e p).
Proof.
intros D P s t C E;destruct(Yd3 _ _ _ _ _ _ E)as(v&u&_&Body& ->).
destruct(P(set_var k v s)u C Body)as[Off|Same];[left;eapply YcJ;eassumption|right;exact Same].
Qed.
Theorem Ybvy {F}:@Ybvw F Ydi.
Proof.
repeat(apply Ybvx;[discriminate|]);intros s t C E;destruct(Ypv _ _ _ _ E)as(u&Reset&Rest).
destruct(Ypv _ _ _ _ Rest)as(v&Choose&Tail).
destruct(assigned_value _ _ _ _ Reset)as(zero& [= <-] & ->).
set(entry:=set_var(strlit "go")(ValWord(n2w 0))s)in*.
assert(Off:inactive(strlit "go")entry)by(unfold inactive,Ya,entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybvu entry v C Off Choose)as[V|Same].
- left;unfold inactive,Ya;rewrite(Ybg(strlit "go")YUl eq_refl v t None Tail I);exact V.
- right;exact(eq_trans(Ybvv v t(eq_trans(evaluate_code_invariant _ _ _ _ Choose)C)Tail)Same).
Qed.
End QaFw.
Module QaFx.
Import Base.
Import words.
Import panLang.
Import panSem panProps.
Import QaP.
Open Scope N_scope.
Local Opaque evaluate.
Lemma Ybvz {F} p(s u t:state 64 F)r:clock u<clock s ->evaluate(p,s)=(r,t) ->evaluate(p,u)=(r,t) ->r<>Some TimeOut ->set_clock(clock s)u<>s.
Proof.
intros Less First Next Done Same.
pose proof(evaluate_add_clock_eq p u r t(clock s-clock u)(conj Next Done))as Extra.
replace(clock u+(clock s-clock u))with(clock s)in Extra by lia.
rewrite Same,First in Extra;injection Extra as Eq.
pose proof(f_equal(@clock 64 F)Eq)as C;cbn[clock set_clock]in C;lia.
Qed.
Theorem Ybw0 {F} g b(s u t:state 64 F)body_result r:Yam g s=true ->evaluate(b,dec_clock s)=(body_result,u) ->Ykh body_result=true ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->set_clock(clock s)u<>s.
Proof.
intros Guard Body Again Run Done;unfold Yam in Guard.
destruct(eval s g)as[[[w]|fs|nm fs]|]eqn:G;try discriminate Guard.
apply Bool.andb_true_iff in Guard as[Take Tick];apply Bool.negb_true_iff in Tick.
pose proof(evaluate_clock _ _ _ _ Body)as Smaller;cbn[clock dec_clock set_clock]in Smaller.
apply(Ybvz(While g b)s u t r);[apply N.eqb_neq in Tick;lia|exact Run| |exact Done].
rewrite(evaluate_eqn(While g b))in Run;cbn[evaluate_body]in Run;rewrite G,Take,Tick,fix_clock_evaluate,Body in Run.
destruct body_result as[result|];[destruct result|];try discriminate Again;exact Run.
Qed.
End QaFx.
Module QaFy.
Import Base Classical.
Import panLang.
Import panSem.
Import Qay QaFx.
Import List.
Import ListNotations.
Open Scope N_scope.
Section Walk.
Context {F X:Type} (p:prog 64) (charge:prog 64->N) (valid:state 64 F->Prop) (phase index:state 64 F->N) (environment:state 64 F->X) (size terminal edge:N).
Hypothesis index_bound:forall s,valid s ->index s<size.
Hypothesis restore:forall s u,valid s ->valid u ->index s=index u ->environment s=environment u ->set_clock(clock s)u=s.
Hypothesis advance:forall s r t k,valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work charge p s=Some k ->k<=terminal \/exists u h,valid u/\clock u<clock s/\phase u<=phase s/\ (phase u=phase s ->environment u=environment s) /\ evaluate(p,u)=(r,t) /\source_work charge p u=Some h/\ k<=edge+h.
Definition Ybw1(s:state 64 F):=phase s*size+index s.
Lemma Ybw2 s u:valid s ->valid u ->Ybw1 s=Ybw1 u ->phase s=phase u/\index s=index u.
Proof.
intros S U;unfold Ybw1;pose proof(index_bound s S);pose proof(index_bound u U);intro E.
destruct(N.lt_trichotomy(phase s)(phase u))as[L|[Eq|G]];[|subst;split;lia|].
all:exfalso;first[assert((phase s+1)*size<=phase u*size)by(apply N.mul_le_mono_r;lia)|assert((phase u+1)*size<=phase s*size)by(apply N.mul_le_mono_r;lia)];nia.
Qed.
Theorem Ybw3 s r t k:valid s ->evaluate(p,s)=(r,t) ->r<>Some TimeOut ->source_work charge p s=Some k ->k<=terminal+edge*((1+phase s)*size).
Proof.
intros S Run Done Work.
assert(Trace:forall f st j,clock st=f ->valid st ->evaluate(p,st)=(r,t) ->source_work charge p st=Some j ->exists path:list N,NoDup path/\(forall id,In id path ->exists u,valid u/\id=Ybw1 u/\ clock u<=f/\phase u<=phase st/\(phase u=phase st ->environment u=environment st) /\evaluate(p,u)=(r,t)) /\ j<=terminal+edge*N.of_nat(length path)).
{ induction f as[f IH]using(well_founded_induction N.lt_wf_0).
intros st j<- V E W;destruct(advance st r t j V E Done W)as[Stop|(u&h&Vu&Lt&Le&Env&EU&WU&Paid)].
- exists[];split;[constructor|split;[intros x H;inversion H|cbn;lia]].
- destruct(IH(clock u)Lt u h eq_refl Vu EU WU)as(xs&ND&Seen&Cost).
exists(Ybw1 st::xs);split.
+constructor;[|exact ND];intro In0;destruct(Seen _ In0)as(z&Vz&Id&Cl&Ph&Same&EZ).
destruct(Ybw2 st z V Vz Id)as[P K].
apply(Ybvz p st z t r ltac:(lia)E EZ Done).
apply(restore st z V Vz K);rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
+split.
*intros x[<-|Member];[exists st;repeat split;auto;lia|].
destruct(Seen x Member)as(z&Vz&Id&Cl&Ph&Same&EZ).
exists z;split;[exact Vz|split;[exact Id|split;[lia|split;[lia|split;[|exact EZ]]]]].
intro Eq;rewrite(Same ltac:(lia)),(Env ltac:(lia));reflexivity.
*cbn[length];rewrite Nat2N.inj_succ;nia. }
destruct(Trace(clock s)s k eq_refl S Run Work)as(xs&ND&Seen&Cost).
set(cap:=(1+phase s)*size).
assert(Incl:incl xs(List.map N.of_nat(seq 0(N.to_nat cap)))).
{ intros x I;destruct(Seen x I)as(u&V& -> &_&Le&_).
apply in_map_iff;exists(N.to_nat(Ybw1 u));split;[apply N2Nat.id|apply in_seq].
assert(Ybw1 u<cap)by(unfold Ybw1,cap;pose proof(index_bound u V);pose proof(N.mul_le_mono_r _ _ size Le);nia);lia. }
pose proof(NoDup_incl_length ND Incl)as Count;rewrite length_map,length_seq in Count;unfold cap in Count;nia.
Qed.
End Walk.
End QaFy.
Module QaFz.
Import Base.
Import panLang.
Import panSem.
Import Qa07 Qay.
Import List.
Import ListNotations.
Open Scope N_scope.
Import words.
Import panProps.
Import QaP Qbn QQ QbM QaFy.
Theorem Ybw4 {F X} charge g b(valid:state 64 F->Prop) (phase index:state 64 F->N)(env:state 64 F->X)size price: @Yb1 F charge b price ->(forall s,valid s ->mapped s) -> (forall s,valid s ->index s<size) -> (forall s u,valid s ->valid u ->index s=index u ->env s=env u ->set_clock(clock s)u=s) -> (forall s r u,valid s ->0<clock s ->evaluate(b,dec_clock s)=(r,u) ->Ykh r=true -> (valid u/\phase u<=phase s/\(phase u=phase s ->env u=env s)) \/Yam g u=false) ->forall s r t k,valid s ->evaluate(While g b,s)=(r,t) ->r<>Some TimeOut ->source_work charge(While g b)s=Some k ->k<=charge(While g b)+(charge(While g b)+price)*(1+(1+phase s)*size).
Proof.
intros cost Map Index Restore Step start r t k V Run NT Work;set(guard:=charge(While g b)).
assert(Bound:k<=guard+(guard+price)+(guard+price)*((1+phase start)*size)).
{ eapply(Ybw3(While g b)charge valid phase index env size(guard+(guard+price)) (guard+price)Index Restore); [|exact V|exact Run|exact NT|exact Work].
intros s out st h small E good W.
rewrite YaO in W;cbn[work_layer]in W;unfold Yam in W.
rewrite evaluate_eqn in E;cbn[evaluate_body]in E;rewrite fix_clock_evaluate in E.
destruct(eval s g)as[[[v]|xs|nm xs]|];try solve[left;injection W as<-;unfold guard;lia].
destruct(bool_decide(v=n2w 0));cbn[negb andb]in W,E;[left;injection W as<-;unfold guard;lia|].
destruct(clock s=?0)eqn:Z;[left;injection W as<-;unfold guard;lia|apply N.eqb_neq in Z].
cbn[andb negb]in W. destruct(evaluate(b,dec_clock s))as[res u]eqn:B.
assert(nt:res<>Some TimeOut)by(intros ->;injection E as<- _;contradiction).
destruct(Yaz charge b(dec_clock s))as[j J].
pose proof(cost(dec_clock s)_ _ _(Map s small)B nt J)as cap.
rewrite<-YaO,J in W.
destruct(Ykh res)eqn:R.
2:{ left;injection W as<-;unfold guard;lia. }
assert(tail:evaluate(While g b,u)=(out,st))by(destruct res as[res|];[destruct res|];try discriminate R;exact E).
destruct(Yaz charge(While g b)u)as[a A];rewrite A in W;injection W as<-.
destruct(Step s res u small ltac:(lia)B R)as[(U&Le&Stable)|stop].
- right;exists u,a;pose proof(evaluate_clock _ _ _ _ B)as Less.
cbn[clock dec_clock set_clock]in Less.
split;[exact U|split;[lia|split;[exact Le|split;[exact Stable|split;[exact tail|split;[exact A|unfold guard;lia]]]]]].
- rewrite YaO in A;cbn[work_layer]in A;rewrite stop in A;injection A as<-;left;unfold guard;lia. }
unfold guard in*;nia.
Qed.
End QaFz.
Module QaG0.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT Qns QQ QJ.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import QZH QaFp QaFs QaFr QaFu QaFt QaFv Qab Qlv QcV Qnm QaP.
Import FunctionalExtensionality.
Definition Ybw5 {F} (entry s:state 64 F):=mapped s/\Ybv6 s/\ YbvR Y9A s/\YbvW Y9A entry s.
Definition Ybw6 {F} (s:state 64 F):=(memory s,Ybvc s).
Lemma Ybw7 {F} (entry s u:state 64 F):Ybw5 entry s ->Ybw5 entry u ->encode_slots Y9A s=encode_slots Y9A u ->Ybw6 s=Ybw6 u ->set_clock(clock s)u=s.
Proof.
intros(_&_&Ws&Fs) (_&_&Wu&Fu)Bank[=Mem Env].
assert(Loc:locals u=locals s).
{ apply fmap_eq_flookup;intro key;destruct(classical_dec(List.In key Y9A))as[In0|Out].
- symmetry;exact(YbvU Y9A s u Ws Wu Bank key In0).
- rewrite(Fs key Out),(Fu key Out);reflexivity. }
clear Ws Wu Fs Fu Bank;destruct s,u;cbn in*;subst;reflexivity.
Qed.
Definition Ybw8:=1+(1+dimword 64)*YbvS Y9A.
Definition Ybw9:=4+(4+YnH Ydi YaDv)*Ybw8.
Lemma YbwA {F} (s t:state 64 F):evaluate(Ydi,s)<>(Some panSem.Continue,t).
Proof. exact(Qlv.YD6 Ydi eq_refl s t). Qed.
Local Opaque YbvN YbvS encode_slots Ydi YnH.
End QaG0.
Module QaG1.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QbT QJ Qao.
Open Scope N_scope.
Import asm.
Local Opaque evaluate.
Import QZH QaFs Qab QaP.
Import FunctionalExtensionality.
Import QaG0 Qa6Q.
Definition YbwB:=declaration_work Yb2B(1+Ybw9+(1+operand_steps(Var Local(strlit "result"):exp 64))).
Local Opaque Ybw9.
End QaG1.
Module QaG2.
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
Import QT QN Qbe.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Parameters.
Import alist.
Import QJ QgM Qbx QaFi QaG1.
Definition YbwC:=Eval vm_compute in match YaI(Ybuh YbwB)(strlit "mpt_set")with Some n=>n|None=>0 end.
End QaG2.
Module QaG3.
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
Import QT QU QN Qax QBQ Qd1 QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qa7 Qbg Qap Qbe QgI QeE QpR Qr4 QdQ QdH QaBA QaDp Q6U Qqd.
Theorem YbwD {F} (s t:state 64 F)tab heap next size stride keys nodes order pos cap value ret:mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ydd s tab(n2w 0)next cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n next<=cap+1 ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_leaf,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M T V Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
rewrite Y1G in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yjl cap stride/\ YjV cap stride).
{ unfold Yjl,YjV;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacY entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbZJ entry z tab heap next size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(YacC entry z tab heap next cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold YacA in Header;destruct(N.ltb_spec cap(w2n next));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Vp:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V).
intros cell Below.
pose proof(Y1N pre tab heap ns ord pos size stride(2*cap)next Lz ltac:(lia))as Lp.
transitivity(memory pre cell).
- exact(Ybd9 pre fin tab next size stride heap ns ord pos(2*cap)value ret Cp Tp(YaS _ _ _)Vp Lp Tail cell(or_introl Below)).
- exact(YbkU entry z tab heap cap stride next _(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node cell Below).
Qed.
End QaG3.
Module QaG4.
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
Import QT QU QN Qax QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qaa Qad QN QT Qa7 Qbg Qap Qbe QgI QAI QdH.
Import Q6R.
Import alignment.
Import Parameters.
Import QFG QaCf QaG3 QaBB.
Theorem YbwE {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n next<=cap+1 ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Hp Low Lim Min Grows BN BP M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbZK entry z tab heap next size stride keys nodes order pos cap value id M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call)as(ns&ord&stop& -> &_&_&_&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w<=2*cap)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros cell Apart;transitivity(memory pre cell).
- exact(YbdG pre fin tab heap ns ord(pos+n2w 1)%w size stride(2*cap)(next+n2w 1)%w next n p d ret(conj Layout Next)BI ltac:(lia)ltac:(lia)ltac:(lia) (eq_trans(evaluate_code_invariant _ _ _ _ Call)(proj1 M))ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell(or_introl Apart)).
- exact(YbwD entry z tab heap next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head Hp Low Lim Min Grows Lay Call cell Apart).
Qed.
End QaG4.
Module QaG5.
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
Import QT QU QN Qax Qd1 QQ.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qt2 Qa7 Qbg Qap Qbe QgI QeE QpR Qr4 QaL QdQ QdH QaBA QaDp Qqd QEB QaCJ QTh.
Theorem YbwF {F}(s t:state 64 F)tab heap keys nodes order pos size stride cap idx bit ret:mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "bit")bit ->Ydd s tab(n2w 0)idx cap stride ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n idx<=cap+1 ->YdN s tab keys nodes order pos size stride cap ->evaluate(Yh guestFn_htab_new_internal,s)=(Some(panSem.Return ret),t) ->ret=ValWord idx/\(exists ns ord,Ynf tab ns ord(2*cap) /\Yan t tab 40 ns) /\ forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M T Bit Head Hp Low Lim Min Grow Layout0 Run.
pose proof Layout0 as(Ranges&KeyLow&Room&P&Width&Len&Str&K&N&Count&O).
pose proof Ranges as(_&RoomN&RoomO);change(w2n Yy)with 2952790016 in RoomO.
assert(Small:cap+2<dimword 64/\ size+32<dimword 64)by(change(dimword 64)with 18446744073709551616;nia).
change(evaluate(DecCall(strlit "n")One(strlit "htab_new_node")[Var Local(strlit "t")]Y5y,s)=(Some(panSem.Return ret),t))in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&A&L&Node&Tail& ->).
cbn[extra.OPT_MMAP eval]in A;rewrite T in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_node")=Some([(strlit "t",One)],(Yh guestFn_htab_new_node,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Node with evaluate(_,?st)=_=>set(entry:=st)in*end.
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Fit:Yjl cap stride/\ YjV cap stride).
{ unfold Yjl,YjV;split;intros d[->|[->| ->]];change(dimword 64)with 18446744073709551616;nia. }
destruct Fit as[Fit Large].
assert(Slots:YacY entry tab size pos)by(split;[exact Len|split;[exact Count|intros f[->|[->| ->]];first[exact(proj1 K)|exact(proj1 N)|exact(proj1 O)]]]).
destruct(YbZJ entry z tab heap idx size stride pos cap id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Slots ltac:(lia)ltac:(lia)Width ltac:(lia)Node)as(ns&ord&stop&Lz&Hz&Bz&Limit).
destruct(YacC entry z tab heap idx cap stride id(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node)as(-> &Header).
unfold YacA in Header;destruct(N.ltb_spec cap(w2n idx));[|lia].
assert(Cp:code pre=Yi)by(change(code z=Yi);rewrite(evaluate_code_invariant _ _ _ _ Node);exact(proj1 M)).
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Bp:Ya pre(strlit "bit")bit)by(apply Yat;[discriminate|exact Bit]).
pose proof Lz as(Range&_&_&_&_&_&_&_&Ns&_).
destruct(YbcK pre fin tab ns idx bit ret Tp(YaS _ _ _)Bp Ns Tail)as(Id&Domains&Writes).
split;[exact Id|split].
- exists ns,ord;split;[exact Range|split].
+change(memaddrs fin(tab+n2w 40)%w);rewrite(proj1(evaluate_invariants _ _ _ _ Tail));exact(proj1 Ns).
+pose proof(YbWf pre fin tab ns ord(2*cap)idx bit ret Range ltac:(lia) (YdB pre tab 40 ns Tp(proj1 Ns)(proj2 Ns)) (YaS _ _ _)Bp Tail)as(_&_&Hdr).
exact(eq_trans(Hdr 40 ltac:(lia))(proj2 Ns)).
- intros cell Below;transitivity(memory pre cell).
+change(memory fin cell=memory pre cell);rewrite Writes,YXg;[reflexivity|].
exact(proj1(Ybd7 tab ns ord(2*cap)idx idx cell Range ltac:(lia)ltac:(lia) (or_introl Below))).
+exact(YbkU entry z tab heap cap stride idx _(proj1 M)eq_refl Head Hp Low Lim ltac:(lia)Fit Large Node cell Below).
Qed.
End QaG5.
Module QaG6.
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
Import QT QU QN Qax QQ Qjj.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qt2 Qa7 Qbg Qap Qbe QgI QAI QdH.
Import Q6R QFG QaCe QaG5 QaCf QCx Qaa.
Theorem YbwG {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap ni nl n p d ret:fresh_layout s tab keys nodes order pos size stride cap ni ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->cap<w2n ni<=cap+1 ->w2n nl<=cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->Ya s(strlit "nl")nl ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(Ypc,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros(Layout&Head)Hp Low Lim Min BI BL BN BP M T Bit L N P Run;pose proof(proj1 M)as Code.
change Ypc with(DecCall(strlit "ni")One(strlit "htab_new_internal")[Var Local(strlit "t");Var Local(strlit "d")]Yvo)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,Bit in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new_internal")=Some([(strlit "t",One);(strlit "bit",One)],(Yh guestFn_htab_new_internal,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite Code,Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbwF entry z tab heap keys nodes order pos size stride cap ni d id M eq_refl eq_refl Head Hp Low Lim Min BI Layout Call)as(-> & (ns&ord&Range&Ns) &Frame).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
assert(Tp:Ya pre(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
assert(Read:eval pre(Ye9 40)=Some(ValWord ns))by(exact(YdB pre tab 40 ns Tp(proj1 Ns)(proj2 Ns))).
intros cell Apart;transitivity(memory pre cell).
- eapply(YbdF pre fin tab ns ord(2*cap)ni nl n p ret cell Range(or_introl Apart)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Tp Read(YaS _ _ _));[apply Yat;[discriminate|exact L]|apply Yat;[discriminate|exact N]|apply Yat;[discriminate|exact P]|exact Tail].
- exact(Frame cell Apart).
Qed.
Theorem YbwH {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next n p d value ret:fresh_layout s tab keys nodes order pos size stride cap next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->2<=cap ->w2n next=cap ->w2n pos<cap ->w2n n<=cap ->w2n p<=cap ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "n")n ->Ya s(strlit "p")p ->evaluate(YjD,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros(Lay&Head)Hp Low Lim Min Room Pos BN BP M T Bit V N P Run.
change YjD with(DecCall(strlit "nl")One(strlit "htab_new_leaf")[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]Ypc)in Run.
destruct(Ybd _ _ _ _ _ _ _ _ Run)as(vs&pc&ls&sh&id&z&fin&Args&Look&Call&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite T,V in Args;destruct(FLOOKUP(locals s)(strlit "key"));[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "htab_new_leaf")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_new_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(Y7P entry z tab next size stride keys nodes order pos cap value id M eq_refl eq_refl Head ltac:(lia)Pos Lay Call)as(-> &Globals&Next&Layout).
lazymatch type of Tail with evaluate(_,?st)=_=>set(pre:=st)in*end.
pose proof Lay as((_&_&OR) &_);change(w2n Yy)with 2952790016 in OR.
assert(BI:w2n(next+n2w 1)%w=cap+1)by(rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia).
intros cell Apart;transitivity(memory pre cell).
- assert(Heap:Yn pre heap)by(change(Yn z heap);unfold Yn;rewrite Globals;exact Hp).
exact(YbwG pre fin tab heap keys nodes order(pos+n2w 1)%w size stride cap(next+n2w 1)%w next n p d ret(conj Layout Next)Heap Low Lim Min ltac:(lia)ltac:(lia)BN BP(YI _ _ _ _ Call M)ltac:(apply Yat;[discriminate|exact T])ltac:(apply Yat;[discriminate|exact Bit]) (YaS _ _ _)ltac:(apply Yat;[discriminate|exact N])ltac:(apply Yat;[discriminate|exact P])Tail cell Apart).
- exact(YbdA entry z tab next size stride keys nodes order pos cap value _ M eq_refl eq_refl Head ltac:(lia)Pos Lay Call cell(or_introl Apart)).
Qed.
End QaG6.
Module QaG7.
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
Import QT QU QN QQ Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad QN QT Qt2 Qa7 Qap Qbe QgI QeE QAI QdH.
Import Q6R QlW QdQ.
Import alignment.
Import Parameters.
Import QaBk Q8B QnW QaBh QBn Qab QaBo QnD QFG QaCg QaG4 QaG6.
Theorem YbwI {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret:let ni:=(next+n2w 1)%w in let count:=(pos+n2w 1)%w in let bits:=(n2w size*n2w 8)%w in let stored:=fun i=>slot_address keys i stride in YdN s tab keys nodes order pos size stride cap ->YE5 s tab nodes order root(n2w size)pos cap live tag ->Ydd s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->YBZ tab order cap key size ->w2n key+size<=dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->Ya s(strlit "d")d ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->w2n d<w2n bits ->tag leaf=bits ->YNi s nodes live tag stored bits ->YSk s nodes live tag stored bits ->Ydj s key d=Some side ->Ydj s(stored leaf)d=Some(negb side) -> (forall q,w2n q<w2n d ->Ydj s key q=Ydj s(stored leaf)q) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(YE7 YjD,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros ni count bits stored Lay Index Head Nonzero Room Pos Min Hp Low Lim Above SR Before M T D V Key Cut Leaf Parts Prefix Query Opp Earlier Path Run.
pose proof Index as((Lo&NR&OR) &_&_&_& [ND NV] &_& [RD RV] & (Tree&Top&_) &_).
pose proof Lay as(_&KL&KR&_&W&_);change(w2n Yy)with 2952790016 in OR.
assert(NZ:forall i,live i ->i<>n2w 0)by(intros i L Eq;specialize(Before i L);rewrite Eq in Before;change(0<0<w2n next)in Before;lia).
destruct(YbbE s t YjD nodes root bits live tag d key stored leaf ret NZ Tree Top D Cut Key Leaf Parts ltac:(rewrite Query,Opp;destruct side;discriminate)Path(YdB s tab 40 nodes T ND NV)(YdB s tab 56 root T RD RV)Run)as(u&fin& (i&p&I&L&P&Par&Strict&Located) &Fr&Loc&Tail&Final).
assert(Tu:Ya u(strlit "t")tab)by(unfold Ya;rewrite(Loc(strlit "t")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact T).
assert(Du:Ya u(strlit "d")d)by(unfold Ya;rewrite(Loc(strlit "d")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact D).
assert(Vu:FLOOKUP(locals u)(strlit "value")=Some(Val value))by(rewrite(Loc(strlit "value")eq_refl ltac:(discriminate)ltac:(discriminate)ltac:(discriminate));exact V).
assert(LayU:fresh_layout u tab keys nodes order pos size stride cap next).
{ change(fresh_layout(Yj u)tab keys nodes order pos size stride cap next);rewrite Fr;exact(conj Lay Head). }
assert(BN:w2n i<=cap)by(pose proof(Before i L);lia).
assert(BP:w2n p<=cap)by(destruct Par as[(-> &_)|(VP&_)];[apply N.le_0_l|pose proof(Before p VP);lia]).
intros cell Apart;change(memory(Yj t)cell=memory(Yj s)cell);rewrite<-Final,<-Fr.
assert(Hpu:Yn u heap)by(change(Yn(Yj u)heap);rewrite Fr;exact Hp).
assert(Mu:mapped u)by(change(mapped(Yj u));rewrite Fr;exact M).
destruct(N.lt_trichotomy(w2n next)cap)as[Free|[Edge|Full]].
- exact(YbdH u fin tab keys nodes order pos size stride cap next i p d value ret LayU ltac:(lia) (Pos ltac:(lia))BN BP Mu Tu Du Vu I P Tail cell(or_introl Apart)).
- exact(YbwH u fin tab heap keys nodes order pos size stride cap next i p d value ret LayU Hpu Low Lim Min Edge(Pos ltac:(lia))BN BP Mu Tu Du Vu I P Tail cell Apart).
- exact(YbwE u fin tab heap keys nodes order pos size stride cap next i p d value ret LayU Hpu Low Lim Min(conj Full Room)BN BP Mu Tu Du Vu I P Tail cell Apart).
Qed.
End QaG7.
Module Q5h.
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
Import QT QU QN Qax QQ Qjj Qhg.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import Qae QiF Qad Qa1 QN QT Qt2 Qa7 Qbg Qap Qbe QgI QeE Qe6 QaL QdH.
Import Q6R QdQ.
Import alignment.
Import Parameters.
Import Q8B QaBh QQl QnD QaCB QOC QQO Qab QaCG QaCH QVX QsX Qy1 Qe6 Q7T Qho QaCf QaG7.
Theorem YbwJ {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap root next live tag value key leaf ret:let stored:=fun i=>slot_address keys i stride in let bits:=(n2w size*n2w 8)%w in YdN s tab keys nodes order pos size stride cap ->Ywt s tab nodes order root size pos cap live tag stored ->Ydd s tab(n2w 0)next cap stride ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->YBZ tab order cap key size ->w2n key+size<=dimword 64 -> (forall i,live i ->0<w2n i<w2n next) ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->Ya s(strlit "klen")(n2w size) ->size=20 \/size=52 ->Ya s(strlit "leaf")leaf ->live leaf ->tag leaf=bits ->eval s Yps=Some(ValWord(stored leaf)) ->lookup_path(Yvz s nodes key tag)(fun j=>j=n2w 0 \/tag j=bits)root leaf ->evaluate(Yq4,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros stored bits Lay Routed Head Nonzero Room Pos Min Hp Low Lim Above SR Before M T V Key Len Width Leaf Live Tag A Path Run.
destruct(YbcB s t(stored leaf)key size ret M Key A Len Width Run)as[(f&w&fin&Ne&Up&Frame)|(f&g&d&fin&side&Small&Side&Opp&Earlier&New&Frame)].
- lazymatch type of Up with evaluate(_,?st)=_=>set(pre:=st)in Up end.
intros cell Apart;change(memory(Yj t)cell=memory s cell);rewrite Frame.
pose proof Lay as(Range&_&_&_&_&_&_&_&Ns&_).
apply(YbdE pre fin tab nodes order cap leaf value ret cell Range(or_introl Apart)ltac:(pose proof(Before leaf Live);lia)).
+apply(YdB pre tab 40 nodes);[unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T|exact(proj1 Ns)|exact(proj2 Ns)].
+unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Leaf.
+unfold pre;cbn[eval set_clock set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact V.
+exact Up.
- lazymatch type of New with evaluate(_,?st)=_=>set(pre:=st)in New end.
destruct Routed as(Index&Part&Prefix).
assert(Cut:w2n d<w2n bits)by(unfold bits;rewrite word_mul_n2w,w2n_n2w,N.mod_small;[exact Small|destruct Width as[->| ->];reflexivity]).
assert(Tu:Ya pre(strlit "t")tab)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(Ku:Ya pre(strlit "key")key)by(unfold pre,Ya;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact Key).
assert(Vu:FLOOKUP(locals pre)(strlit "value")=Some(Val value))by(unfold pre;cbn[set_clock set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact V).
assert(Du:Ya pre(strlit "d")d)by apply YaS.
intros cell Apart;change(memory(Yj t)cell=memory s cell);rewrite Frame.
exact(YbwI pre fin tab heap keys nodes order pos size stride cap root next d live tag value key side leaf ret Lay Index Head Nonzero Room Pos Min Hp Low Lim Above SR Before M Tu Du Vu Ku Cut Tag ltac:(rewrite word_mul_n2w;exact Part)ltac:(rewrite word_mul_n2w;exact Prefix)Side Opp Earlier Path New cell Apart).
Qed.
Theorem YbwK {F} (s t:state 64 F)tab heap keys nodes order pos size stride cap next value key ret:Yxu s tab keys nodes order size stride cap pos next ->0<w2n next ->w2n next<=cap+1 ->(w2n next<=cap ->w2n pos<cap) ->2<=cap ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->YBZ tab order cap key size ->w2n key+size<=dimword 64 ->mapped s ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "value")=Some(Val value) ->Ya s(strlit "key")key ->size=20 \/size=52 ->evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros((Lay&Head) &root&live&tag&Routed&Before)Nonzero Room Pos Min Hp Low Lim Above SR M T V K Width Run.
set(stored:=fun i=>slot_address keys i stride)in*.
pose proof Routed as((R&_&Len&_&Ns&_&Root& (Tree&Top&_) &_) &_).
pose proof Lay as(_&_&_&_&_&_&Str&Ks&_).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(len&last1&Read&R1& ->).
change(eval s(Ye9 0)=Some len)in Read;rewrite(YdB _ _ _ _ T(proj1 Len) (proj2 Len))in Read;injection Read as<-.
destruct(returned_decl _ _ _ _ _ _ _ R1)as(str&last2&ReadS&R2& ->).
assert(T1:Ya(set_var(strlit "klen")(ValWord(n2w size))s)(strlit "t")tab)by(apply Yat;[discriminate|exact T]).
change(eval(set_var(strlit "klen")(ValWord(n2w size))s)(Ye9 8)=Some str)in ReadS.
rewrite(YdB _ _ _ _ T1(proj1 Str)(proj2 Str))in ReadS;injection ReadS as<-.
lazymatch type of R2 with evaluate(_,?st)=_=>set(before:=st)in*end.
assert(Tb:Ya before(strlit "t")tab)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
destruct(Ybd _ _ _ _ _ _ _ _ R2)as(vs&b&ls&rt&val&z&u&A&L&Call&Tail& ->);clear Run R1 R2.
assert(Kb:Ya before(strlit "key")key)by(unfold before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact K).
cbn[extra.OPT_MMAP eval]in A;rewrite Tb,Kb in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_find_leaf")=Some([(strlit "t",One);(strlit "key",One)],(Yh guestFn_htab_find_leaf,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;change(code before)with(code s)in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as B LS RT;subst b ls rt.
lazymatch type of Call with evaluate(_,?st)=_=>set(entry:=st)in*end.
destruct(YbcI entry z tab(n2w size)nodes root live tag key val eq_refl eq_refl Len Ns Root Tree Top Call)as(leaf& -> &Valid&Path).
destruct(YbY2 entry z tab(n2w size)nodes root live tag _ eq_refl Len Ns Root Tree Top Call)as(other&Eq&_&Terminal);injection Eq as<-.
assert(NZ:leaf<>n2w 0)by(intro Eq;pose proof(Before leaf Valid)as B;rewrite Eq in B;change(0<0<w2n next)in B;lia).
destruct Terminal as[Zero|Tag];[contradiction|].
pose proof(Yzz entry z _(proj1 M)Call)as Frame.
destruct(returned_decl _ _ _ _ _ _ _ Tail)as(keyptr&last&KR&End& ->).
lazymatch type of KR with eval ?q _=_=>set(lookup_end:=q)in*end.
assert(Tl:Ya lookup_end(strlit "t")tab)by(unfold lookup_end,before,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;exact T).
assert(KSlot:Yan lookup_end tab 32 keys)by(change(Yan(Yj z)tab 32 keys);rewrite Frame;exact Ks).
change(eval lookup_end(Ye9 32)=Some keyptr)in KR;rewrite(YdB _ _ _ _ Tl(proj1 KSlot)(proj2 KSlot))in KR;injection KR as<-.
lazymatch type of End with evaluate(_,?st)=_=>set(st0:=st)in*end.
assert(F0:Yj st0=Yj s)by exact Frame.
assert(L:Ya st0(strlit "leaf")leaf)by(unfold st0,lookup_end,Ya;cbn[set_var set_locals locals];rewrite !FLOOKUP_UPDATE;reflexivity).
change(evaluate(Seq(If YmZ Yqr panLang.Skip)Yq4,st0)=(Some(panSem.Return ret),last))in End.
rewrite evaluate_eqn in End;cbn[evaluate_body]in End;rewrite fix_clock_evaluate,(evaluate_eqn(If _ _ _))in End;cbn[evaluate_body]in End.
assert(Z:eval st0 YmZ=Some(ValWord(n2w 0))).
{ cbn[YmZ eval];rewrite L;cbn[ValWord word_cmp];destruct(bool_decide(leaf=n2w 0))eqn:Q;[apply bool_decide_spec in Q;contradiction|reflexivity]. }
rewrite Z in End;change(negb(bool_decide((n2w 0:word 64)=n2w 0)))with false in End.
rewrite(evaluate_eqn panLang.Skip)in End;cbn[evaluate_body]in End.
assert(Adr:eval st0 Yps=Some(ValWord(stored leaf))).
{ unfold Yps,st0,lookup_end,before;cbn[eval extra.OPT_MMAP set_var set_locals locals];rewrite !FLOOKUP_UPDATE.
change(Some(ValWord(keys+(leaf*n2w stride+n2w 0))%w)=Some(ValWord(slot_address keys leaf stride))).
unfold slot_address,byte_offset;rewrite(proj1 WORD_ADD_0),<-(n2w_w2n leaf)at 1;rewrite word_mul_n2w;reflexivity. }
intros cell Apart;change(memory last cell=memory(Yj s)cell);rewrite<-F0.
apply(YbwJ st0 last tab heap keys nodes order pos size stride cap root next live tag value key leaf ret).
- change(YdN(Yj st0)tab keys nodes order pos size stride cap);rewrite F0;exact Lay.
- exact(YbcH s st0 _ _ _ _ _ _ _ _ _ _ F0 Routed).
- change(Ydd(Yj st0)tab(n2w 0)next cap stride);rewrite F0;exact Head.
- exact Nonzero.
- exact Room.
- exact Pos.
- exact Min.
- change(Yn(Yj st0)heap);rewrite F0;exact Hp.
- exact Low.
- exact Lim.
- exact Above.
- exact SR.
- exact Before.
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
- change(lookup_path(Yvz(Yj st0)nodes key tag)(fun j=>j=n2w 0 \/tag j=(n2w size*n2w 8)%w)root leaf);rewrite F0;exact Path.
- exact End.
- exact Apart.
Qed.
End Q5h.
Module QaG8.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhC Qdd QuI Qwe QAG QCT QaA QJ QU.
Open Scope N_scope.
Definition YbwL:=indexed_address(strlit "al_addrs")Ywy 8.
Example address_key_syntax:access_key=panLang.Load One YbwL.
Proof. reflexivity. Qed.
Lemma YbwM {F} (s t:state 64 F):evaluate(Y89 access_key,s)=(None,t) ->exists array index key,Ya s(strlit "al_addrs")array/\Ya s Ywy index/\ memory s(Yg1 array index 8)=panSem.Word key/\ eval s access_key=Some(ValWord key).
Proof.
intro E;destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&_).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "aa");access_key;Const(n2w 1)]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;destruct(eval s(Var Local(strlit "aa")))in Args;[|discriminate].
destruct(eval s access_key)as[loaded|]eqn:Read in Args;[|discriminate].
rewrite address_key_syntax in Read;destruct(YgT _ _ _ Read)as(key& ->).
destruct(Yb5n _ _ _ Read)as(p&A&D&Cell).
destruct(Ya7G s(strlit "al_addrs")Ywy 8 _ A)as(array&index&B&I&Eq).
injection Eq as ->;exists array,index,key;split;[exact B|split;[exact I|split;[exact Cell|exact Read]]].
Qed.
End QaG8.
Module Q88.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QaA QiP Qae.
Import alignment.
Import Qhg.
Local Opaque Yi guestAst evaluate.
Import Qwe Qf0 QAG QCT Q5h QaG8 QhC.
Lemma YbwN {F}(s t:state 64 F)tab cap keys nodes order pos next key heap:mapped s ->Ya s(strlit "aa")tab ->Yber s tab cap keys nodes order pos next ->Yn s heap ->w2n tab+88<=w2n heap ->w2n heap<=w2n Yy ->eval s access_key=Some(ValWord key) ->w2n key+27<=w2n tab ->evaluate(Y89 access_key,s)=(None,t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Aa(Ready&Back&Min&Bound&Count&Occupancy&half&Even)Hp Floor Lim K KeyLow E.
assert(Sep:YBZ tab order cap key 20)by(right;lia).
assert(Fit:w2n key+20<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[loc "aa";access_key;Const(n2w 1)]=Some vs)in Args;cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa,K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[|discriminate Look];injection Look as BP LS RT;subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
exact(YbwK en mid tab heap keys nodes order pos 20 24 cap next(panSem.Word(n2w 1))key ret Ready ltac:(lia)ltac:(lia)ltac:(lia)Min Hp Floor Lim Sep Fit M eq_refl eq_refl eq_refl(or_introl eq_refl)Body).
Qed.
Definition YQo {F}(s:state 64 F)(tab array:word 64) (count:N):=forall j,j<count ->let slot:=Yg1 array(n2w j)8 in w2n slot+8<=w2n tab/\exists key,memory s slot=panSem.Word key/\w2n key+27<=w2n tab.
Lemma YbwO {F}(s t:state 64 F)tab array count:YQo s tab array count -> (forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell) ->YQo t tab array count.
Proof.
intros Before Keep j J;destruct(Before j J)as(Low&key&Value&Range).
split;[exact Low|exists key;rewrite Keep by exact Low;auto].
Qed.
Lemma YbwP {F}(s t:state 64 F)tab array count j:Ya s(strlit "al_addrs")array ->Ya s Ywy(n2w j) ->YQo s tab array count ->j<count ->evaluate(Y89 access_key,s)=(None,t) ->exists key,eval s access_key=Some(ValWord key) /\w2n key+27<=w2n tab.
Proof.
intros A I Bound J Run;destruct(YbwM s t Run)as(a&i&k&Ap&Ip&Mem&K).
unfold Ya in Ap,Ip,A,I;rewrite A in Ap;injection Ap as<-;rewrite I in Ip;injection Ip as<-.
destruct(Bound j J)as(_&key&Value&Low);rewrite Mem in Value;injection Value as<-;exists k;exact(conj K Low).
Qed.
End Q88.
Module QaG9.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qwe Qf0 QCT Q88.
Definition YbwQ {F} root(start:state 64 F) (tab:word 64):=forall s,reached root start(Y89 access_key)s ->exists heap,Yn s heap/\w2n tab+88<=w2n heap/\ w2n heap<=w2n Yy/\aligned 3 heap.
Definition YbwR {F}(s:state 64 F)tab:=exists array n,Ya s(strlit "al_addrs")array/\Ya s(strlit "nal")n/\ YQo s tab array(w2n(n+n2w 1)%w).
End QaG9.
Module QaGA.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN QU.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qmo QG QcW Qlc QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qav QY Qae QAG QQm QkG Qe3 QCT Qwe.
Import alignment.
Definition YbwS p:=address_mark p||Ybet p.
Example access_writers_exclusion:forallb(YaD YbwS writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example access_init_exclusion:forallb(YaD YbwS Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem YbwT {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->YbwS p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR YbwS Ykd access_init_exclusion YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel YbwS access_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
Theorem YbwU {F}(start s t:state 64 F)heap:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start QAG.YTK s ->reached QAG.YTK s(Y89 access_key)t ->Yn t heap ->aligned 3 heap.
Proof.
intros M Base At Visit Hp;destruct(YbwT start t(Y89 access_key)M Base eq_refl(reached_trans _ _ _ _ _ _ At Visit))as(p&Ptr&_&_&A).
unfold Yn in Hp;rewrite Hp in Ptr;injection Ptr as<-;exact A.
Qed.
Import QaX QbN QxU Qac QQC QkG QU.
Theorem YbwV {F}(start s:state 64 F)tab:mapped start ->base_addr start=n2w sourceBase ->reached QG.entry_call start YTK s ->Ya s(strlit "aa")tab ->sourceBase<=w2n tab.
Proof.
intros M Base Site Aa;destruct access_entry_checks as(Route&Slot).
destruct(YeX _ _ _ _ start s Route(proj1 M)Site)as(u&Before&Steps).
pose proof(path_mapped _ _ _ _ M Before)as Mu;pose proof(proj1 Mu)as C.
destruct(YbwT start u YbdX M Base eq_refl Before)as(hp&Hp&Low&Fit&Al).
rewrite(proj2 address_constructor_syntax)in Steps;destruct Steps as(q&v& [= <-] &Edge&Rest).
destruct(Ymq _ _ _ _ _ _ _ _ u v Route C Edge)as(pc&ls&rt&val&z& (vs&A&L&Tick) &B& ->).
cbn[extra.OPT_MMAP eval]in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[|discriminate L].
injection L as BP LS RT;subst pc ls rt.
lazymatch type of B with evaluate(_,?st)=_=>set(en:=st)in B end.
destruct(YaaC en z hp(n2w 20)(n2w 64)val C Hp Fit eq_refl eq_refl ltac:(vm_compute;reflexivity)B)as(-> &_).
lazymatch type of Rest with follows_route _ _ ?st _ _=>set(installed:=st)in*end.
assert(Ci:code installed=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C)).
change(follows_route Ybew Ybes installed YTK s)in Rest.
pose proof(YnB Ybew Ybev Ybes YTK(strlit "aa")installed s(proj2 Route)Slot Ci Rest)as Eq.
unfold Ya in Aa;rewrite Aa in Eq;change(Some(ValWord tab)=Some(ValWord hp))in Eq;injection Eq as<-.
exact Low.
Qed.
End QaGA.
Module Q9G.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhC Qdd QZ QaK QAG QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q88 Qaa Qa7.
Definition YbwW:=Op asm.Add[Var Local(strlit "al_addrs");Panop Mul[increment Ywy(n2w 1);panLang.Const(n2w 8)]] :exp 64.
Definition YbwX:=panLang.Store YbwW(panLang.Load One(increment(strlit "acc")(n2w 0))).
Definition YbwY:prog 64:=panLang.Store(Var Local(strlit "al_addrs")) (panLang.Load One(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])).
Import Qak Qdh.
Definition YXl:prog 64:=match find_binding(strlit "al_addrs")Yae with|Some(DecCall _ _ _ _(Seq _(Dec _ _ _(Dec _ _ _(Seq loop _)))))=>loop|_=>panLang.Skip end.
Lemma YbwZ array j:w2n array+j*8<dimword 64 ->w2n(Yg1 array(n2w j)8)=w2n array+j*8.
Proof. intro Small;unfold Yg1;rewrite word_mul_n2w;apply Yq;exact Small. Qed.
Lemma Ybwa {F}(s t:state 64 F)tab array j key:YQo s tab array j ->w2n array+(j+1)*8<=w2n tab ->w2n key+27<=w2n tab ->memory t(Yg1 array(n2w j)8)=panSem.Word key -> (forall cell,cell<>Yg1 array(n2w j)8 ->memory t cell=memory s cell) ->YQo t tab array(j+1).
Proof.
intros B End Low W Keep i I;pose proof(w2n_lt tab)as Fit;pose proof(YbwZ array j ltac:(lia))as Last.
destruct(N.eq_dec i j)as[->|Ne].
- split;[lia|exists key;auto].
- destruct(B i ltac:(lia))as(R&k&V&K);split;[exact R|exists k;split;[|exact K]].
rewrite Keep;[exact V|intro Eq;pose proof(YbwZ array i ltac:(lia))as Earlier;rewrite Eq in Earlier;lia].
Qed.
Lemma copy_address_value {F}(s t:state 64 F)a e dst src w:eval s a=Some(ValWord dst) ->eval s e=Some(ValWord src) ->memory s src=panSem.Word w ->evaluate(panLang.Store a(panLang.Load One e),s)=(None,t) ->memory t dst=panSem.Word w/\forall cell,cell<>dst ->memory t cell=memory s cell.
Proof.
intros A S Mem Run;pose proof Run as R;rewrite evaluate_eqn in R;cbn[evaluate_body]in R;rewrite A in R.
destruct(eval s(panLang.Load One e))as[v|]eqn:L in R;[|discriminate].
destruct(YgT s e v L)as(k& ->);pose proof(YlY s e src k S L)as Cell;rewrite Mem in Cell;injection Cell as<-.
exact(proj2(YbT s t a _ dst w A L Run)).
Qed.
Lemma Ybwb {F}(s t:state 64 F)tab array be key:Ya s(strlit "al_addrs")array ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n array+8<=w2n tab ->w2n key+27<=w2n tab ->evaluate(YbwY,s)=(None,t) ->YQo t tab array 1.
Proof.
intros A Be Cell Room Low Run.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w)).
{ cbn[eval extra.OPT_MMAP];rewrite Be;reflexivity. }
destruct(copy_address_value s t(Var Local(strlit "al_addrs"))_ array _ key A Ptr Cell Run)as(W&Frame).
assert(Z:Yg1 array(n2w 0)8=array)by(unfold Yg1;rewrite word_mul_n2w;apply(proj1 WORD_ADD_0)).
apply(Ybwa s t tab array 0 key);[intros j J;lia|lia|exact Low|rewrite Z;exact W|rewrite Z;exact Frame].
Qed.
Lemma Ybwc {F}(s t:state 64 F)tab array j record key:Ya s(strlit "al_addrs")array ->Ya s Ywy(n2w j) ->Ya s(strlit "acc")record ->memory s record=panSem.Word key ->w2n array+(j+2)*8<=w2n tab ->w2n key+27<=w2n tab ->YQo s tab array(j+1) ->evaluate(YbwX,s)=(None,t) ->YQo t tab array(j+2).
Proof.
intros A I Rec Cell Room Low Old Run.
assert(Dst:eval s YbwW=Some(ValWord(Yg1 array(n2w(j+1))8))).
{ cbn[YbwW eval extra.OPT_MMAP];rewrite A,(Ybj s _ _ _ I).
unfold Yg1;rewrite word_add_n2w;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybj s _ _(n2w 0)Rec)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value s t _ _ _ record key Dst Src Cell Run)as(W&Keep).
replace(j+2)with((j+1)+1)by lia;apply(Ybwa s t tab array(j+1)key Old ltac:(lia)Low W Keep).
Qed.
End Q9G.
Module QaGB.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX QZ Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy QiP.
Import alignment.
Import QxU.
Local Opaque Yi guestAst evaluate.
Import Qwe Qf0 QAG Q8f Q88 QkG QaG9 Q9G.
Lemma Ybwd {F}(s t:state 64 F)m tab base cell:mapped s ->Ybdb s m ->Ya s(strlit "aa")tab ->FLOOKUP(globals s)YFI=Some(ValWord base) ->w2n base+367<=w2n tab ->follows_route Ybek Y8T s YTK t ->40<=w2n cell<=w2n m ->memory t cell=memory s cell.
Proof.
intros M Init Aa Ptr Room Path Bounds;destruct Init as(a&keys&ns&ord&A&Low&Ready).
unfold Ya in A;rewrite Aa in A;injection A as<-.
set(p:=n2w(w2n cell-40):word 64).
assert(P:w2n p=w2n cell-40)by(unfold p;rewrite w2n_n2w;apply N.mod_small;pose proof(w2n_lt cell);lia).
assert(Ip:Ybdb s p)by(exists tab,keys,ns,ord;split;[exact Aa|split;[lia|exact Ready]]).
pose proof(Ybem s t p base tab M Ip Aa Ptr Room Path)as H.
assert(E:(p+n2w 40)%w=cell).
{ unfold p;rewrite word_add_n2w;replace(w2n cell-40+40)with(w2n cell)by lia;apply n2w_w2n. }
unfold Yl in H;rewrite E in H;exact H.
Qed.
Definition Ybwe {F}(s:state 64 F)(tab m:word 64):=exists array n,Ya s(strlit "al_addrs")array/\Ya s(strlit "nal")n/\ 40<=w2n array/\w2n array+w2n(n+n2w 1)%w*8<=w2n m/\YQo s tab array(w2n(n+n2w 1)%w).
Lemma Ybwf:unique_route Ybek Ybev Y8T YTK.
Proof. exact(proj2(proj2(proj2(proj1 access_entry_checks)))). Qed.
Lemma Ybwg {F}(s t:state 64 F)tab m base:mapped s ->Ybdb s m ->Ya s(strlit "aa")tab ->FLOOKUP(globals s)YFI=Some(ValWord base) ->w2n base+367<=w2n tab ->follows_route Ybek Y8T s YTK t ->Ybwe s tab m ->YbwR t tab.
Proof.
intros M Init Aa Ptr Room Path(array&n&A&Nl&Low&End&Old).
exists array,n;split;[unfold Ya;rewrite(YnB _ _ _ _(strlit "al_addrs")s t Ybwf eq_refl(proj1 M)Path);exact A|split].
- unfold Ya;rewrite(YnB _ _ _ _(strlit "nal")s t Ybwf eq_refl(proj1 M)Path);exact Nl.
- intros j J;destruct(Old j J)as(Geo&k&Cell&Fit);split;[exact Geo|exists k;split;[|exact Fit]].
rewrite(Ybwd s t m tab base _ M Init Aa Ptr Room Path);[exact Cell|rewrite YbwZ by(pose proof(w2n_lt m);lia);lia].
Qed.
End QaGB.
Module QaGC.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM QaX QaN Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy Qbg QaA Qdr Qh1 Qv1 QFG QiP Qae.
Import alignment.
Import QaEj QxU.
Local Opaque Yi guestAst evaluate.
Lemma Ybwh {F}(s t:state 64 F)tab keys nodes order:mapped s ->Ya s(strlit "aa")tab ->fresh_layout s tab keys nodes order(n2w 0)20 24 64(n2w 1) ->YeB s tab ->evaluate(warm_sender,s)=(None,t) ->forall cell,w2n cell+8<=w2n tab ->memory t cell=memory s cell.
Proof.
intros M Aa(Lay&H)Empty Run cell Low;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&rt&ret&mid&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval loc]in Args;rewrite Aa in Args;destruct(FLOOKUP(locals s)(strlit "sender"));[injection Args as<-|discriminate].
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look.
rewrite(proj1 M)in Look.
rewrite Fn in Look.
destruct(_&&_)%bool in Look;[|discriminate Look].
injection Look as BP LS RT.
subst pc ls rt.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in Body end.
apply(YbdC en mid tab(n2w 1)20 24 keys nodes order(n2w 0)64 _ ret M eq_refl eq_refl Empty H ltac:(change(1<=64);lia)ltac:(change(0<64);lia)Lay Body).
left;exact Low.
Qed.
Lemma Ybwi {F}(s last:state 64 F)tab:mapped s ->Yn s tab ->sourceBase<=w2n tab ->w2n tab<=w2n Yy ->aligned 3 tab ->follows_route[binding_tail;seq_second;seq_second]YbdX s Y8T last ->Ya last(strlit "aa")tab/\forall cell,w2n cell+8<=w2n tab ->memory last cell=memory s cell.
Proof.
intros M Hp Base Lim Al Path;apply aligned_iff in Al;change(w2n tab mod 8=0)in Al.
rewrite(proj2 address_constructor_syntax)in Path;destruct Path as(q&v& [= <-] &Edge&Rest).
destruct(Ymq _ _ _ _ _ _ _ _ s v(proj2 sender_path_checked) (proj1 M)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
cbn[extra.OPT_MMAP eval]in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "htab_new")=Some([(strlit "key_len",One);(strlit "cap",One)],(Yh guestFn_htab_new,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as BP LS RT;subst pc ls rt|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
pose proof(Ybo2 entry z tab val M Hp Lim Body)as Keep.
destruct(YbXC entry z tab 20 24 64 val M Hp Base Lim Al eq_refl eq_refl ltac:(lia)ltac:(reflexivity)ltac:(vm_compute;reflexivity)ltac:(lia)ltac:(reflexivity)Body)as(-> &keys&nodes&order&Lay&H&Empty).
destruct Rest as(q&x& [= <-] &Skip&q2&y& [= <-] &Call&_& ->).
inversion Skip;subst;match goal with E:evaluate(panLang.Skip,_)=(None,_) |- _=>rewrite evaluate_eqn in E;injection E as<- end.
inversion Call;subst.
lazymatch goal with E:evaluate(warm_sender,?st)=(None,?t) |- _=>pose proof(Ybwh st t tab keys nodes order(YI _ _ _ _ Body M) (YaS _ _ _) (conj Lay H)Empty E)as End;split;[unfold Ya;rewrite(QaN.Ybg(strlit "aa")warm_sender eq_refl st t _ E Logic.I);apply YaS|intros cell Low;exact(eq_trans(End cell Low)(Keep cell Low))]end.
Qed.
End QaGC.
Module QaGD.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM Qa5 QaX Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QdV Qg2 QtU QbN Qpy QiP Qae.
Import alignment.
Import QxU.
Local Opaque Yi guestAst evaluate.
Import Qf0 QZc QaGA QaGB QaGC Q9G Qac.
Definition Ybwj {F}(start:state 64 F):=forall u m tab,reached QG.entry_call start YaeL u ->Ya u(strlit "m")m ->Yn u tab ->w2n m+176<=w2n tab ->Ybwe u tab m.
Theorem Ybwk {F}(start last:state 64 F)m tab:mapped start ->base_addr start=n2w sourceBase ->Ybwj start ->reached QG.entry_call start Y8T last ->Ybdb last m ->Ya last(strlit "m")m ->Ya last(strlit "aa")tab ->Ybwe last tab m.
Proof.
intros M Base Inputs At(a&keys&ns&ord&A&Low&Rest)Msg Aa.
unfold Ya in A;rewrite Aa in A;injection A as<-.
destruct(YeX _ _ _ _ _ _ sender_path_checked(proj1 M)At)as(u&Site&Path).
pose proof(path_mapped _ _ _ _ M Site)as Mu.
assert(MsgU:Ya u(strlit "m")m)by(unfold Ya;rewrite<-(YnB _ _ _ _ _ u last sender_path_checked sender_keeps_message(proj1 Mu)Path);exact Msg).
pose proof Path as Steps;rewrite(proj1 address_constructor_syntax)in Steps,Site;destruct Steps as(q&v& [= <-] &Edge&Tail).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Bind.
destruct(YbwT start v YbdX M Base eq_refl Bind)as(hp&Hp&L&H&Al).
inversion Edge;subst;lazymatch goal with E:evaluate(YbdY,u)=(None,v) |- _=>pose proof E as Put end.
destruct(Ybwi v last hp(YI _ _ _ _ Put Mu)Hp L H Al Tail)as(Known&Frame).
unfold Ya in Known;rewrite Aa in Known;injection Known as<-.
destruct(Ybr _ _ _ _ Put)as(Loc&Gl).
assert(Hu:Yn u tab)by(unfold Yn in*;rewrite Gl in Hp;exact Hp).
rewrite<-(proj1 address_constructor_syntax)in Site.
destruct(Inputs u m tab Site MsgU Hu Low)as(array&n&Ar&Nl&Min&End&Rows).
exists array,n;split;[unfold Ya;rewrite(YnB _ _ _ _(strlit "al_addrs")u last sender_path_checked eq_refl(proj1 Mu)Path);exact Ar|split].
- unfold Ya;rewrite(YnB _ _ _ _(strlit "nal")u last sender_path_checked eq_refl(proj1 Mu)Path);exact Nl.
- split;[exact Min|split;[exact End|]];intros j J;destruct(Rows j J)as(Geo&k&Cell&Fit).
split;[exact Geo|exists k;split;[|exact Fit]];rewrite Frame by exact Geo.
rewrite<-Cell;eapply(YtE u v _ _(m+n2w 56)%w(w2n m+56)Mu(Ybj _ _ _ _ MsgU)); [rewrite Yq by(pose proof(w2n_lt tab);lia);lia|exact Put|rewrite YbwZ by(pose proof(w2n_lt m);lia);lia].
Qed.
End QaGD.
Module QAU.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import Qlg QeM Qae Qa9z QdS Qad.
Local Opaque evaluate Yi.
Theorem Ybwl {F}(s t:state 64 F)ret:code s=Yi ->evaluate(Yh guestFn_msg_new,s)=(Some(panSem.Return ret),t) ->exists m,Yn s m/\ret=ValWord m/\ (w2n m+176<=dimword 64 ->forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell).
Proof.
intros C E;destruct(Ybd _ _ _ _ _ _ _ _ E)as(vs&pc&ls&rt&val&u&last&A&L&B&Body& ->).
injection A as<-;unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as BP LS RT;subst pc ls rt|discriminate].
lazymatch type of B with evaluate(_,?st)=_=>destruct(Yd8 st u(n2w 176)val C eq_refl B)as(m&Hp&Space&Lim& -> &Mem&G)end.
lazymatch type of Body with evaluate(_,?st)=_=>set(entry:=st)in Body end.
assert(M:Ya entry(strlit "m")m)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YrT _ _ _ _ _ _ Body)as(args&p&ls2&rt2&val&z&A&L2&Clear&End).
cbn[extra.OPT_MMAP eval]in A;rewrite M in A;injection A as<-.
pose proof(Yvs _ _ _ _ End)as V;change(FLOOKUP(locals entry)(strlit "m")=Some ret)in V;rewrite M in V;injection V as<-.
apply YOg in End;subst last;exists m;split;[exact Hp|split;[reflexivity|]].
assert(Ce:code entry=Yi)by exact(eq_trans(evaluate_code_invariant _ _ _ _ B)C).
unfold lookup_code in L2;rewrite Ce,Y0m in L2;destruct(_&&_)%bool in L2;[injection L2 as BP LS RT;subst p ls2 rt2|discriminate L2].
intros Room cell Low;lazymatch type of Clear with evaluate(_,?st)=_=>pose proof(YbSc st z m 176 _ eq_refl eq_refl ltac:(reflexivity)Room Clear)as Keep end.
change(memory z cell=memory s cell);rewrite Keep by(left;exact Low);change(memory u cell=memory s cell);rewrite Mem;reflexivity.
Qed.
End QAU.
Module QaGE.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import QaO QdV Qg2 QtU QaCp QaZ.
Fixpoint message_field_writes(p:prog 64):bool:=match p with|Seq a b=>message_field_writes a&&message_field_writes b|panLang.Skip=>true|Store(Op asm.Add[Var Local key;Const off])_=>bool_decide(key=strlit "m") && (w2n off<? 176) |_=>false end.
Lemma Ybwm {F} p:message_field_writes p=true ->forall(s t:state 64 F)m,mapped s ->Ya s(strlit "m")m ->w2n m+176<=dimword 64 ->evaluate(p,s)=(None,t) ->locals t=locals s/\globals t=globals s/\ forall cell,w2n cell+8<=w2n m ->memory t cell=memory s cell.
Proof.
induction p;try discriminate.
- intros _ s t msg M T Fit E;rewrite evaluate_eqn in E;injection E as<-;auto.
- destruct e;try discriminate.
destruct l as[|x[|y[|bad rest]]];try discriminate;destruct b;try discriminate;destruct x;try discriminate;destruct v;try discriminate;destruct y;try discriminate.
cbn[message_field_writes];intros Check s t msg M T Fit E;apply Bool.andb_true_iff in Check as[K Bound].
apply bool_decide_spec in K;subst;apply N.ltb_lt in Bound.
destruct(Ybr _ _ _ _ E)as(Loc&Gl);split;[exact Loc|split;[exact Gl|]].
intros cell Low;match type of E with evaluate(Store(Op _[_;Const ?off])_,_)=_=>rewrite<-(n2w_w2n off)in E;eapply(YtE s t _ _(msg+n2w(w2n off))%w(w2n msg)M(Ybj _ _ _ _ T)); [rewrite Yq by lia;lia|exact E|lia]end.
- cbn[message_field_writes];intros Check s t msg M T Fit Run;apply Bool.andb_true_iff in Check as[A B].
destruct(Ya5 _ _ _ _ Run)as(u&First&Second);destruct(IHp1 A s u msg M T Fit First)as(L&G&Prefix).
assert(Tu:Ya u(strlit "m")msg)by(unfold Ya;rewrite L;exact T).
destruct(IHp2 B u t msg(YI _ _ _ _ First M)Tu Fit Second)as(Lt&Gt&Tail).
split;[congruence|split;[congruence|intros cell Low;exact(eq_trans(Tail cell Low)(Prefix cell Low))]].
Qed.
Example installed_message_fields:message_field_writes Ybei=true.
Proof. reflexivity. Qed.
End QaGE.
Module Q4w.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhC QZ QAG QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q88 Qa7 Q9G QaC QaZ QbC QeL Qbg QaM Qdo.
Import panProps.
Definition Ybwn:=Op asm.Add[panLang.Load One(increment(strlit "tx")(n2w 208));Panop Mul[Var Local Ywy;panLang.Const(n2w 24)]]:exp 64.
Definition YKY:=match YXl with While _ row=>row|_=>panLang.Skip end.
Definition Ybwo:=panLang.Assign Local(strlit "nkeys")(Op asm.Add[Var Local(strlit "nkeys");panLang.Load One(increment(strlit "acc")(n2w 16))]):prog 64.
Example address_row_code:YKY=Dec(strlit "acc")One Ybwn(Seq YbwX(Seq Ybwo Ybdh)).
Proof. reflexivity. Qed.
Definition YVx {F}(s:state 64 F)(tx records array tab:word 64)(count:N):=memory s(tx+n2w 208)%w=panSem.Word records/\ w2n(tx+n2w 208)%w+8<=w2n array/\ forall j,j<count ->let row:=Yg1 records(n2w j)24 in w2n row+8<=w2n array/\exists k,memory s row=panSem.Word k/\w2n k+27<=w2n tab.
Lemma Ybwp {F}(s t:state 64 F)tx records array tab n:YVx s tx records array tab n -> (forall a,w2n a+8<=w2n array ->memory t a=memory s a) ->YVx t tx records array tab n.
Proof.
intros(V&Low&Rows)Keep;split;[rewrite Keep by exact Low;exact V|split;[exact Low|]].
intros j J;destruct(Rows j J)as(B&k&K&L);split;[exact B|exists k;rewrite Keep by exact B;auto].
Qed.
Lemma Ybwq {F}(s:state 64 F)tx records j v:Ya s(strlit "tx")tx ->Ya s Ywy(n2w j) ->memory s(tx+n2w 208)%w=panSem.Word records ->eval s Ybwn=Some v ->v=ValWord(Yg1 records(n2w j)24).
Proof.
intros T I Cell V;destruct(YB5 s _ _ _ V)as(p&q&L&Scale& ->).
pose proof(YlY _ _ _ _(Ybj s _ _ _ T)L)as W;rewrite Cell in W;injection W as<-.
cbn[eval extra.OPT_MMAP]in Scale;rewrite I in Scale;change(Some(ValWord(n2w j*n2w 24)%w)=Some(ValWord q))in Scale;injection Scale as<-;reflexivity.
Qed.
Theorem Ybwr {F}(s t:state 64 F)tx records array tab n j:Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s Ywy(n2w j) ->YVx s tx records array tab n ->YQo s tab array(j+1) ->j<n ->w2n array+(n+1)*8<=w2n tab ->evaluate(YKY,s)=(None,t) ->YVx t tx records array tab n/\YQo t tab array(j+2) /\ Ya t Ywy(n2w(j+1)).
Proof.
intros T A I Rows Old J Room Run;pose proof Run as Orig;rewrite address_row_code in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(v&last&V&Body& ->).
destruct Rows as(C&Low&All);pose proof(Ybwq s tx records j v T I C V)as ->.
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
destruct(Ya5 _ _ _ _ Body)as(u&Put&Tail);destruct(Ya5 _ _ _ _ Tail)as(z&Bump&Next).
destruct(Yc5 _ _ _ _ Bump)as(w&_& ->);destruct(Yc5 _ _ _ _ Next)as(w2&_& ->).
pose proof(All j J)as(_&key&Cell&KeyLow).
assert(Ae:Ya en(strlit "al_addrs")array)by(apply Yat;[discriminate|exact A]).
assert(Ie:Ya en Ywy(n2w j))by(apply Yat;[discriminate|exact I]).
assert(Re:Ya en(strlit "acc")(Yg1 records(n2w j)24))by apply YaS.
pose proof(Ybwc en u tab array j _ key Ae Ie Re Cell ltac:(lia)KeyLow Old Put)as Extended.
assert(Dst:eval en YbwW=Some(ValWord(Yg1 array(n2w(j+1))8))).
{ cbn[YbwW eval extra.OPT_MMAP];rewrite Ae,(Ybj en _ _ _ Ie),word_add_n2w.
unfold Yg1;change(Some(ValWord(array+((n2w(j+1)*n2w 8)+n2w 0))%w)=Some(ValWord(array+n2w(j+1)*n2w 8)%w));rewrite(proj1 WORD_ADD_0);reflexivity. }
pose proof(Ybj en _ _(n2w 0)Re)as Src;rewrite(proj1 WORD_ADD_0)in Src.
destruct(copy_address_value en u _ _ _ _ _ Dst Src Cell Put)as(_&Frame).
assert(Below:forall a,w2n a+8<=w2n array ->memory u a=memory s a).
{ intros a L;apply Frame;intro Eq;rewrite Eq in L;rewrite YbwZ in L by(pose proof(w2n_lt tab);lia);lia. }
split;[exact(Ybwp s u tx records array tab n(conj C(conj Low All))Below)|split;[exact Extended|]].
pose proof(YhI Ywy YKY 1 eq_refl s _ I)as Update;rewrite Orig in Update;rewrite word_add_n2w in Update;exact Update.
Qed.
End Q4w.
Module Q3s.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QaN QAG QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q88 Qa7 Q9G QaM Qd0.
Import panProps.
Import Q4w QaN.
Definition Ybws:=Cmp asm.Less(Var Local Ywy)(Var Local(strlit "nal")):exp 64.
Lemma Ybwt {F}(s:state 64 F)j n:w2n(n2w j:word 64)=j ->w2n(n2w n:word 64)=n ->j<=n ->n<INT_MIN 64 ->Ya s Ywy(n2w j) ->Ya s(strlit "nal")(n2w n) ->eval s Ybws=Some(ValWord(if j<?n then n2w 1 else n2w 0)).
Proof.
intros J Nn Le Small I Nl;cbn[eval Ybws];rewrite I,Nl;cbn[ValWord word_cmp].
rewrite word_lt_Zs;unfold Zs;rewrite J,Nn;destruct(N.leb_spec(INT_MIN 64)j);[lia|];destruct(N.leb_spec(INT_MIN 64)n);[lia|].
destruct(Z.ltb_spec(Z.of_N j)(Z.of_N n)),(N.ltb_spec j n);try lia;reflexivity.
Qed.
Theorem Ybwu {F} tx records array tab n:forall j(s t:state 64 F),Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s Ywy(n2w j) ->Ya s(strlit "nal")(n2w n) ->j<=n ->w2n array+(n+1)*8<=w2n tab ->YVx s tx records array tab n ->YQo s tab array(j+1) ->evaluate(YXl,s)=(None,t) ->YQo t tab array(n+1).
Proof.
intros j s;remember(clock s)as fuel;revert j s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros j s ->t T A I Nl J Room Rows Old Run.
assert(Fit:w2n tab<18446744073709551616)by exact(w2n_lt tab).
assert(Small:n<INT_MIN 64)by(change(INT_MIN 64)with 9223372036854775808;lia).
assert(Cast:forall i,i<=n ->w2n(n2w i:word 64)=i)by(intros i Le;rewrite w2n_n2w;apply N.mod_small;change(dimword 64)with 18446744073709551616;lia).
change(evaluate(While Ybws YKY,s)=(None,t))in Run.
rewrite evaluate_eqn in Run;cbn[evaluate_body]in Run;rewrite(Ybwt s j n(Cast _ J)(Cast n ltac:(lia))J Small I Nl)in Run.
destruct(N.ltb_spec j n)as[Lt|Done]in Run.
2:{ cbn in Run;injection Run as<-;replace n with j by lia;exact Old. }
cbn[ValWord negb]in Run;change(bool_decide((n2w 1:word 64)=n2w 0))with false in Run;cbn[negb]in Run.
destruct(clock s=?0)eqn:Tick in Run;[discriminate|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
destruct(evaluate(YKY,dec_clock s))as[[r|]u]eqn:Row in Run.
{ pose proof(YfU YKY eq_refl _ _ _ Row)as Ex;destruct r;try discriminate;contradiction. }
destruct(Ybwr(dec_clock s)u tx records array tab n j T A I Rows Old Lt Room Row)as(Ru&Bu&Iu).
assert(Tu:Ya u(strlit "tx")tx)by(unfold Ya;rewrite(QaN.Ybg(strlit "tx")YKY eq_refl _ _ _ Row Logic.I);exact T).
assert(Au:Ya u(strlit "al_addrs")array)by(unfold Ya;rewrite(QaN.Ybg(strlit "al_addrs")YKY eq_refl _ _ _ Row Logic.I);exact A).
assert(Nu:Ya u(strlit "nal")(n2w n))by(unfold Ya;rewrite(QaN.Ybg(strlit "nal")YKY eq_refl _ _ _ Row Logic.I);exact Nl).
pose proof(evaluate_clock _ _ _ _ Row)as Dec;change(clock u<=clock s-1)in Dec.
apply(IH(clock u)ltac:(lia) (j+1)u eq_refl t Tu Au Iu Nu ltac:(lia)Room Ru);[replace(j+1+1)with(j+2)by lia;exact Bu|exact Run].
Qed.
End Q3s.
Module QaGF.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaQ QT QN QU.
Open Scope N_scope.
Import QaZ QaY QgI Qf0 QbC QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import Qa8R QKW QjB Qa8S.
Lemma Ybwv {F}(s:state 64 F)n i:Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->n<dimword 64 ->eval s(fst(fst Ya15))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0)).
Proof.
intros N I Fit;change(eval s(Cmp NotLower(local_arg "n")(increment(strlit "i")(n2w 136)))=Some(ValWord(if(i+136)mod dimword 64<=?n then n2w 1 else n2w 0))).
cbn[eval];rewrite(Ybj _ _ _ _ I),N,word_add_n2w;cbn[word_cmp ValWord];rewrite word_lo_w2n,!w2n_n2w,(N.mod_small n _ Fit).
destruct(N.ltb_spec n((i+136)mod dimword 64)),(N.leb_spec((i+136)mod dimword 64)n);try lia;reflexivity.
Qed.
Theorem Ybww {F} base n:forall(s t:state 64 F)i,code s=Yi ->Ya s(strlit "n")(n2w n) ->Ya s(strlit "i")(n2w i) ->Ya s(strlit "stp")base ->i<=n ->n<dimword 64 ->evaluate(Y3m,s)=(None,t) ->exists stop,Ya t(strlit "i")(n2w stop) /\stop<=n/\n-stop<136/\ (forall k,k<>strlit "i" ->FLOOKUP(locals t)k=FLOOKUP(locals s)k) /\ forall frame,YiR(cells frame)(keccak_lanes base) ->holds frame(memory s) ->holds frame(memory t).
Proof.
intro s;remember(clock s)as fuel;revert s Heqfuel;induction fuel as[fuel IH]using(well_founded_induction N.lt_wf_0).
intros s ->t i C Nw I B Le Fit E;unfold Y3m in E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
rewrite(Ybwv s n i Nw I Fit)in E;destruct(N.leb_spec((i+136)mod dimword 64)n)as[More|Done].
2:{ injection E as<-;exists i;split;[exact I|split;[exact Le|split;[|auto]]].
destruct(N.lt_ge_cases(i+136)(dimword 64));[rewrite N.mod_small in Done by lia;lia|lia]. }
change(negb(bool_decide(n2w 1=n2w 0:>word 64)))with true in E;cbn iota in E.
destruct(clock s=?0)eqn:Tick;[discriminate E|];rewrite fix_clock_evaluate in E;fold hash_step in E.
destruct(evaluate(hash_step,dec_clock s))as[[r|]u]eqn:Body.
{ pose proof(Ys8 hash_step eq_refl _ _ _ Body)as Flow;destruct r;contradiction||discriminate E. }
change(evaluate(Seq(discard "keccak_absorb_block"[local_arg "stp";YHL]) (Assign Local(strlit "i")(increment(strlit "i")(n2w 136))),dec_clock s)=(None,u))in Body.
destruct(Ya5 _ _ _ _ Body)as(v&Call&Next).
pose proof(Yil _ _ _ _ Call)as Lv.
assert(Iv:Ya v(strlit "i")(n2w i))by(unfold Ya;rewrite Lv;exact I).
pose proof(evaluate_clock _ _ _ _ Body)as Dec.
destruct(Yc5 _ _ _ _ Next)as(w&V& ->);rewrite(Ybj _ _ _ _ Iv),word_add_n2w in V;injection V as<-.
set(next:=set_var(strlit "i")(ValWord(n2w(i+136)))v)in*.
assert(Names:forall k,k<>strlit "i" ->FLOOKUP(locals next)k=FLOOKUP(locals s)k).
{ intros k D;unfold next;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE,Lv;destruct(decide _);congruence||reflexivity. }
assert(Inext:Ya next(strlit "i")(n2w(i+136)))by(unfold next,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
set(j:=(i+136)mod dimword 64).
assert(Cast:(n2w j:word 64)=n2w(i+136))by(unfold j;pose proof(n2w_w2n(n2w(i+136):word 64))as R;rewrite w2n_n2w in R;exact R).
rewrite<-Cast in Inext;apply N.eqb_neq in Tick;change(clock next<=clock s-1)in Dec.
destruct(IH(clock next)ltac:(lia)next eq_refl t j(eq_trans(evaluate_code_invariant _ _ _ _ Body)C)ltac:(unfold Ya;rewrite Names by discriminate;exact Nw)Inext ltac:(unfold Ya;rewrite Names by discriminate;exact B)More Fit E)as(k&Id&Bound&Small&Later&Keep).
exists k;split;[exact Id|split;[exact Bound|split;[exact Small|split]]].
- intros key Ne;rewrite(Later key Ne);apply Names;exact Ne.
- intros frame D Own;apply(Keep frame D);exact(YbIp(dec_clock s)v(local_arg "stp")YHL base C B Call frame D Own).
Qed.
End QaGF.
Module QaGG.
Import Base Classical.
Import words.
Import lemmas.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Ast.
Import QaQ QT QN QU.
Open Scope N_scope.
Import QaY QgI Qf0 Qa1 QaB QaM.
Import asm.
Import alist finite_map.
Import panProps.
Local Opaque evaluate.
Import QaA QjB Qr7 Qbe.
Import Qfe ProtectedGlobal Qa4.
Import alignment.
Import QgF Qa8T QN QwJ QaGF.
Lemma Ybwx {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "stp")st ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(Ya1E,s)=(Some(panSem.Return ret),t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C Pad St Out Nw Fit Al Rs Rp Ro E frame P Own.
destruct(returned_decl _ _ _ _ _ _ _ E)as(zero&last& [= <-] &Body& ->).
set(entry:=set_var(strlit "i")(ValWord(n2w 0))s)in*.
destruct(YdO Y3m Ya1B entry last ret(fun a b v R=>Ys8 Y3m eq_refl a b _ R)Body)as(u&Loop&Tail).
assert(S:Ya entry(strlit "stp")st)by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact St).
assert(Ns:Ya entry(strlit "n")(n2w n))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw).
assert(Z:Ya entry(strlit "i")(n2w 0))by(unfold entry,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Ybww st n entry u 0 C Ns Z S ltac:(lia)Fit Loop)as(stop&Idx&Le&Small&Other&W).
pose proof(YbU(strlit "keccak_pad")_(@YbM F _ 6)Y3m eq_refl entry u None C Loop)as Gu.
refine(YbJE u last st pad out n _ ret(eq_trans(evaluate_code_invariant _ _ _ _ Loop)C) (eq_trans Gu Pad)_ _ _ Idx Le ltac:(lia)Small Al Rs Rp Ro Tail frame P _).
- unfold Ya;rewrite Other by discriminate;exact S.
- unfold Ya;rewrite Other by discriminate;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Other by discriminate;exact Ns.
- exact(W frame(YbJ3 frame st Rs(proj1 P))Own).
Qed.
Theorem Ybwy {F} (s t:state 64 F)st pad out n ret:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "out")out ->Ya s(strlit "n")(n2w n) ->n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(hash_body,s)=(Some(panSem.Return ret),t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
change hash_body with(Dec(strlit "stp")One(Var Global(strlit "keccak_st")) (Seq Ya0m Ya1E))in E.
destruct(returned_decl _ _ _ _ _ _ _ E)as(value&last&V&Body& ->).
cbn[eval]in V;rewrite St in V;injection V as<-.
set(entry:=set_var(strlit "stp")(ValWord st)s)in*.
destruct(YaG Ya0m _ entry last ret eq_refl Body)as(u&Clear&Rest).
assert(S:eval entry(local_arg "stp")=Some(ValWord st))by(unfold entry;cbn[eval local_arg set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(YbJC entry u(local_arg "stp")200 st C S eq_refl eq_refl As Rs Clear)as(Gu&W).
pose proof(Yil _ _ _ _ Clear)as Lu.
refine(Ybwx u last st pad out n ret(eq_trans(evaluate_code_invariant _ _ _ _ Clear)C)_ _ _ _ Fit Ap Rs Rp Ro Rest frame P _).
- rewrite Gu;exact Pad.
- unfold Ya;rewrite Lu;exact S.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Out.
- unfold Ya;rewrite Lu;unfold entry;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Nw.
- exact(YbIs entry u _ _ W frame(proj1 P)Own).
Qed.
Lemma Ybwz {F} (s t:state 64 F)src len dst st pad out n:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->eval s dst=Some(ValWord out) ->eval s len=Some(ValWord(n2w n)) ->n<dimword 64 ->aligned 3 st ->aligned 3 pad ->w2n st+200<=dimword 64 ->w2n pad+136<=dimword 64 ->w2n out+32<=dimword 64 ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->forall frame,YzR frame st pad out ->holds frame(memory s) ->holds frame(memory t).
Proof.
intros C St Pad Out Nw Fit As Ap Rs Rp Ro E frame P Own.
destruct(YbP _ _ _ _ _ E Logic.I)as(vs&pc&ls&sh&rv&mid&Args&L&R&_& ->).
cbn[extra.OPT_MMAP]in Args;rewrite Out,Nw in Args;destruct(eval s src)as[v|];[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite C,Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of R with evaluate(_,?entry)=_=>refine(Ybwy entry mid st pad out n rv C St Pad _ _ Fit As Ap Rs Rp Ro R frame P Own)end.
all:unfold Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity.
Qed.
Lemma Ybx0 {F}(s t:state 64 F)src len dst:code s=Yi ->evaluate(discard "keccak256"[src;len;dst],s)=(None,t) ->exists w,eval s len=Some(ValWord w).
Proof.
intros C Run;destruct(YbP _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&mid&Args&Look&_).
cbn[extra.OPT_MMAP]in Args;destruct(eval s src)as[x|]in Args;[|discriminate Args].
destruct(eval s len)as[y|]eqn:L in Args;[|discriminate Args];destruct(eval s dst)as[z|]in Args;[injection Args as<-|discriminate Args].
assert(Fn:FLOOKUP Yi(strlit "keccak256")=Some([(strlit "p",One);(strlit "n",One);(strlit "out",One)],(hash_body,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite C,Fn in Look;destruct(_&&_)%bool eqn:OK in Look;[|discriminate Look].
apply Bool.andb_true_iff in OK as[_ Shapes];apply bool_decide_spec in Shapes;inversion Shapes as[|? ? ? ? _ Rest];subst.
inversion Rest as[|? ? ? ? Sy _];subst;destruct y as[[w]| |];try discriminate Sy;exists w;exact L.
Qed.
End QaGG.
Module QaGH.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QhC QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q88 Qa7 Q9G QaM Qak Qdh.
Import panProps.
Import QaX QJ QaQ Qfe QgF Q9G.
Import alignment.
Import QaGG.
Definition Ybx1(array bound:word 64) (n:N):heap_assertion.
Proof.
refine {|cells:=fun cell=>exists j,j<n/\cell=Yg1 array(n2w j)8;holds:=fun mem=>forall j,j<n ->let slot:=Yg1 array(n2w j)8 in w2n slot+8<=w2n bound/\exists k,mem slot=panSem.Word k/\w2n k+27<=w2n bound|}.
intros mem next Same Old j J;destruct(Old j J)as(Low&k&W&K);split;[exact Low|exists k;rewrite Same;[auto|exists j;auto]].
Defined.
Lemma Ybx2 array bound n st pad out:w2n st+200<=w2n array ->w2n pad+136<=w2n array ->w2n array+n*8<=w2n out ->YzR(Ybx1 array bound n)st pad out.
Proof.
intros State Pad End;unfold YzR,YiR;cbn[cells Ybx1].
repeat split;intros a(j&J& ->)Over;pose proof(YbwZ array j ltac:(pose proof(w2n_lt out);lia))as V;unfold Yok in Over;lia.
Qed.
Definition Ybx3:prog 64:=match find_binding(strlit "txh")Yae with|Some(DecCall _ _ _ _(Seq h _))=>h|_=>panLang.Skip end.
Definition Ybx4:=RField 1(Var Local(strlit "enc")):exp 64.
Lemma Ybx5 {F}(s t:state 64 F)array bound count st pad out:code s=Yi ->FLOOKUP(globals s)(strlit "keccak_st")=Some(ValWord st) ->FLOOKUP(globals s)(strlit "keccak_pad")=Some(ValWord pad) ->Ya s(strlit "txh")out ->aligned 3 st ->aligned 3 pad ->w2n st+200<=w2n array ->w2n pad+136<=w2n array ->w2n array+count*8<=w2n out ->w2n out+32<=dimword 64 ->YQo s bound array count ->evaluate(Ybx3,s)=(None,t) ->YQo t bound array count.
Proof.
intros C St Pad O As Ap Rs Rp End Ro Old Run.
destruct(Ybx0 s t(RField 0(Var Local(strlit "enc")))Ybx4(Var Local(strlit "txh"))C Run)as(w&Len).
pose proof(w2n_lt w)as Small;rewrite<-(n2w_w2n w)in Len.
apply(Ybwz s t(RField 0(Var Local(strlit "enc")))Ybx4(Var Local(strlit "txh"))st pad out(w2n w)C St Pad O Len Small As Ap ltac:(pose proof(w2n_lt array);lia)ltac:(pose proof(w2n_lt array);lia)Ro Run(Ybx1 array bound count) (Ybx2 array bound count st pad out Rs Rp End)Old).
Qed.
End QaGH.
Module Q29.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QAG QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q88 Qa7 QaO Q9G Qbg QaM Qak Qdh.
Import panProps.
Import Q4w Q3s QaX QJ Qbg.
Definition YwB:=match find_binding(strlit "al_keys")Yae with Some b=>b|_=>panLang.Skip end.
Definition Y06:=match find_binding(strlit "al_addrs")Yae with Some(DecCall _ _ _ _ q)=>q|_=>panLang.Skip end.
Definition Ybx6:=[seq_second;declaration_tail;declaration_tail;seq_second].
Example address_builder_code:Y06=Seq YbwY(Dec(strlit "nkeys")One(panLang.Const(n2w 0))(Dec Ywy One(panLang.Const(n2w 0))(Seq YXl YwB))).
Proof. reflexivity. Qed.
Theorem Ybx7 {F}(s t:state 64 F)tx records array tab n be key:Ya s(strlit "tx")tx ->Ya s(strlit "al_addrs")array ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->w2n array+(n+1)*8<=w2n tab ->YVx s tx records array tab n ->follows_route Ybx6 Y06 s YwB t ->YQo t tab array(n+1).
Proof.
intros T A Nl Be Cell Low Room Rows Path;rewrite address_builder_code in Path.
destruct Path as(q&u& [= <-] &Edge&q2&v& [= <-] &D1&q3&w& [= <-] &D2&q4&z& [= <-] &Loop&_& ->).
inversion Edge;subst.
match goal with E:evaluate(YbwY,s)=(None,u) |- _=>pose proof E as Put end.
pose proof(Ybwb s u tab array be key A Be Cell ltac:(lia)Low Put)as First.
assert(Ptr:eval s(Op asm.Add[Var Global(strlit "be");panLang.Const(n2w 32)])=Some(ValWord(be+n2w 32)%w))by(cbn[eval extra.OPT_MMAP];rewrite Be;reflexivity).
destruct(copy_address_value s u(Var Local(strlit "al_addrs"))_ array _ key A Ptr Cell Put)as(_&Keep).
assert(Ru:YVx u tx records array tab n)by(apply(Ybwp s u tx records array tab n Rows);intros a L;apply Keep;intro Eq;rewrite Eq in L;lia).
destruct(Ybr _ _ _ _ Put)as(Lu&_).
inversion D1;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion D2;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion Loop;subst.
lazymatch goal with E:evaluate(YXl,?st)=(None,?last) |- _=>apply(Ybwu tx records array tab n 0 st last);[apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact T]]|apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact A]]|apply YaS|apply Yat;[discriminate|apply Yat;[discriminate|unfold Ya;rewrite Lu;exact Nl]]|apply N.le_0_l|exact Room|exact Ru|exact First|exact E]end.
Qed.
End Q29.
Module QaGI.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB Qda QaM Qdh QaX Qa2 Qa7 Qaa Qbe QbX.
Import Parameters.
Import lemmas.
Import QaO Qdy QaK Qg2 QtU Qbl Qpy QiP.
Import alignment.
Import Qag Qcf.
Local Opaque Yi guestAst evaluate.
Import Qf0 Q88 Q9G QaZ QaGH QaQ.
Definition Ybx8:=match find_binding(strlit "txh")Yae with Some p=>p|_=>panLang.Skip end.
Definition Ybx9:=match Ybx8 with DecCall _ _ _ _ q=>q|_=>panLang.Skip end.
Definition YbxA:=[binding_tail;seq_second;seq_second;seq_second;seq_second;seq_second].
Definition YbxB:=YLk YbSz YRa.
Lemma YbxC:unique_route YbxA YbxB Ybx8 Y2C.
Proof. vm_compute;repeat split;reflexivity. Qed.
Definition YbxD:=Ydz(map strlit["keccak256";"keccak_absorb_block";"keccak_f1600";"memzero";"memcpy"]).
Lemma YbxE:forallb(entry_ok(strlit "heap_ptr")YbxD)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Definition YbxF:= [(176,loc "txh");(184,RField 0(loc "intrinsic"));(192,RField 1(loc "intrinsic"))].
Fixpoint write_receipt_fields(fs:list(N*exp 64)):prog 64:=match fs with|[]=>Seq panLang.Skip panLang.Skip|(off,e)::tail=>Seq(Store(increment(strlit "te")(n2w off))e)(write_receipt_fields tail)end.
Definition YbxG {F}(s:state 64 F)(fs:list(N*exp 64)):=forall off e,In(off,e)fs ->exists w,forall u:state 64 F,locals u=locals s ->eval u e=Some(ValWord w).
Lemma YbxH:before_mark YbxB Ybx9=Seq Ybx3(write_receipt_fields YbxF).
Proof. reflexivity. Qed.
Lemma YbxI {F} fs(s t:state 64 F)te array bound count:Ya s(strlit "te")te ->YbxG s fs ->(forall off e,In(off,e)fs ->off<200) ->w2n te+200<=w2n array ->w2n array+count*8<=w2n bound ->evaluate(write_receipt_fields fs,s)=(None,t) ->YQo s bound array count ->YQo t bound array count.
Proof.
revert s;induction fs as[|[off e]fs IH];intros s Te Values Sizes Room End Run Old.
- cbn[write_receipt_fields]in Run;destruct(Ya5 _ _ _ _ Run)as(u&A&B);rewrite evaluate_eqn in A,B;injection A as<-;injection B as<-;exact Old.
- destruct(Ya5 _ _ _ _ Run)as(u&Put&Tail);destruct(Values off e(or_introl eq_refl))as(w&Vw);pose proof(Vw s eq_refl)as W.
pose proof(YbT s u _ _ _ _(Ybj _ _ _ _ Te)W Put)as(_&_&Keep).
destruct(Ybr _ _ _ _ Put)as(Loc&Gl).
assert(Tu:Ya u(strlit "te")te)by(unfold Ya;rewrite Loc;exact Te).
assert(Offset:off<200)by(exact(Sizes off e(or_introl eq_refl))).
apply(IH u Tu);[|intros o v V;exact(Sizes o v(or_intror V))|exact Room|exact End|exact Tail|].
+intros o v V;destruct(Values o v(or_intror V))as(k&K).
exists k;intros z L;apply K;congruence.
+intros j J;destruct(Old j J)as(L&k&K&Low);split;[exact L|exists k;split;[|exact Low]].
rewrite Keep;[exact K|intro Eq;pose proof(YbwZ array j ltac:(pose proof(w2n_lt bound);lia))as Pos;rewrite Eq,Yq in Pos by(pose proof(w2n_lt array);lia);lia].
Qed.
End QaGI.
Module QaGJ.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qdy Qg2 QtU QbN Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaGI Q6V.
Definition YbxJ(p:prog 64):=match p with DecCall k _ f[Const b](Seq(Call _ h _)_)=>bool_decide(k=strlit "txh")&&bool_decide(f=strlit "alloc")&&bool_decide(b=n2w 32)&&bool_decide(h=strlit "keccak256")|_=>false end.
Definition YbxK:=spine_route YbxJ validated_tail.
Example validated_hash_route:unique_route(binding_tail::YbxK)YbxJ Yaet Ybx8/\ slot_route(strlit "intrinsic")YbxK validated_tail=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
End QaGJ.
Module QaGK.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ Qaf QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import Qaf QU QiB Qda QaM QaX Qa2 Qa7 Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU QbN Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ QaGI Q6V Qiv QaGJ.
Lemma YbxL {F}(start s:state 64 F):code start=Yi ->reached QG.entry_call start Ybx8 s ->exists regular floor,FLOOKUP(locals s)(strlit "intrinsic")=Some(YaMh regular floor).
Proof.
intros C At;destruct validated_hash_route as(Route&Frame).
destruct(YeX _ _ _ _ _ _ Route C At)as(en&Site&q&b& [= <-] &Edge&Tail).
pose proof(YN _ _ C _ _ Site)as Ce.
destruct(Ymq _ _ _ _ _ _ _ _ en b Route Ce Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &Body& ->).
assert(Fn:FLOOKUP Yi(strlit "validate_transaction")=Some([(strlit "tx",One);(strlit "sender",One)],(Yh guestFn_validate_transaction,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _ Ce Fn Look)as ->.
destruct(YaMi(set_locals ls(dec_clock en))z val Ce Body)as(g&reg&fl&_& -> &_).
lazymatch type of Tail with follows_route _ _ ?st _ _=>set(bound:=st)in Tail end.
exists reg,fl;rewrite(YnB YbxK YbxJ validated_tail Ybx8(strlit "intrinsic")bound s(proj2 Route)Frame(eq_trans(evaluate_code_invariant _ _ _ _ Body)Ce)Tail).
unfold bound;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
Lemma YbxM {F}(s:state 64 F)out regular floor:Ya s(strlit "txh")out ->FLOOKUP(locals s)(strlit "intrinsic")=Some(YaMh regular floor) ->YbxG s YbxF.
Proof.
intros O I off e[[= <- <-]|[[= <- <-]|[[= <- <-]|[]]]].
- exists out;intros u L;unfold loc;cbn[eval];rewrite L;exact O.
- exists regular;intros u L;cbn[eval loc];rewrite L,I;reflexivity.
- exists(n2w 0);intros u L;cbn[eval loc];rewrite L,I;reflexivity.
Qed.
End QaGK.
Module QaGL.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH QG Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qdy Qg2 QtU QcA QeT QbN Qpy Qbg QiP Qae.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaGB Qac QaGD QAU QaGE QaCp.
Definition YbxN {F}(start:state 64 F):=forall en msg,reached QG.entry_call start Y2C en ->Yn en msg ->Ybwe en msg msg.
Theorem YbxO {F}(start:state 64 F):mapped start ->YbxN start ->Ybwj start.
Proof.
intros M Inputs s msg tab At Msg Hp Room.
destruct(YeX _ _ _ _ _ _ paid_region_route(proj1 M)At)as(en&Site&Steps).
pose proof(path_mapped _ _ _ _ M Site)as Me.
destruct Steps as(q&bound& [= <-] &Edge&Path).
destruct(Ymq _ _ _ _ _ _ _ _ _ _ paid_region_route(proj1 Me)Edge)as(pc&ls&rt&val&z& (vs&Args&Look&Tick) &B& ->).
assert(Fn:FLOOKUP Yi(strlit "msg_new")=Some([],(Yh guestFn_msg_new,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Me)Fn Look)as ->.
destruct(Ybwl(set_locals ls(dec_clock en))z val(proj1 Me)B)as(m&Ptr& -> &Keep).
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ B Me).
pose proof(YnB _ _ _ _(strlit "m")b s Ybej(proj2(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Lm.
unfold Ya in Msg;rewrite Lm in Msg;change(Ya b(strlit "m")msg)in Msg.
assert(Mm:Ya b(strlit "m")m)by apply YaS;unfold Ya in Msg,Mm;rewrite Mm in Msg;injection Msg as<-.
destruct(Inputs en m Site Ptr)as(array&n&A&Nl&Min&End&Old).
assert(Ar:Ya b(strlit "al_addrs")array)by(apply Yat;[discriminate|exact A]).
assert(Nb:Ya b(strlit "nal")n)by(apply Yat;[discriminate|exact Nl]).
exists array,n;split;[unfold Ya;rewrite(YnB _ _ _ _(strlit "al_addrs")b s Ybej eq_refl(proj1 Mb)Path);exact Ar|split].
- unfold Ya;rewrite(YnB _ _ _ _(strlit "nal")b s Ybej eq_refl(proj1 Mb)Path);exact Nb.
- split;[exact Min|split;[exact End|]].
pose proof(YtS _ _ _ _ _ b s Ybej(proj1(proj2(proj2 paid_region_checks))) (proj1 Mb)Path)as Prefix.
destruct(YfS _ _ _ _ _ Prefix)as(last&Run&Eq);change(evaluate(Ybei,b)=(None,last))in Run.
pose proof(f_equal fst Eq)as Out;change(memory last=memory s)in Out.
assert(Small:w2n m+176<=dimword 64)by(pose proof(w2n_lt tab);lia).
destruct(Ybwm _ installed_message_fields b last m Mb Mm Small Run)as(_&_&Frame).
intros j J;destruct(Old j J)as(Low&k&Cell&Bound);split;[lia|exists k;split;[|lia]].
rewrite<-Out,Frame by exact Low;exact(eq_trans(Keep Small _ Low)Cell).
Qed.
End QaGL.
Module QJ5.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qan QmQ QcB Qmo QG QcW Qlc QaI Qci QhB Qf7.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Qci.
Import Parameters.
Import QaI Qav QQm.
Import alignment.
Import Qu3 Qan QmQ QcW QcB.
Definition transaction_array_mark(p:prog 64):=match p with DecCall k _ f _ _=>bool_decide(f=strlit "alloc") &&List.existsb(fun name=>bool_decide(name=k))(map strlit["al_addrs";"al_keys";"txh"])|_=>false end.
Example early_array_exclusion:forallb(YaD transaction_array_mark YL6)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma skip_before_arrays {F} a b(s dest:state 64 F)p:code s=Yi ->excludes_site transaction_array_mark YL6 a=true ->transaction_array_mark p=true ->reached(Seq a b)s p dest ->exists u,evaluate(a,s)=(None,u) /\reached b u p dest.
Proof.
intros C Early Mark Visit;destruct(Ya3 _ _ _ _ Visit)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
- pose proof(YaR _ _ early_array_exclusion _ _ _ _ C Early Tail);congruence.
- eauto.
Qed.
Theorem transaction_sponge_workspace {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->Yb5 u YcZ YcY YG.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(skip_before_arrays YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
exact(YbLQ entry a b c M Base Mem Sha Sponge p u T3).
Qed.
Example array_writers_exclusion:forallb(YaD transaction_array_mark writer_family)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Example array_init_exclusion:forallb(YaD transaction_array_mark Ykd)(functions guestAst)=true.
Proof. vm_compute;reflexivity. Qed.
Theorem transaction_array_heap {F} (s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->YgZ u.
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Seq YgO Ypq)x p u)in Tail end.
destruct(Ya3 _ _ _ _ Tail)as[(<- & <-)|(q&t&Edge2&More)];[discriminate|].
inversion Edge2;subst.
- pose proof(YaR transaction_array_mark Ykd array_init_exclusion YgO(set_locals ls(dec_clock s))p u(proj1 M)eq_refl More);congruence.
- lazymatch goal with Init:evaluate(YgO,?st)=(None,?a) |- _=>pose proof(Yzy st a M Base Init)as(hp&fp&sp& (Ptr&_) &Lo&Hi&_&_&_&Align&_);pose proof(evaluate_invariants _ _ _ _ Init)as(_&_&_&_&BaseA&_);assert(InitRange:YgZ a)by(exact(ex_intro _ hp(conj Ptr(conj Lo(conj Hi Align)))));assert(C:code a=Yi)by(exact(eq_trans(evaluate_code_invariant _ _ _ _ Init)(proj1 M)));assert(B:base_addr a=n2w sourceBase)by(exact(eq_trans BaseA Base));assert(Rel:YXK Ypq a 0)by(apply(Yb2p Ypq a C post_init_marks);intros lower Sites k sh tail inner Visit Low;exact(YbLe Ypq a lower C B Sites InitRange post_init_heap_frame _ inner Visit eq_refl Low));exact(Ybdm Ypq a 0 C B Rel transaction_array_mark array_writers_exclusion InitRange post_init_heap_frame p u More Mark(N.le_0_l _))end.
Qed.
End QJ5.
Module QaGM.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qaa Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QhC QaQ Qfe Q29 QaY QaZ Qvf Qix Qaa QU QbC.
Import asm.
Definition YbxP:=match YwB with|DecCall _ _ _ _(Dec _ _ _(Seq _(Seq(While _(Dec _ _ _(Dec _ _ _(Dec _ _ _(Seq(While _ inner)_)))))_)))=>inner|_=>panLang.Skip end.
Definition YbxQ:=indexed_address(strlit "al_keys")(strlit "k")52.
Definition YbxR:exp 64:=Op Add[Var Local(strlit "al_keys");Panop Mul[Var Local(strlit "k");panLang.Const(n2w 52)];panLang.Const(n2w 20)].
Definition YbxS:=match YbxP with Seq(panLang.Call _ _[_;a;_])(Seq(panLang.Call _ _[_;b;_])_) =>(a,b)|_=>(panLang.Const(n2w 0),panLang.Const(n2w 0))end.
Definition YbxT(x:mlstring):prog 64:=panLang.Assign Local x(increment x(n2w 1)).
Example key_copy_shape:YbxP=Seq(copy_call YbxQ(fst YbxS)(panLang.Const(n2w 20))) (Seq(copy_call YbxR(snd YbxS)(panLang.Const(n2w 32))) (Seq(YbxT(strlit "k"))(YbxT(strlit "j")))).
Proof. reflexivity. Qed.
Definition YbxU(keys:word 64)(k:N):=w2n keys+52*k<=heapEnd+32.
Theorem YbxV {F}(s t:state 64 F)keys k:mapped s ->Ya s(strlit "al_keys")keys ->Ya s(strlit "k")(n2w k) ->YbxU keys k ->evaluate(YbxP,s)=(None,t) ->Ya t(strlit "k")(n2w(k+1)) /\YbxU keys(k+1) /\ forall a,w2n a+8<=w2n keys ->memory t a=memory s a.
Proof.
intros M Keys K Room Run;unfold YbxU in*;rewrite key_copy_shape in Run.
destruct(Ya5 _ _ _ _ Run)as(u&One&Tail);destruct(Ya5 _ _ _ _ Tail)as(v&Two&Rest).
destruct(Ya5 _ _ _ _ Rest)as(w&Inc&Next).
set(base:=Yg1 keys(n2w k)52).
assert(B:w2n base=w2n keys+k*52)by(unfold base,Yg1;rewrite word_mul_n2w;apply Yq;change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia).
assert(D:eval s YbxQ=Some(ValWord base))by(exact(Yvy s _ _ _ _ _ Keys K)).
destruct(Qix.copy_call_range s u YbxQ(fst YbxS) (panLang.Const(n2w 20))base 20(proj1 M)D eq_refl eq_refl ltac:(change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia)One)as(Lu&W1).
assert(Du:eval u YbxQ=Some(ValWord base))by(apply Yvy;unfold Ya;rewrite Lu;assumption).
assert(D2:eval u YbxR=Some(ValWord(base+n2w 20)%w)).
{ unfold YbxR;cbn[eval extra.OPT_MMAP];rewrite Lu;unfold Ya in Keys,K;rewrite Keys,K.
change(Some(ValWord(keys+((n2w k*n2w 52)+(n2w 20+n2w 0)))%w)=Some(ValWord((keys+n2w k*n2w 52)+n2w 20)%w));rewrite(proj1 WORD_ADD_0);rewrite WORD_ADD_ASSOC;reflexivity. }
assert(P:w2n(base+n2w 20)%w=w2n base+20)by(apply Yq;change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia).
pose proof(YI _ _ _ _ One M)as Mu.
destruct(Qix.copy_call_range u v YbxR(snd YbxS) (panLang.Const(n2w 32))_ 32(proj1 Mu)D2 eq_refl eq_refl ltac:(change heapEnd with 33806089704 in*;change(dimword 64)with 18446744073709551616 in*;lia)Two)as(Lv&W2).
assert(Writable:YKW(base+n2w 20)%w).
{ apply NNPP;intro No;pose proof(Ya3h u YbxR(snd YbxS)_ Mu D2 No)as Fail;unfold fails in Fail;change(evaluate(discard "memcpy" [YbxR;snd YbxS;panLang.Const(n2w 32)],u)=(None,v))in Two;rewrite Two in Fail;exact Fail. }
unfold YKW in Writable.
destruct(Yc5 _ _ _ _ Inc)as(kw&Vk& ->);destruct(Yc5 _ _ _ _ Next)as(jw&Vj& ->).
assert(Kv:Ya v(strlit "k")(n2w k))by(unfold Ya;rewrite Lv,Lu;exact K).
rewrite(Ybj _ _ _ _ Kv),word_add_n2w in Vk;injection Vk as<-.
split;[apply Yat;[discriminate|apply YaS]|split;[lia|]].
intros a Low;change(memory v a=memory s a);rewrite W2,W1 by(left;lia);reflexivity.
Qed.
End QaGM.
Module Q8S.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX QaN Qa2 Qa7 Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Q29 QaZ QU QbC.
Import asm.
Import QaGM QBk QaC QYC Q4w.
Definition Y1E:=match YwB with DecCall _ _ _ _(Dec _ _ _(Seq _(Seq(While _ row)_)))=>row|_=>panLang.Skip end.
Definition YbxW:=Cmp Less(Var Local(strlit "i"))(Var Local(strlit "nal")):exp 64.
Definition YbxX:=Cmp Less(Var Local(strlit "j"))(Var Local(strlit "ns")):exp 64.
Definition YbxY {F}(initial:state 64 F)(keys:word 64)(s:state 64 F):=mapped s/\Ya s(strlit "al_keys")keys/\(exists k,Ya s(strlit "k")(n2w k) /\YbxU keys k) /\ forall a,w2n a+8<=w2n keys ->memory s a=memory initial a.
Lemma YbxZ {F}(initial s t:state 64 F)keys:YbxY initial keys s ->mapped t ->FLOOKUP(locals t)(strlit "al_keys")=FLOOKUP(locals s)(strlit "al_keys") ->FLOOKUP(locals t)(strlit "k")=FLOOKUP(locals s)(strlit "k") ->memory t=memory s ->YbxY initial keys t.
Proof. intros(_&A& (k&K&R) &W)M Ak Kk Mem;split;[exact M|split;[unfold Ya;rewrite Ak;exact A|split;[exists k;unfold Ya;rewrite Kk;auto|intros a L;rewrite Mem;exact(W a L)]]]. Qed.
Lemma Ybxa {F}(initial s t:state 64 F)keys:YbxY initial keys s ->evaluate(While YbxX YbxP,s)=(None,t) ->YbxY initial keys t.
Proof.
apply(Ybnu(YbxY initial keys)YbxX YbxP eq_refl(fun _ H=>H)).
intros u v(M&Keys& (k&K&R) &W)Run.
destruct(YbxV u v keys k M Keys K R Run)as(Kv&Room&Keep).
split;[exact(YI _ _ _ _ Run M)|split].
- unfold Ya;rewrite(QaN.Ybg(strlit "al_keys")YbxP eq_refl _ _ _ Run Logic.I);exact Keys.
- split;[exists(k+1);auto|intros a L;rewrite Keep by exact L;exact(W a L)].
Qed.
Lemma Ybxb {F}(initial s t:state 64 F)keys:YbxY initial keys s ->evaluate(While YbxW Y1E,s)=(None,t) ->YbxY initial keys t.
Proof.
apply(Ybnu(YbxY initial keys)YbxW Y1E eq_refl(fun _ H=>H)).
intros u v Area Run;pose proof Run as Orig.
change(evaluate(Dec(strlit "acc2")One Ybwn(Dec(strlit "ns")One(panLang.Load One(increment(strlit "acc2")(n2w 16))) (Dec(strlit "j")One(panLang.Const(n2w 0)) (Seq(While YbxX YbxP)(YbxT(strlit "i"))))),u)=(None,v))in Run.
destruct(Yd3 _ _ _ _ _ _ Run)as(x&a&X&A& ->).
destruct(Yd3 _ _ _ _ _ _ A)as(y&b&Y&B& ->).
destruct(Yd3 _ _ _ _ _ _ B)as(z&c&Z&C& ->).
destruct(Ya5 _ _ _ _ C)as(d&Loop&Next).
lazymatch type of Loop with evaluate(_,?st)=_=>assert(E:YbxY initial keys st)by(apply(YbxZ initial u _ keys Area(proj1 Area));unfold set_var,set_locals;cbn[locals];rewrite ?FLOOKUP_UPDATE;reflexivity)end.
pose proof(Ybxa initial _ d keys E Loop)as Mid.
destruct(Yc5 _ _ _ _ Next)as(w&V& ->).
apply(YbxZ initial d _ keys Mid);[exact(proj1 Mid)|..];repeat rewrite Yb18 by discriminate;cbn[set_var set_locals locals];rewrite ?FLOOKUP_UPDATE;reflexivity.
Qed.
End Q8S.
Module QaGN.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qpy Qbg QiP.
Import alignment.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Q29 QU QbC.
Import asm.
Import QaGM Q8S.
Definition Ybxc:=match YwB with DecCall _ _ _ _ b=>b|_=>panLang.Skip end.
Definition YRB:=match Ybxc with Dec _ _ _(Seq _(Seq _ rest))=>rest|_=>panLang.Skip end.
Definition Ybxd:=[declaration_tail;seq_second;seq_second].
Lemma Ybxe:Ybxc=Dec(strlit "k")One(panLang.Const(n2w 0)) (Seq(panLang.Assign Local(strlit "i")(panLang.Const(n2w 0)))(Seq(While YbxW Y1E)YRB)).
Proof. reflexivity. Qed.
Theorem Ybxf {F}(s t:state 64 F)keys:mapped s ->Ya s(strlit "al_keys")keys ->w2n keys<=w2n Yy ->follows_route Ybxd Ybxc s YRB t ->forall a,w2n a+8<=w2n keys ->memory t a=memory s a.
Proof.
intros M Keys Fit Path;rewrite Ybxe in Path.
destruct Path as(q&u& [= <-] &K0&q2&v& [= <-] &SetI&q3&w& [= <-] &Loop&_& ->).
inversion K0;subst;match goal with E:eval _(panLang.Const _) =Some _|- _=>cbn[eval]in E;injection E as<- end.
inversion SetI;subst;match goal with E:evaluate(panLang.Assign _ _ _,_)=(None,_)|-_=>destruct(Yc5 _ _ _ _ E)as(iv&_& ->)end.
inversion Loop;subst.
lazymatch goal with E:evaluate(While YbxW Y1E,?st)=(None,?last)|-_=>assert(I:YbxY s keys st); [split;[exact M|split;[apply Yat;[discriminate|apply Yat;[discriminate|exact Keys]]|split;[exists 0;split;[apply Yat;[discriminate|apply YaS]|unfold YbxU;change heapEnd with 33806089704;change(w2n Yy)with 2952790016 in Fit;lia]|reflexivity]]]|exact(proj2(proj2(proj2(Ybxb s st last keys I E))))]end.
Qed.
End QaGN.
Module Q4f.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import QT QN QJ QU.
Open Scope N_scope.
Import lemmas.
Import asm.
Import Q88 Qa7 Qax Qbg QaM Qak.
Import panProps.
Import Q4w QaX QJ Qbg Q29 QbN Qad Qae.
Import alist.
Definition Ybxg:=Panop Mul[increment(strlit "nal")(n2w 1);panLang.Const(n2w 8)]:exp 64.
Definition YoR:=DecCall(strlit "al_addrs")One(strlit "alloc")[Ybxg]Y06.
Example address_array_route:unique_route(binding_tail::Ybx6)(YfK "al_keys")YoR YwB.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybxh {F}(s u:state 64 F)array n:code s=Yi ->Yn s array ->w2n array<=w2n Yy ->Ya s(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->child_run YoR s Y06 u ->let stop:=Yac array(n2w((n+1)*8))in Ya u(strlit "al_addrs")array/\w2n array+(n+1)*8<=w2n stop/\w2n stop<=w2n Yy/\ memory u=memory s/\globals u=globals s|+ (strlit "heap_ptr",ValWord stop) /\ locals u=locals s|+ (strlit "al_addrs",ValWord array).
Proof.
intros C H Fit Nl Small Edge;destruct(Ymq _ _ _ _ _ _ _ _ s u address_array_route C Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
assert(Bytes:eval s Ybxg=Some(ValWord(n2w((n+1)*8)))).
{ cbn[Ybxg eval extra.OPT_MMAP];rewrite(Ybj _ _ _ _ Nl);change(Some(ValWord((((n2w n:word 64)+n2w 1)*n2w 8)%w))=Some(ValWord(n2w((n+1)*8))));rewrite word_add_n2w,word_mul_n2w;reflexivity. }
cbn[extra.OPT_MMAP]in A;rewrite Bytes in A;injection A as<-.
unfold lookup_code in L;rewrite C,Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yd8 st z _ ret C eq_refl Call)as(p&Ptr&Space&Lim& -> &Mem&G)end.
change(Yn s p)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
specialize(Space Fit);rewrite w2n_n2w,N.mod_small in Space by exact Small.
cbn zeta;split;[apply YaS|split;[exact Space|split;[exact Lim|split;[exact Mem|split;[exact G|reflexivity]]]]].
Qed.
Theorem Ybxi {F}(s t:state 64 F)tx records array tab n be key:code s=Yi ->Yn s array ->w2n array<=w2n Yy ->(n+1)*8<dimword 64 ->Ya s(strlit "tx")tx ->Ya s(strlit "nal")(n2w n) ->FLOOKUP(globals s)(strlit "be")=Some(ValWord be) ->memory s(be+n2w 32)%w=panSem.Word key ->w2n key+27<=w2n tab ->w2n(Yac array(n2w((n+1)*8)))<=w2n tab ->YVx s tx records array tab n ->follows_route(binding_tail::Ybx6)YoR s YwB t ->YQo t tab array(n+1).
Proof.
intros C H Fit Small T Nl Be Cell Low End Rows(q&u& [= <-] &Edge&Path).
destruct(Ybxh s u array n C H Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
apply(Ybx7 u t tx records array tab n be key);try assumption.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact T.
- unfold Ya;rewrite L,FLOOKUP_UPDATE;exact Nl.
- rewrite G,FLOOKUP_UPDATE;exact Be.
- rewrite Mem;exact Cell.
- lia.
- unfold YVx in*;rewrite Mem;exact Rows.
Qed.
End Q4f.
Module Qfd.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem.
Import QN.
Open Scope N_scope.
Import panLang.
Import QQ QT QJ.
Local Opaque evaluate.
Import QaA.
Import Ast.
Import lemmas.
Import alist.
Import panProps.
Import asm.
Import Qap Qbe Qa7 QgM.
Import Parameters.
Local Opaque Yi.
Local Opaque Yi.
Import QaM Qwt Qav Qbs Qan QmQ QcB Qmo QG QbH Qlc Qaq Qce.
Import QN QJ ProtectedGlobal.
Import string.
Open Scope N_scope.
Import Parameters.
Import Qce Qaq QbH Qav Qe3.
Import alignment.
Import Qan QmQ QJ5 Qak QaS QcB Qqp.
Definition Yno(f:funname):=negb(bool_decide(f=strlit "main")).
Example permanent_sponge_checks:forallb(YaD Ynb Yno)(functions guestAst)=true/\ excludes_site Ynb Yno YGs=true/\ check_marks[]YGs=true/\Yg8 YGs=true.
Proof. vm_compute;repeat split;reflexivity. Qed.
Lemma Ybxj {F}(s a b c:state 64 F):mapped s ->base_addr s=n2w sourceBase ->evaluate(YgO,s)=(None,a) ->evaluate(YnI,a)=(None,b) ->evaluate(Yn3,b)=(None,c) ->YaJ(w2n YG)(globals c).
Proof.
intros M Base Mem Sha Sponge.
pose proof(YI _ _ _ _ Mem M)as Ma;pose proof(YI _ _ _ _ Sha Ma)as Mb.
pose proof(YbLO s a(proj1 M)Mem)as Hp;rewrite Base in Hp.
pose proof(YbLP a b _(proj1 Ma)Hp ltac:(vm_compute;discriminate)Sha)as Hb.
destruct(YbP _ _ _ _ _ Sponge Logic.I)as(vs&pc&ls&sh&val&z&Args&Look&Call&_& ->).
assert(Fn:FLOOKUP Yi(strlit "keccak_init")=Some([],(Yh guestFn_keccak_init,One)))by(vm_compute;reflexivity).
pose proof(Yal _ _ _ _ _ _ _ _ _(proj1 Mb)Fn Look)as ->.
destruct(YbJO(set_locals ls(dec_clock b))z _ val(proj1 Mb)Hb ltac:(vm_compute;discriminate)Call)as(_&Ptr&_).
exists YG;split;[exact Ptr|split;[apply N.le_refl|vm_compute;discriminate]].
Qed.
Theorem Ybxk {F}(s u:state 64 F)p:mapped s ->base_addr s=n2w sourceBase ->transaction_array_mark p=true ->reached QG.entry_call s p u ->YaJ(w2n YG)(globals u).
Proof.
intros M Base Mark Path;destruct(Ya3 _ _ _ _ Path)as[(<- & <-)|(q&t&Edge&Tail)];[discriminate|].
inversion Edge;subst.
match goal with E:QJ.entry_call _ _ _ _ _ _|- _=>destruct E as(vs&Args&L&_);unfold lookup_code in L;rewrite(proj1 M),entry_declaration in L;destruct(_&&_)%bool in L;[injection L as<- _ _|discriminate]end.
lazymatch type of Tail with reached _ ?x _ _=>change(reached(Yh guestFn_main)x p u)in Tail end.
rewrite main_scratch_prefix in Tail.
lazymatch type of Tail with reached _ ?x _ _=>set(entry:=x)in Tail end.
assert(C:code entry=Yi)by exact(proj1 M).
destruct(skip_before_arrays YgO _ entry u p C eq_refl Mark Tail)as(a&Mem&T1).
pose proof(evaluate_code_invariant _ _ _ _ Mem)as Ca;rewrite C in Ca.
destruct(skip_before_arrays YnI _ a u p Ca eq_refl Mark T1)as(b&Sha&T2).
pose proof(evaluate_code_invariant _ _ _ _ Sha)as Cb;rewrite Ca in Cb.
destruct(skip_before_arrays Yn3 _ b u p Cb eq_refl Mark T2)as(c&Sponge&T3).
pose proof(Ybxj entry a b c M Base Mem Sha Sponge)as Floor.
pose proof(evaluate_code_invariant _ _ _ _ Sponge)as Cc;rewrite Cb in Cc.
destruct permanent_sponge_checks as(Closed&Early&Marks&Pure).
refine(Yom YGs c(w2n YG)Cc _ transaction_array_mark array_writers_exclusion Marks Pure Floor p u T3 Mark).
intros q y args Visit Here;pose proof(YaR _ _ Closed _ _ _ _ Cc Early Visit)as Ex.
destruct q;cbn[YJ]in Here;try contradiction;destruct Here as[->_];discriminate Ex.
Qed.
End Qfd.
Module QaGO.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH Qak.
Open Scope N_scope.
Import asm.
Import panLang.
Import QU QiB QaM QaX Qa2 Qa7 Qad Qbe QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qbl QcA QeT QbN Qpy QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Q29 QaGI Q4f.
Lemma Ybxl {F}(s t:state 64 F)hp n:code s=Yi ->Yn s hp ->w2n hp<=w2n Yy ->Ya s(strlit "nal")(n2w n) ->(n+1)*8<dimword 64 ->follows_route(binding_tail::Ybx6)YoR s YwB t ->Ya t(strlit "al_addrs")hp/\ Ya t(strlit "nal")(n2w n) /\ Yn t(Yac hp(n2w((n+1)*8))) /\ w2n hp+(n+1)*8<=w2n(Yac hp(n2w((n+1)*8))).
Proof.
intros C H Fit Nl Small(q&u& [= <-] &Edge&Path).
destruct(Ybxh s u hp n C H Fit Nl Small Edge)as(A&Room&Limit&Mem&G&L).
assert(Cu:code u=Yi)by exact(YfE _ _ _ _ C Edge).
pose proof(proj2 address_array_route)as Route.
split;[unfold Ya;rewrite(YnB Ybx6(YfK "al_keys")Y06 YwB(strlit "al_addrs")u t Route eq_refl Cu Path);exact A|split].
- unfold Ya;rewrite(YnB Ybx6(YfK "al_keys")Y06 YwB(strlit "nal")u t Route eq_refl Cu Path),L,FLOOKUP_UPDATE;exact Nl.
- split;[|exact Room].
pose proof(YtS Ybx6(YfK "al_keys") (YfK "al_keys")Y06 YwB u t Route eq_refl Cu Path)as Pre.
destruct(YfS _ _ _ _ _ Pre)as(z&Run&Eq).
pose proof(Yao _ _ YbxE(before_mark(YfK "al_keys")Y06,u)Cu eq_refl _ _ Run)as Glob.
pose proof(f_equal snd Eq)as Gz;change(globals z=globals t)in Gz.
unfold Yn;rewrite<-Gz;change(FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals u)(strlit "heap_ptr"))in Glob;rewrite Glob,G,FLOOKUP_UPDATE;reflexivity.
Qed.
End QaGO.
Module QaGP.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QN QT QJ QaH.
Open Scope N_scope.
Import asm.
Import panLang.
Import QiB QaM QaX Qa2 Qax Qa7 Qad Qbe QQ QbX.
Import Parameters.
Import lemmas.
Import Qg2 QtU Qbl QcA QeT QbN Qpy Qbg QiP Qae.
Import alignment.
Import Qag.
Local Opaque Yi guestAst evaluate.
Import Qf0 QaQ Q29 QaGI.
Import asm.
Import QaGN QeL.
Definition Ybxm(p:prog 64):=match p with Seq(panLang.Store _(Var Local nm))_=>bool_decide(nm=strlit "al_addrs")|_=>false end.
Lemma Ybxn:unique_route(binding_tail::Ybxd)Ybxm YwB YRB.
Proof. vm_compute;repeat split;reflexivity. Qed.
Theorem Ybxo {F}(s t:state 64 F)keys:mapped s ->Yn s keys ->w2n keys<=w2n Yy ->follows_route(binding_tail::Ybxd)YwB s YRB t -> (forall a,w2n a+8<=w2n keys ->memory t a=memory s a) /\exists stop,Yn t stop/\w2n keys<=w2n stop<=w2n Yy.
Proof.
intros M H Fit(q&u& [= <-] &Edge&Path).
destruct(Ymq _ _ _ _ _ _ _ _ s u Ybxn(proj1 M)Edge)as(pc&ls&rt&ret&z& (vs&A&L&Tick) &Call& ->).
cbn[extra.OPT_MMAP]in A.
let b:=match type of A with context[eval s ?b]=>b end in destruct(eval s b)as[x|]eqn:V;[|discriminate A].
injection A as<-.
destruct(YB5 _ _ _ _ V)as(p&r&_&_& ->).
unfold lookup_code in L;rewrite(proj1 M),Yey in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate].
lazymatch type of Call with evaluate(_,?st)=_=>destruct(Yd8 st z _ ret(proj1 M)eq_refl Call)as(h&Ptr&Space&Lim& -> &Mem&G)end.
change(Yn s h)in Ptr;unfold Yn in Ptr,H;rewrite H in Ptr;injection Ptr as<-.
lazymatch type of Path with follows_route _ _ ?st _ _=>set(b:=st)in Path end.
assert(Mb:mapped b)by exact(YI _ _ _ _ Call M).
split.
- intros a Low;rewrite(Ybxf b t keys Mb(YaS _ _ _)Fit Path a Low);exact(f_equal(fun mem=>mem a)Mem).
- pose proof(proj2 Ybxn)as Route.
pose proof(YtS Ybxd Ybxm Ybxm Ybxc YRB b t Route eq_refl(proj1 Mb)Path)as Pre.
destruct(YfS _ _ _ _ _ Pre)as(last&Run&Eq).
pose proof(Yao _ _ YbxE(before_mark Ybxm Ybxc,b) (proj1 Mb)eq_refl _ _ Run)as Gl.
pose proof(f_equal snd Eq)as Et;change(globals last=globals t)in Et.
exists(Yac keys(p+r)%w);split;[unfold Yn;rewrite<-Et;change(FLOOKUP(globals last)(strlit "heap_ptr")=FLOOKUP(globals z)(strlit "heap_ptr"))in Gl;rewrite Gl,G,FLOOKUP_UPDATE;reflexivity|specialize(Space Fit);lia].
Qed.
End QaGP.
