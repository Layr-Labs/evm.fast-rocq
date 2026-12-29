From Candidate Require Import ProofBatch0095 ProofBatch0097 ProofBatch0096 ProofBatch0111 ProofBatch0098 ProofBatch0122 ProofBatch0070 ProofBatch0022 ProofBatch0034 ProofBatch0014 ProofBatch0007 ProofBatch0062 ProofBatch0083 ProofBatch0032 ProofBatch0084 ProofBatch0035 ProofBatch0000 ProofBatch0055 ProofBatch0024 ProofBatch0039 ProofBatch0124 ProofBatch0013 ProofBatch0003 ProofBatch0100 ProofBatch0081 ProofBatch0058 ProofBatch0001 ProofBatch0121 ProofBatch0089 ProofBatch0066 ProofBatch0002 ProofBatch0082 ProofBatch0085 ProofBatch0067 ProofBatch0036 ProofBatch0012 ProofBatch0123 ProofBatch0023 ProofBatch0006 ProofBatch0056 ProofBatch0021 ProofBatch0018 ProofBatch0054 ProofBatch0025 ProofBatch0063 ProofBatch0086 ProofBatch0059 ProofBatch0108 ProofBatch0011 ProofBatch0101 ProofBatch0099 ProofBatch0080 ProofBatch0045 ProofBatch0057 ProofBatch0040 ProofBatch0044 ProofBatch0114 ProofBatch0073 ProofBatch0104 ProofBatch0075 ProofBatch0047 ProofBatch0072 ProofBatch0046 ProofBatch0120 ProofBatch0078 ProofBatch0092 ProofBatch0009 ProofBatch0051 ProofBatch0043 ProofBatch0090 ProofBatch0064 ProofBatch0065 ProofBatch0010 ProofBatch0004 ProofBatch0077 ProofBatch0103 ProofBatch0091 ProofBatch0093 ProofBatch0076 ProofBatch0019 ProofBatch0094 ProofBatch0037 ProofBatch0074 ProofBatch0029 ProofBatch0068 ProofBatch0041 ProofBatch0106 ProofBatch0069 ProofBatch0020 ProofBatch0053 ProofBatch0119 ProofBatch0049 ProofBatch0117 ProofBatch0061 ProofBatch0038 ProofBatch0005 ProofBatch0026 ProofBatch0028 ProofBatch0060 ProofBatch0052 ProofBatch0071 ProofBatch0105.
From Galette.cakeml.compiler.encoders.asm Require asm.
From Galette Require Base Classical.
From Galette.HOL.src.n_bit Require words alignment.
From Galette.HOL.src.finite_maps Require finite_map alist.
From Galette.HOL.src.string Require string.
From Galette.cakeml.basis.pure Require mlstring.
From Galette.cakeml.pancake Require panLang.
From Galette.cakeml.pancake.semantics Require panSem panProps pan_commonProps.
From InitE.Guest Require Ast HostMemory.
From InitE.InitE Require SourceSemantics Parameters SourceAllocation Challenge NatE Observations SubmissionModel.
From Galette.HOL.src.list.src.list Require extra.
From Galette.HOL.src.n_bit.words Require lemmas.
From Galette.HOL.src.coretypes Require option.
From InitE.Baseline Require Submission.
From Galette.HOL.src.list.src Require list.
From Galette.cakeml.semantics.ffi Require ffi.

Module QcR4.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QCx QJj QbYF Qc1B Qbb8 QKx Qbc7 QH6 QNC QSF QcM3 Qkd Qd3 Qan QaJ Qap QgL QgF Qcb QXU Qbq QQ Qa8 Qab Qai QJ QcR2 QcR3 QcR0 QcQx Qaa QN QG QtX Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiJy sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->
forall q,Yex ev rec q ->YeC ev rec q ->cellP e ev rec q(memory e q) ->
YiJr e ev rec bs pl rows n bo arr tx log msg fence first sel q builder pre.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow q Clear Hand Cell.
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(Yn _ _ _ _ _ _ Site Rd)as Root.
pose proof(proj1(proj2(proj2 Clear)))as Level.
set(Layout:=fun x:S=>YdR x bs pl rows n bo arr tx log builder msg fence first/\
YkX e x bs tx msg fence first sel).
assert(Shift:forall x z,Yo2 x z ev ->Layout x ->Layout z).
{ intros x z D0(Ix&Lx);split.
- exact(YgTe x z _ _ _ _ _ _ _ _ _ _ _ _(proj1 D0)Ix).
- exact(Yib e x z _ _ _ _ _ sel Lx
(YhPx x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(Ygbe e ev ev ev ev ev ev rec q Fr Gap Clear Hand Layout Shift e false d M _
(YiJs e ev rec bs pl rows n bo arr tx log msg fence first sel q builder d false Level M Scratch Floor Fr Gap)
e r pre(reached_root _ _)_ Run Flow).
- intros site f args[->|(-> & ->)]Here.
+intros x p ls rt rr z At I Enter Body Fl.
destruct(YgI Yjh _ _ _ _ _ _ _ _ Root At Here)as(w&V&Hw).
exact(YiJw sel start e x z w ev rec args p ls rt rr q bs pl rows n bo arr tx log msg fence first builder
C V Hw(path_mapped _ _ _ _ M At)Fr Gap Clear I Enter Body Fl).
+exact(YiJx sel q input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder
site args D U P Site Rd DRun Low M Fr Gap Floor Order Seed Level Here).
- destruct Seed as((_&Buf&Ga) & (Ix&_) &_).
assert(Empty:YeP e e ev ev ev ev ev).
{ intros y(_&_&_&_&_&_&_&Bad&_);lia. }
exact(conj(conj(conj(conj Empty Cell)(conj Ix(Yof e e _ _ _ _ _ sel eq_refl)))(conj Buf Ga))
(fun _ _=>eq_refl)).
Qed.

Lemma YiJz sel input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
mapped e ->YH ev ->w2n rec+104<=w2n ev ->w2n YG<=w2n bs ->Yaj bs tx ->
Yb4 e Yc8 Yc7 YG ->
sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->
YNM e pre ev/\record_words e pre rec/\
YdR pre bs pl rows n bo arr tx log builder msg fence first/\
YkX e pre bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow.
pose proof(YiJy sel input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Rd DRun Low M Fr Gap Floor Order Scratch Seed pre r Run Flow)as Watch.
pose proof(proj1(proj1(proj1 Seed)))as Ex.
split.
- intros rec' q _ _ Cls Hand Cell.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
exact(proj2(proj1(proj1(proj1(Watch q Cls Hand Cell))))).
- destruct(Yj9 e ev rec 112 Fr Gap Ex eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.Ydn in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
destruct(Watch _ Cls Hand Cell)as(((_&Result) &_) &Words).
exact(conj Words Result).
Qed.
End QcR4.

Module QcR5.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QJj QKx Qef QH6 QcM3 Qau Qet Qan QaJ QbM Qaj QgL QbEJ Qcb Qbq Quo Qrk QpW QQ QbP Qab Qai QJ Qac Qag QcQy QgF QcQx QcR4 QcQv QeN Qaa QN QG QtX Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiK0 root stack tail l input ctxt s0 k lower(a u e:S)ev rec bs pl rows n bo arr tx log msg fence first builder d:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yl e=Yl a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
forall pre r,evaluate(creation_prefix d,e)=(r,pre) ->YaW r ->
YZj a pre ev rec tail/\YNM a pre ev/\record_words e pre rec/\
YdR pre bs pl rows n bo arr tx log builder msg fence first/\
YkX a pre bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb(Floor&Order&Ix&_)Target Chain pre r Run Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(Base:base_addr start=n2w sourceBase).
{ unfold start;cbn[base_addr set_clock];rewrite(Yae _ _ _ D);reflexivity. }
pose proof(YG6 start a YA M Base ltac:(vm_compute;reflexivity)Site)as Scratch.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
assert(ScratchE:Yb4 e Yc8 Yc7 YG).
{ unfold Yb4;rewrite(f_equal globals Ea:globals e=globals a);exact Scratch. }
assert(I:rjbL e ev rec e).
{ apply(rjbL_data e a e ev rec(f_equal(@Yy HostMemory.HostMemory)Ea)).
split;[split;[exact Ex|intros addr _;rewrite(f_equal memory Ea:memory e=memory a);reflexivity]|exact(conj Pb Arena)]. }
assert(Seed:sender_scan e ev rec bs pl rows n bo arr tx log msg fence first builder e).
{ exact(conj I(conj(conj(Yfo a e _ _ _ _ _ _ _ _ _ _ _ _ Ea Ix)
(YfT bs tx msg fence first a e ev Ea Target))(conj eq_refl(conj eq_refl(fun H=>H))))). }
destruct(YiJz(fun _ _=>True)input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Me Fr Gap Floor Order ScratchE Seed pre r Run Flow)as(Cells&Words&Index&Pack).
assert(Q:YNM a pre ev).
{ intros c q F G Clear Hand Cell.
assert(Mem:memory e=memory a)by exact(f_equal(@memory 64 _)Ea).
rewrite<-Mem;refine(Cells c q F G Clear Hand _).
rewrite Mem;exact(cellP_data a e ev c q _(f_equal(@Yy HostMemory.HostMemory)Ea)Cell). }
pose proof(Yib a e pre _ _ _ _ _ _(Yof a e _ _ _ _ _ _ Ea)Pack)as Pass.
exact(conj(YiJo a pre ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q Pass)
(conj Q(conj Words(conj Index Pass)))).
Qed.
End QcR5.

Module QcR6.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcQx QJj QZ1 QKx Qef QH6 QT Qke Qb3 Qet QaJ Qf5 QbM Qaj QgL QaU QXU Qrk QaN QQ QbP Qab Qai QJ Qac Qag QcR5 QcOQ QwE QcQv QeN Qaa QN QG QtX Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Definition YiK1(a e t:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:Prop:=
forall pre caller ls rt mid,
evaluate(creation_prefix d,e)=(None,pre) ->Yy pre=Yy caller ->
caller_path Yjh(YCs d)caller(Yff d)e ->
QJ.entry_call caller(strlit "generic_create")(creation_args d)YbB ls rt ->
reached(Yff d)e YbB(set_locals ls(dec_clock caller)) ->
Y0L caller(set_locals ls(dec_clock caller))mid t r ->
YZj a pre ev rec tail ->YNM a pre ev ->record_words e pre rec ->
YdR pre bs pl rows n bo arr tx log builder msg fence first ->
YkX a pre bs tx msg fence first(fun _ _=>True) ->
YZj a t ev rec tail.

Lemma creation_packet_exit root stack tail l input ctxt s0 k lower(a u e t:S)ev rec bs pl rows n bo arr tx log msg fence first builder d r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
Yl e=Yl a ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
YIo d e ev rec ->
evaluate(Yff d,e)=(r,t) ->Yaf r ->
YiK1 a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r ->
YZj a t ev rec tail/\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yay t ev rec).
Proof.
intros D start U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain Ctx Run Flow After.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Handler))as Me.
split.
2:{ intros ex Eq;subst r.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YiDH input ctxt s0 k lower a u e t d ev rec _ D U P Site Handler Body Low
Me Fr Gap Ctx Run eq_refl)as[(((St&_) &_) &_)|((v&Bad) &_)];[exact St|discriminate Bad]. }
pose proof(YiK0 root stack tail l input ctxt s0 k lower a u e ev rec bs pl rows n bo arr tx log msg fence first builder d
D U P Site Handler Body Low Ea Nest X Arena Pb Layout Target Chain)as Prefix.
assert(Shape:(exists v,r=Some(panSem.Return v)) \/ (exists ex,r=Some(Exception(strlit "EvmErr")ex))).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- left;exists ret;reflexivity.
- change(tag=strlit "EvmErr")in Flow;subst tag;right;exists ex;reflexivity. }
destruct(YQb e t d r Me Shape Run)as[(ex&Early)|(pre&caller&ls&rt&mid&Pre&Data&Path&Enter&At&Outcome)].
- exact(proj1(Prefix t _ Early eq_refl)).
- destruct(Prefix pre None Pre Logic.I)as(Fields&Cells&Words&Index&Pack).
exact(After pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Index Pack).
Qed.

Lemma YiK2 root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
(op=240 \/op=245) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached YA a(Yff d)e ->
Yl e=Yl a ->YIo d e ev rec) ->
(forall d e t r,op=(if d:bool then 245 else 240) ->reached YA a(Yff d)e ->
Yl e=Yl a ->YIo d e ev rec ->
evaluate(Yff d,e)=(r,t) ->Yaf r ->
YiK1 a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r) ->
Y7s op YA a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready After.
set(d:=(op=?245)%N).
assert(Kind:op=(if d then 245 else 240))by(unfold d;destruct Op as[->| ->];reflexivity).
assert(Decl:Yh(Yaz op)=Yff d)by(rewrite Kind;destruct d;reflexivity).
unfold Y7s;rewrite Decl.
assert(Exit:forall e t r,reached YA a(Yff d)e ->
Yl e=Yl a ->evaluate(Yff d,e)=(r,t) ->Yaf r ->
YZj a t ev rec tail/\
(forall ex,r=Some(Exception(strlit "EvmErr")ex) ->Yay t ev rec)).
{ intros e t r At Eq Run Flow.
pose proof(Ready d e Kind At Eq)as ContextE.
exact(creation_packet_exit root stack tail l input ctxt s0 k lower a u e t ev rec bs pl rows n bo arr tx log msg fence first builder d r
D U P Site At Body Low Eq Nest X Arena Pb Layout Target Chain ContextE Run Flow
(After d e t r Kind At Eq ContextE Run Flow)). }
split.
- intros h y v At Eq Run;exact(proj1(Exit h y _ At Eq Run Logic.I)).
- intros h y ex At Eq Run.
destruct(Exit h y _ At Eq Run eq_refl)as(Fields&Stack).
destruct(Stack ex eq_refl)as((V&C&E&_) &_).
exact(conj V(conj C(conj E Fields))).
Qed.
End QcR6.

Module Q7G.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QbJ QbVy QCx QYG QKx QbfV Qef QH6 QY QT Qke QcLL QcLx QcMW QcMa Qnk Qd3 Qan QaJ QZ QbF Qap Qbr QaF Q0y QgL QgF Qkb Qsz QQ Qa8 Qab QA1 QZs QVg Qai Qao QJ QcPN QhT Qaa QN QkE Qa2 QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Definition creation_cells(a x:S)ev:=
forall rec q,YH ev ->w2n rec+104<=w2n ev ->Yex ev rec q ->
YeC ev rec q ->(forall i,List.In i Yjv ->q<>(ev+n2w i)%w) ->
cellP a ev rec q(memory a q) ->cellP x ev rec q(memory a q).

Definition Ysa(a e o:S)ev rec bs pl rows n bo arr tx log builder msg fence first(x:S):=
qbb o ev rec x/\creation_cells a x ev/\record_words e x rec/\
YdR x bs pl rows n bo arr tx log builder msg fence first/\
YkX a x bs tx msg fence first(fun _ _=>True).

Lemma YiK3(a e o x z:S)ev rec:
YH ev ->w2n rec+104<=w2n ev ->qbb o ev rec x ->qbb o ev rec z ->
(forall q,w2n rec<=w2n q ->memory z q=memory x q) ->
creation_cells a x ev ->record_words e x rec ->
creation_cells a z ev/\record_words e z rec.
Proof.
intros Fr Gap Ix Iz High Quiet Words.
split.
- intros rec' q Fr0 G Cl Hand Away C.
pose proof(Quiet rec' q Fr0 G Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
refine(conj(proj1(proj1 Iz))(conj _(eq_trans(High q(proj1(proj2(proj2 Cl))))(proj2(proj2 Cell))))).
assert(Same:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply High.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite Same in E,F by auto;exact(proj1(proj2 Cell)base cap E F).
- intros i L0;rewrite<-(Words i L0);apply High.
rewrite Yq by(pose proof(w2n_lt ev);lia);lia.
Qed.

Lemma YiK4 input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YF h ev ->Ybh h ->
YdR h bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
YN site(strlit "get_account")args ->
Yhx(before_mark gc_m1 YbB)h
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "get_account")args.
Proof.
intros Decl start U P Site R DRun Low M Fr Gap Ev Emp Idx Target Floor Order Here x p ls rt r z Route
(Ix0&Quiet&Words&Index&Pack)Enter Body Fl.
assert(Iz:qbb o ev rec z).
{ refine(Yi3x input ctxt s0 k lower a u h o ev rec gc_m1 YbB site args
Decl U P Site R DRun Low M Fr Gap Here(sender_runtime h M _)x p ls rt r z Route Ix0 Enter Body Fl).
exists ev,bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first;auto. }
pose proof(Yac _ _ _ _ Route)as At.
destruct(Yi8F h x site args(proj1 M)At Here)as(Path& ->).
pose proof(proj1 Idx)as(hp&old&fresh&warm&Ptr&Align&Hi&_&_&_&Msg&First&_).
change(w2n hp<=scratchStart)in Hi.
destruct(YgkH h x ev bs tx msg fence first(proj1 M)Fr Ev Emp Target ltac:(lia)Path)
as(Clear&addr&KeyAt&Key0&_).
pose proof(Yi8G h x ev Fr Clear)as Outer.
destruct(YBE h x ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Outer)as(_&Pass).
pose proof(Ylm bs tx msg fence first h x addr Pass Key0)as Key.
pose proof Enter as(vs&Args&Lookup&_).
rewrite(proj1(path_mapped _ _ _ _ M At))in Lookup.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr&_).
cbn[sender_args extra.OPT_MMAP eval]in Args;rewrite KeyAt in Args;injection Args as<-.
destruct(YrZ a u h x z gc_m1 YbB site _ sender_args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
assert(Phase:YGd true x tx addr).
{ destruct(Ywd bs tx msg fence first x addr Key(proj2(proj2 Index)))as[[Band|Above]|[Res _]].
- left;exact(proj1(YfZ x bs tx addr(proj2(proj2 Index))(Yi5V x bs pl rows n bo arr tx log builder msg fence first addr Index Band))).
- left;left;exact(conj(proj1(proj2(proj2 Index)))Above).
- right;exact Res. }
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs0&_&Found&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
assert(Dn:YoJ(strlit "get_account")=true)by(vm_compute;reflexivity).
exact(YhN(strlit "get_account")Dn _ _ _ _ Lookup(set_locals ls(dec_clock x))z ex(proj1 Mx)Body). }
set(c:=set_locals ls(dec_clock x))in*.
pose proof(Yn _ _ _ _ _ _ Site Rp)as Into.
pose proof(Yim x c _ _ _ _ _ _ _ _ _ _ _ _ Index eq_refl eq_refl eq_refl)as Ic.
pose proof(Ylm bs tx msg fence first h c addr
(Yuy h x c _ _ _ _ _ eq_refl Pass)Key0)as Kc.
destruct(Yi61 input ctxt s0 k c z addr lower bs pl rows n bo arr tx log builder msg fence first rv
Decl Into U P Ic Addr Kc Floor Order Body Lz)as(_&Post&_).
destruct(YeV x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&HiSp).
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory x q).
{ intros qq B;exact(YIF input ctxt s0 k c z rv qq sp lower bs pl rows n bo arr tx log builder msg fence first
Decl Into(proj1 Ic)addr(readable_frame true x c tx addr eq_refl Phase)Addr Sp ltac:(lia)ltac:(lia)U P Body Lz). }
destruct(YiK3 a e o x z ev rec Fr Gap Ix0 Iz High Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(Yib a x z _ _ _ _ _ _ Pack _).
refine(Yib x c z _ _ _ _ _ _(Yof x c _ _ _ _ _ _ eq_refl)_).
exact(YiFg(fun _ _=>True)input ctxt s0 k c z rv lower bs pl rows n bo arr tx log builder msg fence first
Decl Into U P Body Lz Floor addr(Ywd bs tx msg fence first c addr Kc(proj2(proj2 Ic)))Addr Ic).
Qed.
End Q7G.

Module QcR7.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QcMT Quo QRN QCx QJj QZ1 Qc1B Qbb8 QKx QH6 QNC QY QU Qke QVy Qet QDW QgL QaU QgF QQ1 QXU Qbq QaN QQ QbP Qab QJ Qac Qag QcR6 QcQv QcQu QcQy QcQx QeN QN QtX Qav Qa6 Q7G Qbvb QbXs QbXq Qbvk Q0y.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiK5(a mid t:S)ev rec tail:
Yl t=Yl mid ->YZj a mid ev rec tail ->YZj a t ev rec tail.
Proof.
intros E;unfold YZj,YiJd,YCn,Yj.
now rewrite(f_equal memory E:memory t=memory mid).
Qed.

Lemma YiK6(s t:S)ev rec root stack tail l bs tx msg fence first:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l s ->Y8 s ->
Ycp s bs tx msg fence first((ev,rec)::tail) ->
creation_cells s t ev ->YkX s t bs tx msg fence first(fun _ _=>True) ->
YZj s t ev rec tail.
Proof.
intros Nest X(hp&fp&sp& (Hp&_) &_&Hi&_) (owns&R&Chain)Cells Pass.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Keep:Y02 s t ev).
{ intros x Own High.
destruct(Y5X s root stack ev rec tail l hp x Nest X Hp Hi Own High)as(Cls&Away&Cell).
destruct(YEg s root stack ev rec tail l hp Nest X Hp Hi x Own High)as(_&Hand&_).
exact(proj2(proj2(Cells rec x Fr Gap Cls Hand Away Cell))). }
pose proof(YhGl s t ev rec tail l Fr Gap X(fun x=>Cells rec x Fr Gap)Keep)as(Place&_).
refine(conj(conj _ Place)Keep).
intros p r I b len Seg q InQ.
destruct(Chain p r I b len Seg)as(Own&Floor).
exact(proj2(Pass owns R)b len q Own Logic.I Floor InQ).
Qed.

Lemma YiK7 root stack tail l(a mid post w:S)ev rec bs tx msg fence first r:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
creation_cells a mid ev ->YkX a mid bs tx msg fence first(fun _ _=>True) ->
Yl post=Yl mid ->mapped post ->
evaluate(QDW.after_started,post)=(r,w) ->YaW r ->
YZj a w ev rec tail.
Proof.
intros Nest X Arena Chain Quiet Pass E M Run Flow.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Q:creation_cells a post ev).
{ intros z q F G Cl H Away C.
exact(cellP_data mid post _ _ _ _(f_equal(@Yy HostMemory.HostMemory)E)(Quiet z q F G Cl H Away C)). }
apply(YiK6 a w ev rec root stack tail l bs tx msg fence first Nest X Arena Chain).
- intros z q F G Cl H Away C.
exact(Y1v _ post w ev z 1 _ q _ started_tail_checked M F G(proj1 Cl)(Q z q F G Cl H Away C)Run Flow).
- destruct(Yj9 a ev rec 112 Fr Gap(proj1 X)eq_refl)as(K&Hand&Unt&Lev&Cell).
assert(Cls:Yex ev rec(ev+n2w 112)%w).
{ refine(conj K(conj Unt(conj Lev _)));split;intro Alias;apply Qa6.Ydn in Alias;change(dimword 64)with 18446744073709551616 in*;lia. }
assert(Away:forall i,List.In i Yjv ->(ev+n2w 112)%w<>(ev+n2w i)%w).
{ intros i I E0;apply Qa6.Ydn in E0;change(dimword 64)with 18446744073709551616 in*;cbn[Yjv List.In]in I;intuition lia. }
pose proof(proj1(proj1(Q rec _ Fr Gap Cls Hand Away Cell)))as St.
refine(Yib a mid w _ _ _ _ _ _ Pass _).
refine(Yib mid post w _ _ _ _ _ _(Yof mid post _ _ _ _ _ _ E)_).
exact(YhPx post w _ _ _ _ _ _(refund_stack _ post w ev rec 1 _ started_tail_checked M Fr St Run Flow)).
Qed.

Definition YiK8(a mid:S)ev rec tail bs tx msg fence first(rr:option(result 64)):Prop:=
(creation_cells a mid ev/\YkX a mid bs tx msg fence first(fun _ _=>True)) \/
((rr=Some(panSem.Return(ValWord(n2w 1))) \/ (exists ex,rr=Some(Exception(strlit "EvmErr")ex))) /\
YZj a mid ev rec tail).

Definition YiK9(a e:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder:Prop:=
forall en mid rr,
reached(Yff d)e YbB en ->
evaluate(YbB,en)=(rr,mid) ->Yaf rr ->
YNM a en ev ->record_words e en rec ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
YkX a en bs tx msg fence first(fun _ _=>True) ->
YiK8 a mid ev rec tail bs tx msg fence first rr.

Lemma YiKA root stack l(a e t:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder r:
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->mapped e ->Yaf r ->
YiK9 a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder ->
YiK1 a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r.
Proof.
intros Nest X Arena Chain Me Flow Body pre caller ls rt mid Pre Data Path Enter At Outcome Fields Cells Words Ix Pass.
set(en:=set_locals ls(dec_clock caller))in*.
destruct(YXl d e en(proj1 Me)At)as(z&Exec&Eq).
rewrite Pre in Exec;injection Exec as<-.
assert(C:YNM a en ev).
{ intros c q Fr Gap Cl Hand Cell.
exact(cellP_data pre en _ _ _ _(f_equal(@Yy HostMemory.HostMemory)Eq)(Cells c q Fr Gap Cl Hand Cell)). }
assert(W:record_words e en rec).
{ intros i Hi;unfold Yj;rewrite(f_equal memory Eq:memory en=memory pre);exact(Words i Hi). }
pose proof(Yfo pre en _ _ _ _ _ _ _ _ _ _ _ _ Eq Ix)as Index.
pose proof(Yib a pre en _ _ _ _ _ _ Pass(Yof pre en _ _ _ _ _ _ Eq))as Pn.
clear Eq.
pose proof(fun rr Call F=>Body en mid rr At Call F C W Index Pn)as Step.
destruct Outcome as[(err& -> &Throw&Back)|(val&w&Call&Tail&Back)].
- apply(YiK5 a mid t ev rec tail Back).
destruct(Step _ Throw eq_refl)as[(Q&P)|(_&Result)];[|exact Result].
exact(YiK6 a mid ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Q P).
- set(post:=set_var(strlit "started")val(set_locals(locals caller)mid))in*.
assert(F:Yl post=Yl mid)by exact(QVy.frame_set_var mid _ val _).
apply(YiK5 a w t ev rec tail Back).
destruct(Step _ Call Logic.I)as[(Q&P)|([Eq|(ex&Eq)] &Result)].
+assert(Mp:mapped post)by exact(YQ _ _ _ _ Call(path_mapped _ _ _ _ Me At)).
assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiK7 root stack tail l a mid post w ev rec bs tx msg fence first r Nest X Arena Chain Q P F Mp Tail Go).
+injection Eq as E;subst val.
assert(Hs:Ya post(strlit "started")(n2w 1))
by(unfold Ya,post;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(Y1Z post w _ Hs Tail)as(ret& ->).
refine(YiK5 a mid w ev rec tail _ Result). rewrite(QDW.started_skip post w ret Hs Tail). exact F.
+discriminate Eq.
Qed.
End QcR7.

Module QPv.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qhh Qef QY QU Qan QgL QC7 QN QdF Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YUH(w:S)bs pl rows n bo arr tx log builder msg fence first:
Yvu w msg ->YdR w bs pl rows n bo arr tx log builder msg fence first ->
Ybu w bs pl rows n bo arr tx log builder msg fence first/\
w2n YG<=w2n bs/\
exists m ca sender sp fp,Ya w(strlit "cm")m/\
Yj w m 32=panSem.Word ca/\Ycb w bs tx msg fence first ca/\
Yj w m 16=panSem.Word sender/\Ycv bs tx msg fence first w sender/\
Ya w(strlit "child_mark")sp/\Ya w(strlit "child_mem_mark")fp/\
w2n m+176<=w2n sp/\FLOOKUP(globals w)(strlit "scratch_ptr")=Some(ValWord m) /\
FLOOKUP(globals w)(strlit "frame_mem_ptr")=Some(ValWord fp).
Proof.
intros(b&pl0&rows0&n0&bo0&arr0&t&log0&builder0&f&i&m&ca&sender&sp&fp&
(R0&_&Fields&Links) &_&Floor&Cm&Addr&K&Snd&Key&Rest) (R&_&Reads).
pose proof R as(hp&_&_&_&Ptr&_&_&_&Tx&Fence&Msg&Bound&B&T&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&B0&T0&_).
rewrite B in B0;injection B0 as<-;rewrite T in T0;injection T0 as<-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
assert(Move:forall k,Ycb w bs tx msg f i k ->Ycb w bs tx msg fence first k).
{ intros k(Al&Low&X& (h&old&fresh&warm&P&A&L&G&_&_&_&_&Tail) &Own).
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))). }
exists m,ca,sender,sp,fp.
refine(conj Cm(conj Addr(conj(Move ca K)(conj Snd(conj _ Rest))))).
destruct Key as[L|H];[now left|right;exact(Move sender H)].
Qed.
End QPv.

Module QcR8.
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
Import QbYd Qhh QbhM QXq Qya Qbex QbeN QKx Qef QCe Qb6 QeE QT QCB QU QcLE Qan QaJ Qaj Qu4 QgL QQ QbT Qa8 Qab Qai QJ Qac Qag Qb9 QcPN Qaa QN Qaq QdF QG QaQ Qbt QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Lemma YiKB {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
Ybu s bs pl rows n bo arr tx log builder msg fence first ->
Yaj bs tx ->YdR s bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros(R&Read&Floor&Links) (_&Gap).
refine(conj R(conj _ Read)).
destruct R as(hp&old&fresh&warm&Ptr&_&_&_&_&_&_&_&_&_&_&Tx&_&Group&_).
assert(Member:List.In(Build_record_table 40 52 56 8)tx_rows)by(unfold tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh _ Tx Member)as(pre&item&post&ListEq& (Slot&Size&_)).
assert(It:List.In item((old++fresh)++warm))by(apply in_or_app;left;apply in_or_app;right;rewrite ListEq;apply in_elt).
destruct(Links _ Member)as(h&row&H&Cell&Tr).
pose proof(proj2 Slot)as Field.
rewrite Field in Cell;injection Cell as Eq.
pose proof(Floor _ _ Member Field)as Bound.
pose proof(Ya7 s hp h item row(proj1(proj1 Group item It))(proj1 Tr)Eq)as Same;subst row.
exists hp,item;refine(conj Ptr(conj Slot(conj(conj(proj1(proj1 Group item It))(proj2 Tr))(conj Size _)))).
lia.
Qed.

Theorem YiKC input ctxt s0 k d en t bs pl rows n bo arr tx log builder msg fence first addr ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA d ->
reached YA d(Yh guestFn_modify_state_commit)en ->
Ybu en bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals en)(strlit "journal")=Some(ValWord log) ->
Ya en(strlit "addr")addr ->Ycv bs tx msg fence first en addr ->
evaluate(Yh guestFn_modify_state_commit,en)=(Some(panSem.Return ret),t) ->
YrJ en t bs tx msg fence first.
Proof.
intros D start Site Path(R&Ix&Fields&Links)J Arg Key Run.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Path))as Me.
destruct(YVU input ctxt s0 k d _ en bs pl rows n bo arr tx log builder msg fence first
D Site Path R J)as(Order&K&Before&After&Cap).
destruct Key as[Sep|Created].
- assert(Range:Yow tx addr).
{ destruct Sep as[Low|Hi];[left;lia|now right]. }
exact(proj2(YgUU en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Range Run)).
- exact(proj2(YgpL en t bs pl rows n bo arr tx log builder msg fence first ret addr
Me R Ix Fields Links Order K Before After J Cap Arg Created Run)).
Qed.
Local Abbreviation nonce:=(Yh guestFn_increment_nonce).

Theorem YiKD input ctxt initial k d(s t:S)ca lower bs pl rows n bo arr tx log builder msg fence first ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some initial ->
let boot:=set_clock k initial in
let Tables:=fun u:S=>Ybu u bs pl rows n bo arr tx log builder msg fence first in
let Key:=fun u:S=>Ycv bs tx msg fence first u ca in
reached QG.entry_call boot YA d ->reached YA d nonce s ->
YD QG.entry_call boot lower ->YC QG.entry_call boot lower ->
mapped s ->Tables s ->Ya s(strlit "addr")ca ->Key s ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->evaluate(nonce,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YkX s t bs tx msg fence first(fun _ _=>True).
Proof.
intros D boot Tables Key Root Rd U P M I Addr K J Floor Call Time.
pose proof(proj1(YVU input ctxt initial k d _ s bs pl rows n bo arr tx log builder msg fence first D Root Rd(proj1 I)J))as Order.
pose proof(YiKB s bs pl rows n bo arr tx log builder msg fence first I Order)as IxS.
pose proof(Yn _ _ _ _ _ _ Root Rd)as Site.
assert(Read:forall g z val,reached nonce s(Yh guestFn_get_account)g ->
Yl g=Yl s ->Ya g(strlit "addr")ca ->
evaluate(Yh guestFn_get_account,g)=(Some(panSem.Return val),z) ->
Tables z/\Key z/\YkX s z bs tx msg fence first(fun _ _=>True)).
{ intros g z val At E Arg Get.
pose proof(Yel s g bs pl rows n bo arr tx log builder msg fence first
(f_equal Yy E)(f_equal memaddrs E)(f_equal be E)I)as L.
pose proof(Ya6 _ _ _ _ _ _ _ _ At Call Get)as Tl.
pose proof(Yn _ _ _ _ _ _ Site At)as Visit.
assert(Kg:Key g).
{ destruct K as[Sep|Created];[now left|right].
exact(Yb9 s g _ _ _ _ _ _(Ya1 s g _ _ _ _ _ E)Created). }
assert(Both:Tables z/\Yb6 g z bs tx msg fence first/\
(forall a,YB msg 176 a ->memory z a=memory g a)).
{ destruct Kg as[Sep|Created].
- destruct(YZ6 input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Sep Floor Get ltac:(lia))as(New&Keep&Words);auto.
- destruct(YYJ input ctxt initial k g z ca lower bs pl rows n bo arr tx log builder msg fence first val
D Visit U P L Arg Created Floor Get ltac:(lia))as(New&Keep&Words);auto. }
destruct Both as(New&Keep&Words).
split;[exact New|split].
- destruct Kg as[Sep|Created];[now left|right];exact(Yb9 g z _ _ _ _ _ _ Keep Created).
- refine(Yib s g z _ _ _ _ _ _(Yof s g _ _ _ _ _ _ E)_).
exact(YiFg(fun _ _=>True)input ctxt initial k g z val lower bs pl rows n bo arr tx log builder msg fence first
D Visit U P Get ltac:(lia)Floor ca(Ywd bs tx msg fence first g ca Kg(proj1(proj2 L)))Arg
(Yim s g _ _ _ _ _ _ _ _ _ _ _ _ IxS(f_equal Yy E)(f_equal memaddrs E)(f_equal be E))). }
unshelve epose proof(YghX s t ret ca M Addr _ Call)as Case.
2:destruct Case as(g&z&val&u&last&v&hp&top&Visit&E&Arg&Get&At&A&Fresh&Frame&Body&End).
{ intros g z val V E Arg Get.
destruct(proj1(proj1(Read g z val V E Arg Get)))as(ptr&old&fresh&warm&Ptr&Align&Lim&_).
exists ptr;auto. }
destruct(Read g z val Visit E Arg Get)as((Live&Ix&Ord&Links) &Kz&Rz).
pose proof(Yr0 z u bs pl rows n bo arr tx log builder msg fence first hp top Live Ix Ord Links Frame)as New.
assert(Ku:Key u).
{ destruct Kz as[Sep|Created];[now left|right].
exact(Yb9 z u _ _ _ _ _ _(fun X H=>proj1(Yxt z u _ _ _ _ _ hp top Frame X H))Created). }
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
assert(Ju:FLOOKUP(globals u)(strlit "journal")=Some(ValWord log)).
{ rewrite(dispatch_journal input ctxt initial k d _ u _ D Root Path(proj1 journal_globals_fixed)),
<-(dispatch_journal input ctxt initial k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
pose proof(YiKC input ctxt initial k d u last bs pl rows n bo arr tx log builder msg fence first ca v
D Root Path New Ju A Ku Body)as Move.
refine(Yib s z t _ _ _ _ _ _ Rz _).
pose proof(Yp2 z u t _ _ _ _ _(Yxt z u _ _ _ _ _ hp top Frame)
(Yp2 u last t _ _ _ _ _ Move(YvF last t _ _ _ _ _ End)))as Tail.
intros X Rx;destruct(Tail X Rx)as(Rt&Fix0);split;[exact Rt|].
intros ptr len q Part _ H Cell;exact(Fix0 ptr len Part H q Cell).
Qed.
End QcR8.

Module QcR9.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import Qhh Qya Qc1e QKx QCe Qbep QeE QkY QY QU QcLF QIG QcLN Qan QaJ QQ QbT Qab Qai QJ QcR8 Qaa QN QdF QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiKE bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower(d u s z:S):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA d ->reached YA d Yge s ->
evaluate(YA,d)=(None,u) ->lower<=clock u ->
mapped s ->Ybu s bs pl rows n bo arr tx log builder msg fence first ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->w2n YG<=w2n bs ->
Ya s(strlit "cm")m ->Yj s m 32=panSem.Word ca ->Ycb s bs tx msg fence first ca ->
Ya s(strlit "kind")(n2w 2) ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m) ->
evaluate(Yge,s)=(None,z) ->
YkX s z bs tx msg fence first(fun _ _=>True).
Proof.
intros D start U P Root Rd DRun Cut M T J Floor Cm Cell K Kind Sp Pre.
destruct(Yi47 s z m ca(proj1 M)Cm Kind Cell Pre)as
(a&b&c&v&e&f&A& (At&_&ret&Del) &B& (Ct&Addr&rv&Mark) &E& (Et&Arg&r&Inc) &F).
pose proof(Yn _ _ _ _ _ _ Rd At)as Ra.
pose proof(Yn _ _ _ _ _ _ Rd Et)as Re.
pose proof(path_mapped _ _ _ _ M At)as Ma.
pose proof(path_mapped _ _ _ _ M Ct)as Mc.
assert(Jd:FLOOKUP(globals d)(strlit "journal")=Some(ValWord log)).
{ rewrite<-(dispatch_journal input ctxt s0 k d _ s _ D Root Rd(proj1 journal_globals_fixed));exact J. }
destruct(Ynz s a bs pl rows n bo arr tx log builder msg fence first ca A T K)as(Ta&Ka).
destruct(Yi3c input ctxt s0 k d a b bs pl rows n bo arr tx log builder msg fence first ca ret
D Root Ra Ma Ta Ka(eq_trans(dispatch_journal input ctxt s0 k d _ a _ D Root Ra(proj1 journal_globals_fixed))Jd)Del)
as(Tb&Kb&Step&High&DelKeep).
destruct(Ynz b c bs pl rows n bo arr tx log builder msg fence first ca B Tb Kb)as(Tc&Kc).
destruct(YSf c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)
as(Tv&Keep&Hi&MarkKeep).
pose proof(Yb9 c v bs tx msg fence first ca Keep Kc)as Kv.
destruct(Ynz v e bs pl rows n bo arr tx log builder msg fence first ca E Tv Kv)as(Te&Ke).
pose proof(Ya6 _ _ _ _ _ _ _ _ Re DRun Inc)as Time.
pose proof(path_mapped _ _ _ _ M Et)as Me.
assert(Je:FLOOKUP(globals e)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k d _ e _ D Root Re(proj1 journal_globals_fixed))Jd).
pose proof(YhQe c v bs pl rows n bo arr tx log builder msg fence first ca rv Mc Tc Addr Kc Mark)as Marked.
pose proof(YiKD input ctxt s0 k d e f ca lower bs pl rows n bo arr tx log builder msg fence first r
D Root Re U P Me Te Arg(or_intror Ke)Je Floor Inc ltac:(lia))as Nonce.
refine(Yib s e z _ _ _ _ _ _ _
(Yib e f z _ _ _ _ _ _ Nonce(Yof f z _ _ _ _ _ _ F))).
assert(Move:YrJ s e bs tx msg fence first).
{ refine(Yp2 s a e _ _ _ _ _(YvF s a _ _ _ _ _ A)_).
refine(Yp2 a b e _ _ _ _ _(proj2 Step)_).
refine(Yp2 b c e _ _ _ _ _(YvF b c _ _ _ _ _ B)_).
exact(Yp2 c v e _ _ _ _ _ Marked(YvF v e _ _ _ _ _ E)). }
intros X Rx;destruct(Move X Rx)as(Re' &W);split;[exact Re'|].
intros ptr len q Part _ H Loc;exact(W ptr len Part H q Loc).
Qed.
End QcR9.

Module QcRA.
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
Import Qbg Qhh Qc1H Qc1B Qc7q QKx QNC Qb6 QT QU Qan Qaj QgL QQ Qab QVg Qai QJ QN QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Theorem YiKF sel input ctxt s0 k(en z:S)ret lower bs pl rows n bo arr tx log builder msg fence first target sp:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_is_account_alive)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock z ->w2n YG<=w2n bs ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
Ya en(strlit "addr")target ->Ycb en bs tx msg fence first target ->
FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
evaluate(Yh guestFn_is_account_alive,en)=(Some(panSem.Return ret),z) ->YkX en z bs tx msg fence first sel/\
(forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Time Sponge Ix Addr Created Sp Low Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Visit)as M.
rewrite evaluate_eqn in Run;cbn[Yh body guestFn_is_account_alive evaluate_body]in Run.
destruct(extra.OPT_MMAP _ _)as[vs|]eqn:A in Run;[|discriminate Run].
destruct(lookup_code _ _ _)as[[b[ls rt]]|]eqn:L in Run;[|discriminate Run].
destruct(clock en=?0)eqn:Tick in Run;[discriminate Run|apply N.eqb_neq in Tick].
rewrite fix_clock_evaluate in Run.
assert(Enter:QJ.entry_call en(strlit "get_account_optional")[Var Local(strlit "addr")]b ls rt)by(exists vs;auto).
cbn[extra.OPT_MMAP eval]in A;rewrite Addr in A;injection A as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Enter with QJ.entry_call _ _ _ _ ?bindings _=>set(x:=set_locals bindings(dec_clock en))in Run end.
assert(At:reached QG.entry_call start(Yh guestFn_get_account_optional)x)
by(eapply reached_child;[exact Visit|cbn[Yh body guestFn_is_account_alive];econstructor;exact Enter]).
lazymatch type of Run with context[evaluate(?b,x)]=>change b with(Yh guestFn_get_account_optional)in Run end.
destruct(evaluate(Yh guestFn_get_account_optional,x))as[[r|]y]eqn:B in Run;[destruct r|];try discriminate Run.
destruct(_&&_)%bool in Run;[|discriminate Run].
lazymatch type of Run with context[evaluate(?q,?st)]=>set(u:=st)in Run;set(tail:=q)in Run end.
destruct(evaluate(tail,u))as[result last]eqn:Rest in Run;injection Run as -> <-.
pose proof(evaluate_clock _ _ _ _ Rest)as Ck;change(clock last<=clock y)in Ck.
pose proof(Yim en x bs pl rows n bo arr tx log builder msg fence first Ix eq_refl eq_refl eq_refl)as I.
pose proof(Yb9 en x bs tx msg fence first target(Ya1 en x _ _ _ _ _ eq_refl)Created)as Cx.
destruct(Yk3 x bs tx msg fence first target Cx(proj2(proj2 I)))as(Tx&Bl).
pose proof(YhaH sel input ctxt s0 k x y _ lower bs pl rows n bo arr tx log builder msg fence first
D At U P B(N.le_trans _ _ _ Time Ck)Sponge target Tx Bl eq_refl(proj1 I))as Keep.
pose proof(YQ _ _ _ _ B M)as My.
assert(Check:arithmetic_read_only(arithmetic_reader 12)tail=true)by(vm_compute;reflexivity).
pose proof(Ydk _(YbQ 12)_ Check u last _(proj1 My)Rest)as Data.
destruct(evaluate_invariants _ _ _ _ Rest)as(Dom&_&Byte&_).
split.
2:{ intros q G.
change(memory last q=memory en q).
rewrite(f_equal fst Data:memory last=memory u).
exact(Yi3e input ctxt s0 k x y target _ q sp lower bs pl rows n bo arr tx log builder msg fence first
D At(proj1 I)(or_intror Tx)eq_refl Sp G(N.le_trans _ _ _ Low G)U P B(N.le_trans _ _ _ Time Ck)). }
refine(Y3r en last _ _ _ _ _ _ sel _ _);[reflexivity|].
refine(Yib en y last _ _ _ _ _ sel(Yib en x y _ _ _ _ _ sel(Yof en x _ _ _ _ _ sel eq_refl)Keep) (YhPx y last _ _ _ _ _ sel(refund_memory y last _))).
refine(conj(f_equal snd Data)(conj Dom(conj Byte _)));intros;exact(f_equal(fun mem=>mem _) (f_equal fst Data:memory last=memory u)).
Qed.
End QcRA.

Module QcRB.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import QaA QKp QUv Qhh QKx Qb6 Qfn QY QU QcLf QcLe Qly Qap QgL Quo QQ QR1 Qbn Qac QN Qas Qad Qcp Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem creation_warm_packet sel {F}(s t:state 64 F)ev bs pl rows n bo arr tx log builder msg fence first ca:
mapped s ->YH ev ->FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->
Yj s ev 168=Yj s msg 152 ->YjK s msg 152 ->
Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
evaluate(YtF,s)=(None,t) ->
YkX s t bs tx msg fence first sel/\
(forall q,w2n Yz<=w2n q ->memory t q=memory s q).
Proof.
intros M Fr Ev Link Tr K Created I Run.
destruct(proj1 I)as(hp&old&fresh&warm&Ptr&_&Lim&_).
destruct(Tr hp Ptr)as(r&Slot&Row).
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
destruct(Yi4n s t ev(Yx r)ca M K Ev(conj D(eq_trans Link Slot))Run)
as(en&fin&rv&Entry&Exit&Names&Tab&Key&V&SetCall).
pose proof(Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ Entry I)as(Rm&Cache&Idx).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(SlotE:Yj en msg 152=Word(Yx r))by(rewrite(f_equal(fun x=>Yj x msg 152)Entry:Yj en msg 152=Yj s msg 152);exact Slot).
assert(H:Yo en hp)by(change(Yo(Yl en)hp);rewrite Entry;exact Ptr).
pose proof(YhG s en hp r(f_equal memory Entry)(f_equal memaddrs Entry)(f_equal be Entry)Row)as Re.
pose proof(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ Entry)Created)as Ce.
pose proof(Yi4l en bs tx msg fence first ca hp r Ce SlotE H(proj1 Re))as Query.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
split.
- intros X Old.
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yid en bs tx msg fence first O X Rm
(Ya1 s en _ _ _ _ _ Entry X Old))as Joined.
assert(Bs:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(Tx:Both tx 72)by(left;left;right;split;reflexivity).
assert(Msg:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Yi4m en fin bs tx msg fence first r hp ca(n2w 1)rv Both Bs Tx Msg
Me Joined(or_introl SlotE)Re H Query Tab Key V SetCall)as(Post&Keep&_).
split.
+exact(Yej t bs tx msg fence first X Both
(Yg7 fin t bs tx msg fence first Both Exit Post)(fun b len I=>or_intror I)).
+intros b len q Part _ _ Cell.
rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin), (Keep b len q(or_intror Part)Cell).
now rewrite(f_equal(@memory 64 _)Entry:memory en=memory s).
- intros q Hi;rewrite(f_equal(@memory 64 _)Exit:memory t=memory fin).
rewrite(YeYu en fin hp r ca(n2w 1)rv Re H Lim Me Tab Key V SetCall q Hi).
now rewrite(f_equal(@memory 64 _)Entry:memory en=memory s).
Qed.
End QcRB.

Module QcRC.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import SourceSemantics Parameters.
Import extra.
Import QbJ QaB QUv Qhh QKx QY QT QU Qke QcLf QcLg Qly Qap Qbr Quo Qsz QQ QjV Qao QJ Qac Q7G QcRB QhT Qjh QN QkE Qa2 Q63 Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiKG(s z:S)p ls rt rv:
mapped s ->QJ.entry_call s(strlit "warm_address")QUv.YnO p ls rt ->
evaluate(p,set_locals ls(dec_clock s))=(Some(panSem.Return rv),z) ->
exists t,evaluate(YtF,s)=(None,t) /\Yl t=Yl z.
Proof.
intros M(vs&Args&Look&Tick)Run.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof Look as L;unfold lookup_code in L;rewrite(proj1 M),Fn in L.
destruct(_&&_)%bool in L;[injection L as<- _<-|discriminate L].
assert(Value:rv=ValWord(n2w 0)).
{ set(en:=set_locals ls(dec_clock s))in*.
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),en)=(Some(panSem.Return rv),z))in Run.
destruct(YaD warm_mark _ en z rv eq_refl Run)as(mid&Write&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;[injection End as E _;exact(eq_sym E)|discriminate End]. }
subst rv;apply N.eqb_neq in Tick.
unfold YtF;rewrite evaluate_eqn;cbn[evaluate_body];rewrite Args,Look,Tick,fix_clock_evaluate,Run.
assert(OK:bool_decide(shape_of(ValWord(n2w 0:word 64))=One)=true)by(apply bool_decide_spec;reflexivity). rewrite OK. eexists;split;reflexivity.
Qed.

Lemma YiKH(a e o s:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
mapped s ->YH ev ->w2n rec+104<=w2n ev ->
Yj s ev 168=Yj s msg 152 ->YjK s msg 152 ->
Ya s(strlit "contract_address")ca ->Ycb s bs tx msg fence first ca ->
YN site(strlit "warm_address")args ->
Yhx(before_mark gc_m2 YgH)s
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "warm_address")args.
Proof.
intros M Fr Gap Link Tr K Created Here x p ls rt r z Route(Ix&Quiet&Words&Idx&Pack)Enter Body Fl.
assert(E:x=s/\args=QUv.YnO).
{ change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(u&_&L)]];[contradiction Here| |].
- destruct(YeQF _ _ _ _ _ _ L)as[[-> ->]|(dst&tag&key&h&body&ls' &rt' &exn&u&sh&Eq&_)];[|discriminate Eq].
split;[reflexivity|symmetry;exact(proj2 Here)].
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)). }
destruct E as[-> ->].
pose proof(Yi4r s o ev rec site _ M Fr Gap
(Yi4q s ev bs pl rows n bo arr tx log builder msg fence first(proj1 Idx)Link)Here
s p ls rt r z Route Ix Enter Body Fl)as Iz.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
destruct Enter as(vs&_&Look&_);rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr&_&Addr& ->).
exact(Y18(set_locals ls(dec_clock s))z ex(proj1 M)Body). }
destruct(YiKG s z p ls rt rv M Enter Body)as(t&Run&Exit).
pose proof(proj1(proj1 Ix))as Ex.
pose proof(proj1(proj1 Ex))as Ev.
destruct(YeV s ev rec Ex)as(sp&_&Low&High).
destruct(Y6S s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)
as(_&_&It&_).
destruct(creation_warm_packet(fun _ _=>True)s t ev bs pl rows n bo arr tx log builder msg fence first ca M Fr Ev Link Tr K Created Idx Run)
as(Pass&Above).
assert(H:forall q,w2n rec<=w2n q ->memory z q=memory s q).
{ intros q I;rewrite<-(f_equal memory Exit:memory t=memory z);apply Above;change(w2n Yz)with scratchStart;lia. }
destruct(YiK3 a e o s z ev rec Fr Gap Ix Iz H Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj(Yfo t z _ _ _ _ _ _ _ _ _ _ _ _(eq_sym Exit)It)_)))).
refine(Yib a s z _ _ _ _ _ _ Pack _).
exact(Yib s t z _ _ _ _ _ _ Pass(Yof t z _ _ _ _ _ _(eq_sym Exit))).
Qed.
End QcRC.

Module QcRD.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc1B QOu QKx QNC Qar QY QT Qog QU QZ Qap QaK QaG QbU Q0y Qbq Qkb Qsu QQ QqE Qhz Q5v Qag Q7G Qkw QN Qay Qa6.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma YiKI(x z:S):
YH ev ->w2n rec+104<=w2n ev ->
globals z=globals x ->memaddrs z=memaddrs x ->be z=be x ->
(forall q,(forall i,List.In i(184::Yjv) ->q<>(ev+n2w i)%w) ->memory z q=memory x q) ->
Live x ->qbb o ev rec z ->Live z.
Proof.
intros Fr Gap G D B Keep(Ix&Quiet&Words&Idx&Pack)Iz.
assert(Low:Yle x z).
{ refine(conj G(conj D(conj B _))).
intros q H;apply Keep;intros i I;apply Yp5;[exact Fr|cbn[Yjv List.In]in I;intuition lia|lia]. }
refine(conj Iz(conj _(conj _(conj _ _)))).
- intros rec' q F Gp Cl Hand Away C.
pose proof(Quiet rec' q F Gp Cl Hand Away C)as Cell.
pose proof(proj1(proj2(proj1(proj1(proj1 Ix)))))as R.
pose proof(proj1(proj2(proj1(proj1 Cell))))as R'.
rewrite R in R';injection R' as<-.
refine(conj(proj1(proj1 Iz))(conj _ _)).
+assert(Eq:forall j,List.In j[8;232] ->Yj z ev j=Yj x ev j).
{ intros j J;unfold Yj;apply Keep;intros i I Eq;apply Ydn in Eq;
cbn[Yjv List.In]in J,I;change(dimword 64)with 18446744073709551616 in*;intuition lia. }
intros b c H K;rewrite Eq in H,K by(cbn;auto);exact(proj1(proj2 Cell)b c H K).
+refine(eq_trans(Keep q _) (proj2(proj2 Cell))).
intros i[<-|I];[apply(proj1 Hand);cbn;auto 8|exact(Away i I)].
- intros i L;rewrite<-(Words i L);unfold Yj;apply Keep.
intros j J E;apply(f_equal w2n)in E.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
assert(j<280)by(cbn[Yjv List.In]in J;intuition lia).
rewrite !Yq in E by(change(dimword 64)with 18446744073709551616;lia);lia.
- exact(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1(proj1(proj1 Ix))))Idx)(fun k _=>f_equal(fun g=>FLOOKUP g k)G)
ltac:(now rewrite G)D B(proj2(proj2(proj2 Low))))).
- exact(Yib a x z _ _ _ _ _ _ Pack
(YhPx x z _ _ _ _ _ _(refund_memory x z Low))).
Qed.

Lemma YiKJ(x z:S):
YH ev ->w2n rec+104<=w2n ev ->Yy z=Yy x ->
memaddrs z=memaddrs x ->be z=be x ->Live x ->Live z.
Proof.
intros Fr Gap E D B L.
exact(YiKI x z Fr Gap(f_equal snd E:globals z=globals x)D B
(fun q _=>f_equal(fun m=>m q)(f_equal fst E:memory z=memory x))L(Ypa o x z ev rec E(proj1 L))).
Qed.

Lemma YiKK(x z:S)dst val r:
YH ev ->w2n rec+104<=w2n ev ->Yvn[64;72;184]dst val=true ->
Live x ->evaluate(panLang.Store dst val,x)=(r,z) ->YaW r ->Live z.
Proof.
intros Fe Gap Sp L Body Fl.
pose proof(proj1 L)as Ix.
pose proof(YfzO x z o ev rec _ _ _ Sp Fe Gap Ix Body Fl)as Iz.
destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
pose proof Body as E;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval x dst)as[[[ptr]| |]|]eqn:A,(eval x val)as[w|]eqn:V;try(injection E as<- <-;cbn in Fl;contradiction).
destruct(mem_stores _ _ _ _)eqn:St in E;try(injection E as<- <-;cbn in Fl;contradiction).
injection E as<- _.
destruct(YAb _ _ _ x ev ptr w Sp(proj1(proj1(proj1(proj1 Ix))))A V)as(i&wv&In& -> & ->).
refine(YiKI x z Fe Gap(proj2(Ybj _ _ _ _ Body))D B _ L Iz).
intros q Free;apply(proj2(proj2(YbH _ _ _ _ _ _ A V Body)));apply Free.
cbn[List.In Yjv]in In|-*;tauto.
Qed.

Lemma YiKL(x z:S)r:
mapped x ->YH ev ->w2n rec+104<=w2n ev ->Live x ->
evaluate(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)],x)=(r,z) ->YaW r ->Live z.
Proof.
intros Mx Fe Gap L Run Flow.
pose proof(YfzN x z o ev rec r Mx Fe Gap(proj1 L)Run Flow)as Iz.
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
pose proof(proj1(proj1(proj1 L)))as Sx.
pose proof(proj1 Sx)as(Ev&Cur& (empty&Empty) &_).
assert(Safe:@YDu HostMemory.HostMemory(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])).
{ assert(Ck:evm_error_free(evm_safe_callee 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])=true)by(vm_compute;reflexivity).
exact(YAd _(Ym7 16)(panLang.Call(Some(None,None))(strlit "set_retdata")[Var Local(strlit "empty");panLang.Const(n2w 0)])Ck). }
assert(NR:Qay.normal_or_return r).
{ destruct r as[[| | | |rv|tag ex|evt]|];cbn;auto;try contradiction Flow.
change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Safe x z ex(proj1 Mx)Run). }
destruct(YbC _ _ x z r Run NR)as(vs&p&ls&sh&out&u&Args&Look&Body&_& ->).
cbn[extra.OPT_MMAP eval]in Args.
destruct(FLOOKUP(locals x)(strlit "empty"))as[ve|]eqn:Le;[|discriminate Args].
injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "set_retdata")=Some([(strlit "p",One);(strlit "n",One)],(Yh guestFn_set_retdata,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mx),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?entry)=_=>destruct(Y6L entry u ev empty out ltac:(unfold Ya;cbn[set_locals locals];vm_compute;reflexivity)Ev Empty Body)as(G&Keep)end.
lazymatch type of Iz with qbb _ _ _ ?y=>refine(YiKI x y Fe Gap G D B _ L Iz)end.
intros q Free;apply Keep;intros i I;apply Free;cbn[Yjv List.In]in I|-*;tauto.
Qed.
End LocalWrite.
End QcRD.

Module QcRE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qar Qap Q0y QT3 QbNF Qsu QQ Qab Q3O Qao Qbw Q7G QcRD QN Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma YiKM root(h:S)site f args:
mapped h ->YH ev ->w2n rec+104<=w2n ev ->
(f=strlit "charge_state_gas" \/f=strlit "credit_state_gas_refund") ->
YN site f args ->YcE root h Live site f args.
Proof.
intros M Fr Gap Kind Here x p ls rt r z At L Enter Run Flow.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof(proj1 L)as Ix.
pose proof Enter as(vs&_&Found&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
assert(Free:forall q,(forall i,List.In i(184::Yjv) ->q<>(ev+n2w i)%w) ->
forall i,List.In i[64;72;192] ->q<>(ev+n2w i)%w).
{ intros q H i I;apply H;cbn[Yjv List.In]in I|-*;tauto. }
destruct Kind as[->| ->].
- pose proof(YfzM root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)charge_lookup Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiKI a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap
(YfZU c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YGl c z ev _ YbNy r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 state_charge_writes_checked)(proj1(proj2 state_charge_writes_checked))
(proj2(proj2 state_charge_writes_checked))charge_cw Run q(Free q H)).
- pose proof(Yfz8 root h o ev rec site args M Fr Gap Here x p ls rt r z At Ix Enter Run Flow)as Iz.
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)YfZT Found)as ->.
set(c:=set_locals ls(dec_clock x))in*.
refine(YiKI a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fr Gap
(YfZV c z r(proj1 Mx)Run)D B _ L Iz).
intros q H;exact(YGl c z ev _[strlit "min"]r(proj1 Mx)
(proj1(proj1(proj1(proj1 Ix))))(proj1 credit_writes_checked)(proj1(proj2 credit_writes_checked))
(proj2(proj2 credit_writes_checked))credit_cw Run q(Free q H)).
Qed.
End LocalWrite.
End QcRE.

Module QcRF.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qeo QKx Qbb9 Qar Qap Qsu QQ Q5v Qao Qbw Q7G QmS QN QEo QkM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma YiKN root(h:S)site f args:
mapped h ->YH ev ->w2n rec+104<=w2n ev ->
YcH f=true ->YN site f args ->YcE root h Live site f args.
Proof.
intros M Fr Gap Check Here x p ls rt r z At L Enter Run Flow.
destruct L as(Ix&Quiet&W&Idx&Pack).
pose proof(proj1(proj1 Ix))as Sx.
pose proof(YVm root h o ev rec site f args M Fr Gap Check Here x p ls rt r z At Ix Enter Run Flow)as Iz.
destruct(YDi root h x ev rec M Fr site f args Check Here x p ls rt r z At
(conj(proj1 Sx)(conj(fun _ _=>eq_refl)(fun _ _=>eq_refl)))Enter Run Flow)as(_&Keys&Low).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&B&_).
refine(conj Iz(conj _(conj _(conj _ _)))).
- intros rec' q F G Cl Hand Away C.
pose proof(Quiet rec' q F G Cl Hand Away C)as Cell.
exact(YB6 root h ev rec' q _ M Fr G(proj1 Cl)site f args Check Here x p ls rt r z At Cell Enter Run Flow).
- intros i I.
exact(proj2(YgYp root h ev rec(rec+n2w i)%w _ M Fr Gap(or_introl(ex_intro _ i(conj I eq_refl)))
site f args Check Here x p ls rt r z At(conj Sx(W i I))Enter Run Flow)).
- refine(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1 Sx))Idx)_ _ D B Low)).
+intros k I;apply Keys;apply in_or_app;right;apply in_or_app;now left.
+apply Keys;now left.
- refine(Yib a x z _ _ _ _ _ _ Pack _).
apply YhPp.
+intros X R;refine(YiS x z _ _ _ _ _ _ R D B _ Low).
intros k I;apply Keys;apply in_or_app;now right.
+intros q _ H;exact(Low q H).
Qed.
End LocalWrite.
End QcRF.

Module QcRG.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qbg Qef Qar QyK Qe2 Qke Q8J Qan QaJ Qap Qbr QD5 Qbq QpP Qyx QQ Qa8 Qab Qai Qao QJ QcOL Q7G QcRE QcRD QcRF QcOK QhT QN Qa2 QG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma YiKO(s t:S)stmt r writers:
Yj3 YKc(YFe writers)stmt=true ->
mapped s ->YH ev ->w2n rec+104<=w2n ev ->Live s ->
(forall site f args,writers f=true ->YN site f args ->
Yhx stmt s Live site f args) ->
evaluate(stmt,s)=(r,t) ->YaW r ->Live t.
Proof.
intros Check M Fe Gap Init Writers Run Flow.
pose proof(fun x z=>YiKJ a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z Fe Gap)as T.
refine(YEc stmt s Live(fun p=>YKc p||arithmetic_read_only(arithmetic_reader 5)p)
(YEy(YFe writers))M(fun x z _=>T x z)_ _ Check r t Init Run Flow).
- intros q Kind x r0 z Route Full Body Fl.
pose proof(Yac _ _ _ _ Route)as At.
pose proof(path_mapped _ _ _ _ M At)as Mx.
apply orb_true_iff in Kind as[Sp|Read].
2:{ destruct(evaluate_invariants _ _ _ _ Body)as(D&_&B&_).
exact(T x z(Ydk _(YbQ 5)q Read x z r0(proj1 Mx)Body)D B Full). }
unfold YKc in Sp;apply Bool.orb_true_iff in Sp as[Rc|Sp].
+apply YfZL in Rc;subst q.
exact(YiKL a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z r0 Mx Fe Gap Full Body Fl).
+destruct q;try discriminate Sp.
exact(YiKK a e o ev rec bs pl rows n bo arr tx log builder msg fence first x z _ _ r0 Fe Gap Sp Full Body Fl).
- intros site f args Reg Here.
apply orb_true_iff in Reg as[Ar|Reg].
{ apply Ytg;exact(reader_invocation stmt s Live f Ar T M site args Here). }
unfold YFe in Reg;rewrite !orb_true_iff in Reg.
destruct Reg as[[[[Stack|Lt]|Cg]|Credit]|Wr].
+apply Ytg.
exact(YiKN a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap Stack Here).
+apply bool_decide_spec in Lt;subst f.
assert(Ar:arithmetic_reader 5(strlit "u256_lt")=true)by(vm_compute;reflexivity).
apply Ytg;exact(reader_invocation stmt s Live _ Ar T M site args Here).
+apply bool_decide_spec in Cg;apply Ytg.
exact(YiKM a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap(or_introl Cg)Here).
+apply bool_decide_spec in Credit;apply Ytg.
exact(YiKM a e o ev rec bs pl rows n bo arr tx log builder msg fence first stmt s site f args M Fe Gap(or_intror Credit)Here).
+exact(Writers site f args Wr Here).
Qed.
End LocalWrite.

Lemma YiKP input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
evaluate(before_mark gc_m1 YbB,h)=(r,t) ->YaW r ->
Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first t.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
refine(YiKO a e o ev rec bs pl rows n bo arr tx log builder msg fence first h t _ r YYI
(proj1 YiCu)M Fr Gap L _ Run Flow).
intros site f args Name Here;unfold YYI in Name;apply bool_decide_spec in Name;subst f.
destruct L as(((St&_) &_) &_&_&Ix&_).
destruct(proj1 St)as(Ev&_&Emp&_).
exact(YiK4 input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first site args
D U P Site R DRun Low M Fr Gap Ev Emp Ix Target Floor Order Here).
Qed.
End QcRG.

Module QcRH.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qef Qch Qsk Qar QjP QyK Qke Q8J Qan QaJ Qap Qbr QaU QCd Qbq QaN QQ Qa8 Qab Qai Qao QJ Qac Qag QcOL Q7G QcRG QcRD QcOK QhT QN QG QRT.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import SourceAllocation.

Section LocalWrite.
Context(a e o:S) (ev rec bs pl rows n bo arr tx log:word 64)(builder:Qar.builder_region)(msg fence first:word 64).
Local Abbreviation Live:=(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first).

Lemma YiKQ(en:S)p mark c yes b(s t:S)r arm:
mapped en ->YH ev ->w2n rec+104<=w2n ev ->
prefix_target mark[]p=Some(Seq(If c yes panLang.Skip)b) ->
(forall y v,evaluate(before_mark mark p,s)=(v,y) ->YaW v ->Live y) ->
Yj3 YKc(YFe arm)yes=true ->
(forall u,reached YbB en yes u ->forall site f args,arm f=true ->YN site f args ->
Yhx yes u Live site f args) ->
reached YbB en p s ->evaluate(p,s)=(r,t) ->Yaf r ->
Live t \/exists m last,reached YbB en b m/\Live m/\evaluate(b,m)=(r,last) /\Yl t=Yl last.
Proof.
intros M Fr Gap Cut Prefix L ArmSites Root Run Flow.
assert(Cases:evaluate(before_mark mark p,s)=(r,t) \/
exists u last,caller_path mark(Seq(If c yes panLang.Skip)b)u p s/\
reached YbB en(Seq(If c yes panLang.Skip)b)u/\evaluate(Seq(If c yes panLang.Skip)b,u)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgF _ _ _ _ Cut _ _ _ _ _ Root Run)as(u&last&Path&Site&_&Bind).
right;exists u,last;auto.
- exact(YDo _ _ _ Cut _ _ _ _ _ _ Root Run). }
pose proof(path_mapped _ _ _ _ M Root)as Ms.
assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
destruct Cases as[Pre|(u&last&Path&Site&Bind)];[left;exact(Prefix t r Pre Go)|].
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z&Back&Exit);rewrite Run in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
pose proof(Prefix pre None Exec Logic.I)as Ipre.
assert(Iu:Live u).
{ pose proof(path_mapped _ _ _ _ M Site)as Mu.
pose proof(YQ _ _ _ _ Exec Ms)as Mp.
refine(YiKJ a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre u Fr Gap
(eq_sym Data)_ _ Ipre).
- rewrite(proj2 Mu),(proj2 Mp);reflexivity.
- rewrite(reached_byte_order _ _ _ _ Site),(proj1(proj2(proj2(evaluate_invariants _ _ _ _ Exec)))),
(reached_byte_order _ _ _ _ Root);reflexivity. }
pose proof(reached_child _ _ _ _ _ _ Site(seq_left_run _ _ _))as SiteIf.
assert(Arm:forall m v,evaluate(If c yes panLang.Skip,u)=(v,m) ->YaW v ->Live m).
{ intros m v E G;rewrite evaluate_eqn in E;cbn[evaluate_body]in E.
destruct(eval u c)as[[[w]| |]|]eqn:Guard;try(injection E as<- <-;cbn in G;contradiction).
pose proof(reached_child _ _ _ _ _ _ SiteIf(branch_run _ _ _ _ _ Guard))as SiteB.
destruct(negb(bool_decide(w=n2w 0)))in E,SiteB.
- exact(YiKO a e o ev rec bs pl rows n bo arr tx log builder msg fence first u m _ v arm L(path_mapped _ _ _ _ M Site)Fr Gap Iu(ArmSites u SiteB)E G).
- rewrite evaluate_eqn in E;cbn[evaluate_body]in E;injection E as<- <-;exact Iu. }
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Rest)|(_&Test)].
- right;exists m,last;exact(conj(reached_child _ _ _ _ _ _ Site(seq_right_run _ _ _ _ Test))
(conj(Arm m None Test Logic.I)(conj Rest Exit))).
- left;exact(YiKJ a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Arm last r Test Go)).
Qed.
End LocalWrite.

Lemma YiKR input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached YbB h YgH m/\P m/\evaluate(YgH,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow.
destruct gc_cut1 as(C1&S1);rewrite S1 in C1.
refine(YiKQ a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ h t r
(fun _=>false)M Fr Gap C1 _(proj1(proj2 YiCu))_(reached_root _ _)Run Flow).
- intros y v;exact(YiKP input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first y v
D U P Site R DRun Low M Fr Gap Target Floor Order L).
- intros x _ site f args Bad;discriminate Bad.
Qed.

Lemma YiKS input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
YH ev ->w2n rec+104<=w2n ev ->YcB bs tx msg fence first h ev ->
w2n YG<=w2n bs ->Yaj bs tx ->
Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall m,reached YbB h YgH m ->
Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->
forall site f args,YNh f=true ->YN site f args ->
Yhx(before_mark gc_m2 YgH)m
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site f args) ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Fr Gap Target Floor Order L Reads Inc Run Flow.
destruct(YiKR input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r
D U P Site R DRun Low M Fr Gap Target Floor Order L Run Flow)as[Done|(m&last&Visit&Im&Rest&Exit)];[now left|].
destruct gc_cut2 as(C2&S2);rewrite S2 in C2.
destruct YiCu as(_&_&K&J).
assert(Prefix:forall y v,evaluate(before_mark gc_m2 YgH,m)=(v,y) ->YaW v ->
Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first y).
{ intros y v;exact(YiKO a e o ev rec bs pl rows n bo arr tx log builder msg fence first m y _ v YNh
K(path_mapped _ _ _ _ M Visit)Fr Gap Im(Reads m Visit Im)). }
destruct(YiKQ a e o ev rec bs pl rows n bo arr tx log builder msg fence first h _ _ _ _ _ m last r
YO4 M Fr Gap C2 Prefix J ltac:(intros x A site f args Name Here;unfold YO4 in Name;apply bool_decide_spec in Name;subst f;exact(Inc x A site args Here))Visit Rest Flow)as[Done|(y&z&Hit&Iy&Body&Final)].
- left;exact(YiKJ a e o ev rec bs pl rows n bo arr tx log builder msg fence first last t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)Done).
- right;exists y,z;exact(conj Hit(conj Iy(conj Body(eq_trans Exit Final)))).
Qed.
End QcRH.

Module QcRI.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QbJ QUv Qhh QKx Qb6 QT QU QcLY Qke Q8J QcLd QcLh QcMY QcLf QcLg Qnk Qly QaJ Qap Qbr QaU Quo Qsz QQ Qab Qai QjV Qao QJ Qac QcRA Q7G QcRC QcRH QhT Qjh Qaa QN QkE Qa2 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YiKT input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "is_account_alive")args ->
Yhx(before_mark gc_m2 YgH)s
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "is_account_alive")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi4s s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(Yi4h input ctxt s0 k lower a u s o ev rec gc_m2 YgH site args
D U P Site R DRun Low M Fr Gap Here(Yi4x s ev M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M At)as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&_&_&_&_&Rest)].
2:{ exfalso;exact(YgA _ _ _ _ _ _ Rest Here ltac:(vm_compute;reflexivity)). }
pose proof(proj2 Here)as Eq;subst args.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Names&Created&_).
assert(K:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Names;exact K0).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(YhN(strlit "is_account_alive")ltac:(vm_compute;reflexivity)_ _ _ _ Look(set_locals ls(dec_clock w))z ex(proj1 Mx)Body). }
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock w))in*.
pose proof(Yfo w en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 w en bs tx msg fence first ca(Ya1 w en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeV w ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
destruct(YiKF(fun _ _=>True)input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca sp
D V U P Lz Floor Index Addr Cx Sp Lo Body)as(Pass&High).
pose proof(proj1(Yi4a input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first ca
D V U P Body Lz Floor ltac:(pose proof(proj1 Order);lia)Index Cx Addr))as Post.
destruct(YiK3 a e o w z ev rec Fr Gap Ix0 Iz(fun q H=>High q ltac:(lia))Quiet Words)as(Q&W).
refine(conj Iz(conj Q(conj W(conj Post _)))).
refine(Yib a w z _ _ _ _ _ _ Pack _).
exact(Yib w en z _ _ _ _ _ _(Yof w en _ _ _ _ _ _ eq_refl)Pass).
Qed.

Lemma YiKU input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y5C h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjK h msg 152 ->
Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall m,reached YbB h YgH m ->
Y9b m ev bs tx msg fence first ca ->
Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first m ->
forall site args,YN site(strlit "account_deployable")args ->
Yhx(before_mark gc_m2 YgH)m
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args) ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Deploy Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_&_&_&Target&Floor&Order&_).
refine(YiKS input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first t r
D U P Site R DRun Low M Fr Gap Target Floor Order L _ Inc Run Flow).
intros m At Im site f args Name Here.
pose proof(proj2(Yi8L input ctxt s0 k lower a u h m ev bs tx msg fence first
D U P Site R DRun Low M Sender At)ca K Created Tr)as Seed.
pose proof(path_mapped _ _ _ _ M At)as Mm.
unfold YNh in Name;rewrite !orb_true_iff in Name;destruct Name as[[W|A]|B].
- apply bool_decide_spec in W;subst f.
destruct Seed as(pl1&rows1&n1&bo1&arr1&log1&b1&_&_&Link&T&Arg&C&_).
exact(YiKH a e o m ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
Mm Fr Gap Link T Arg C Here).
- apply bool_decide_spec in A;subst f.
exact(YiKT input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site(Yn _ _ _ _ _ _ R At)DRun Low Mm Fr Gap Seed Here).
- apply bool_decide_spec in B;subst f;exact(Deploy m At Seed Im site args Here).
Qed.
End QcRI.

Module QcRJ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QcLJ QbJ QME QUv Qhh QN7 Qb6 QT QU QcLY Qan QZ Qap QaF QgL Quo QQ Qa8 QA1 Qai QJ QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YiKV input ctxt s0 k lower(s z:S)b ls rt val ev bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start b(set_locals ls(dec_clock s)) ->
mapped s ->w2n YG<=w2n bs ->YdR s bs pl rows n bo arr tx log builder msg fence first ->
Ycb s bs tx msg fence first ca ->Ya s(strlit "contract_address")ca ->
Yaj bs tx ->YF s ev ->
QJ.entry_call s(strlit "is_account_alive")QUv.YnO b ls rt ->
evaluate(b,set_locals ls(dec_clock s))=(Some(panSem.Return val),z) ->lower<=clock z ->
let q:=set_var(strlit "alive")val(set_locals(locals s)z)in
YF q ev/\YdR q bs pl rows n bo arr tx log builder msg fence first/\
Ycb q bs tx msg fence first ca/\Ya q(strlit "contract_address")ca.
Proof.
intros D start U P At M Floor Ix Created K Order Ev(vs&Args&Look&_)Run Time.
rewrite(proj1 M)in Look.
assert(Fn:FLOOKUP Yi(strlit "is_account_alive")=Some([(strlit "addr",One)],(Yh guestFn_is_account_alive,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
set(en:=set_locals ls(dec_clock s))in*.
destruct(Yi4a input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first ca
D At U P Run Time Floor ltac:(pose proof(proj1 Order);lia) (Yfo s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created)Addr)
as(Post&Pass&_).
pose proof(Yb9 en z bs tx msg fence first ca Pass
(Yb9 s en bs tx msg fence first ca(Ya1 s en _ _ _ _ _ eq_refl)Created))as Cz.
set(q:=set_var(strlit "alive")val(set_locals(locals s)z)).
split.
- change(YF z ev);unfold YF.
rewrite(Y5r en z _(proj1 M)Run _(or_introl eq_refl));exact Ev.
- refine(conj(Yfo z q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Post)
(conj(Yb9 z q bs tx msg fence first ca(Ya1 z q _ _ _ _ _ eq_refl)Cz)_)).
unfold q,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact K.
Qed.

Lemma YiKW(s t:S)ev bs pl rows n bo arr tx log builder msg fence first ca:
YH ev ->YF s ev ->gas_step s t ev ->YY8 s t ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
Ycb s bs tx msg fence first ca ->Ya s(strlit "contract_address")ca ->
Ycb t bs tx msg fence first ca/\Ya t(strlit "contract_address")ca.
Proof.
intros Fr Act(G&D&B&W)Names Ix Created K.
assert(Outer:Y7J s t ev).
{ refine(conj D(conj B(conj _ _))).
- intros;rewrite G;reflexivity.
- intros a Range;apply W;intros i In ->.
destruct Fr as(Lo&Hi&_);change(scratchStart<=w2n ev)in Lo;change(w2n ev+280<=2965299200)in Hi;cbn in In.
rewrite Yq in Range by(change(dimword 64)with 18446744073709551616;lia);lia. }
destruct(YBE s t ev bs pl rows n bo arr tx log builder msg fence first(proj1 Ix)Outer)as(_&Pass).
split;[exact(YRA s t bs tx msg fence first ca Pass Created)|].
unfold Ya;rewrite Names by(left;reflexivity);exact K.
Qed.
End QcRJ.

Module QcRK.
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
Import panSem.
Import alist.
Import panProps.
Import asm.
Import Parameters.
Import alignment.
Import Parameters SourceSemantics.
Import SourceAllocation.
Import SourceSemantics.
Import SourceSemantics Parameters.
Import QaA Qbbp Qbbs Qbbv QKx Qb6 Qbc0 Qfn Qbc4 Qbbz Qb9E Qb9J QT QU QcLZ QcMe Qan QaF Qaj QgL Quo QQ QbT Qab Qai QJ Qgr Qac Qnx Qaa QN Qaq Qnw QG Qad Qae.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation root_read:=(Yh guestFn_ws_storage_root_of).

Theorem YiKX sel input ctxt s0 k(s t:S)ev sp key ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start deploy_checks s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(deploy_checks,s)=(Some(panSem.Return ret),t) ->lower<=clock t ->
YF s ev ->FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Ya s(strlit "addr")key ->Ye2 s bs 72 20 key ->
YdR s bs pl rows n bo arr tx log builder msg fence first ->
YkX s t bs tx msg fence first sel/\
(forall q,w2n sp<=w2n q ->memory t q=memory s q).
Proof.
intros D start At U P Run Low Act Sp Floor Sponge Key Bk Ix.
pose proof(proj1 Ix)as RM.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(YgbW _ _ _ _ _ _(reached_root _ _) (proj1 Ms)Key Run)
as[Eq|(x&y&a&b&r&q&Rx&Ex&Kx&Mark&Ra&Ea&Read&Et)].
{ split;[exact(Yof s t _ _ _ _ _ _ Eq)|].
intros q _;now rewrite(f_equal memory Eq:memory t=memory s). }
pose proof(path_mapped _ _ _ _ Ms Rx)as Mx.
pose proof(Ycl s x _ _ _ _ _ _ _ _ _ _ _ _ Ex RM)as R.
destruct(Yf5z x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark)
as(G&hp&H&Fit).
pose proof(YnC s x bs 72 20 key Ex Bk)as Bx.
pose proof(Ygb6 x y key r bs pl rows n bo arr tx log builder msg fence first Mx R Bx Kx Mark
(Yfo s x _ _ _ _ _ _ _ _ _ _ _ _ Ex Ix))as Iy.
pose proof(Yn _ _ _ _ _ _ At Ra)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Ma.
destruct(Yi4b input ctxt s0 k a D Root)as(owner&nib&Bs&Nib&Nlo).
pose proof R as(h&old&fresh&warm&Ptr&Al&Lim&Room&Tx&Fm&Mf&End&BG&_).
assert(Ka:forall name,List.In name YwR ->FLOOKUP(globals a)name=FLOOKUP(globals x)name).
{ intros name In;rewrite(f_equal globals Ea:globals a=globals y);exact(G name In). }
rewrite(Ka _(or_introl eq_refl)),BG in Bs;injection Bs as<-.
assert(Spa:FLOOKUP(globals a)(strlit "scratch_ptr")=Some(ValWord sp)).
{ rewrite Ka;[rewrite(f_equal globals Ex:globals x=globals s);exact Sp|unfold YwR;cbn[List.map List.In];tauto]. }
assert(Ha:Yo a hp)by(change(Yo(Yl a)hp);rewrite Ea;exact H).
pose proof(Ya6 _ _ _ _ _ _ _ _ Ra Run Read)as Time.
destruct(proj1 Iy)as(h2&os&fs&ws&HH&Align&Hi&BT&TF&FM&MF&Fh&_).
unfold Yo in H,HH;rewrite H in HH;injection HH as<-.
destruct(YgbN input ctxt s0 k a b lower bs hp nib sp sp q D Root U P ltac:(lia)Ha Align ltac:(lia)
Sponge Nib Nlo Read Floor(N.le_refl _)Spa)as(stop&Out).
destruct(Yi8d a b bs pl rows n bo arr tx log builder msg fence first hp stop sp Out
(Yfo y a _ _ _ _ _ _ _ _ _ _ _ _ Ea Iy))as(Ib&Pass).
split.
2:{ intros cell High.
rewrite(f_equal memory Et:memory t=memory b),(window_high _ _ _ _ _ _ Out cell High),
(f_equal memory Ea:memory a=memory y),(Yf5U x y bs pl rows n bo arr tx log builder msg fence first r R Mx Mark cell),
(f_equal memory Ex:memory x=memory s);[reflexivity|change(w2n Yz)with scratchStart;lia]. }
intros X Old.
set(O:=YS bs pl rows n bo arr tx log builder fence first).
set(Both:=fun b len=>O b len \/X b len).
pose proof(Yid x bs tx msg fence first O X R
(Ya1 s x _ _ _ _ _ Ex X Old))as Joined.
assert(BsO:Both bs 80)by(left;left;left;left;split;reflexivity).
assert(TxO:Both tx 72)by(left;left;right;split;reflexivity).
assert(MsgO:Both fence(w2n first-w2n fence))by(left;right;split;reflexivity).
destruct(Ygb2 x y key r bs pl rows n bo arr tx log builder msg fence first
Mx R Bx Kx Mark Both Joined BsO TxO MsgO)as(Y&Keep).
pose proof(Yej y bs tx msg fence first X Both Y(fun _ _ I=>or_intror I))as Ry.
split.
- exact(Ya1 b t _ _ _ _ _ Et X
(Pass X(Ya1 y a _ _ _ _ _ Ea X Ry))).
- intros base len cell Own _ Bound InCell.
assert(Same:memory y cell=memory x cell).
{ apply(Keep cell cell);split;[lia|exists base,len;exact(conj(or_intror Own)InCell)]. }
destruct Ry as(hy&_&_&_&PtrY&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
unfold Yo in PtrY;rewrite H in PtrY;injection PtrY as<-.
destruct(Bounds base len Own)as(_&_&EndB).
unfold YB in InCell.
rewrite(f_equal memory Et:memory t=memory b),(window_low _ _ _ _ _ _ Out cell),
(f_equal memory Ea:memory a=memory y),Same,(f_equal memory Ex:memory x=memory s);[reflexivity|lia|lia].
Qed.
End QcRK.

Module QcRL.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import finite_map alist.
Import QbZW Qhh Qbbp QKx Qb6 QT QU QcLx Qan QSs QaF Qaj QgL Quo QQ QbT Qa8 Qab QVg Qai Qaf QJ QcRK QcPN Qfd Qnx Qaa QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Lemma deploy_entry:Yh guestFn_account_deployable=
DecCall(strlit "a")One(strlit "get_account")[Var Local(strlit "addr")]deploy_checks.
Proof. reflexivity. Qed.

Theorem YiKY sel input ctxt s0 k(en z:S)ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_account_deployable)en ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
evaluate(Yh guestFn_account_deployable,en)=(Some(panSem.Return ret),z) ->lower<=clock z ->
YF en ev ->FLOOKUP(globals en)(strlit "scratch_ptr")=Some(ValWord sp) ->scratchStart<=w2n sp ->
w2n YG<=w2n bs ->Yaj bs tx ->Ya en(strlit "addr")target ->
Ycb en bs tx msg fence first target ->
YdR en bs pl rows n bo arr tx log builder msg fence first ->
YkX en z bs tx msg fence first sel/\
(forall q,w2n sp<=w2n q ->memory z q=memory en q).
Proof.
intros D start Visit U P Run Low Act Sp Floor Sponge Order Addr Created Ix.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(Qaj.YR guestAst _ s0 D)).
assert(C:panSem.code start=Yi)by exact(evaluate_decls_functions _ guestAst s0 D).
pose proof(YP _ _ C _ _ Visit)as Ce.
rewrite deploy_entry in Visit,Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _(reached_root _ _)Run)
as(vs&body&ls&rt&value&mid&last&Args&Lookup&ReadSite&Get&Post&Tail&Frame&_).
cbn[extra.OPT_MMAP eval]in Args;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in Lookup;rewrite(Ce),Fn in Lookup;destruct(_&&_)%bool in Lookup;[injection Lookup as<- <- <-|discriminate Lookup].
lazymatch type of Get with evaluate(_,?st)=_=>set(e:=st)in*end.

pose proof(Ya6 _ _ _ _ _ _ _ _ ReadSite Run Get)as Time.
pose proof(Yn _ _ _ _ _ _ Visit ReadSite)as Root.
pose proof(Yb9 en e bs tx msg fence first target
(Ya1 en e _ _ _ _ _ eq_refl)Created)as CeKey.
destruct(Yi61 input ctxt s0 k e mid target lower bs pl rows n bo arr tx log builder msg fence first value
D Root U P(Yfo en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)
eq_refl(or_intror CeKey)Sponge Order Get ltac:(lia))as(Pass&Im&Cells&_).
set(x:=set_var(strlit "a")value(set_locals(locals en)mid)).
assert(Key:Ya x(strlit "addr")target)by(unfold Ya,x;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr).
pose proof(Yfo mid x _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Im)as Ixx.
pose proof(Yb9 e mid bs tx msg fence first target Pass CeKey)as(Al&_&Owned).
pose proof(proj2(YT4 mid bs tx msg fence first target Owned Al(proj2(proj2 Im))))as Bk.
assert(Ax:YF x ev).
{ change(YF mid ev);unfold YF;rewrite(YsV e mid _ Ce Get _(or_introl eq_refl));exact Act. }
pose proof(YKC e mid sp value(path_mapped _ _ _ _ Map Root)Sp Get)as Sx.
pose proof(Ya6 _ _ _ _ _ _ _ _ Post Run Tail)as Time2.
destruct(YiKX sel input ctxt s0 k x last ev sp target ret lower bs pl rows n bo arr tx log builder msg fence first
D(Yn _ _ _ _ _ _ Visit Post)U P Tail ltac:(lia)Ax Sx Floor Sponge Key
(YnC mid x _ _ _ _ eq_refl Bk)Ixx)as(P2&High).
pose proof(Yfo en e _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Ie.
destruct(Yk3 e bs tx msg fence first target CeKey(proj2(proj2 Ie)))as(Tx&Bl).
split.
- pose proof(YiFg sel input ctxt s0 k e mid value lower bs pl rows n bo arr tx log builder msg fence first
D Root U P Get ltac:(lia)Sponge target(or_intror(conj Tx Bl))eq_refl Ie)as P1.
refine(Yib en e z _ _ _ _ _ _(Yof en e _ _ _ _ _ _ eq_refl)_).
refine(Yib e mid z _ _ _ _ _ _ P1 _).
refine(Yib mid x z _ _ _ _ _ _(Yof mid x _ _ _ _ _ _ eq_refl)_).
exact(Yib x last z _ _ _ _ _ _ P2(Yof last z _ _ _ _ _ _ Frame)).
- intros q H;rewrite(f_equal memory Frame:memory z=memory last),(High q H).
exact(YIF input ctxt s0 k e mid value q sp lower bs pl rows n bo arr tx log builder msg fence first
D Root(proj1 Ie)target(or_intror Tx)eq_refl Sp H ltac:(lia)U P Get ltac:(lia)).
Qed.
End QcRL.

Module QcRM.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QbJ QbbT QUv Qhh QKx Qb6 QT QU Qke QcLc QcMg QcLr QcLq QcLh QcMY QcLf QcLg Qly QcA QaJ Qap Qbr QaF QaU Quo Qsz QQ QbT Qe8 Qab Qai Qbn QjV Qao QJ Qac QcRI QcRJ QcRL Q7G Qbz QhT Qjh Qaa QN QkE Qa2 QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YiKZ input ctxt s0 k lower(a u s o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YgH s ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped s ->
YH ev ->w2n rec+104<=w2n ev ->Y9b s ev bs tx msg fence first ca ->
YN site(strlit "account_deployable")args ->
Yhx(before_mark gc_m2 YgH)s
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "account_deployable")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap Seed Here x p ls rt r z Route(Ix0&Quiet&Words&Ix&Pack)Enter Body Fl.
assert(Read:Yi4s s ev).
{ destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&F).
exists bs,pl0,rows0,n0,bo0,arr0,tx,log0,builder0,msg,fence,first,ca;exact F. }
pose proof(Yi4f input ctxt s0 k lower a u s o ev rec gc_m2 YgH site args
D U P Site R DRun Low M Fr Gap Here(Yi5U input ctxt s0 k lower a u s ev D U P Site R DRun Low M Read)
x p ls rt r z Route Ix0 Enter Body Fl)as Iz.
pose proof(Yac _ _ _ _ Route)as At.
destruct(YrZ a u s x z gc_m2 YgH site _ args p ls rt r lower R DRun Low At Here Enter Body)as(Lz&Rp).
pose proof(path_mapped _ _ _ _ M(Yac _ _ _ _ Route))as Mx.
change(lreach(Seq YtF YVz)s site x)in Route.
destruct(YeD _ _ _ _ _ Route)as[[->_]|[L|(w&Warm&L)]].
- contradiction.
- exfalso;exact(YgA _ _ _ _ _ _ L Here ltac:(vm_compute;reflexivity)).
- change(lreach(DecCall(strlit "alive")One(strlit "is_account_alive")QUv.YnO Yi4w)w site x)in L.
destruct(YgU _ _ _ _ _ _ _ _ L)as[(-> & ->)|(b&l&ty&val&fin&E&Call&_&_&Rest)].
+exfalso;pose proof(proj1 Here)as Bad;discriminate Bad.
+rewrite Yga4,Yga8 in R.
pose proof(reached_child _ _ _ _ _ _ R(seq_right_run _ _ _ _ Warm))as W.
pose proof(reached_child _ _ _ _ _ _ W(bound_run _ _ _ _ _ w _ _ _ E))as Hit.
pose proof(Ya6 _ _ _ _ _ _ _ _ Hit DRun Call)as Ck.
destruct Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&_&Ev&Link&Tr&K0&C0&I0&Floor&Order&_).
destruct(Y6S s w ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca M Fr Ev Link Tr K0 C0 I0 Warm)
as(Nw&CreatedW&Iw&_).
assert(Kw:Ya w(strlit "contract_address")ca)by(unfold Ya;rewrite Nw;exact K0).
assert(Aw:YF w ev).
{ destruct(Yi4n s w ev(Yaa(memory s)ev 168)ca M K0 Ev
(conj(Ycf s ev 168 M Fr ltac:(lia)eq_refl)(Ybp s ev 168))Warm)
as(en&endw&rv&Entry&Exit&_&_&_&_&RunW).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
unfold YF;rewrite(f_equal globals Exit:globals w=globals endw),
(YV4 en endw _(proj1 Me)RunW _(or_introl eq_refl)),
(f_equal globals Entry:globals en=globals s);exact Ev.
}
destruct(YiKV input ctxt s0 k lower w fin b l ty val ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca
D U P(Yn _ _ _ _ _ _ Site Hit)(YQ _ _ _ _ Warm M)Floor Iw CreatedW Kw Order Aw E Call ltac:(lia))
as(Active&Iq&Cq&Kq).
set(q:=set_var(strlit "alive")val(set_locals(locals w)fin))in*.
assert(Mq:mapped q)by exact(YQ _ _ _ _ Call(YQ _ _ _ _ Warm M)).
destruct(Yi5T ev q x site args Mq Active Rest Here)as(G&Names& ->).
destruct(YiKW q x ev bs pl0 rows0 n0 bo0 arr0 tx log0 builder0 msg fence first ca Fr Active G Names Iq Cq Kq)as(Created&K).
destruct Enter as(vs&Args&Look&_).
rewrite(proj1 Mx)in Look.
assert(Fn:FLOOKUP Yi(strlit "account_deployable")=Some([(strlit "addr",One)],(Yh guestFn_account_deployable,One)))by(vm_compute;reflexivity).
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(addr& -> &Addr& ->).
cbn[QUv.YnO extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_account_deployable,set_locals ls(dec_clock x))(proj1 Mx)
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Yfo x en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix)as Index.
pose proof(Yb9 x en bs tx msg fence first ca(Ya1 x en _ _ _ _ _ eq_refl)Created)as Cx.
pose proof(Yn _ _ _ _ _ _ Site Rp)as V.
destruct(YeV x ev rec(proj1(proj1 Ix0)))as(sp&Sp&Lo&Hi).
pose proof(proj1(proj1(proj1(proj1 Ix0))))as Ex.
destruct(YiKY(fun _ _=>True)input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(Pass&High).
destruct(Yi8g input ctxt s0 k en z ev sp ca rv lower bs pl rows n bo arr tx log builder msg fence first
D V U P Body Lz Ex Sp Lo Floor Order Addr Cx Index)as(_&Post&_).
destruct(YiK3 a e o x z ev rec Fr Gap Ix0 Iz(fun h H=>High h ltac:(lia))Quiet Words)as(Q&WordsZ).
refine(conj Iz(conj Q(conj WordsZ(conj Post _)))).
refine(Yib a x z _ _ _ _ _ _ Pack _).
exact(Yib x en z _ _ _ _ _ _(Yof x en _ _ _ _ _ _ eq_refl)Pass).
Qed.

Lemma YiKa input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ca t r:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped h ->
w2n rec+104<=w2n ev ->Y5C h ev bs tx msg fence first ->
Ya h(strlit "contract_address")ca ->Ycb h bs tx msg fence first ca ->YjK h msg 152 ->
Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first h ->
(forall x,reached YbB h gc_col x ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx gc_col x
(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args) ->
evaluate(YbB,h)=(r,t) ->Yaf r ->
let P:=Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
P t \/exists m last,reached YbB h YcR m/\P m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last.
Proof.
intros D start U P Site R DRun Low M Gap Sender K Created Tr L Inc Run Flow.
pose proof Sender as(pl0&rows0&n0&bo0&arr0&log0&b0&sp0&Fr&_).
refine(YiKU input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r
D U P Site R DRun Low M Gap Sender K Created Tr L _ Inc Run Flow).
intros m At Seed Im site args Here.
exact(YiKZ input ctxt s0 k lower a u m o e ev rec bs pl rows n bo arr tx log builder msg fence first ca site args
D U P Site(Yn _ _ _ _ _ _ R At)DRun Low(path_mapped _ _ _ _ M At)Fr Gap Seed Here).
Qed.
End QcRM.

Module QcRN.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QbJ QYG Qhh Qya QKx Qef Qb6 QeE QT QU Qke QcLE QL3 QEF QcLM QcMh QyR Qan QaJ Qap Qbr QgL Qkb Qsu Qsz QQ QbT Qe8 Qab Qai Qao QJ QcNR QcR8 Q7G QhT Qaa QN QkE QdF Qa2 QG Qad.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import ListNotations.

Lemma YiKb(x:S)child bs pl rows n bo arr tx log builder msg fence first:
YHE x child msg ->YdR x bs pl rows n bo arr tx log builder msg fence first ->
Ybu x bs pl rows n bo arr tx log builder msg fence first/\
w2n YG<=w2n bs/\
exists sender,Ya x(strlit "sender_address")sender/\Ycv bs tx msg fence first x sender.
Proof.
intros(b&pl0&rows0&n0&bo0&arr0&t&log0&builder0&f&i&ca&sender&
_&_& (R0&_&Fields&Links) &Name&Key&_&Floor&_) (R&_&Reads).
pose proof R as(hp&_&_&_&Ptr&_&_&_&Tx&Fence&Msg&Bound&B&T&_).
destruct R0 as(_&_&_&_&_&_&_&_&_&_&_&_&B0&T0&_).
rewrite B in B0;injection B0 as<-;rewrite T in T0;injection T0 as<-.
refine(conj(conj R(conj Reads(conj Fields Links)))(conj Floor _)).
exists sender;split;[exact Name|].
destruct Key as[Sep|(Al&Low&X& (h&old&fresh&warm&P&A&L&G&_&_&_&_&Tail) &Own)];[now left|right].
unfold Yo in Ptr,P;rewrite Ptr in P;injection P as<-.
refine(conj Al(conj Low _));exists X;split;[|exact Own].
exists hp,old,fresh,warm;exact(conj Ptr(conj A(conj L(conj G(conj Tx(conj Fence(conj Msg(conj Bound Tail)))))))).
Qed.

Lemma YiKc input ctxt s0 k lower(a u en o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
YH ev ->w2n rec+104<=w2n ev ->
forall branch h root,(branch=gc_col/\root=gc_col \/branch=YcR/\root=before_mark Ysg YcR) ->
reached YbB en branch h ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(exists child,YHE h child msg) ->
forall site args,YN site(strlit "increment_nonce")args ->
Yhx root h(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "increment_nonce")args.
Proof.
intros D start U P Site R DRun Low M Fr Gap branch h root Kind At Journal(child&Packet)
site args Here x p ls rt r z Route(Bank&Quiet&Words&Ix&Pack)Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mh.
pose proof(Yn _ _ _ _ _ _ R At)as Rh.
pose proof(Yac _ _ _ _ Route)as Reach.
pose proof(path_mapped _ _ _ _ Mh Reach)as Mx.
assert(Visit:reached YA a p(set_locals ls(dec_clock x))).
{ destruct Kind as[(-> & ->)|(-> & ->)].
- exact(reached_child _ _ _ _ _ _(Yn _ _ _ _ _ _ Rh Reach)
(YNe x site _ args p ls rt Here Enter)).
- exact(proj2(YrZ a u h x z Ysg YcR site _ args p ls rt r lower Rh DRun Low Reach Here Enter Body)). }
pose proof(Ya6 _ _ _ _ _ _ _ _ Visit DRun Body)as Bound.
assert(Time:lower<=clock z)by lia.
assert(Hit:exists hit,lreach(nonce_part hit)h site x).
{ destruct Kind as[(-> & ->)|(-> & ->)];[exists true|exists false];exact Route. }
destruct Hit as(hit&L).
pose proof Packet as(_&_&_&_&_&_&_&_&_&_&_&_&_&_&Act&_).
destruct(Yi8h h x child hit site args Mh Act L Here)as(Gas&Names& ->).
destruct(YiKb x child bs pl rows n bo arr tx log builder msg fence first
(YiAY h x child msg Packet Gas Names)Ix)as(Tables&Floor&sender&Sender&Key).
assert(J:FLOOKUP(globals x)(strlit "journal")=Some(ValWord log)).
{ change(FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "journal")=Some(ValWord log)).
rewrite(dispatch_journal input ctxt s0 k a _ _ _ D Site Visit(proj1 journal_globals_fixed));exact Journal. }
destruct Enter as(vs&Args&Lookup&_);
rewrite(proj1 Mx)in Lookup;
assert(Fn:FLOOKUP Yi(strlit "increment_nonce")=Some([(strlit "addr",One)],(Yh guestFn_increment_nonce,One)))by(vm_compute;reflexivity);
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Lookup)as(q& -> &Addr& ->);
cbn[QYG.sender_args extra.OPT_MMAP eval]in Args;rewrite Sender in Args;injection Args as<-.
all:destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
all:try solve[change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;
exact(Yjw(Yh guestFn_increment_nonce,set_locals ls(dec_clock x))(proj1 Mx)
nonce_evm_check _ _ Body ex eq_refl)].
all:set(c:=set_locals ls(dec_clock x))in*;
pose proof(Yel x c bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Tables)as Tc;
assert(Kc:Qef.Ycv bs tx msg fence first c sender)by
(destruct Key as[Sep|Created];[now left|right];
exact(Yb9 x c _ _ _ _ _ _(Qb6.Ya1 x c _ _ _ _ _ eq_refl)Created)).
assert(Bz:Qkb.qbb o ev rec z).
{ refine(Yi43 input ctxt s0 k a c z o ev rec rv lower D Site Visit U P Body Time Fr Gap _(Ypa o x c ev rec eq_refl Bank)).
right;exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender.
exact(conj Tc(conj Addr(conj Kc(conj J Floor)))). }
destruct(YeV x ev rec(proj1(proj1 Bank)))as(sp&Sp&LowSp&Hi).
destruct(Yi3k input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv sp
D Site Visit U P Mx Tc Addr Kc J Sp Floor Body Time)as(Post&High).
destruct(YiK3 a e o x z ev rec Fr Gap Bank Bz(fun q H=>High q ltac:(lia)ltac:(lia))Quiet Words)as(Q&W).
pose proof(proj1(YVU input ctxt s0 k a _ c bs pl rows n bo arr tx log builder msg fence first D Site Visit(proj1 Tc)J))as Order.
refine(conj Bz(conj Q(conj W(conj(YiKB z bs pl rows n bo arr tx log builder msg fence first Post Order)_)))).
refine(Yib a x z _ _ _ _ _ _ Pack _).
refine(Yib x c z _ _ _ _ _ _(Yof x c _ _ _ _ _ _ eq_refl)_).
exact(YiKD input ctxt s0 k a c z sender lower bs pl rows n bo arr tx log builder msg fence first rv
D Site Visit U P Mx Tc Addr Kc J Floor Body Time).
Qed.
End QcRN.

Module QcRO.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qhh QU Qke Q6A QyR QcMY Qly QaJ Qbr QaU QQ Qab Qai Qao QJ Qac QcNR QcRM QcRN Q7G QcOa QcOb QhT QN QG.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiKd input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YJm a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjK en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->
evaluate(YbB,en)=(r,t) ->Yaf r ->
let Q:=Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
Q t \/exists m last,reached YbB en YcR m/\Q m/\evaluate(YcR,m)=(r,last) /\Yl t=Yl last/\
(exists child,YHE m child msg) /\
(forall site args,YN site(strlit "increment_nonce")args ->
Yhx(before_mark Ysg YcR)m Q site(strlit "increment_nonce")args).
Proof.
intros D start U P Site R Body Low M Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(pl0&rows0&n0&bo0&arr0&log0&builder0&sp&Fr&Ev&Emp&Idx&Target&Floor&Order&Sp&Lo&Hi&Aa&_).
assert(Sender:Y5C en ev bs tx msg fence first).
{ exists pl0,rows0,n0,bo0,arr0,log0,builder0,sp;do 10(split;[assumption|]);exact Aa. }
assert(Ready:forall w,reached YbB en YgH w ->YiDc msg a w ev).
{ intros w At;exact(proj2(YiDe input ctxt s0 k lower a u en w ev bs tx msg fence first
D U P Site R Body Low M Seed At)ca Arg Key Link). }
assert(Contract:forall branch h,reached YbB en branch h ->(branch=gc_col \/branch=YcR) ->
exists child,YHE h child msg).
{ intros branch h At Kind;refine(YiDb msg input ctxt s0 k lower a u en h branch
D U P Site R Body Low M At Kind _).
intros w s Hit Warm;exact(YiDd msg a w s ev(path_mapped _ _ _ _ M Hit)(Ready w Hit)Warm). }
pose proof(YiKc input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site R Body Low M Fr Gap)as Nonce.
destruct(YiKa input ctxt s0 k lower a u en o e ev rec bs pl rows n bo arr tx log builder msg fence first ca t r
D U P Site R Body Low M Gap Sender Arg Key Link Init
(fun h At=>Nonce gc_col h gc_col(or_introl(conj eq_refl eq_refl))At Journal(Contract _ _ At(or_introl eq_refl)))
Run Flow)as[Done|(m&last&Visit&Live&Tail&End)].
- now left.
- pose proof(Contract _ _ Visit(or_intror eq_refl))as Facts.
right;exists m,last;refine(conj Visit(conj Live(conj Tail(conj End(conj Facts _))))).
exact(Nonce YcR m _(or_intror(conj eq_refl eq_refl))Visit Journal Facts).
Qed.
End QcRO.

Module QcRP.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import QKx QzX QkQ Qqa QT QcLO Qkd Qau QaJ Qap Qbr Qaj QQ Qe8 Qab Q5v Qai QfW Qao QJ Q7G QhT QoA Qaa QmS QN QkE Qa2 QdB QG QnE.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiKe input ctxt s0 k lower(a u h o e:S)ev rec bs pl rows n bo arr tx log builder msg fence first mark body site args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body h ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "child_message")args ->
Yhx(before_mark mark body)h(Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first)site(strlit "child_message")args.
Proof.
intros D start U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route(Ix&Quiet&Words&Idx&Pack)Enter Body Fl.
pose proof(Yi48 input ctxt s0 k lower a u h o ev rec mark body site args D U P Site Rd DRun Cut Fe Gap Here x p ls rt r z Route Ix Enter Body Fl)as Iz.
assert(Map:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR _ _ _ D)]).
pose proof(Yac _ _ _ _ Route)as At.
destruct(YgI mark _ _ _ _ _ _ _ _ Rd At Here)as(site' &R' &H').
pose proof(Ywc _ _ _ _ R')as Bound;rewrite DRun in Bound;cbn[snd]in Bound.
pose proof(YdNv start a YA lower site' x args Map
(Qau.Yae _ _ _ D)U P Site R' H' ltac:(lia))as Ga.
pose proof(proj1(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Site R')))as C.
destruct Enter as(vs&_&Look&_);rewrite C in Look.
destruct(YJa(dec_clock x)vs p ls rt Look)as(-> &gas&bank&Typed).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction Fl.
2:{ change(tag=strlit "EvmErr")in Fl;subst tag;exfalso.
exact(Yjw(Yh guestFn_child_message,set_locals ls(dec_clock x))C
ltac:(vm_compute;reflexivity)_ _ Body ex eq_refl). }
pose proof Ga as(hp&fp&sp& (_&Fp&Sp) &_&_&Floor&Order&_).
destruct(YVK(set_locals ls(dec_clock x))z fp sp gas bank rv C Sp Fp Order Typed Body)as(region&Rlo&Rhi&Outside).
destruct(YeV x ev rec(proj1(proj1 Ix)))as(q&Q&_&Cap).
rewrite Sp in Q;injection Q as<-.
destruct(YP7(set_locals ls(dec_clock x))z fp sp rv C Sp Fp Order Body)as(m&_&_&_&Gm).
change(globals z=globals x|+ (strlit "scratch_ptr",ValWord m))in Gm.
destruct(evaluate_invariants _ _ _ _ Body)as(Dom&_&Byte&_).
assert(Keep:forall b,w2n b+8<=scratchStart ->memory z b=memory x b).
{ intros b L;apply Outside;left;lia. }
assert(High:forall b,w2n rec<=w2n b ->memory z b=memory x b).
{ intros b L;apply Outside;right;lia. }
destruct(YiK3 a e o x z ev rec Fe Gap Ix Iz High Quiet Words)as(Qz&Wz).
refine(conj Iz(conj Qz(conj Wz(conj _ _)))).
- refine(proj2(YE0 ev bs pl rows n bo arr tx log builder msg fence first x z
(conj(proj1(proj1(proj1(proj1 Ix))))Idx)_ _ Dom Byte Keep)).
+intros key I;cbn[YlS List.map List.In]in I.
destruct I as[<-|[<-|[<-|[]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
+rewrite Gm,FLOOKUP_UPDATE;reflexivity.
- refine(Yib a x z _ _ _ _ _ _ Pack _).
apply YhPp;[|intros b _ L;exact(Keep b L)].
intros X R;refine(YiS x z _ _ _ _ _ _ R Dom Byte _ Keep).
intros key I;cbn[Yx5 List.In]in I.
destruct I as[<-|[<-|[<-|[<-|[<-|[]]]]]];rewrite Gm,FLOOKUP_UPDATE;reflexivity.
Qed.
End QcRP.

Module QcRQ.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qhh Qch Qsk QjP Qka QU Qke Q8J Q6A QyR QcLQ Qly QaJ Qbr QaU QCd Qbq QaN QQ Qab Qai QJ Qac Qag QcRO QcRP Q7G QcOO QcRG QcRD Qaa QN QG QRT.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Local Abbreviation prefix:=(before_mark Ysg YcR).

Theorem YiKf input ctxt s0 k lower(a u en o e t:S)ev rec r bs pl rows n bo arr tx log builder msg fence first ca:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YbB en ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped en ->
w2n rec+104<=w2n ev ->YJm a en ev bs tx msg fence first ->
Ya en(strlit "contract_address")ca ->Ycb en bs tx msg fence first ca ->YjK en msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first en ->
evaluate(YbB,en)=(r,t) ->Yaf r ->
let Q:=Ysa a e o ev rec bs pl rows n bo arr tx log builder msg fence first in
Q t \/exists h z w last v,reached YbB en YcR h/\Q h/\Yl t=Yl z/\
evaluate(YcR,h)=(r,z) /\reached YcR h YhO w/\Q w/\
evaluate(YhO,w)=(v,last) /\Yl t=Yl last/\
((v=None/\r=Some(panSem.Return(ValWord(n2w 1)))) \/ (v=r/\exists err,r=Some(Exception(strlit "EvmErr")err))).
Proof.
intros D start U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow Q.
pose proof Seed as(_&_&_&_&_&_&_&_&Fr&_).
destruct(YiKd input ctxt s0 k lower a u en o e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca
D U P Site R DRun Low Me Gap Seed Arg Key Link Journal Init Run Flow)
as[Done|(h&z&At&Bank&Rest&Exit&Info&Inc)];[now left|].
pose proof(path_mapped _ _ _ _ Me At)as Mh.
assert(Check:forall pre v,evaluate(prefix,h)=(v,pre) ->YaW v ->Q pre).
{ intros pre v Prefix Good.
refine(YiKO a e o ev rec bs pl rows n bo arr tx log builder msg fence first h pre _ v YSu
YiD4 Mh Fr Gap Bank _ Prefix Good).
intros site f args Name Here;unfold YSu,YO4 in Name;apply orb_true_iff in Name.
destruct Name as[N|N];apply bool_decide_spec in N;subst f.
- exact(Inc site args Here).
- exact(YiKe input ctxt s0 k lower a u h o e ev rec bs pl rows n bo arr tx log builder msg fence first Ysg YcR site args
D U P Site(Yn _ _ _ _ _ _ R At)DRun Low Fr Gap Here). }
assert(Cases:evaluate(prefix,h)=(r,z) \/
exists w last,caller_path Ysg(Seq YhO(panLang.Return(panLang.Const(n2w 1))))w YcR h/\
reached YbB en(Seq YhO(panLang.Return(panLang.Const(n2w 1))))w/\
evaluate(Seq YhO(panLang.Return(panLang.Const(n2w 1))),w)=(r,last)).
{ destruct r as[[| | | |ret|tag ex|evt]|];try contradiction.
- destruct(YgF _ _ _ _ sc_cut _ _ _ _ _ At Rest)as(w&last&Path&Visit&_&Bind).
right;exists w,last;auto.
- exact(YDo _ _ _ sc_cut _ _ _ _ _ _ At Rest). }
destruct Cases as[Early|(w&last&Path&Visit&Bind)].
{ left;assert(Go:YaW r)by(destruct r;[exact Flow|exact Logic.I]).
exact(YiKJ a e o ev rec bs pl rows n bo arr tx log builder msg fence first z t Fr Gap
(f_equal(@Yy HostMemory.HostMemory)Exit)(f_equal memaddrs Exit)(f_equal be Exit)(Check z r Early Go)). }
destruct(YjO _ _ _ _ _ Path _ _ Bind)as(z' &Back&Final);rewrite Rest in Back;injection Back as<-.
destruct(YfH _ _ _ _ _ Path)as(pre&Exec&Data).
assert(Iw:Q w).
{ destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
refine(YiKJ a e o ev rec bs pl rows n bo arr tx log builder msg fence first pre w Fr Gap
(eq_sym Data)_ _(Check pre None Exec Logic.I)).
- rewrite Dom,(proj2 Mh),(proj2(path_mapped _ _ _ _ Me Visit));reflexivity.
- rewrite Byte,(reached_byte_order _ _ _ _ Visit),(reached_byte_order _ _ _ _ At);reflexivity. }
pose proof(reached_child _ _ _ _ _ _(cut_path_reaches _ _ _ _ _ Path)(seq_left_run _ _ _))as Call.
right;exists h,z,w.
destruct(seq_split _ _ _ _ _ Bind)as[(m&Test&Ret)|(_&Test)].
- exists m,None;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test _))))))).
rewrite evaluate_eqn in Ret;cbn[evaluate_body eval]in Ret;destruct(_<=?_)in Ret;injection Ret as<- <-;
try contradiction Flow;split;[exact(eq_trans Exit Final)|left;auto].
- exists last,r;refine(conj At(conj Bank(conj Exit(conj Rest(conj Call(conj Iw(conj Test(conj(eq_trans Exit Final)_)))))))).
right;split;[reflexivity|].
destruct r as[[| | | |ret|tag err|evt]|];try contradiction.
+exfalso;exact(YiD5 w last ret Test).
+change(tag=strlit "EvmErr")in Flow;subst tag;exists err;reflexivity.
Qed.
End QcRQ.

Module QcRR.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.
Import HostMemory.
Import extra.
Import Qhh QBd QU Qke QcMT Q6A QyR Qly QaJ Qsu QQ Qab Qai QJ QcOg QcRQ QcR7 Q7G QwE QcQv QC7 Qaa QN QG QtX.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiKg input ctxt s0 k lower(a u e:S)d ev rec tail bs pl rows n bo arr tx log msg fence first builder:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
reached YA a(Yff d)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->mapped e ->
w2n rec+104<=w2n ev ->YIo d e ev rec ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
(forall en,reached(Yff d)e YbB en ->
YJm a en ev bs tx msg fence first/\
exists ca,Ya en(strlit "contract_address")ca/\Ycb en bs tx msg fence first ca/\YjK en msg 152) ->
(forall w last v,reached YA a YhO w ->
Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yvu w msg ->evaluate(YhO,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
YZj a last ev rec tail) ->
YiK9 a e d ev rec tail bs pl rows n bo arr tx log msg fence first builder.
Proof.
intros D start U P Site Handler Body Low Me Gap(_&_&Setup)Journal Sender Child
en t r At Run Flow Cells Words Index Pass.
destruct(YXl d e en(proj1 Me)At)as(pre&Exec&Eq).
destruct(Setup pre None Exec Logic.I)as((Banks&Buffer&_) &Entry).
assert(Init:Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first en).
{ refine(conj(YgV e pre en ev rec Eq(conj Banks Buffer))(conj _(conj Words(conj Index Pass)))).
intros c q Fr G Cl Hand _;exact(Cells c q Fr G Cl Hand). }
destruct(Sender en At)as(Seed&ca&Arg&Key&Link).
pose proof(path_mapped _ _ _ _ Me At)as Men.
pose proof(Yn _ _ _ _ _ _ Handler At)as Rh.
destruct(YiKf input ctxt s0 k lower a u en e e t ev rec r bs pl rows n bo arr tx log builder msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link Journal Init Run Flow)
as[(_&Q&_&_&Pack)|(h&z&w&last&v&V&Live&Zframe&Rest&Call&Iw&Test&Exit&Cases)].
{ left;exact(conj Q Pack). }
assert(F:YqE r).
{ destruct Cases as[(_&Ret)|(_&Err)];[left;eexists;exact Ret|now right]. }
pose proof(YiDp input ctxt s0 k lower a u en h w z ev rec r bs tx msg fence first ca
D U P Site Rh Body Low Men Gap Seed Arg Key Link V(proj1(proj1(proj1 Live)))Call Rest F)as Launch.
right;split.
- destruct Cases as[(_&Ret)|(_&Err)];auto.
- refine(YiK5 a last t ev rec tail Exit(Child w last v
(Yn _ _ _ _ _ _ Rh(Yn _ _ _ _ _ _ V Call))Iw Launch Test _)).
destruct Cases as[(-> &_)|(-> &Err)];auto.
Qed.
End QcRR.

Module QcRS.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qef QY QyR Qet Qly QaJ QbM Qaj Qrk QQ QbP Qab Qai QJ Qac QcRR QcR6 QcR7 Q7G QwE QcOf QcQv QC7 QeN Qaa QN QG QtX Qee QlF QaW Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiKh root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
(op=240 \/op=245) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached YA a(Yff d)e ->
Yl e=Yl a ->YIo d e ev rec) ->
Yj a ev 168=Yj a msg 152 ->YjK a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
(forall d e,reached YA a(Yff d)e ->Yl e=Yl a ->
forall w last v,reached YA a YhO w ->
Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yvu w msg ->evaluate(YhO,w)=(v,last) ->
(v=None \/exists err,v=Some(Exception(strlit "EvmErr")err)) ->
YZj a last ev rec tail) ->
Y7s op YA a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Child.
refine(YiK2 root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready _).
intros d e t r Kind At Eq Ctx Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site At))as Me.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj2(YiDn input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low(proj1 X)Fr Gap Pb Arena(proj1(proj2(proj2 Layout)))Target Link Init Journal Fields Links d e At Eq))as Sender.
refine(YiKA root stack l a e t d ev rec tail bs pl rows n bo arr tx log msg fence first builder r
Nest X Arena Chain Me Flow _).
exact(YiKg input ctxt s0 k lower a u e d ev rec tail bs pl rows n bo arr tx log msg fence first builder
D U P Site At Body Low Me Gap Ctx Journal Sender(Child d e At Eq)).
Qed.
End QcRS.

Module QcRT.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qya QKx Qef QCe QeE QY QU QIG QcLW QyR Qet Qly QaJ QbM Qaj Qrk QQ QbP Qab Qai QJ Qac QPv QcR7 QcR9 Q7G QcRS QwE QcQv QC7 QeN Qaa QN QkE QG QtX Qee QlF QaW Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiKi root stack tail l input ctxt s0 k lower(a u w last e:S)ev rec bs pl rows n bo arr tx log builder msg fence first ex:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yvu w msg ->evaluate(YhO,w)=(Some(Exception(strlit "EvmErr")ex),last) ->
YZj a last ev rec tail.
Proof.
intros D start U P Root Rd Body Cut Nest X Arena Chain Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YUH w bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&_&_&_&_&_&Sp&_).
assert(J:FLOOKUP(globals w)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ w _ D Root Rd(proj1 journal_globals_fixed))Journal).
assert(Seed:Yi4U w msg).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca;auto 8. }
assert(Any:Yi4T w).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca;auto 8. }
pose proof(proj1(Yi4X input ctxt s0 k lower a u w last e ev rec ex
D U P Root Rd Body Cut Fr Gap Any Bank Run))as Bz.
destruct(Yi4V msg w last ex(proj1 Mw)Seed Run)as(s&z& (_&Kind&Name) &At&Frame&Pre&Data).
destruct(Ynz w s bs pl rows n bo arr tx log builder msg fence first ca Frame T K)as(Ts&Ks).
assert(Cms:Ya s(strlit "cm")m)by(unfold Ya;rewrite Name;exact Cm).
assert(CellS:Yj s m 32=panSem.Word ca)by(unfold Yj;rewrite(f_equal memory Frame:memory s=memory w);exact Cell).
assert(Js:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by(rewrite(f_equal globals Frame:globals s=globals w);exact J).
assert(Sps:FLOOKUP(globals s)(strlit "scratch_ptr")=Some(ValWord m))by(rewrite(f_equal globals Frame:globals s=globals w);exact Sp).
pose proof(Yn _ _ _ _ _ _ Rd At)as Path.
pose proof(path_mapped _ _ _ _ Mw At)as Ms.
pose proof(YiKE bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as Step.
destruct(YiAW bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms Ts Js Floor Cms CellS Ks Kind Sps Pre)as(_&_&_&_&_&High).
destruct(YeV w ev rec(proj1(proj1 Bank)))as(q&Q&Low&Cap).
rewrite Sp in Q;injection Q as<-.
assert(Above:forall p,w2n rec<=w2n p ->memory last p=memory w p).
{ intros p H;rewrite(f_equal fst Data:memory last=memory z),High by lia.
now rewrite(f_equal memory Frame:memory s=memory w). }
pose proof(proj1(YiK3 a e e w last ev rec Fr Gap Bank Bz Above Quiet Words))as Cells.
refine(YiK6 a last ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells _).
refine(Yib a w last _ _ _ _ _ _ Pack _).
refine(Yib w s last _ _ _ _ _ _(Yof w s _ _ _ _ _ _ Frame)_).
refine(Yib s z last _ _ _ _ _ _ Step _).
destruct(evaluate_invariants _ _ _ _ Run)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Pre)as(Dz&_&B&_).
intros O R;split;[|intros;now rewrite(f_equal fst Data:memory last=memory z)].
refine(proj1(YgRK z last bs tx msg fence first Data _ _ O R)).
- now rewrite Dl,Dz,(f_equal memaddrs Frame:memaddrs s=memaddrs w).
- now rewrite Bl,B,(f_equal be Frame:be s=be w).
Qed.

Lemma YiKj root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
(op=240 \/op=245) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached YA a(Yff d)e ->
Yl e=Yl a ->YIo d e ev rec) ->
Yj a ev 168=Yj a msg 152 ->YjK a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
(forall d e,reached YA a(Yff d)e ->Yl e=Yl a ->
forall w last,reached YA a YhO w ->
Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yvu w msg ->evaluate(YhO,w)=(None,last) ->
YZj a last ev rec tail) ->
Y7s op YA a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Normal.
refine(YiKh root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w last v Hit Live Launch Run[->|(ex& ->)].
- exact(Normal d e At Eq w last Hit Live Launch Run).
- exact(YiKi root stack tail l input ctxt s0 k lower a u w last e ev rec bs pl rows n bo arr tx log builder msg fence first ex
D U P Site Hit Body Low Nest X Arena Chain Journal Live Launch Run).
Qed.
End QcRT.

Module QcRU.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qhh Qya Qbew QKx Qef QeE QY Qgu QU QcLE QIG QyR Qet Qly QaJ QZ Qap QbM Qaj Qsu Quo Qrk QQ QbP QcOT Qab Qai QAe QJ Qac QPv QcR7 QcR8 QcR9 Q7G QcRT QwE QcOU QcQv QC7 QeN Qaa QN QkE QG QM6 QtX Qee QlF QaW Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiKk input ctxt s0 k lower(a u w mid e:S)ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a YhO w ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first w ->
Yvu w msg ->evaluate(YhO,w)=(None,mid) ->
exists child z last rv,reached YA a YfE z/\
YWH z ev rec child(n2w 2) /\YiP z(strlit "csnap"::YfD) /\
Y8 z/\Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first z/\
Yvu z msg/\evaluate(YfE,z)=(Some(panSem.Return rv),last) /\Yl mid=Yl last.
Proof.
intros D start U P Root Rd Body Cut Fr Gap Journal(Bank&Quiet&Words&Ix&Pack)Launch Run.
assert(Map:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ Map(Yn _ _ _ _ _ _ Root Rd))as Mw.
destruct(YiDK w mid ev rec(proj1 Mw)(proj2(YiAV w)(ex_intro _ msg Launch))(proj1(proj1 Bank))Run)
as(child&s&z&caller&last&rv&Same&Seed&Kind&Names&R&Frame&Pre&Data&At&Bind&RunO&Exit&Keys).
subst caller.
pose proof(Yn _ _ _ _ _ _ Rd At)as Visit.
pose proof(Yn _ _ _ _ _ _ Rd R)as Path.
pose proof(path_mapped _ _ _ _ Mw R)as Ms.
pose proof(YiDL w s msg Frame Seed Launch)as Start.
destruct(YUH s bs pl rows n bo arr tx log builder msg fence first Start
(Yfo w s _ _ _ _ _ _ _ _ _ _ _ _ Frame Ix))
as(T&Floor&m&ca&sender&sp&fp&Cm&Cell&K&From&Read&MarkS&Fs&Room&Sp&Fp).
assert(J:FLOOKUP(globals s)(strlit "journal")=Some(ValWord log))by
exact(eq_trans(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed))Journal).
assert(Base:Yi4Q s).
{ exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,m,ca.
exact(conj T(conj J(conj Floor(conj Cm(conj Kind(conj Cell K)))))). }
pose proof(proj1(Yi4R input ctxt s0 k lower a u s z e ev rec D U P Root Path Body Cut Fr Gap Ms
Base(YgV e w s ev rec Frame Bank)Pre))as Iz.
pose proof(YiKE bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as Step.
destruct(YiAW bs pl rows n bo arr tx log builder msg fence first m ca input ctxt s0 k lower a u s z
D U P Root Path Body Cut Ms T J Floor Cm Cell K Kind Sp Pre)as(_&Tz&Kz&All&Close&Above).
destruct(YeV s ev rec(proj1(proj1(YgV e w s ev rec Frame Bank))))as(top&H&Bound&Cap).
rewrite Sp in H;injection H as<-.
assert(High:forall q,w2n rec<=w2n q ->memory z q=memory w q).
{ intros q L;rewrite Above by lia;now rewrite(f_equal memory Frame:memory s=memory w). }
destruct(YiK3 a e e w z ev rec Fr Gap Bank Iz High Quiet Words)as(Q&W).
assert(Time:lower<=clock(snd(evaluate(YA,a))))by(now rewrite Body).
exists child,z,last,rv;refine(conj Visit(conj Bind(conj Keys(conj
(YXb input ctxt s0 k lower _ a z D U P Root Visit Time)(conj _(conj _(conj RunO Exit))))))).
{ pose proof(proj1(YVU input ctxt s0 k a _ s bs pl rows n bo arr tx log builder msg fence first D Root Path(proj1 T)J))as Order.
refine(conj Iz(conj Q(conj W(conj(YiKB z bs pl rows n bo arr tx log builder msg fence first Tz Order)_)))).
exact(Yib a w z _ _ _ _ _ _ Pack
(Yib w s z _ _ _ _ _ _(Yof w s _ _ _ _ _ _ Frame)Step)). }
assert(Cells:forall i,i<176 ->Yj z m i=Yj s m i).
{ intros i L;pose proof(w2n_lt sp)as Limit.
assert(Off:w2n(m+n2w i)%w=w2n m+i)by(rewrite Yq by lia;reflexivity).
unfold Yj;apply Above;lia. }
exists bs,pl,rows,n,bo,arr,tx,log,builder,fence,first,m,ca,sender,sp,fp.
refine(conj Tz(conj _(conj Floor(conj _(conj _(conj Kz(conj _(conj _(conj _(conj _(conj Room _))))))))))).
- exact(eq_trans(dispatch_journal input ctxt s0 k a YfE z _ D Root Visit(proj1 journal_globals_fixed))
(eq_trans(eq_sym(dispatch_journal input ctxt s0 k a _ s _ D Root Path(proj1 journal_globals_fixed)))J)).
- unfold Ya;rewrite Names by auto;exact Cm.
- rewrite Cells by lia;exact Cell.
- rewrite Cells by lia;exact From.
- destruct Read as[Sep|Cr];[now left|right;exact(Yb9 s z _ _ _ _ _ _ All Cr)].
- unfold Ya;rewrite Names by(right;left;reflexivity);exact MarkS.
- unfold Ya;rewrite Names by(right;right;left;reflexivity);exact Fs.
- split;rewrite Close by(cbn;tauto);assumption.
Qed.

Lemma YiKl root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
(op=240 \/op=245) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached YA a(Yff d)e ->
Yl e=Yl a ->YIo d e ev rec) ->
Yj a ev 168=Yj a msg 152 ->YjK a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
(forall d e,reached YA a(Yff d)e ->Yl e=Yl a ->
forall z child last rv,reached YA a YfE z ->
YWH z ev rec child(n2w 2) ->YiP z(strlit "csnap"::YfD) ->
Y8 z ->Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
Yvu z msg ->evaluate(YfE,z)=(Some(panSem.Return rv),last) ->
YZj a last ev rec tail) ->
Y7s op YA a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links Opened.
refine(YiKj root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq w mid Hit Live Launch Run.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YiKk input ctxt s0 k lower a u w mid e ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Fr Gap Journal Live Launch Run)
as(child&z&last&rv&Vis&Bind&Keys&Ga&Lz&Seed&Test&Exit).
exact(YiK5 a last mid ev rec tail Exit
(Opened d e At Eq z child last rv Vis Bind Keys Ga Lz Seed Test)).
Qed.
End QcRU.

Module QcRV.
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
Import QFa Qhh QPq QB2 Qc1U Qc1V QQ0 QI0 Qef QCe Qb6 Qtz Qar QY QT Qda Qci QcR Qjt QZ Qap QaF Qaj QbI QQ QbT Qab Qai QAU Qaf QJ Qac Qaa QN QdF QG QaW.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Prologue.
Context(pre:S) (bs pl rows n bo arr tx log:word 64).
Context(builder:Qar.builder_region).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Local Abbreviation Heap:=(fun x:S=>Ym1 pre x bs tx msg fence first).

Local Abbreviation Ready:=(Yxm pre bs pl rows n bo arr tx log builder msg fence first).

Import ListNotations.
Lemma YiKm input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
YrJ pre entry bs tx msg fence first ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
Yd7(w2n cr)(globals entry) ->YgM entry child(cr+n2w 103)%w ->
Ready entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Ycb entry bs tx msg fence first recipient ->
Ready final/\YrJ pre final bs tx msg fence first.
Proof.
intros D start U P R Prior Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M R)as Mi.
pose proof(YeE input ctxt s0 k _ _ entry(strlit "evm_empty")D R(or_introl eq_refl))as Empty.
refine(YhQR pre bs pl rows n bo arr tx log builder msg fence first entry final child cr out
Mi Empty Ev Cur Fr Lo Gap _ Run).
intros p z r Pro E Body Flow.
pose proof(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ Pro Run Body))as Cut.
pose proof(YOD pre bs pl rows n bo arr tx log builder msg fence first entry p E Init)as Seed.
pose proof(Yn _ _ _ _ _ _ R Pro)as Visit.
assert(Act:YF p child)by(change(YF(Yl p)child);now rewrite E).
assert(Cells:forall q i,Yj p q i=Yj entry q i)by(intros;unfold Yj;now rewrite(f_equal memory E:memory p=memory entry)).
assert(G:globals p=globals entry)by exact(f_equal globals E).
pose proof(Yb9 entry p _ _ _ _ _ _(Ya1 entry p _ _ _ _ _ E)C)as Key.
pose proof(Ygin input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key))as Move.
assert(Off:w2n(cr+n2w 103)%w=w2n cr+103)by(apply Yq;pose proof(w2n_lt child);lia).
pose proof(Yp2 pre entry p _ _ _ _ _ Prior(YvF entry p _ _ _ _ _ E))as Initial.
pose proof(YhQS input ctxt s0 k lower p r z child cm bs pl rows n bo arr tx log builder msg fence first sender recipient
D U P Visit Body Cut Act Fr(eq_trans(Cells _ _)Ptr) (proj1 Seed)ltac:(rewrite G;exact J)
(eq_trans(Cells _ _)From) (eq_trans(Cells _ _)To) (YgK entry p _ _ _ _ _ sender(Ya1 entry p _ _ _ _ _ E)A) (or_intror Key))as Rel.
refine(YhQO pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k
p z child(cr+n2w 103)%w lower r D Visit Act Fr ltac:(lia)_ _(conj Seed Initial)Body Flow Cut _
(YhQM pre bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k p child D Visit Act Fr Low)).
- change(YgM(Yl p)child(cr+n2w 103)%w);now rewrite E.
- intros w High site s args b ls rt Reach Here Enter outcome t Call Good.
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(_&_&Keep).
refine(Keep w ltac:(lia)_).
intros u y rv Seen Exit.
pose proof(YbK _ _ _ _ _ _ _ _ _ Reach Here Enter)as At.
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Visit Reach))as Cs.
assert(B:b=Yh guestFn_move_ether)by(rewrite(Qci.entry_body s _ _ _ _ _ Cs Enter);reflexivity).
rewrite B in At.
pose proof(Yn _ _ _ _ _ _ At Seen)as Read.
refine(Yfva input ctxt s0 k p u y rv w lower D U P
(N.le_trans _ _ _ Cut(Ya6 _ _ _ _ _ _ _ _ Read Body Exit))Visit Read ltac:(lia)_ Exit).
rewrite G;destruct Order as(fp&sp&Fp&Sp&Le);exists fp,sp;split;[exact Fp|split;[exact Sp|lia]].
- intros site s args b ls rt Reach Here Enter outcome t Call Good.
split.
2:exact(Yp2 pre p t _ _ _ _ _ Initial(Rel site s args b ls rt Reach Here Enter outcome t Call Good)).
destruct(Move site s args b ls rt Reach Here Enter outcome t Call Good)as(Tt& (Rt&Kt&Lt) &_).
destruct Seed as(_&Rp&Kp&_).
split;[exact Tt|split;[intros owns H;exact(Rt owns(Rp owns H))|]].
split;[intros i I;exact(eq_trans(Kt i I)(Kp i I))|exact Lt].
Qed.
End Prologue.

Section Start.
Context(bs pl rows n bo arr tx log:word 64).
Context(builder:Qar.builder_region).
Context(msg fence first:word 64).
Local Abbreviation Tables:=(fun x:S=>Ybu x bs pl rows n bo arr tx log builder msg fence first).
Lemma YiKn input ctxt s0 k lower(entry final:S)child cr cm sender recipient out:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_frame_start)entry ->
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) ->
lower<=clock final ->sourceBase<=w2n bs ->
YF entry child ->FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) ->
YH child ->scratchStart<=w2n cr ->w2n cr+104<=w2n child ->
Yj entry child 112=panSem.Word cm ->
Yd7(w2n cr)(globals entry) ->YgM entry child(cr+n2w 103)%w ->
Tables entry ->FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log) ->
Yj entry cm 16=panSem.Word sender ->Yj entry cm 32=panSem.Word recipient ->
Ycv bs tx msg fence first entry sender ->Ycb entry bs tx msg fence first recipient ->
YrJ entry final bs tx msg fence first.
Proof.
intros D start U P R Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh Init J From To A C.
assert(Id:Ym1 entry entry bs tx msg fence first).
{ split;[intros own H;exact H|split;[intros;reflexivity|]].
pose proof(proj2(proj2(proj2 Init)))as Fields.
unfold Yga;split;apply Fields;cbn[tx_rows List.In];tauto. }
exact(proj2(YiKm entry bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr cm sender recipient out
D U P R(YvF entry entry _ _ _ _ _ eq_refl)Run Time Low Ev Cur Fr Lo Gap Ptr Order Fresh(conj Init Id)J From To A C)).
Qed.
End Start.
End QcRV.

Module QRz.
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
Import Qbet Qbeu QY Qgu QT Qa3 QU QcZ QQ Qmp QAe QJ Qac Qag Qmi QN.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiKo {F} root(start z t:state 64 F)m ev rec ret:
mapped z ->Ya z(strlit "cm")m ->Ya z(strlit "kind")(n2w 2) ->
YiP z(strlit "csnap"::YfD) ->
FLOOKUP(globals z)(strlit "ev")=Some(ValWord ev) ->
FLOOKUP(globals z)(strlit "cur_cont")=Some(ValWord rec) ->
reached root start YfE z ->evaluate(YfE,z)=(Some(panSem.Return ret),t) ->
exists en opened child cr entry final out,
reached root start(Yh guestFn_frame_open)en/\Yl en=Yl z/\
Ya en(strlit "msg")m/\Ya en(strlit "kind")(n2w 2) /\
evaluate(Yh guestFn_frame_open,en)=(Some(panSem.Return(ValWord child)),opened) /\
reached root start(Yh guestFn_frame_start)entry/\mapped entry/\globals entry=globals opened/\
FLOOKUP(globals entry)(strlit "ev")=Some(ValWord child) /\
FLOOKUP(globals entry)(strlit "cur_cont")=Some(ValWord cr) /\
w2n cr+104<=w2n child/\YiQ entry cr ev rec(n2w 2)m/\
(forall a,~YIK cr a ->memory entry a=memory opened a) /\
evaluate(Yh guestFn_frame_start,entry)=(Some(panSem.Return out),final) /\
Yy t=Yy final.
Proof.
intros M Cm Kind Sc Ev Cur Reach Run.
destruct(Ygig root start z t m ret(proj1 M)Cm Kind Reach Run)
as(en&opened&frame&ready&Path&Msg&Tag&E&Open&After&B&L&Rest).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite E;exact M).
assert(Ee:FLOOKUP(globals en)(strlit "ev")=Some(ValWord ev))by(rewrite(f_equal globals E:globals en=globals z);exact Ev).
assert(Ce:FLOOKUP(globals en)(strlit "cur_cont")=Some(ValWord rec))by(rewrite(f_equal globals E:globals en=globals z);exact Cur).
destruct(Y2U en opened ev rec(n2w 2)m frame(proj1 Me)Ee Ce Tag Msg Open)
as(child&cr& -> &Act&C& (Parent&Prev&K&Ptr)).
destruct(YbPf en opened ev(n2w 2)m _ Me Ee(ex_intro _ rec Ce)Tag Msg Open)
as(c&r& [= <-] &_&Cr&Gap&_).
rewrite C in Cr;injection Cr as<-.
pose proof(f_equal globals B:globals ready=globals opened)as G.
pose proof(f_equal memory B:memory ready=memory opened)as W.
assert(Mr:mapped ready)by(change(mapped(Yl ready));rewrite B;exact(YQ _ _ _ _ Open Me)).
assert(Sr:YiP ready(strlit "csnap"::YfD))by(unfold YiP,Ya;rewrite L;exact Sc).
destruct(Ygih root start ready t cr ret After Mr ltac:(rewrite G;exact C)Sr Rest)
as(entry&final&out&Site&Mp&Ge&Sp&O&S&A&Links&Other&Call&End).
rewrite G in Ge.
exists en,opened,child,cr,entry,final,out.
refine(conj Path(conj E(conj Msg(conj Tag(conj Open(conj Site(conj Mp(conj Ge _)))))))).
rewrite Ge.
refine(conj Act(conj C(conj Gap _))).
split.
{ unfold YiQ.
assert(Cells:forall j,j=0 \/j=8 \/j=16 \/j=40 ->Yj entry cr j=Yj opened cr j).
{ intros j J;rewrite(Links j J);unfold Yj;now rewrite W. }
pose proof(Cells 0(or_introl eq_refl))as Z;unfold Yj in Z;rewrite !(proj1 WORD_ADD_0)in Z.
rewrite Z,(Cells 8 ltac:(auto)),(Cells 16 ltac:(auto)),(Cells 40 ltac:(auto));auto. }
refine(conj _(conj Call End)).
intros a H;rewrite(Other a H);now rewrite W.
Qed.
End QRz.

Module QcRW.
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
Import Qya QOM QON QB2 QbfN QbfM Qef QCe Qb6 QeE QY Qgu QU QIG Qan QaJ QZ QbF Qap Qbh Qaj QQ QbT Qab Qai QAe QJ Qac QPv Q7G QcRV QRz QC7 Qaa QN Qaq QkE QG QM6 Qad Qbi Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiKp input ctxt s0 k lower(a u e z last:S)ev rec bs pl rows n bo arr tx log builder msg fence first m v:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
reached YA a YfE z ->
YWH z ev rec m(n2w 2) ->YiP z(strlit "csnap"::YfD) ->
Y8 z ->Ysa a e e ev rec bs pl rows n bo arr tx log builder msg fence first z ->
Yvu z msg ->evaluate(YfE,z)=(Some(panSem.Return v),last) ->
YrJ z last bs tx msg fence first/\
(forall q,w2n rec<=w2n q ->memory last q=memory z q).
Proof.
intros D boot U P Site DRun Time Fr Sep J0 Reach(_&Ez&Cz&Cm&Kind)Sc Arena(Bank&_&_&Ix&_)Launch Eval.
assert(M:mapped boot)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Site Reach))as Mz.
destruct(YUH z bs pl rows n bo arr tx log builder msg fence first Launch Ix)
as(Tbl&Floor&cm&ca&sender&sp&fp&Cm0&Target&K&From&Sender&_&_&Room&Ptr&_).
unfold Ya in Cm0;rewrite Cm in Cm0;injection Cm0 as<-.
destruct(YeV z ev rec(proj1(proj1 Bank)))as(top&H&Bound0&Cap).
rewrite Ptr in H;injection H as<-.
pose proof(proj1(proj2(proj2(proj1(proj1(proj1 Bank))))))as Empty.
assert(Bound:w2n m+176<=dimword 64)by(pose proof(w2n_lt sp);lia).
destruct(YiKo YA a z last m ev rec v Mz Cm Kind Sc Ez Cz Reach Eval)
as(op&opened&child&cr&entry&final&out&Path&E&Msg&Tag&Open&At&_&G&Act&C&_&
Record&Other&Call&End).
assert(BeforeEv:w2n m<=w2n ev)by lia.
assert(Mop:mapped op)by(change(mapped(Yl op));now rewrite E).
pose proof(f_equal globals E:globals op=globals z)as Ge.
pose proof(f_equal memory E:memory op=memory z)as Me.
destruct(YUr op opened entry m ca ev rec child cr Mop
ltac:(change(Y8(Yl op));now rewrite E)
ltac:(unfold Ybh;rewrite Ge;exact Empty)Fr
ltac:(rewrite Ge;exact Ez)ltac:(rewrite Ge;exact Cz)ltac:(rewrite Ge;exact Ptr)
Bound BeforeEv ltac:(unfold Yj;rewrite Me;exact Target)Msg Tag Open G C Other)
as(Fc&Bottom&Gap&Cut&Link&To&Upper&Lower&Hp&Order&Fresh).
rewrite Me in Upper,Lower;unfold Yo in Hp;rewrite Ge in Hp.
destruct(Ynz z op bs pl rows n bo arr tx log builder msg fence first ca E Tbl K)as(Tp&Kp).
pose proof(YUq op opened entry child bs pl rows n bo arr tx log builder msg fence first ca Mop
(eq_trans(YbD _ _ _ _ At)(eq_sym(YbD _ _ _ _ Path)))
(eq_trans(reached_byte_order _ _ _ _ At)(eq_sym(reached_byte_order _ _ _ _ Path)))Open G
ltac:(rewrite Me;exact Lower)Tp Kp)as(Switch&Te&Ke&J).
rewrite Ge in J.
assert(Journal:FLOOKUP(globals entry)(strlit "journal")=Some(ValWord log)).
{ rewrite J,(dispatch_journal input ctxt s0 k a _ z _ D Site Reach(proj1 journal_globals_fixed));exact J0. }
assert(Sent:Yj entry m 16=panSem.Word sender).
{ unfold Yj;rewrite Upper;[exact From|rewrite Yq by lia;lia]. }
assert(SenderEntry:Ycv bs tx msg fence first entry sender).
{ exact(YgK z entry _ _ _ _ _ sender
(YeL z op entry _ _ _ _ _(Ya1 z op _ _ _ _ _ E)(proj1 Switch))Sender). }
pose proof(Yn _ _ _ _ _ _ Site At)as Entry.
assert(TimeE:lower<=clock final)by exact(N.le_trans _ _ _ Time(Ya6 _ _ _ _ _ _ _ _ At DRun Call)).
split.
2:{ assert(Mode:Yyq entry child cr m).
{ refine(conj _(conj Order Fresh)).
exists bs,pl,rows,n,bo,arr,tx,log,builder,msg,fence,first,sender,ca.
exact(conj Te(conj Journal(conj Sent(conj To(conj SenderEntry(or_intror Ke)))))). }
destruct(Ygjv input ctxt s0 k lower entry final child cr m out
D U P TimeE Entry Act C Fc Bottom Gap Link Mode Call)as(_&_&Keep&_).
intros q Hi;rewrite(f_equal fst End:memory last=memory final),Keep;[apply Upper;lia|].
split;[right;lia|intro Eq;rewrite Eq,Yq in Hi by lia;lia]. }
assert(Low:sourceBase<=w2n bs)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Floor).
pose proof(YiKn bs pl rows n bo arr tx log builder msg fence first input ctxt s0 k lower entry final child cr m sender ca out
D U P Entry Call TimeE Low Act C Fc Bottom Gap Link Order Fresh Te Journal Sent To SenderEntry Ke)as Final.
destruct(evaluate_invariants _ _ _ _ Eval)as(Dl&_&Bl&_).
destruct(evaluate_invariants _ _ _ _ Call)as(Df&_&Bf&_).
refine(Yp2 z entry last _ _ _ _ _ _(Yp2 entry final last _ _ _ _ _ Final(YgRK final last _ _ _ _ _ End _ _))).
- intros X R;split;[exact(proj1 Switch X(Ya1 z op _ _ _ _ _ E X R))|].
intros ptr len Part _ q Cell.
destruct R as(h&_&_&_&_&_&Lim&_&_&_&_&_&_&_&_&_&_&_&_&Fit).
destruct(Fit ptr len Part)as(_&_&Roof).
change(w2n h<=scratchStart)in Lim;apply Lower;unfold YB in Cell;lia.
- rewrite Dl,Df,(YbD _ _ _ _ At);exact(YbD _ _ _ _ Reach).
- rewrite Bl,Bf,(reached_byte_order _ _ _ _ At);exact(reached_byte_order _ _ _ _ Reach).
Qed.
End QcRW.

Module QcRX.
Import SourceSemantics Parameters.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QRN Qef QbXs QY Qet Qly QaJ QZ QbM Qrk QbP Qai QJ Qac QcR7 QcRU QcRW QwE QcQv QeN QN QG QtX Qee QlF QaW Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiKq root stack tail l input ctxt s0 k lower(a u:S)ev rec bs pl rows n bo arr tx log msg fence first builder op:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
(op=240 \/op=245) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->Y8 a ->Yad a ev ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->
YcB bs tx msg fence first a ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
(forall d e,op=(if d:bool then 245 else 240) ->reached YA a(Yff d)e ->
Yl e=Yl a ->YIo d e ev rec) ->
Yj a ev 168=Yj a msg 152 ->YjK a msg 152 ->
FLOOKUP(globals a)(strlit "journal")=Some(ValWord log) ->
YbY a tx ->
(forall spec,List.In spec tx_rows ->YfW a tx spec) ->
Y7s op YA a a ev rec tail.
Proof.
intros D start U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links.
refine(YiKl root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder op
D U P Site Op Body Low Nest X Arena Pb Layout Target Chain Ready Link Init Journal Fields Links _).
intros d e At Eq z child last rv Reach Bind Sc ArenaZ Live Launch Call.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
destruct(YiKp input ctxt s0 k lower a u e z last ev rec bs pl rows n bo arr tx log builder msg fence first child rv
D U P Site Body Low Fr Gap Journal Reach Bind Sc ArenaZ Live Launch Call)as(Move&Above).
destruct Live as(_&Cells&_&_&Pass).
destruct(YiK6 a z ev rec root stack tail l bs tx msg fence first Nest X Arena Chain Cells Pass)
as((Heap& (lbl&Place&Slot)) &Keep).
refine(conj(conj _(ex_intro _ lbl _))_).
- destruct Chain as(owns&R&Chain).
intros p r I b len Seg q Q.
destruct(Chain p r I b len Seg)as(Own&Floor).
rewrite(proj2(Move owns(proj1(Pass owns R)))b len Own Floor q Q).
exact(Heap p r I b len Seg q Q).
- assert(Same:forall i,i<280 ->Yj last ev i=Yj z ev i).
{ intros i Hi;apply Above.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
split;[unfold YCn;rewrite !Same by lia;exact Place|now rewrite Same by lia].
- destruct Arena as(hp&fp&sp& (Hp&_) &_&Hi&_).
intros q Own High.
destruct(Y5X a root stack ev rec tail l hp q Nest X Hp Hi Own High)as(Cls&_).
rewrite(Above q(proj1(proj2(proj2 Cls))));exact(Keep q Own High).
Qed.
End QcRX.

Module QcRY.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qid Qk0 Quq Qjj QfY Qef Qb6 Qdg QcOP Qet QcA QaJ Qc4 QaX Qbe Qb4 Qak QbY QbM QbB Qa4 QaL QbP Qjo Qkz Qai QaE Qcu QJ Qac QcRX QcQv Qkt Qe4 Qmh Qs6 Qj1 QkC QeN Qaa Qmc QaR QN QG Qat Qd8 QnI Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Definition YiKr(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live Aux:state 64 HostMemory.HostMemory->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->Live x ->Aux x ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w b)) ->evaluate(YA,a)=(None,u) ->
~YbS(dec_clock x)y j ->y=YjJ(dec_clock x)u pc ->
~YeJ a b ->List.In(w2n b)Yfw ->(w2n b=240 \/w2n b=245) ->Y8 a ->
forall ev rec tail root stack l,YaK x ev rec tail ->xinv ev rec tail l a ->
nested_frames root stack((ev,rec)::tail) ->Yad x ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
Y7s(w2n b)YA a a ev rec tail.

Lemma YiKs input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->YmD start lower ->YAv start lower ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->Live x ->
forall a,Yl a=Yl x ->receipt_journal a bs pl rows n bo arr tx log builder msg fence first) ->
(forall x,Live x ->exists owns,Y7 x bs tx msg fence first owns/\Yi4 head msg owns) ->
YiKr start head lower bs tx msg fence first Live(fun x=>Ynr bs tx msg fence first x/\YoI head bs msg x).
Proof.
intros D start U P At AWH Src RootAt Heap x y j Past On Run Next Cut Lx(Keys&Targets)Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l C X Nest Buf Chain.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
pose proof(Yen x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx a eq_refl)as(Tables&FloorR&LeftJ&RightJ&ActWarm&IxLive&CallerLinks&Jname&Jcap).
destruct(Heap x Lx)as(owns&RuntimeAtX&RootQuery).
assert(Target:YkZ bs tx msg fence first x ev).
{ destruct(classic(YsM x ev rec tail))as[Saved|Missing].
- exact(YtT x bs tx msg fence first ev rec tail C Keys Saved).
- refine(Yt7 head x bs tx msg fence first ev owns RootQuery RuntimeAtX _).
exact(Yt8 head bs msg x ev rec tail Targets C Missing). }
pose proof(YfT bs tx msg fence first x a ev eq_refl Target)as Targ.
pose proof(YpS bs pl rows n bo arr tx log builder msg fence first a(dec_clock x)eq_refl ActWarm)as Ax.
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log builder msg fence first Ax Ex)
as(_&Links&W1&W2).
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first
D Site(Yh7 a _ _ _ _ _ _ _ _ _ _ _ _ Tables IxLive))as Lay.
destruct Tables as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs&Ts&_).
destruct(CallerLinks bs tx Bs Ts)as(Fields&Rows&_).
refine(YiKq root stack tail l input ctxt s0 k lower a u ev rec bs pl rows n bo arr tx log msg fence first builder(w2n op)
D U P Site Lop Body Low Nest X Arena Pb Lay Targ Chain _ _ _ Jname Fields Rows).
- pose proof(YBg(dec_clock x)y j pc op Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
pose proof(YiDF input ctxt s0 k lower D U P AWH Src head x y j At Past On Run Next Cut Bank W pc u op
AS NC N1 N2(fun B=>Skip(proj1 B))NK Pc Site Body Ey Fetch Lop Arena ev rec Ex Fr Gap Pb)as Ready.
intros d e Kind Hit Eq;exact(proj1(proj2(Ready d e Kind Hit(Yn _ _ _ _ _ _ Site Hit)Eq))).
- rewrite !Ybp;exact(f_equal panSem.Word(proj1 Links)).
- pose proof RuntimeAtX as R.
destruct ActWarm as(c&cr&r&t&_&_&_&_&_& (floor&Access) &L&H).
intros h Ptr.
destruct(YxN a bs tx h msg fence first owns c floor r t(Ya1 x a bs tx msg fence first eq_refl owns R)Ptr Access L H)
as(A&_&_&_&Ra&_).
exists r;split;[rewrite A,L;apply Ybp|exact Ra].
Qed.
End QcRY.

Module QcRZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QfY Qdg Qet QaJ Qc4 QaX Qbe Qb4 Qak QbY QbM QbB Qa4 QbP Qjo QaE Qcu QJ QcQv QeN QN QG Qat Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Definition YiKt(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live Aux:state 64 HostMemory.HostMemory->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->Live x ->Aux x ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w b)) ->evaluate(YA,a)=(None,u) ->
~YbS(dec_clock x)y j ->y=YjJ(dec_clock x)u pc ->
~YeJ a b ->List.In(w2n b)Yfw ->(w2n b=241 \/w2n b=242) ->Y8 a ->
forall ev rec tail root stack l,YaK x ev rec tail ->xinv ev rec tail l a ->
nested_frames root stack((ev,rec)::tail) ->Yad x ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
Y7s(w2n b)YA a a ev rec tail.
End QcRZ.

Module QcRa.
Import Qbq QKx.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import HostMemory.
Import QY QT Qb3 QaJ Qap QbU QcNL Qf5 QbM Qaj QaU QpW QQ QbT QjE Qbm Qab Qai Qao QJ Qbw Qac Qag QcPE QcOF QcP6 QaS Qk5 QeN Qkm Qaa QaR QN Qaq QG Qd8 Qav Qae.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Opaque Yi guestAst evaluate dispatcher.

Lemma YiKu input ctxt s0 k lower(a u h y:S)f ev rec result bs tx msg fence first owns(q:word 64):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(f=guestFn_op_staticcall \/f=guestFn_op_delegatecall) ->
reached YA a(Yh f)h ->Yl h=Yl a ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Y7 a bs tx msg fence first owns ->
w2n bs<=w2n q ->YaJ(w2n q+8)(globals a) ->
(forall pre rr,evaluate(YdK(Yh f),h)=(rr,pre) ->
YaW rr ->launch_cell h ev rec q 0 pre) ->
evaluate(Yh f,h)=(result,y) ->Yaf result ->
memory y q=memory a q.
Proof.
intros D start U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R Floor Alloc Writer Run Good.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(path_mapped _ _ _ _ M Site)as Ma.
pose proof(path_mapped _ _ _ _ Ma Hit)as Mh.
assert(MG:Yy h=Yy a)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 h).
{ unfold Y8,YaL in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena. }
assert(Loc:YQD ev q 0).
{ right;rewrite(proj1 WORD_ADD_0);destruct Alloc as(hp&_&Bound&Hi).
change(w2n Yz)with scratchStart in Hi;lia. }
enough(Keep:Yj y q 0=Yj h q 0).
{ unfold Yj in Keep;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a)in Keep;exact Keep. }
refine(YiFI q 0 start h y f ev rec result Kind(proj1 M)
(Yn _ _ _ _ _ _ Site Hit)Mh Fr Gap Loc Writer(Yer a h ev rec MG Ex)
(Yen a h ev MG Pb)Ah Run Good _).
intros en mid flag Inner Live Quiet Eval Flow.
pose proof(Yn _ _ _ _ _ _ Hit Inner)as At.
pose proof(path_mapped _ _ _ _ Ma At)as Me.
apply(YiEz q 0 en mid h ev rec flag Me Fr Loc Gap Live Eval Flow).
intros ->.
destruct(proj2(generic_publication_records input ctxt s0 k lower en mid ev rec D
(Yn _ _ _ _ _ _ Site At)Me(proj2(proj2 Live))Fr Gap(proj1(proj1 Live))(or_introl Quiet)U P
(N.le_trans _ _ _ Low(Ya6 _ _ _ _ _ _ _ _ At Body Eval))Eval))
as(child&cr&cm&_&_&_&_&_&_&_&Words&_).
unfold Yj;rewrite(proj1 WORD_ADD_0).
exact(Words Quiet a(proj1 Ma)Site(ex_intro _ f(ex_intro _ h(conj Kind(conj Hit Inner))))bs tx msg fence first owns R q Floor Alloc).
Qed.

Lemma YiKv input ctxt s0 k lower(a u:S)op ev rec tail bs tx msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->(op=244 \/op=250) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
let body:=Yh(Yaz op)in
(forall h,reached YA a body h ->Yl h=Yl a ->
forall site name args,Ydr YhW name=true ->name<>strlit "extend_memory" ->YN site name args ->
YcE(YdK body)h(rjbL h ev rec)site name args) ->
(forall h,reached YA a body h ->Yl h=Yl a ->
forall pre rr,evaluate(YdK body,h)=(rr,pre) ->YaW rr ->
YkX a pre bs tx msg fence first(fun b len=>exists p z,List.In(p,z)((ev,rec)::tail) /\Yev a p b len)) ->
forall h y r,reached YA a body h ->Yl h=Yl a ->evaluate(body,h)=(r,y) ->
(exists v,r=Some(panSem.Return v)) \/ (exists err,r=Some(Exception(strlit "EvmErr")err)) ->
forall p z,List.In(p,z)((ev,rec)::tail) ->forall b len,Yev a p b len ->
forall q,YB b len q ->memory y q=memory a q.
Proof.
intros D start U P Site Body Low Op Fr Gap Ex Pb Arena(owns&R&Chain)body Bank Heap h y r Hit Eq Run Flow p z InP b len Seg q InQ.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Op as[->| ->];[right|left];reflexivity).
destruct(Chain p z InP b len Seg)as(Own&Floor).
pose proof R as(hp&_&_&_&Hp&_&Lim&BT&TF&FM&_&_&_&_&_&_&_&_&_&Bound).
pose proof(proj2(proj2(Bound b len Own)))as Roof.
pose proof InQ as(Lo&Hi).
assert(Through:YaJ(w2n q+8)(globals a))by(exists hp;split;[exact Hp|lia]).
refine(YiKu input ctxt s0 k lower a u h y _ ev rec r bs tx msg fence first owns q
D U P Site Body Low Kind Hit Eq Fr Gap Ex Pb Arena R ltac:(lia)Through _ Run _).
- intros pre rr Pre FlowP.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(f_equal(@Yy HostMemory.HostMemory)Eq:Yy h=Yy a)as MG.
split.
+refine(Yfyt start h pre h _ ev rec rr Kind(proj1 M)Root(path_mapped _ _ _ _ M Root)
Fr Gap(Bank h Hit Eq)_ Pre FlowP).
refine(conj(conj(Yer a h ev rec MG Ex)(fun _ _=>eq_refl))
(conj(Yen a h ev MG Pb)_)).
unfold Y8,YaL in*;rewrite(f_equal snd MG:globals h=globals a);exact Arena.
+unfold Yj;rewrite(proj1 WORD_ADD_0),(f_equal fst MG:memory h=memory a).
exact(proj2(Heap h Hit Eq pre rr Pre FlowP owns R)b len q Own
(ex_intro _ p(ex_intro _ z(conj InP Seg)))Floor InQ).
- destruct Flow as[(v& ->)|(err& ->)];[exact Logic.I|reflexivity].
Qed.
End QcRa.

Module QcRb.
Import QaU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QEs Qnk QcLR QaJ Qap Qbr Qaj Q9h QRo QpW Qsz QQ Qab Qai QcLS Qao QJ Qbw Qaa QN QG Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Lemma YiKw input ctxt s0 k lower(a u e o:S)ev rec mark body site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
Yi3M(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->rjbL o ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
split;[exact(Yi3P input ctxt s0 k lower a u e o ev rec mark body site f args D U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl)|].
destruct(YrZ a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Qaa.Yn _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(bs&pl&rows&n&bo&arr&tx&log&builder&msg&fence&first&target&Floor&Order&RM&Idx&Addr&Key).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi4F input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap(conj(proj1 Ien)(proj1(proj2 Ien)))RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(YhN(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(Yi4I input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3J en z ex C Body).
Qed.
End QcRb.

Module QcRc.
Import Base Classical.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import asm.
Import alignment.
Import Parameters SourceSemantics.

Import SourceAllocation.
Import Parameters.
Import SourceSemantics.

Import Base.
Import words alignment.
Import panSem.
Import SourceSemantics Parameters.
Import Ast HostMemory.
Import extra.
Import option.
Import alist.
Import panProps.
Import Challenge NatE Observations Parameters SourceSemantics SubmissionModel.
Import Submission.
Import list.
Import ffi.
Import QKp QaB QY QT QU QDr QcA Qap QaU Qkb Qsu Qsz QQ Qbm Qab Qbn Qao QJ Qac Qbz Qbo QN Qas Qc0 QhR Qad Qam Qcp Qae.
Open Scope N_scope.
Local Opaque Yi guestAst evaluate dispatcher.

Theorem YiKx {F}(s t o:state 64 F)ev rec r hp addr ret:
YH ev ->w2n rec+104<=w2n ev ->w2n Yz<=w2n rec ->mapped s ->
FLOOKUP(globals s)(strlit "ev")=Some(ValWord ev) ->Yj s ev 168=Word(Yx r) ->
YaP s hp r ->Yo s hp ->w2n hp<=w2n Yz ->Ya s(strlit "addr")addr ->
qbb o ev rec s ->evaluate(Yh guestFn_warm_address,s)=(Some(panSem.Return ret),t) ->forall a,w2n rec<=w2n a ->memory t a=memory s a.
Proof.
intros Fr Gap HL M Ev S168 Row Hp Lim Addr(Bs&Ps)Run.
set(tab:=Yx r)in*.
assert(D:memaddrs s(ev+n2w 168)%w)by(apply(Ycf s ev 168 M Fr);[lia|reflexivity]).
assert(Slot:Yj s ev 168=Word(Yaa(memory s)ev 168))by apply Ybp.
assert(Tab:Yaa(memory s)ev 168=tab)by(rewrite S168 in Slot;injection Slot as E;exact(eq_sym E)).
change(evaluate(Seq warm_mark(panLang.Return(panLang.Const(n2w 0))),s)=(Some(panSem.Return ret),t))in Run;destruct(YaD warm_mark _ s t ret eq_refl Run)as(mid&Write&End).
assert(EndFrame:Yl t=Yl mid).
{ rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;destruct(_<=?_)in End;injection End as _<-;reflexivity. }
destruct(Yc1 s mid None _ _ Write)as(pc&l0&rt&rv&fin& (vals&Read&L&_) &SetCall&Inner&_).
change(extra.OPT_MMAP(eval s)[Ygk 168;Var Local(strlit "addr");panLang.Const(n2w 1)]=Some vals)in Read.
cbn[extra.OPT_MMAP]in Read;rewrite(YeI s ev 168(Yaa(memory s)ev 168)Ev D(Ybp s ev 168))in Read.
rewrite Tab in Read.
change(eval s(Var Local(strlit "addr")))with(FLOOKUP(locals s)(strlit "addr"))in Read;unfold Ya in Addr;rewrite Addr in Read;injection Read as<-.
assert(Fs:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 M),Fs in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of SetCall with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Men:mapped en)by exact M.
pose proof(YeYu en fin hp r addr(n2w 1)rv(YhG s en hp r eq_refl eq_refl eq_refl Row)Hp Lim Men eq_refl eq_refl eq_refl SetCall)as High.
assert(FrT:Yl t=Yl fin)by(now rewrite EndFrame,Inner).
intros a A;rewrite(f_equal(@memory 64 _)FrT:memory t=memory fin);apply High;lia.
Qed.
Lemma YiKy {F} root(start o:state 64 F)ev rec site args:
mapped start ->YH ev ->w2n rec+104<=w2n ev ->YN site(strlit "warm_address")args ->
(forall x p ls rt,reached root start site x ->QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x))) ->
forall x p ls rt r z,reached root start site x ->qbb o ev rec x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
evaluate(p,set_locals ls(dec_clock x))=(r,z) ->Yaf r ->forall a,w2n rec<=w2n a ->memory z a=memory x a.
Proof.
intros M Fe Gap Here Seeds x p ls rt r z At Ix Enter Body Fl.
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct(Seeds x _ ls rt At Enter)as(ev' &r0&hp&addr&Ev' &S168&Row&Hp&Lim&Addr&HL).
pose proof Ix as((Sx&_) &_).
assert(Ev:FLOOKUP(globals(set_locals ls(dec_clock x)))(strlit "ev")=Some(ValWord ev))by exact(proj1(proj1 Sx)).
rewrite Ev in Ev';injection Ev' as<-.
assert(Ien:qbb o ev rec(set_locals ls(dec_clock x)))by exact(Ypa o x _ ev rec eq_refl Ix).
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- exact(YiKx(set_locals ls(dec_clock x))z o ev rec r0 hp addr rv Fe Gap HL Mx Ev S168 Row Hp Lim Addr Ien Body).
- change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Y18(set_locals ls(dec_clock x))z ex(proj1 Mx)Body).
Qed.
End QcRc.

Module QcRd.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qb8 QT Qpa Qkd Q8U QPy Qb3 QaJ Qap QbU QAX QaU QVe Qrk QpW Qsz QQ QbT QjE Qai Qao QJ Qac Qag QcRb QcRc Qk5 Qaa QaI QN QG QEw QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Lemma YiKz input ctxt s0 k lower(a u e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first site f args:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a(Yh f0)e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->Yh5 op=f0 ->mapped e ->Yl e=Yl(Ya0 a(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
let P:=fun v=>YfR v ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdK(Yh f0))e(Yob op)z ->YrD(Yob op)z P) ->
Ydr YhW f=true ->f<>strlit "extend_memory" ->YN site f args ->
forall x p ls rt r z,reached(YdK(Yh f0))e site x ->rjbL x ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->rjbL x ev rec z/\forall q,w2n rec<=w2n q ->memory z q=memory x q.
Proof.
intros D start U Saved Site Rd DRun Low Op Lf M En Fe Gap Sx Ba RM Layout Links W1 W2 P Cb W Ne Here
x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0.
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ assert(Seeds:forall x p ls rt,reached(YdK(Yh f0))e site x ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->Yfza rec(set_locals ls(dec_clock x))).
{ intros x p ls rt At Enter.
exact(Yi6T a e f0 op ev rec bs pl rows n bo arr tx log builder msg fence first Op Lf M En Fe Sx Ba RM Links W1 W2 Cb site x args p ls rt At Here Enter). }
split.
- exact(YgBT input ctxt s0 k lower a u e x0 ev rec Yg6 _ site args D U Saved Site Rd DRun Low Fe Gap Here Seeds
x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
- exact(YiKy _ e x0 ev rec site args M Fe Gap Here Seeds
x0 p0 ls0 rt0 r0 z0 At0(conj(proj1 I0)(proj1(proj2 I0)))Enter0 Run0 Fl0). }
destruct Layout as(Floor&Order&Ix&Handles).
subst f0.
pose proof(YQq f W Ne Nw)as Kind.
refine(YiKw input ctxt s0 k lower a u e x0 ev rec Yg6 _ site f args D U Saved Site Rd DRun Low Fe Gap Here Kind _ x0 p0 ls0 rt0 r0 z0 At0 I0 Enter0 Run0 Fl0).
intros x p ls rt At Enter.
assert(J:Ylg e ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a e _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)En)(f_equal memaddrs En)(f_equal be En)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fe Sx Ba(proj1 Ix)Links W1 W2)
(conj Ix Handles))). }
refine(Yi6Q input ctxt s0 k lower op e x ev rec bs pl rows n bo arr tx log builder msg fence first site f args p ls rt
D U Saved Op M Fe Floor Order J Cb(Yn _ _ _ _ _ _ Site Rd)At _ Kind Here Enter).
destruct(YgI Yg6 _ _ _ _ _ _ _ _ Rd At Here)as(q&R&_).
destruct(evaluate(q,x))as[r z]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ R DRun E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcRd.

Module QcRe.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QkP QCx QbXo Qo2 QY QT Qkd Qd3 Qh2 QZ Qap QbU QbM Qx6 QaU QgF Qbq QQ QjE Qi7 Qab Qao QJ Qbw Qac Qag QcQx Qk5 QN QG Qd8 Qam Qav QcR1 QKx Qc1B Qc1E Qbb8 QNC QSF QbmC Qa6 Qb3.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.

Import ListNotations.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiL0(start s h pre:S)f0 ev rec r bs tx msg fence first sel:
(f0=guestFn_op_staticcall \/f0=guestFn_op_delegatecall) ->
mapped start ->reached QG.entry_call start(Yh f0)h ->Yl h=Yl s ->
YH ev ->w2n rec+104<=w2n ev ->Yay s ev rec ->
Yad s ev ->Y8 s ->
let Layout:=fun y=>YkX s y bs tx msg fence first sel in
(forall site name args,Ydr YhW name=true ->name<>strlit "extend_memory" ->YN site name args ->
forall x p ls rt out z,reached(YdK(Yh f0))h site x ->
Y8f s ev rec(ev+n2w 112)%w x ->Layout x ->
QJ.entry_call x name args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(out,z) ->Yaf out ->
Y8f s ev rec(ev+n2w 112)%w z/\Layout z) ->
evaluate(YdK(Yh f0),h)=(r,pre) ->YaW r ->Layout pre.
Proof.
intros Kind M Site Eq Fr Gap Stack Buf Arena Layout Writers Run Flow.
pose proof(path_mapped _ _ _ _ M Site)as Mh.
assert(MG:Yy h=Yy s)by exact(f_equal(@Yy HostMemory.HostMemory)Eq).
assert(Ah:Y8 h).
{ unfold Y8,YaL in*;rewrite(f_equal snd MG:globals h=globals s);exact Arena. }
assert(Empty:forall y:S,QkP.YeP s y ev ev ev ev ev).
{ intros y owns(_&_&_&_&_&_&_&Bad&_);lia. }
destruct(Yj9 s ev rec 112 Fr Gap Stack eq_refl)as(K&Hand&Unt&Lev&Cell).
set(a:=(ev+n2w 112)%w)in*.
assert(Cls:Yex ev rec a).
{ refine(conj K(conj Unt(conj Lev _)));unfold a;split;intro EqAddr;apply Qa6.Ydn in EqAddr;change(dimword 64)with 18446744073709551616 in*;lia. }

assert(Shift:forall x z,Yo2 x z ev ->Layout x ->Layout z).
{ intros x z D0 Lx;exact(Yib s x z _ _ _ _ _ sel Lx
(YhPx x z _ _ _ _ _ sel(refund_memory x z(proj1 D0)))). }
refine(proj2(proj1(YgSP s ev ev ev ev ev ev rec a Fr Gap Cls Hand
Layout Shift h pre f0 r Kind Mh _ _ Run Flow))).
- intros site name args W Here x p ls rt out z At(((_&Watch) &Lx) &B&A)Enter Eval Good.
assert(Keep:Y8f s ev rec a z/\Layout z).
{ destruct(classic(name=strlit "extend_memory"))as[->|Ne].
- destruct(YgI Yg6 _ _ _ _ _ _ _ _ Site At Here)as(site' &Root&H).
pose proof(path_mapped _ _ _ _ Mh At)as Mx.
split;[exact(YiJt start x z s site' ev rec args p ls rt out a(proj1 M)Root H
Mx Fr Gap Cls(conj Watch(conj B A))Enter Eval Good)|].
exact(Yib s x z _ _ _ _ _ sel Lx(YhQ2 sel start x z ev rec site' args p ls rt out bs tx msg fence first
(proj1 M)Root H Mx Fr Gap(proj1 Watch)B A Enter Eval Good)).
- exact(Writers site name args W Ne Here x p ls rt out z At
(conj Watch(conj B A))Lx Enter Eval Good). }
exact(conj(conj(conj(Empty z)(proj1(proj1 Keep)))(proj2 Keep))(proj2(proj1 Keep))).
- exact(conj(conj(conj(Empty h)(cellP_data s h ev rec a _ MG Cell))
(Yof s h _ _ _ _ _ sel Eq))
(conj(Yen s h ev MG Buf)Ah)).
Qed.
End QcRe.

Module QcRf.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qjl QwP QjA QkP QbVy QD6 Qar QT QU Qb3 QbHM QbHN Qan Qaj QaC QgL Qr2 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qac Qaa QaI QN QG Qaz Qam Qae.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque evaluate guestAst Yi.

Import extra.


Import Qc1F Qc1G QKx QbXj QOs QO4 Qc1H.
Theorem YiL1 sel input ctxt s0 k ex ef v lower bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return v),ef) ->
YkX ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge RM C Idx Order Addr Mode Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.
pose proof At as AtF.
assert(Sh:exists q,Yh guestFn_ext_code_of=panLang.DecCall(strlit "a")One(strlit "get_account")[panLang.Var Local(strlit "addr")]q)by(eexists;reflexivity).
destruct Sh as(q&Sh).
rewrite Sh in At,Run.
pose proof Run as Run0.
lazymatch type of Run with evaluate(?Q0,_)=_=>pose proof(reached_root Q0 ex)as S0 end.
destruct(Yh0 _ ex ex ef _ _ _ _ q _ S0 Run Logic.I)as(bd&ls&rt&r0&z&Entry&In&Body&Fl0&Cases).
destruct Cases as[(v1& -> &Next&last1&Tail&Ft1)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Idxen:YbW en bs tx)by exact(YdM ex en _ _ eq_refl Idx).
assert(Key:Yd5 en bs tx target).
{ destruct Mode as[H|(A&B)];[now left|right].
exact(conj(YJY true ex en tx target eq_refl A)(YDD ex en bs target eq_refl B)). }


destruct(YfZ en bs tx _ Idxen Key)as(Kp&Kb).
assert(Kaddr:Ya en(strlit "addr")target)by exact eq_refl.
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run0 Body)as Tz.
assert(RMen:Yam en bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM).
pose proof(YhQ3 sel input ctxt s0 k en z v1 lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P Body ltac:(lia)RMen Sponge target Kp Kb Kaddr)as CacheZ.
pose proof(Yib ex en z _ _ _ _ _ sel(Yof ex en _ _ _ _ _ _ eq_refl)CacheZ)as PostZ.
destruct(Y9v input ctxt s0 k en z v1 target lower bs pl rows n bo arr tx log builder msg fence first D
(Qaa.Yn _ _ _ _ _ _ At In)U P ltac:(lia)Sponge RMen(Yi3 ex en _ _ eq_refl C)Idxen Order Kaddr Key Body)as(RMz&Cz&_).
lazymatch type of Tail with evaluate(_,?st)=_=>set(u1:=st)in*end.
assert(RM1:Yam u1 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl z u1 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RMz).
assert(C1:YfO u1 tx(YE bs))by exact(Yi3 z u1 _ _ eq_refl Cz).
pose proof(path_mapped _ _ _ _ Mx Next)as M1.
apply(Y3r ex last1 ef bs tx msg fence first sel Ft1).
assert(Sh2:exists r2,q=panLang.DecCall(strlit "c")(Comb[One;One])(strlit "get_code")r2(panLang.Return(panLang.Var Local(strlit "c")))).
{ assert(Q:Yh guestFn_ext_code_of=Yh guestFn_ext_code_of)by reflexivity.
rewrite Sh in Q at 1;injection Q as Eq;rewrite Eq;eexists;reflexivity. }
destruct Sh2 as(r2& ->).
destruct(Yh0 _ ex u1 last1 _ _ _ _ _ _ Next Tail Logic.I)as(bd2&ls2&rt2&r02&z2&Entry2&In2&Body2&Fl2&Cases2).
destruct Cases2 as[(v2& -> &Next2&last2&Tail2&Ft2)|(tag&ex' &E0&E1&_)];[|rewrite E0 in E1;discriminate E1].
pose proof Entry2 as(vs2&A2&L2&_).
assert(Fn2:exists ps,FLOOKUP Yi(strlit "get_code")=Some(ps,(Yh guestFn_get_code,Comb[One;One])))by(eexists;vm_compute;reflexivity).
destruct Fn2 as(ps&Fn2).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 M1)Fn2 L2)as ->.
lazymatch type of Body2 with evaluate(_,?st)=_=>set(en2:=st)in*end.
assert(Me2:mapped en2)by exact M1.
assert(RM2:Yam en2 bs pl rows n bo arr tx log builder msg fence first)by exact(Ycl u1 en2 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM1).
assert(C2:YfO en2 tx(YE bs))by exact(Yi3 u1 en2 _ _ eq_refl C1).
assert(In2f:reached(Yh guestFn_ext_code_of)ex(Yh guestFn_get_code)en2)by(rewrite Sh;exact In2).
destruct(YOh input ctxt s0 k ex _ en2 D AtF In2f)as(bs' &Bs' &Sk).
pose proof RM2 as(hp&old&fresh&warm&_&_&_&_&_&_&_&_&Bs2&_).
rewrite Bs2 in Bs';injection Bs' as<-.
pose proof(YhQ4 sel en2 z2 bs pl rows n bo arr tx log builder msg fence first v2 RM2
C2(proj1 Order)(proj2 Order)Me2 Sk Body2)as Keep.
pose proof(Yib ex en2 z2 _ _ _ _ _ sel(Y3r ex z en2 _ _ _ _ _ sel eq_refl PostZ)Keep)as Cache2.
apply(Y3r ex last2 last1 bs tx msg fence first sel Ft2).
lazymatch type of Tail2 with evaluate(_,?st)=_=>set(u2:=st)in*end.
assert(Final:Yl last2=Yl u2).
{ rewrite evaluate_eqn in Tail2;cbn[evaluate_body eval]in Tail2.
destruct(FLOOKUP _ _)as[w|]in Tail2;[destruct(_<=?_)in Tail2|];injection Tail2 as _<-;reflexivity. }
exact(Y3r ex u2 last2 bs tx msg fence first sel Final(Y3r ex z2 u2 bs tx msg fence first sel eq_refl Cache2)).
Qed.
End QcRf.

Module QcRg.
Import QkE.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QblB Q6e Qar QY QT QU QEs QcLR Qan QZ Qap Qaj QgL QVe Qsu Q7t Q9h QpW QG8 QQ QbT Qa8 Qab Qai QJ QeI Qgr Qy3 Qaa QaI QN QG QcRf QKx Qc1E Qc1B QNC QwP QaC Qr2 Qaz.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Theorem YiL2 sel input ctxt s0 k ex ef v lower o ev rec bs(pl rows n bo arr:word 64)tx(log:word 64)(builder:Qar.builder_region)msg fence first target:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(YiM)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->w2n YG<=w2n bs ->
YH ev ->w2n rec+104<=w2n ev ->rjbL o ev rec ex ->
Yam ex bs pl rows n bo arr tx log builder msg fence first ->YfO ex tx(YE bs) ->YbW ex bs tx ->
Yaj bs tx ->Ya ex(strlit "addr")target ->Yd5 ex bs tx target ->
evaluate(YiM,ex)=(Some(panSem.Return v),ef) ->
YkX ex ef bs tx msg fence first sel.
Proof.
intros D start At U P Time Sponge Fe Gap Ix RM Cache Idx Order Addr Target Run.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 At)as Mx.

refine(proj2(Y1A ex ef v(fun y=>rjbL o ev rec y/\YkX ex y bs tx msg fence first sel)Mx Run _
(fun x X=>proj2(proj2(proj1 X)))_ _)).
{ intros x y E Dom B(Bx&Fx);split;[exact(rjbL_data o x y ev rec E Bx)|].
refine(Yib ex x y _ _ _ _ _ sel Fx(YhPx x y _ _ _ _ _ sel(refund_memory x y _))).
refine(conj(f_equal snd E)(conj Dom(conj B _)));intros;now rewrite(f_equal fst E:memory y=memory x). }
{ intros x y Step(Bx&Fx);split;[exact(Yi3K x y o ev rec Fe Gap Step Bx)|].
exact(Yib ex x y _ _ _ _ _ sel Fx(YhQ1 sel x y bs tx msg fence first Step)). }
intros b ls rt val z Enter Body.
pose proof Enter as(vs&Av&L&_).
cbn[extra.OPT_MMAP eval]in Av;unfold Ya in Addr;rewrite Addr in Av;injection Av as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Mx),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- _|discriminate L].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(In:reached YiM ex ec en).
{ eapply reached_child;[exact(reached_root _ _)|eapply bound_run;exact Enter]. }
pose proof(Ya6 _ _ _ _ _ _ _ _ In Run Body)as Tz.
pose proof(Qaa.Yn _ _ _ _ _ _ At In)as Re.
destruct(Yi3G input ctxt s0 k en z val lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge Fe Gap(Ypa o ex en ev rec eq_refl(conj(proj1 Ix)(proj1(proj2 Ix))))
(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(YdM ex en _ _ eq_refl Idx)Order eq_refl(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl)Body)as(W&Buf).
split.
2:{ refine(Yib ex en z _ _ _ _ _ sel(Yof ex en _ _ _ _ _ sel eq_refl)_).
exact(YiL1 sel input ctxt s0 k en z val lower bs pl rows n bo arr tx log builder msg fence first target
D Re U P ltac:(lia)Sponge(Ycl ex en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)
(Yi3 ex en _ _ eq_refl Cache)
(YdM ex en _ _ eq_refl Idx)Order eq_refl(YCC ex en _ _ _ Target eq_refl eq_refl eq_refl)Body). }
exact(conj W(conj Buf(YgBS input ctxt s0 k lower en z ec _ D U P Re Yi3H Yi3I Body Logic.I ltac:(lia)(proj2(proj2 Ix))))).
Qed.
End QcRg.

Module QcRh.
Import QaU.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Parameters.
Import QT QEs Qnk QcLR QaJ Qap Qbr Qaj Q9h QRo QpW Qsz QQ Qab Qai QcLS Qao QJ Qbw Qaa QN QG Qam QRP QKx QcRf QcRg Qaz QaC Qac.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import ListNotations.
Import SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation ec:=(Yh guestFn_ext_code_of).

Lemma YiL3 sel input ctxt s0 k lower(a u e o:S)ev rec mark body site f args bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->reached YA a body e ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YH ev ->w2n rec+104<=w2n ev ->YN site f args ->
(f=strlit "ext_code_of" \/f=strlit "calculate_delegation_cost") ->
(forall x p ls rt,reached(before_mark mark body)e site x ->QJ.entry_call x f args p ls rt ->
YNp(set_locals ls(dec_clock x))bs pl rows n bo arr tx log builder msg fence first) ->
forall x p ls rt r z,reached(before_mark mark body)e site x ->rjbL o ev rec x ->
QJ.entry_call x f args p ls rt ->evaluate(p,set_locals ls(dec_clock x))=(r,z) ->
Yaf r ->YkX x z bs tx msg fence first sel.
Proof.
intros D start U P Site Rd DRun Low Fe Gap Here Kind Seeds x p ls rt r z At Ix Enter Body Fl.
destruct(YrZ a u e x z mark body site _ args p ls rt r lower Rd DRun Low At Here Enter Body)as(Lz&Rp).
set(en:=set_locals ls(dec_clock x))in*.
pose proof(Qaa.Yn _ _ _ _ _ _ Site Rp)as Re.
assert(M0:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M0 Re)as Men.
pose proof(rjbL_data o x en ev rec eq_refl Ix)as Ien.
destruct(Seeds x p ls rt At Enter)as(target&Floor&Order& (RM&Cache&Idx) &Addr&Key).
refine(Yib x en z _ _ _ _ _ sel(Yof x en _ _ _ _ _ _ eq_refl)_).
destruct Enter as(vs&_&Found&_).
assert(C:panSem.code x=Yi)by exact(proj1 Men).
destruct Kind as[->| ->].
- assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(ec,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiL1 sel input ctxt s0 k en z rv lower bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor RM Cache Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;rewrite C in Found.
exact(YhN(strlit "ext_code_of")ltac:(vm_compute;reflexivity)_ _ _ _ Found en z ex C Body).
- assert(Fn:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _ C Fn Found)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
+exact(YiL2 sel input ctxt s0 k en z rv lower o ev rec bs pl rows n bo arr tx log builder msg fence first target
D Re U P Lz Floor Fe Gap Ien RM Cache Idx Order Addr Key Body).
+change(tag=strlit "EvmErr")in Fl;subst tag;exfalso;exact(Yi3J en z ex C Body).
Qed.
End QcRh.

Module QcRi.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import QbcM QHR Qar Qpa QU QYd Q5l QEs Qbf QPy Qap Qbl QQ Qab Q2H Q8j QJ Qac Qag Qbz Qadj QN Qam.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Section Key.
Context(ev rec root bs pl rows n bo arr tx log:word 64) (builder:builder_region) (msg fence first:word 64).
Local Abbreviation LiveAt:=(fun t:S=>YfR t ev rec root bs pl rows n bo arr tx log builder msg fence first).
Hypotheses(Fr:YH ev)(Root:YH root)(Geo:root=ev \/w2n ev+280<=w2n root).
Lemma YiL4(g x:S)val:LiveAt g ->
mapped g ->YdGg g ev val ->FLOOKUP(locals g)(strlit "dl")=Some val ->
(forall key fee,val=panSem.RStruct[ValWord(n2w 1);ValWord key;ValWord(n2w fee)] ->Ya g(strlit "code_address")key) ->
reached YSS g delegated_warm x ->exists key,Ya x(strlit "code_address")key/\YwZ x(Yaa(memory x)ev 168)key.
Proof.
intros Live M Priced Dl Project At.
destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold YSS in Edge;inversion Edge;subst;try rename u into g.
match goal with Eq:eval _ _=Some(ValWord _) |- _=>
cbn[eval]in Eq;rewrite Dl in Eq;
destruct Priced as[(other& ->)|(key&fee&R&Rel)];
[injection Eq as<-|pose proof(Project key fee R)as Word;rewrite R in Eq;injection Eq as<-]
end.
- change(reached panLang.Skip g delegated_warm x)in Tail.
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(? & ? &Impossible&_)];[discriminate Bad|inversion Impossible].
- change(reached(Seq delegation_charge delegated_warm)g delegated_warm x)in Tail.
destruct(charge_site g x delegated_warm M Tail eq_refl)as(_&Run).

destruct(YdGi g x ev rec root bs pl rows n bo arr tx log builder msg fence first key M Fr Root Geo Live Rel Run)as(_&K&Loc).
exists key;split;[|exact K];unfold Ya;rewrite Loc;exact Word.
Qed.

Lemma YiL5 suffix(mid x:S)val:LiveAt mid ->
Ygc8 suffix=true ->suffix<>delegated_warm ->mapped mid ->YdGg mid ev val ->FLOOKUP(locals mid)(strlit "dl")=Some val ->
reached(after_price suffix)mid delegated_warm x ->exists key,Ya x(strlit "code_address")key/\YwZ x(Yaa(memory x)ev 168)key.
Proof.
intros Live Checked Ne M Placed Dl At.
destruct(Ya2 _ _ _ _ At)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
unfold after_price in Edge;inversion Edge;subst.
lazymatch type of Tail with reached _ ?st _ _=>set(g:=st)in*end.
destruct(Ya2 _ _ _ _ Tail)as[(Bad&_)|(q&u&E&R)];[discriminate Bad|].
inversion E;subst.
- refine(YiL4 g x val(YnL mid g ev rec root bs pl rows n bo arr tx log builder msg fence first eq_refl eq_refl eq_refl Live)M(YUW mid g ev val eq_refl Placed)Dl _ R).
intros key fee Eq;match goal with H:eval mid _=Some _|-_=>cbn[eval]in H;rewrite Dl,Eq in H;injection H as<- end;apply YaS.
- match goal with Run:evaluate(YSS,g)=(None,u)|-_=>pose proof(YQ _ _ _ _ Run(M:mapped g))as Mu end.
destruct(Ygc9 _ _ _ _ Checked Mu R eq_refl)as(Bad&_).
exact(False_rect _(Ne(eq_sym Bad))).
Qed.

End Key.
Lemma YiL6 suffix main(start s x:S)name ev rec root bs pl rows n bo arr tx log builder msg fence first:
Ygc8 suffix=true ->suffix<>delegated_warm ->
mapped start ->YH ev ->YH root ->(root=ev \/w2n ev+280<=w2n root) ->
let P:=fun u=>YfR u ev rec root bs pl rows n bo arr tx log builder msg fence first in
YrD main start P ->
reached main start(price_and_warm name suffix)s ->P s ->
reached(price_and_warm name suffix)s delegated_warm x ->
exists key,Ya x(strlit "code_address")key/\YwZ x(Yaa(memory x)ev 168)key.
Proof.
intros Checked Ne M Fr Root Geo P Code At Live R.
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Ya2 _ _ _ _ R)as[(Bad&_)|(q&u&Edge&Tail)];[discriminate Bad|].
assert(Fd:FLOOKUP Yi(strlit "calculate_delegation_cost")=Some([(strlit "addr",One)],(YiM,Comb[One;One;One])))by(vm_compute;reflexivity).
unfold price_and_warm in Edge;inversion Edge;subst;
match goal with E:QJ.entry_call s _ _ _ _ _|-_=>rename E into Enter end;
pose proof Enter as(vs&Args&Lookup&_);pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Ms)Fd Lookup)as ->;
set(en:=set_locals ls(dec_clock s))in*.
- destruct(Ygc9 _ _ _ _(proj1(YgcA 244(or_introl eq_refl))) (Ms:mapped en)Tail eq_refl)as(Bad&_);discriminate Bad.
- match goal with R:evaluate(YiM,en)=(Some(panSem.Return _),_)|-_=>rename R into Call end.
assert(Same:forall x y:S,Yl y=Yl x ->P x ->P y).
{ intros x0 y E;apply(YnL x0 y ev rec root bs pl rows n bo arr tx log builder msg fence first);[exact(f_equal(@Yy _)E)|exact(f_equal(@memaddrs _ _)E)|exact(f_equal(@be _ _)E)]. }
pose proof(Code _ s _ ls _ At(conj eq_refl eq_refl)Enter(Same s en eq_refl Live))as Inner.

match type of Call with evaluate(_,_)=(Some(panSem.Return ?rv),?z)=>
pose proof(YdGh en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Placed;
lazymatch type of Tail with reached _ ?state0 _ _=>set(mid:=state0)in*end;
pose proof(YdGa en z ev rec root bs pl rows n bo arr tx log builder msg fence first rv Ms Fr Root(Same s en eq_refl Live)Call Inner)as Post;
refine(YiL5 ev rec root bs pl rows n bo arr tx log builder msg fence first Fr Root Geo suffix mid x rv(Same z mid eq_refl Post)Checked Ne(YQ _ _ _ _ Call Ms)(YUW z mid ev rv eq_refl Placed)_ Tail)
end.
unfold mid;cbn[set_var locals set_locals];rewrite FLOOKUP_UPDATE;reflexivity.
Qed.
End QcRi.

Module QcRj.
Import QHR QbcM.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import Qc1I QKx QbcK QTC QbY7 QbRK Qb8 QT Qpa QcLm QYd QPy QcLn Qb3 QaJ Qap QaU Qsz QQ QjE QFc QbRJ Qab QbEz Qao QJ Qac QcRi Qk5 QaI QN QAh Qam QEw QPu QbRI QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import ListNotations.

Import alignment.

Theorem YiL7 sel(s e:S)f0 op ev rec bs pl rows n bo arr tx log builder msg fence first:
(op=244 \/op=250) ->Yh5 op=f0 ->
mapped e ->Yl e=Yl(Ya0 s(n2w op)) ->
YH ev ->Yay s ev rec ->Y8 s ->
Yam s bs pl rows n bo arr tx log builder msg fence first ->Ybg s ev msg ->
YbT s msg 152 ->YbT s msg 160 ->
let P:=fun u=>YfR u ev rec ev bs pl rows n bo arr tx log builder msg fence first in
(forall z,reached(YdK(Yh f0))e(Yob op)z ->
YrD(Yob op)z P) ->
forall site x args p ls rt,reached(YdK(Yh f0))e site x ->YN site(strlit "warm_address")args ->
QJ.entry_call x(strlit "warm_address")args p ls rt ->
forall r t,evaluate(p,set_locals ls(dec_clock x))=(r,t) ->Yaf r ->
YkX x t bs tx msg fence first sel.
Proof.
intros Op Lf M En Fe Sx Ba RM Links W1 W2 P Cb site x args p ls rt At Here Enter r t Body Flow.
subst f0.
pose proof(YgBz s e op ev rec bs pl rows n bo arr tx log builder msg fence first En Fe Sx Ba RM Links W1 W2)as Pe.
destruct(YgBd wcall wcx(YgJ op)wcall_closed ev rec ev bs pl rows n bo arr tx log builder msg fence first 7 Fe Fe(or_introl eq_refl)
_ _ e x site false(cut_setup op Op)(cut_donly op Op)M Pe(fun B=>False_ind _(Bool.diff_false_true B))At(Y8G _ _ _ Here eq_refl))
as(z&Rz&Rs&Mz&Pz&Kz).
specialize(Kz(cut_scanned op Op)).
pose proof(Cb z Rz)as Code.
pose proof(Yi57 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Mz Fe Fe Code)as CD.
destruct(Yi56 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz wcall wcx wcall_closed(early_warm_check op Op)site x Rs(Y8G _ _ _ Here eq_refl))as(Px&Kx).
assert(Word:YE1(set_locals ls(dec_clock x))ev).
{ destruct(wmark(YgJ op)site)eqn:Mk.
- apply YgBY in Mk;subst site;destruct Here as(_& <-).
apply(Y59 x ev ls Fe(proj1 Px));exact(Y6u x _ _ p ls rt(path_mapped _ _ _ _ Mz Rs)Kx Enter).
- destruct(YgT6 op e x site args Op M At Here Mk)as(-> & ->).
destruct(Ygc2 price_site price_leaf Y1z price_leaf_closed _ _(price_setup_route op Op)
z x delegated_warm(proj1 Mz)Rs eq_refl)as(mid&Price&Tail).
destruct(Yi56 op z ev rec ev bs pl rows n bo arr tx log builder msg fence first Op Mz Fe Fe(or_introl eq_refl)
CD Pz Kz price_site YfbH price_spine_checked(early_price_check op Op)_ mid Price eq_refl)as(Pm&_).
destruct(YiL6(YdGo op)_ z mid x(YgJ op)ev rec ev bs pl rows n bo arr tx log builder msg fence first
(proj1(proj2(YgcA op Op)))ltac:(destruct Op as[->| ->];intro Bad;discriminate Bad)Mz Fe Fe(or_introl eq_refl)Code Price Pm Tail)as(key&Word&Rel).
exists key;split;[|exact Rel];exact(Y6u x _ key p ls rt(path_mapped _ _ _ _ Mz Rs)Word Enter). }

destruct Word as(addr&Addr&Rel).
pose proof(path_mapped _ _ _ _ M At)as Mx.
pose proof Enter as(vs&_&Look&_).
assert(Fn:FLOOKUP Yi(strlit "warm_address")=Some([(strlit "addr",One)],(Yh guestFn_warm_address,One)))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(proj1 Mx)Fn Look)as ->.
destruct r as[[| | | |rv|tag ex|evt]|];try contradiction.
- set(en:=set_locals ls(dec_clock x))in*.
exact(Yib x en t _ _ _ _ _ sel(Yof x en _ _ _ _ _ sel eq_refl)
(YhQ6 sel en t ev rec addr rv bs pl rows n bo arr tx log builder msg fence first Fe Mx
(YnL x en _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl eq_refl Px)Rel Addr Body)).
- change(tag=strlit "EvmErr")in Flow;subst tag;exfalso;exact(Y18(set_locals ls(dec_clock x))t ex(proj1 Mx)Body).
Qed.
End QcRj.

Module QcRk.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import QKx Qb8 QY QT Qkd Q8U Qb3 QaJ QZ Qap QAX Qf5 QbM Qaj QaC QcM6 Qbq Qrk QpW QQ QbT Qab Qai QJ Qac Qag QcRd QcRe QcRh QcRj Qk5 Qaa QaI QN QG Qaz QEw QPu QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma YiL8 sel input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
forall h,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
forall pre r,evaluate(YdK(Yh(Yaz op)),h)=(r,pre) ->
YaW r ->YkX a pre bs tx msg fence first sel.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Yh5 op=Yaz op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y7j input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YiL0 start a h pre _ ev rec r bs tx msg fence first sel Kind M Root Eq Fr Gap Ex Pb Arena _ Run Flow).
intros site f args W Ne Here x p ls rt out z At((Sx&Bank&Cell) &Bx&Ax)Lx Enter Eval Good.
assert(Above:w2n rec<=w2n(ev+n2w 112)%w).
{ destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(YiKz input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)
as(((Sz&_) &Bz&Az) &Keep).
split.
{ split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep _ Above)Cell)]].
assert(B:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
}
refine(Yib a x z _ _ _ _ _ sel Lx _).
destruct(classic(f=strlit "warm_address"))as[->|Nw].
{ exact(YiL7 sel a h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
Lop Lf Mh Eq Fr Ex Arena RM Links W1 W2 Cbk site x args p ls rt At Here Enter out z Eval Good). }
destruct Lay as(Floor&Order&Ind&Handles).
pose proof(YQq f W Ne Nw)as Ty.
refine(YiL3 sel input ctxt s0 k lower a u h x ev rec Yg6 _ site f args bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Fr Gap Here Ty _ x p ls rt out z At Ix Enter Eval Good).
intros y py ly rty AtY EntY.
assert(J:Ylg h ev rec ev bs pl rows n bo arr tx log builder msg fence first).
{ exact(Yoi a h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
(f_equal(@Yy _)Eq)(f_equal memaddrs Eq)(f_equal be Eq)
(conj(Yrm a ev rec bs pl rows n bo arr tx log builder msg fence first Fr Ex Arena(proj1 Ind)Links W1 W2)
(conj Ind Handles))). }
rewrite<-Lf in AtY,Root,Cbk.
refine(Y9m input ctxt s0 k lower op h y ev rec bs pl rows n bo arr tx log builder msg fence first site f args py ly rty
D U P Lop Mh Fr Floor Order J Cbk Root AtY _ Ty Here EntY).
rewrite<-Lf in Hit.
destruct(YgI Yg6 _ _ _ _ _ _ _ _ Hit AtY Here)as(q' &Reach&_).
destruct(evaluate(q',y))as[rr zz]eqn:E.
pose proof(Ya6 _ _ _ _ _ _ _ _ Reach Body E)as T.
pose proof(evaluate_clock _ _ _ _ E)as C;lia.
Qed.
End QcRk.

Module QcRl.
Import asm.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast HostMemory.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Import SourceSemantics Parameters.
Import extra.

Import Qb8 QY QT Qb3 QaJ QZ Qap Qf5 QbM Qaj QcM6 Qbq Qrk QpW QQ Qab Qai QJ Qac QcQx QcRd QcR1 Qk5 Qaa QaI QN QG QEw QiE Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Lemma YiL9 input ctxt s0 k lower(a u:S)op ev rec bs pl rows n bo arr tx log builder msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YA a ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
(op=244 \/op=250) ->eval a Yaq=Some(ValWord(n2w op)) ->
YH ev ->w2n rec+104<=w2n ev ->Yay a ev rec ->Yad a ev ->Y8 a ->
Yam a bs pl rows n bo arr tx log builder msg fence first ->
YfY a bs pl rows n bo arr tx log builder msg fence first ->Ybg a ev msg ->
YbT a msg 152 ->YbT a msg 160 ->
forall h,reached YA a(Yh(Yaz op))h ->Yl h=Yl a ->
forall pre r,evaluate(YdK(Yh(Yaz op)),h)=(r,pre) ->
YaW r ->YNM a pre ev.
Proof.
intros D start U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 h Hit Eq pre r Run Flow.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
pose proof(Yn _ _ _ _ _ _ Site Hit)as Root.
pose proof(path_mapped _ _ _ _ M Root)as Mh.
assert(Kind:Yaz op=guestFn_op_staticcall \/Yaz op=guestFn_op_delegatecall)
by(destruct Lop as[->| ->];[right|left];reflexivity).
assert(Lf:Yh5 op=Yaz op)by(destruct Lop as[->| ->];reflexivity).
pose proof(Y7j input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena Lay Links W1 W2)as Cbk.
refine(YiJu start a h pre _ ev r Kind M Root Eq Pb Arena _ Run Flow).
intros rec' q _ _(_&_&Above&_)_ C site f args W Ne Here x p ls rt out z At
((Sx&Bank&Cell) &Bx&Ax)Enter Eval Good.
pose proof(proj1(proj2(proj1 Ex)))as R.
pose proof(proj1(proj2(proj1(proj1 C))))as R'.
rewrite R in R';injection R' as<-.
assert(Ix:rjbL x ev rec x)by exact(conj(conj Sx(fun _ _=>eq_refl))(conj Bx Ax)).
destruct(YiKz input ctxt s0 k lower a u h _ op ev rec bs pl rows n bo arr tx log builder msg fence first site f args
D U P Site Hit Body Low Lop Lf Mh Eq Fr Gap Ex Arena RM Lay Links W1 W2 Cbk W Ne Here x p ls rt out z At Ix Enter Eval Good)
as(((Sz&_) &Bz&Az) &Keep).
split;[|exact(conj Bz Az)].
split;[exact Sz|split;[|exact(eq_trans(Keep q Above)Cell)]].
assert(B:forall i,i=8 \/i=232 ->Yj z ev i=Yj x ev i).
{ intros i I;apply Keep.
destruct Fr as(_&Roof&_);change scratchEnd with 2965299200 in Roof.
rewrite Yq by(change(dimword 64)with 18446744073709551616;lia);lia. }
intros base cap E F;rewrite B in E,F by auto;exact(Bank base cap E F).
Qed.
End QcRl.

Module QcRm.
Import QcRk Qid Qkz Qgr QKx QcRa QcRl QeN QcQx.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Quq BBCopy QfY Qdg Qet QaJ Qc4 QaX Qbe Qb4 Qak QbM QaM QO5 QcO QbB Qa4 QaL QbP Qjo Qai QaE Qcu QJ QcQv QcQw QN QG Qat Qd8 QnI Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.

Import HostMemory.

Definition YiLA(start head:state 64 HostMemory.HostMemory)lower bs tx msg fence first(Live:state 64 HostMemory.HostMemory->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->Live x ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w b)) ->evaluate(YA,a)=(None,u) ->
~YbS(dec_clock x)y j ->y=YjJ(dec_clock x)u pc ->
~YeJ a b ->List.In(w2n b)Yfw ->(w2n b=244 \/w2n b=250) ->Y8 a ->
forall ev rec tail root stack l,xinv ev rec tail l a ->
nested_frames root stack((ev,rec)::tail) ->Yad x ev ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
Y7s(w2n b)YA a a ev rec tail.

Lemma YiLB input ctxt s0 k head lower bs pl rows n bo arr tx log builder msg fence first(Live:state 64 HostMemory.HostMemory->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->Live x ->
YlU bs pl rows n bo arr tx log builder msg fence first(dec_clock x) /\YoK(dec_clock x)) ->
YiLA start head lower bs tx msg fence first Live.
Proof.
intros D start U P RootAt x y j Past On Run Next Cut Lx Bank W pc u op a Pc Site Fetch Body NC Ey No Writer Lop Arena ev rec tail root stack l X Nest Buf Chain.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
pose proof(proj1 X)as Ex.
pose proof(Yen x a ev eq_refl Buf)as Pb.
assert(Low:lower<=clock u)by(rewrite Ey in Cut;exact Cut).
assert(Fa:eval a Yaq=Some(ValWord(n2w(w2n op))))by(rewrite Fetch;reflexivity).
assert(Tx:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(RootAt x Past On Tx Lx)as(AW&Core).
destruct(YVJ x pc ev rec bs pl rows n bo arr tx log builder msg fence first AW Ex)as(RM&Links&W1&W2).
pose proof(Yh7(dec_clock x)bs pl rows n bo arr tx log builder msg fence first
(Ycl a(dec_clock x)_ _ _ _ _ _ _ _ _ _ _ _ eq_refl RM)Core)as Ix.
pose proof(Yk5 input ctxt s0 k a bs pl rows n bo arr tx log builder msg fence first D Site
(YKG(dec_clock x)a _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Ix))as Lay.
refine(YiJk tail input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2 _).
intros Room Writers.
refine(YiJn input ctxt s0 k lower a u(w2n op)ev rec root stack tail l
D U P Site Body Low Lop Nest X Arena Room _).
split.
- exact(YiL9 input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2).
- exact(YiKv input ctxt s0 k lower a u(w2n op)ev rec tail bs tx msg fence first
D U P Site Body Low Lop Fr Gap Ex Pb Arena Chain Writers
(YiL8 _ input ctxt s0 k lower a u(w2n op)ev rec bs pl rows n bo arr tx log builder msg fence first
D U P Site Body Low Lop Fa Fr Gap Ex Pb Arena RM Lay Links W1 W2)).
Qed.
End QcRm.

Module QcRn.
Import QqV.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import HostMemory.
Import Qe7 BBCopy QfY Qdg Qau Qb3 QaJ Qc4 QaX Qbe Q5g Qb4 Qak QbY QbM Qaj Qkb Qs2 QbB Qa4 QQ QaL QbP Qjo Qai QaE Qcu Qaf Qao QJ Qrt QtJ Qe4 Qaa QN QG Qat Quk Qav.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.
Import Parameters SourceSemantics.

Definition YiLC(start head:state 64 HostMemory.HostMemory)lower:=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->lower<=clock y ->
YbR start x ->source_work YI YV(dec_clock x)=Some j ->
forall pc u(b:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w b)) ->evaluate(YA,a)=(None,u) ->
~YbS(dec_clock x)y j ->y=YjJ(dec_clock x)u pc ->
~YeJ a b ->List.In(w2n b)Yfw ->List.In(w2n b)YnS ->Y8 a ->
forall ev rec tail root stack,YaK x ev rec tail ->Yay x ev rec ->
nested_frames root stack((ev,rec)::tail) ->Yad x ev ->
YbR start y/\(qbb a ev rec u \/YUk start a a u ev rec tail lower).

Lemma YiLD input ctxt s0 k head lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start driver head ->
YiBd start lower ->YgBJ start lower/\payment_rejected start lower ->YiLC start head lower.
Proof.
intros D start U P At Launch(Disp&Reject)x y j Past On Run Next Cut Bank W pc u b a Pc Site Fetch Body NC End No Writer I Arena ev rec tail root stack Chain L Nest Buf.
pose proof(YBg(dec_clock x)y j pc b Pc Fetch No Writer)as AS.
destruct(Yxq _ Writer)as(_&_&_&_&_&_&N1&N2&Skip&NK).
assert(NCp:~(List.In(w2n b)[55;57;62;94;82;83] /\Yd8(dec_clock x)))by(intros[INo _];contradiction).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR _ _ _ D)).
assert(P2:forall fp fp',FLOOKUP(globals(dec_clock x))(strlit "frame_mem_ptr")=Some(ValWord fp) ->FLOOKUP(globals y)(strlit "frame_mem_ptr")=Some(ValWord fp') ->w2n fp<=w2n fp').
{ intros fp fp' Fs Ft.
assert(Cu:lower<=clock u)by(rewrite End in Cut;exact Cut).
assert(Init:Y9o(w2n fp)(globals(Ybm(Ya5(dec_clock x))pc)))by(exists fp;split;[exact Fs|lia]).
assert(Ar:forall p s args,reached YA(Ybm(Ya5(dec_clock x))pc)p s ->
YN p(strlit "frame_mem_alloc")args ->lower<=clock s ->Y8 s).
{ intros p s args Sub Call Low.
assert(Al:alloc_site p=true)by(destruct p;cbn[YN]in Call;try contradiction;destruct Call as[->_];cbn[alloc_site];apply bool_decide_spec;reflexivity).
exact(Yg6P start s p lower M(Yae _ _ _ D)U P Al(Qaa.Yn _ _ _ _ _ _ Site Sub)Low). }
destruct(Yg6W _ u(w2n fp)lower None(YP _ _(proj1 M)_ _ Site)Ar Body Logic.I Cu Init)as(fp'' &F2&L2).
rewrite End in Ft;change(FLOOKUP(globals u)(strlit "frame_mem_ptr")=Some(ValWord fp'))in Ft;rewrite F2 in Ft;injection Ft as<-;exact L2.
}
split;[exact(Disp head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch P2 Arena)|].
destruct(classic(YiEw a u(w2n b)))as[Success|Not].
2:{ left;destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
exact(Reject head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 NCp NK Pc Site Body End Fetch Arena
I Not ev rec(Yer x a ev rec eq_refl L)Buf Fr Gap). }
destruct Success as(_&L44&L42&L41&LC).
assert(Wide:~(List.In(w2n b)[60;55;57;62;94;82;83] /\Yd8(dec_clock x))).
{ intros([Q|Q] &C);[|exact(NCp(conj Q C))].
rewrite<-Q in I;cbn in I;do 6(destruct I as[I|I];[discriminate I|]);exact I. }
pose proof(Launch head x y j At Past On Run Next Cut Bank W pc u b AS NC N1 N2 Wide NK Pc Site Body End Fetch
L44 L42 L41 LC P2 Arena I ev rec tail root stack Chain(Yer x a ev rec eq_refl L)Nest Buf)as Pub.
destruct Pub as[Keep|(Published&Kind)];[now left|now right].
Qed.
End QcRn.

Module QcRo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qmw QkP QbY0 QbVo QbR7 QgA Qh7 Qet QnZ QZ Qap QbY QaF Qkb Qs2 QbP QsJ QjZ QwG Qac Q7N Q0o Qpu QlZ QHC QN Qba Qi8 QoN.
Open Scope N_scope.
Import ListNotations.
Local Opaque evaluate Yi guestAst.

Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YiLE(start s t:S)lower ev rec tail root stack(Q:word 64->N->Prop):
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yt5 s ev rec tail ->Yt6 s ->YMz s Q ->
(qbb s ev rec t \/YUk start s s t ev rec tail lower) ->
(forall x,Yec s ev x ->scratchStart<=w2n x ->memory t x=memory s x) ->
(~YF t ev ->~YHh t) ->
Yt6 t/\YMz t Q.
Proof.
intros C N(Act&Full&_)Old Seg Route Cells Fresh.
assert(Obs:Yeb s t ev rec)by(destruct Route as[((St&H) &_)|(H&_)];exact H).
destruct(YaM _ _ _ N)as(((Low&Roof&Room) &Gap&_) &_).
change scratchEnd with 2965299200 in Roof.
pose proof(Ypy s t ev rec _ _(proj2(proj2 C))
(proj1(YpO _ _ _ _ _ N))Obs)as Sp.
assert(High:Ypg s t ev).
{ intros a A;apply Obs;split;[right;exact A|].
intro Eq;subst a;rewrite Yq in A by(change(dimword 64)with 18446744073709551616;lia);lia. }
assert(Fr:YH ev)by exact(conj Low(conj Roof Room)).
assert(Back:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,
YcI t p b len ->YcI s p b len).
{ intros p r[Pair|I].
- injection Pair as<- <-;exact(Y7M s t ev rec Fr Act Cells).
- destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fp).
exact(Y1u s t ev p r High Fp Above(Full p r I)). }
assert(Prior:packet_order t((ev,rec)::tail)).
{ refine(Yi1R s t _(Old ev rec tail C)_ Back).
intros p r[Pair|I].
- injection Pair as<- <-.
exact(Yi1U s(set_globals(globals s)t)ev rec(proj1 C)(proj1 C)Fr Act Cells).
- destruct(Ylv _ _ _ _ _ N p r I)as(Above&Fp).
exact(Yi1S s t ev p r High Fp Above(Full p r I)). }
assert(P:forall p r,List.In(p,r)((ev,rec)::tail) ->forall b len,YcI t p b len ->Q b len).
{ intros p r I b len Item;exact(Seg ev rec tail C p r I b len(Back p r I b len Item)). }
enough(Both:forall e top rest,YaK t e top rest ->packet_order t((e,top)::rest) /\
forall p r,List.In(p,r)((e,top)::rest) ->forall b len,YcI t p b len ->Q b len).
{ split;intros e top rest K;[exact(proj1(Both e top rest K))|exact(proj2(Both e top rest K))]. }
intros e top rest(E&R&Chain).
destruct Route as[((((Et&Ct&_) &_) &_) &_) | (_&_&_&child&fresh&kind&msg&Et&Ct&_&_&Below&NZ&Link&_)].
- unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Yls t ev rec _ Sp _ Chain)as Eq;injection Eq as<-.
exact(conj Prior P).
- assert(Diff:~YF t ev).
{ unfold YF in*;intro A;rewrite Et in A;injection A as<-;lia. }
assert(Empty:forall b len,~YcI t child b len).
{ intros b len A;apply(Fresh Diff);exists child;split;[exact Et|left;exists b,len;exact A]. }
unfold YF in Et;rewrite Et in E;injection E as<-;rewrite Ct in R;injection R as<-.
pose proof(Yls t child fresh _(spill_child t child fresh ev rec kind msg _ NZ Link Sp)_ Chain)as Eq.
injection Eq as<-.
split.
+split;[|split;[exact Prior|intros b len A;exfalso;exact(Empty b len A)]].
intros l d A B K;apply(Fresh Diff);exists child;split;[exact Et|right;exists l,d;auto].
+intros p r[Pair|I];[injection Pair as<- <-;intros b len A;exfalso;exact(Empty b len A)|exact(P p r I)].
Qed.

Lemma YiLF(start x a u y:S)lower root stack ev rec tail l bs tx msg fence first:
Yl a=Yl x ->Yl y=Yl u ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yr5 x msg ->YrT x bs tx msg fence first ->Yt6 x ->
YeP a u bs tx msg fence first ->
(qbb a ev rec u \/YUk start a a u ev rec tail lower) ->
(forall p,Yec a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
(~YF u ev ->~YHh u) ->
Yr5 y msg/\YrT y bs tx msg fence first/\Yt6 y.
Proof.
intros Begin End Chain Nest(_&Pack&_)Floor Own Order Move Route Cells Fresh.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yip x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Carry:forall Q:word 64->N->Prop,YMz a Q ->Yt6 u/\YMz u Q).
{ intros Q Old;exact(YiLE start a u lower ev rec tail root stack Q C Nest Pack
(YEm x a Begin Order)Old Route Cells Fresh). }
destruct(Carry(Yi1V msg)(Yyo x a msg Begin Floor))as(O&F).
split;[exact(Yyo u y msg End F)|].
split;[|exact(YEm u y End O)].
exact(YAN u y bs tx msg fence first End
(Yi1d a u bs tx msg fence first(YAN x a bs tx msg fence first Begin Own)
Move(fun Q Old=>proj2(Carry Q Old)))).
Qed.
End QcRo.

Module QcRp.
Import list.
Import pan_commonProps.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import QaA Qbd QcF Qd5 Qbb Qbj QaI QmS QaR Qad Qbt QaW Qae.
Open Scope N_scope.

Import alignment.

 
Definition YiLG(owns:word 64->N->Prop) (hp stop b:word 64) (len:N):=
owns b len \/(w2n hp<=w2n b/\24<=len/\w2n b+len<=w2n stop).

Theorem YiLH {F}(s t:state 64 F)bs tx msg fence first hp stop owns:
Y7 s bs tx msg fence first owns ->Yo s hp ->Yo t stop ->
aligned 3 stop ->w2n hp<=w2n stop<=w2n Yz ->FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->memaddrs t=memaddrs s ->be t=be s ->
(forall old fresh warm,List.Forall2(YaR s bs)(block_rows++[YaF])old ->
List.Forall2(YaR s tx)tx_rows fresh ->List.Forall2(YaR s msg)message_access_rows warm ->
YcY s hp owns((old++fresh)++warm) ->forall a,Yh9 bs tx msg((old++fresh)++warm)a ->memory t a=memory s a) ->Y7 t bs tx msg fence first(YiLG owns hp stop).
Proof.
intros(h&old&fresh&warm&H&Ah&Hi&BsFit&TxFit&Floor&Top&First&Bs&Ts&Block&Tx&Warm&Gr&Unique&Bounds)Ptr Stop Al Span BG TG Dom Byte Write.
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(Write old fresh warm Block Tx Warm Gr)as Keep.
exists stop,old,fresh,warm.
split;[exact Stop|split;[exact Al|split;[lia|split;[exact BsFit|split;[exact TxFit|split;[exact Floor|split;[exact Top|split;[lia|]]]]]]]].
split;[rewrite BG;exact Bs|split;[rewrite TG;exact Ts|]].
split.
- apply(transfer_table_bindings s t bs _ _ 80 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;left;exact V]|exact Block].
intros row I;apply in_app_or in I as[I|[<-|[]]];[exact(Yiz _ _ block_rows_checked _ I)|reflexivity].
- split.
+apply(transfer_table_bindings s t tx _ _ 72 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;left;exact V]|exact Tx].
intros row I;unfold tx_rows in I;cbn[List.In]in I;repeat destruct I as[<-|I];try contradiction;reflexivity|| (vm_compute;discriminate).
+split.
*apply(transfer_table_bindings s t msg _ _ 176 ltac:(pose proof(w2n_lt hp);lia));[|split;[exact Dom|intros x V;apply Keep;right;right;left;exact V]|exact Warm].
intros row[<-|[<-|[]]];vm_compute;discriminate.
*split.
-- assert(Post:YcY t stop owns((old++fresh)++warm)).
{ apply(YkD s t hp stop _ _ Gr(proj1 Span)Dom Byte);intros r b len a I Seg Word.
apply Keep;right;right;right;exists r,b,len;auto. }
split;[|exact(proj2 Post)].
intros r I;destruct(proj1 Post r I)as(Ready&Apart).
split;[exact Ready|].
intros b len c k[Before|(Low&_)]Seg.
++exact(Apart b len c k Before Seg).
++right;pose proof(YPB s hp r c k(proj1(proj1 Gr r I))Seg);lia.
-- split;[exact Unique|intros b len[O|Fresh]].
++specialize(Bounds b len O);lia.
++lia.
Qed.
End QcRp.

Module QcRq.
Import QaR Qpu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe7 BBCopy QbS2 QbS5 Qto Qbcd Qb6 QHg QY QgA Qet QcA QaJ QbY QbM QQ QbP Qab QjZ Qzg QJ Qac Qag QcRp Q7N Q0o QlZ QHC QeN Qkm QN QG Qad Qav.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiLI(a u:S)ev rec tail l hp stop root stack(Q:word 64->N->Prop):
YaK a ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
xinv ev rec tail l a ->Yeb a u ev rec ->Yo u stop ->
YgdB a u ev rec tail l hp ->Yj a l 16<>panSem.Word(n2w 1) ->
YMz a Q ->YMz u(YiLG Q hp stop).
Proof.
intros C N(_& (_&Tl&_) &_&L)Obs Ptr
((St&_&_&Slot) &Back&top&Top&Origin)Big Old.
unfold Yo in Ptr,Top;rewrite Ptr in Top;injection Top as<-.
refine(Yi1W a u ev rec tail root stack _ C N Tl _(proj1 St)Obs _).
- intros e t rest Chain p r I b len Item;left;exact(Old e t rest Chain p r I b len Item).
- intros b len[Del|(l0&c&S0&D&Cap&Small&Low& ->)].
+left;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len(or_introl(Back b len Del))).
+rewrite Slot in S0;injection S0 as<-.
destruct(Origin b c D Cap Small)as[(D0&C0)|(Floor&Span&_& [Size|Tiny])];[|right;lia|contradiction].
left;apply(Old ev rec tail C ev rec(or_introl eq_refl));right;exists l,c;auto 8.
Qed.

Lemma YiLJ(en u:S)root stack ev rec tail l hp bs tx msg fence first owns:
YaK en ev rec tail ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
Yt6 en ->YMz en owns ->Y7 en bs tx msg fence first owns ->
Yo en hp ->Yeb en u ev rec ->YgdB en u ev rec tail l hp ->
Yt6 u.
Proof.
intros C N(_& (_&Tl&_) &_&L)Order Prefix
(h&_&_&_&H&_&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds)
Ptr Obs((St&_&_&Slot) &Back&top&Top&Origin).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
refine(Yi1T en u ev rec tail root stack C N Tl Order(proj1 St)Obs _ _).
- intros Big q d A D Cap;rewrite Slot in A;injection A as<-.
assert(Small:1<dimword 64)by reflexivity.
destruct(Origin d 1 D Cap Small)as[(D0&C0)|(_&_&Size&_)];[exact(Big l d L D0 C0)|lia].
- intros b len[Del|(q&c&S0&D&Cap&Small&Low& ->)].
+exact(or_introl(or_introl(Back b len Del))).
+rewrite Slot in S0;injection S0 as<-.
destruct(Origin b c D Cap Small)as[(D0&C0)|(Floor&_)].
*left;right;exists l,c;auto 8.
*right;intros p r I a n W.
pose proof(Bounds a n(Prefix ev rec tail C p r(or_intror I)a n W))as B;lia.
Qed.

Theorem YiLK(start en u:S)root stack ev rec tail l op bs tx msg fence first:
mapped start ->reached QG.entry_call start YA en ->
160<=op<=164 ->eval en Yaq=Some(ValWord(n2w op)) ->mapped en ->
nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l en ->
YaK en ev rec tail ->Ycp en bs tx msg fence first((ev,rec)::tail) ->
Yad en ev ->Y8 en ->Yd8 en ->YjH en bs tx msg fence first ev ->
YTf en ev tail ->Yj en l 16<>panSem.Word(n2w 1) ->
Yr5 en msg ->YrT en bs tx msg fence first ->Yt6 en ->
evaluate(YA,en)=(None,u) ->
xinv ev rec tail l u/\Yeb en u ev rec/\Yr5 u msg/\YrT u bs tx msg fence first/\Yt6 u.
Proof.
intros M Site Range Fetch Men N X Chain C Buf Arena Ready Res Tail Big Floor(owns&Rt&Prefix)Order Call.
pose proof Rt as(hp&_&_&_&Ptr&_&Hi&_&_&_&MF&FH&_).
change(w2n hp<=scratchStart)in Hi.
pose proof X as(_&Pen&_&L).
destruct(YuG en ev Buf Arena(Ready ev(proj1(proj1(proj1 X)))))as(H32&H64&Gas&Align&_).
assert(Origin:YgdB en u ev rec tail l hp).
{ refine(YgdD start en u root stack ev rec tail l op _ _ bs tx msg fence first hp C Ptr Hi _
M Site Range Fetch Men N X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call).
intros x more Eq Rtx Px.
assert(Top:Yo x hp)by(change(Yo(Yl x)hp);rewrite Eq;exact Ptr).
assert(Lx:Yj x ev 88=panSem.Word l)by(change(Yj(Yl x)ev 88=panSem.Word l);rewrite Eq;exact L).
assert(Tx:YTf x ev tail)by(change(YTf(Yl x)ev tail);rewrite Eq;exact Tail).
exact(YgEn x ev rec tail l bs tx msg fence first hp more Px Lx
(Ysy en x bs tx msg fence first ev Eq Res)Tx Rtx Top Hi). }
pose proof(YgEn en ev rec tail l bs tx msg fence first hp owns Pen L Res Tail Rt Ptr Hi)as Storage.
destruct(Y5v start en u root stack ev rec tail l op _ _ hp _ Storage
M Site Range Fetch Men N X Buf Arena(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)
as(_&Bs&Ts&Keep&_&stop&Top&Al&Span).
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Be&_).
destruct(YgEW start en u root stack ev rec tail l op _ _ M Site Range Fetch Men N X Buf Arena
(Ybp _ _ _)H64 Gas(ex_intro _ _(conj H32 Align))Call)as((_&Obs) &_).
refine(conj(proj1 Origin)(conj Obs _));split.
- pose proof(YiLI en u ev rec tail l hp stop root stack(Yi1V msg)
Chain N X Obs Top Origin Big Floor)as More.
intros e t rest K p r I b len Item.
destruct(More e t rest K p r I b len Item)as[Prev|Fresh];[exact Prev|lia].
- split;[|exact(YiLJ en u root stack ev rec tail l hp bs tx msg fence first owns Chain N X Order Prefix Rt Ptr Obs Origin)].
exists(YiLG owns hp stop);split.
+apply(YiLH en u bs tx msg fence first hp stop owns Rt Ptr Top Al Span Bs Ts Dom Be).
intros old fresh warm B T W G a A;apply Keep;left;exists old,fresh,warm;auto.
+exact(YiLI en u ev rec tail l hp stop root stack owns Chain N X Obs Top Origin Big Prefix).
Qed.

Theorem YiLL(start x a u y:S)root stack ev rec tail l bs tx msg fence first(op:word 8):
mapped start ->reached QG.entry_call start YA a ->
List.In(w2n op)YmX ->eval a Yaq=Some(ValWord(w2w op)) ->
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yuw start x ->Yr5 x msg ->YrT x bs tx msg fence first ->Yt6 x ->
xinv ev rec tail l a ->Yad x ev ->Y8 x ->Yd8 a ->
evaluate(YA,a)=(None,u) ->
Yuw start y/\Yr5 y msg/\YrT y bs tx msg fence first/\Yt6 y.
Proof.
intros M Site Hit Fetch Begin End Time Chain Nest Full Floor Own Order Xa Buf Arena Ready Call.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yip x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Range:160<=w2n op<=164).
{ generalize Hit;generalize(w2n op);clear;intros v H;cbn in H;lia. }
destruct(Yia start x bs tx msg fence first Full Floor Own)as(Res&Logs).
assert(R:Ycp a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail Chain)as(owns&Rt&All).
exists owns;split;[exact(Ya1 x a bs tx msg fence first Begin owns Rt)|].
intros p rr I b len Item;apply(All p rr I b len).
change(Yev(Yl x)p b len);rewrite<-Begin;exact Item. }
assert(Ba:Yad a ev)by(change(Yad(Yl a)ev);rewrite Begin;exact Buf).
assert(Aa:Y8 a)by(change(Y8(Yl a));rewrite Begin;exact Arena).
pose proof(YEm x a Begin Order)as Oa.
destruct(Yi1Q a ev rec tail l Oa C Xa)as(Tail&Big).
destruct(YiLK start a u root stack ev rec tail l(w2n op)bs tx msg fence first
M Site Range Fetch(path_mapped _ _ _ _ M Site)Nest Xa C R Ba Aa Ready
(Ysy x a bs tx msg fence first ev Begin(Logs ev rec tail Chain ev rec(or_introl eq_refl)))
Tail Big(Yyo x a msg Begin Floor)(YAN x a bs tx msg fence first Begin Own)Oa Call)
as(Xu&Obs&NewFloor&NewOwner&Ou).
split.
- refine(Yi2y start x y ev rec tail l Full Chain Time _
(Yhg u y root stack ev rec tail l Nest(f_equal(@Yy _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yl y)p=memory(Yl x)p);rewrite End,<-Begin;exact(Obs p L).
- exact(conj(Yyo u y msg End NewFloor)(conj(YAN u y bs tx msg fence first End NewOwner)(YEm u y End Ou))).
Qed.
End QcRq.

Module QcRr.
Import Qpu.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QkP QbY0 QgA Qet QbY QbP QsJ QjZ Qzg Qac Qag Q7N Q0o QlZ QHC QN.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Theorem YiLM(start x a u y:S)root stack ev rec tail l bs tx msg fence first:
Yl a=Yl x ->Yl y=Yl u ->clock y<=clock x ->
YaK x ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Yuw start x ->Yr5 x msg ->YrT x bs tx msg fence first ->Yt6 x ->
xinv ev rec tail l a ->xinv ev rec tail l u ->Yeb a u ev rec ->
YeP a u bs tx msg fence first ->
(forall p,Yec a ev p ->scratchStart<=w2n p ->memory u p=memory a p) ->
Yuw start y/\Yr5 y msg/\YrT y bs tx msg fence first/\Yt6 y.
Proof.
intros Begin End Time Chain Nest Full Floor Own Order Xa Xu Obs Move Keep.
assert(C:YaK a ev rec tail).
{ destruct Chain as(E&R&Ch).
rewrite<-(f_equal(@globals 64 _)Begin:globals a=globals x)in E,R.
exact(conj E(conj R(Yip x a ev rec _(f_equal(@memory 64 _)Begin)Ch))). }
assert(Carry:forall Q:word 64->N->Prop,YMz a Q ->YMz u Q).
{ intros Q Old.
destruct(YaM _ _ _ Nest)as((Fe&_) &_).
pose proof Xa as(_& (Act&Tl&_) &_).
refine(Yi1W a u ev rec tail root stack Q C Nest Tl Old(proj1(proj1 Xu))Obs _).
intros b len Item;exact(Old ev rec tail C ev rec(or_introl eq_refl)b len
(Y7M a u ev rec Fe Act Keep b len Item)). }
split.
- refine(Yi2y start x y ev rec tail l Full Chain Time _
(Yhg u y root stack ev rec tail l Nest(f_equal(@Yy _)End)(f_equal(@memaddrs 64 _)End)Xu)).
intros p L;change(memory(Yl y)p=memory(Yl x)p);rewrite End,<-Begin;exact(Obs p L).
- split.
+exact(Yyo u y msg End(Carry(Yi1V msg) (Yyo x a msg Begin Floor))).
+split.
*exact(YAN u y bs tx msg fence first End
(Yi1d a u bs tx msg fence first(YAN x a bs tx msg fence first Begin Own)Move Carry)).
*refine(YEm u y End _).
destruct(YaM _ _ _ Nest)as((Fe&_) &_).
pose proof Xa as(_& (Act&Tl&_) &_).
exact(Yi1T a u ev rec tail root stack C Nest Tl(YEm x a Begin Order)
(proj1(proj1 Xu))Obs(Yi1U a u ev rec(proj1 C)(proj1(proj1(proj1 Xu)))Fe Act Keep)
(fun b len Item=>or_introl(Y7M a u ev rec Fe Act Keep b len Item))).
Qed.
End QcRr.

Module QqW.
Import Qkt Qan Qid Qaz Qar QcQC QcQt QdC Qct QcRY QcRZ QcRa QeN QWI Qb6 QcQx QcRm QcQv QjZ Qfb Q7h QcQu Qab QcRn QcRo QaF QbVo Qpu QY QcRq Qto QQ Qav Qjo.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qe7 BBCopy QkP Qi4 QfY QiF QHg Qdg QgA Qet QaJ Qc4 QaX Qbe Qb4 Qak QbY QbM QbB Qa4 QaL QbP QsJ Qzg QaE Qcu QJ Qac Qiv Q0o QcRr QlZ QHC QWI QN QG Qat.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Import Parameters SourceSemantics.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition YiLN {F}(head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop):=
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->
lower+1<=clock x ->Live x ->live_history Live head x ->
forall a u(op:word 8),Yl a=Yl x ->
reached driver head YA a ->eval a Yaq=Some(ValWord(w2w op)) ->
~YeJ a op ->List.In(w2n op)Yfw ->evaluate(YA,a)=(None,u) ->
lower<=clock u ->YeP a u bs tx msg fence first/\
((w2n op=60 \/List.In(w2n op)YmX) ->Yd8 a).

 
Import ListNotations.
Definition YiLO(v:N):=List.In v[49;59;60;63;71;84;85;93].

 
Definition YiLP {F}(start head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop) (Covered:N->Prop):=
forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->Live x ->
forall a u(op:word 8),Yl a=Yl x ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->
evaluate(YA,a)=(None,u) ->lower<=clock u ->
YeP a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)YmX) ->Yd8 a) ->
forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->
YaK x ev rec tail ->Yvh start x bs tx msg fence first ->
xinv ev rec tail l a ->Yad x ev ->
Covered(w2n op) ->xinv ev rec tail l u/\Yeb a u ev rec/\
(forall p,Yec a ev p ->scratchStart<=w2n p ->memory u p=memory a p).

Definition YiLQ {F}(start head:state 64 F)lower bs tx msg fence first(Live:state 64 F->Prop)pl rows n bo arr log buf:=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Yuw start x ->Yr5 x msg ->YrT x bs tx msg fence first ->Yt6 x ->
Yvh start x bs tx msg fence first ->
(forall ev rec tail,YaK x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
YjH x bs tx msg fence first p) ->
YbS(dec_clock x)y j ->YiJb x y bs pl rows n bo arr tx log buf msg fence first.

Definition YiLR {F}(start head:state 64 F)lower bs tx msg fence first(Live Aux:state 64 F->Prop):=
forall x y j,QbB.driver_prefix head x ->Yao Yar x=true ->
evaluate(YV,dec_clock x)=(None,y) ->Yao Yar y=true ->
Live x ->live_history Live head x ->Live y ->lower<=clock y ->
source_work YI YV(dec_clock x)=Some j ->
YbR start x ->Yuw start x ->Yr5 x msg ->YrT x bs tx msg fence first ->
Yvh start x bs tx msg fence first ->
(forall ev rec tail,YaK x ev rec tail ->forall p r,List.In(p,r)((ev,rec)::tail) ->
YjH x bs tx msg fence first p) ->
Aux x ->
(forall pc u(op:word 8),let a:=Ybm(Ya5(dec_clock x))pc in
eval(dec_clock x)(Yba(strlit "ev")0)=Some pc ->
reached QG.entry_call start YA a ->
eval a Yaq=Some(ValWord(w2w op)) ->~(((Ykf op \/w2n op=64) \/w2n op=92) \/Ymr a(w2n op)) ->
evaluate(YA,a)=(None,u) ->Yl y=Yl u ->
reached driver head YA a ->lower<=clock u ->
~YbS(dec_clock x)y j ->y=YjJ(dec_clock x)u pc ->
~YeJ a op ->List.In(w2n op)Yfw ->
YeP a u bs tx msg fence first ->
((w2n op=60 \/List.In(w2n op)YmX) ->Yd8 a) ->
forall root stack ev rec tail l,nested_frames root stack((ev,rec)::tail) ->
YaK x ev rec tail ->xinv ev rec tail l a ->Yad x ev ->
Yt6 x ->(w2n op=85 ->xinv ev rec tail l u/\Yeb a u ev rec/\
(forall p,Yec a ev p ->scratchStart<=w2n p ->memory u p=memory a p)) /\
(w2n op=255 ->Yuw start y/\Yr5 y msg/\YrT y bs tx msg fence first/\Yt6 y)).

Lemma YiLS v:List.In v Yfw ->~YiLO v ->
~List.In v YmX ->v<>255 ->List.In v YnS.
Proof.
intros I Fixed Logs Last.
do 8(destruct I as[Eq|I];[subst v;exfalso;apply Fixed;unfold YiLO;cbn;auto 10|]).
do 5(destruct I as[Eq|I];[subst v;exfalso;apply Logs;cbn;auto 7|]).
do 6(destruct I as[Eq|I];[subst v;cbn;auto 8|]).
destruct I as[Eq|[]];exact(False_rect _(Last(eq_sym Eq))).
Qed.

Theorem YiLT(start head:S)lower bs tx msg fence first(Live Aux:S->Prop)Covered pl rows n bo arr log buf floor:
(forall x,Aux x ->Ynr bs tx msg fence first x) ->
YiJX start head lower bs tx msg fence first ->
YiLC start head lower ->YiLA start head lower bs tx msg fence first Live ->
YiKt start head lower bs tx msg fence first Live Aux ->
YiKr start head lower bs tx msg fence first Live Aux ->
YiLP start head lower bs tx msg fence first(fun x=>(Live x/\live_history Live head x) /\Aux x)Covered ->
YiLN head lower bs tx msg fence first Live ->
YiLQ start head lower bs tx msg fence first Live pl rows n bo arr log buf ->
YbM bs tx log bo arr floor ->
w2n(YE bs)+59<=w2n tx ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->lower<=clock x ->
Live x ->YlU bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first x) ->
(forall x,Live x ->Yaw x) ->
(forall x,QbB.driver_prefix head x ->mapped x) ->
(forall x,QbB.driver_prefix head x ->Ybt x log) ->
mapped start ->base_addr start=n2w sourceBase ->w2n YG<=w2n bs ->
(forall x,QbB.driver_prefix head x ->lower<=clock x ->Y8 x) ->
(forall v,YiLO v ->Covered v \/v=85) ->
YiLR start head lower bs tx msg fence first Live Aux ->
Yi32 start head lower bs tx msg fence first Live Aux.
Proof.
intros Keys Pop Launch Quiet Paid Create Solved Pass Cases Geo Addr Warm Links MapHead Jx M BaseStart SpongeStart Arena Class Store x y j Past On Run Next Lx H Ly Time W Evidence Bank Full Floor Own Order.
destruct(Yia start x bs tx msg fence first Full Floor Own)as(Res&Logs).
pose proof(Cases x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Order Res Logs)as Clean.
pose proof(evaluate_clock _ _ _ _ Run)as Le;change(clock y<=clock x-1)in Le.
split;[intro Done;exact(Pop x y j Past On Run Next Time Bank Done Full Floor Own Order
(YiJc start x y j bs pl rows n bo arr tx log buf msg fence first floor
M BaseStart SpongeStart(Jx x Past) (MapHead x Past)Bank Full Own Floor(Warm x Past On ltac:(lia)Lx)Addr(Links x Lx)Geo Run Next Done(Keys x Evidence) (Clean Done)))|].
intros pc u op a Pc Site Fetch Other Call End Here Bound NC EndFull No I.
destruct(Qcm.YeQ x On)as(_&_&_&Positive).
destruct(Pass x Past On ltac:(lia)Lx H a u op eq_refl Here Fetch No I Call Bound)as(Move&Copy).
pose proof Bank as(ev&rec&tail&root&stack&Exec&Nest&Spill&_&_&Buf&_).
pose proof(proj1 Exec)as(E&Cur&_).
assert(C:YaK x ev rec tail)by exact(conj E(conj Cur Spill)).
destruct(proj2 Full ev rec tail C)as((l&X) &_).
assert(Xa:xinv ev rec tail l a)by exact(Yhg x a root stack ev rec tail l Nest eq_refl eq_refl X).
pose proof(Store x y j Past On Run Next Lx H Ly Time W Bank Full Floor Own Res Logs Evidence
pc u op Pc Site Fetch Other Call End Here Bound NC EndFull No I Move Copy root stack ev rec tail l Nest C Xa Buf Order)as(Write&Destruct).
destruct(classic(YiLO(w2n op)))as[Byte|OtherByte].
2:{ destruct(N.eq_dec(w2n op)255)as[Hit|Other255];[exact(Destruct Hit)|].
destruct(classic(List.In(w2n op)YmX))as[IsLog|Skip].
2:{ pose proof(YiLS _ I OtherByte Skip Other255)as Byte.
destruct(YaM _ _ _ Nest)as((Fr&Gap&_) &_).
assert(Ca:YaK a ev rec tail)by exact(conj E(conj Cur(Yip x a ev rec _ eq_refl Spill))).
assert(Handlers:Y7s(w2n op)YA a a ev rec tail).
{
assert(Chain:Ycp a bs tx msg fence first((ev,rec)::tail)).
{ destruct(proj2 Res ev rec tail C)as(owns&Rt&Ch).
exists owns;exact(conj(Ya1 x a bs tx msg fence first eq_refl owns Rt)Ch). }
destruct((N.eqb(w2n op)244||N.eqb(w2n op)250)%bool)eqn:Kind.
- apply Bool.orb_true_iff in Kind;rewrite !N.eqb_eq in Kind.
exact(Quiet x y j Past On Run Next Time Lx Bank W pc u op Pc Site Fetch Call NC EndFull No I Kind
(Arena x Past ltac:(lia))ev rec tail root stack l Xa Nest Buf Chain).
- destruct((N.eqb(w2n op)241||N.eqb(w2n op)242)%bool)eqn:Value.
2:{ apply Bool.orb_false_iff in Kind,Value;rewrite !N.eqb_neq in Kind,Value.
assert(Cr:w2n op=240 \/w2n op=245).
{ cbn[YnS List.In]in Byte.
destruct Byte as[H0|[H0|[H0|[H0|[H0|[H0|[]]]]]]];lia. }
exact(Create x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Cr
(Arena x Past ltac:(lia))ev rec tail root stack l C Xa Nest Buf Chain). }
apply Bool.orb_true_iff in Value;rewrite !N.eqb_eq in Value.
exact(Paid x y j Past On Run Next Time Lx Evidence Bank W pc u op Pc Site Fetch Call NC EndFull No I Value
(Arena x Past ltac:(lia))ev rec tail root stack l C Xa Nest Buf Chain). }
destruct(YiJi(w2n op)YA a a u ev rec tail l bs tx msg fence first
Ca Xa(YAN x a bs tx msg fence first eq_refl Own)Byte(reached_root _ _)Fetch
(path_mapped _ _ _ _ M Site)Fr Gap Handlers Call)as(Sites&Cells).
destruct(Launch x y j Past On Run Next Time Bank W pc u op Pc Site Fetch Call NC EndFull No I Byte
(Arena x Past ltac:(lia))ev rec tail root stack C Exec Nest Buf)as(By&Route).
pose proof(YiJg start a u ev rec tail lower
(YQ _ _ _ _ Call(path_mapped _ _ _ _ M Site))Route)as Fresh.
pose proof(YiLF start x a u y lower root stack ev rec tail l bs tx msg fence first
eq_refl End C Nest Xa Floor Own Order Move Route Cells Fresh)as Post.
split;[|exact Post].
rewrite EndFull in By,Post|-*.
exact(YiJf start x u lower root stack ev rec tail pc bs tx msg fence first
(path_mapped _ _ _ _ M Site) (Arena x Past ltac:(lia))Call C Nest Res Move Route By
(proj2(proj2 Post))Cells Fresh Sites). }
exact(YiLL start x a u y root stack ev rec tail l bs tx msg fence first op
M Site IsLog Fetch eq_refl End ltac:(lia)C Nest Full Floor Own Order Xa Buf(Arena x Past ltac:(lia))
(Copy(or_intror IsLog))Call). }
assert(Ready:xinv ev rec tail l u/\Yeb a u ev rec/\
(forall p,Yec a ev p ->scratchStart<=w2n p ->memory u p=memory a p)).
{ destruct(Class _ Byte)as[Hit|Hit85].
2:{
exact(Write Hit85). }
exact(Solved x Past On ltac:(lia) (conj(conj Lx H)Evidence)a u op eq_refl Site Fetch Call Bound Move Copy root stack ev rec tail l Nest C Res Xa Buf Hit). }
destruct Ready as(Xu&Obs&Keep).
exact(YiLM start x a u y root stack ev rec tail l bs tx msg fence first eq_refl End
ltac:(lia)C Nest Full Floor Own Order Xa Xu Obs Move Keep).
Qed.
End QqW.

Module Qia.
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
Import list.
Import pan_commonProps.
Import QcM Qw3 Qb6 Qar QY Qxs Qbe QbY QaC QbB Qa4 Qb4C QqG Qac Qag QtQ Qfy QcK3 QqW QZH QeN Qkm QlS QaI Qaq Qas Qad Qiv QnZ.
Open Scope N_scope.
Import ListNotations.

Local Opaque evaluate guestAst.

Section StorageHead.
Context {F:Type}(start head:state 64 F)(lower:N)
(bs pl rows n bo arr tx log buf msg fence first:word 64)(Live:state 64 F->Prop).

 
Definition YiLU(s:state 64 F)frames lo b len:=
(Ycp s bs tx msg fence first frames/\exists p r,List.In(p,r)frames/\YcI s p b len) \/
(lo<w2n b+len/\exists ws item,YaC s ws item/\YZ item b len).

Definition YZC(s:state 64 F) (frames:list(word 64*word 64)):=
forall ws item,YaC s ws item ->forall p r,List.In(p,r)frames ->
forall base len,YcI s p base len ->
forall d size,YZ item d size ->w2n msg+176<=w2n d ->YU base len d size.

Definition YfC(s:state 64 F)frames:=
YkB s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
(forall ws item,YaC s ws item ->forall c k,YZ item c k ->YU log YJ c k) /\
(Ycp s bs tx msg fence first frames ->YZC s frames) /\
exists address lo prior,w2n tx<=lo/\
Yrl s bs pl rows n bo arr tx first log(n2w 0)address(BuilderKeyBuffer buf)msg fence first prior/\YQP lo prior/\
YiHO s prior(YiLU s frames lo).

Lemma Yh2 x y frames:
Yl y=Yl x ->YfC x frames ->YfC y frames.
Proof.
intros E((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&State&Floor&Gap).
assert(Mem:memory y=memory x)by exact(f_equal(@memory _ _)E).
assert(Gl:globals y=globals x)by exact(f_equal(@globals _ _)E).
assert(Dom:memaddrs y=memaddrs x)by exact(f_equal(@memaddrs _ _)E).
assert(B:be y=be x)by exact(f_equal(@be _ _)E).
assert(MG:Yy y=Yy x)by(unfold Yy;now rewrite Mem,Gl).
pose proof(fun w q H=>YqH y x w q H(eq_sym MG)(eq_sym Dom)(eq_sym B))as Back.
pose proof(Yko y x bs tx msg fence first frames(eq_sym Mem)(eq_sym Gl)(eq_sym Dom)(eq_sym B))as R.
assert(Rel:forall p b len,YcI y p b len ->YcI x p b len).
{ unfold YcI,Yev,Yj;now rewrite Mem. }
split.
{ exists ws,item;refine(conj Gaps(conj(Yom _ _ _ _ E Place)(conj(YqH _ _ _ _ Cache MG Dom B)_))).
exact(Ya1 x y bs tx msg fence first E _ Tables). }
split;[intros w q H;exact(Loc w q(Back w q H))|split].
{ intros C w q H p r I b len L;exact(High(R C)w q(Back w q H)p r I b len(Rel p b len L)). }
exists address,lo,prior;refine((conj Low(conj(YIL x y _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E State)(conj Floor _)))).
intros h q H Ready Reg b len c k Watch Seg.
assert(Hs:Yo x h)by(unfold Yo;rewrite<-(f_equal(@globals _ _)E:globals y=globals x);exact H).
assert(Rs:Ybe x h q).
{ destruct Ready as(Base&Width&Wide&Contents).
split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly y x h h _ _ _(table_lanes q)_ Contents(N.le_refl _)Width eq_refl);
[symmetry;exact(f_equal(@memaddrs _ _)E)|symmetry;exact(f_equal(@be _ _)E)|intros;now rewrite Mem]. }
apply(Gap h q Hs Rs Reg b len c k);[|exact Seg].
destruct Watch as[(C&p&r&I&L)|(Above&w&it&K&S)].
- left;split;[exact(R C)|exists p,r;exact(conj I(Rel p b len L))].
- right;split;[exact Above|exists w,it;exact(conj(Back w it K)S)].
Qed.

Theorem YiLV:
w2n log<=w2n tx ->
(forall x,QbB.driver_prefix head x ->Yao Yar x=true ->
lower<=clock x ->Live x ->live_history Live head x ->forall ev rec tail,YaK x ev rec tail ->YfC x((ev,rec)::tail)) ->
YiLQ start head lower bs tx msg fence first Live pl rows n bo arr log buf/\
YiHL start head lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Live.
Proof.
intros LogTx Heads;split.
- intros x y j Past On Run Next L H Ly Cut Work Bank Full Stack Owner Order(_&R)Logs Clean
child rec parent prev rest Chain Fp Above Startup Obs P count N Positive.
assert(Time:lower<=clock x)by(pose proof(evaluate_clock _ _ _ _ Run)as Ck;change(clock(dec_clock x))with(clock x-1)in Ck;lia).
destruct(Heads x Past On Time L H child rec _ Chain)as(_&_&_&address&lo&prior&Low&State&Floor&Gap).
pose proof(R child rec _ Chain)as All.
refine(YiHR x _ bs pl rows n bo arr tx log buf address msg fence first lo prior State Floor _ _).
+refine(YfIn _ _ _ _ _ _ _ _ All _);intros p I;now right.
+intros hp q Hp Ready Reg b len c k Watch Seg.
apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(_&p&r&I&Rel)|Cache];[left|now right].
split;[exact All|exists p,r;split;[now right|left;exact Rel]].
- intros x Past On Time L H Keys Targets a u byte E Visit Fetch Call Low ev rec tail Chain Route.
destruct(Yh2 x a _ E(Heads x Past On Time L H ev rec tail Chain))as(Owner&Loc&High&Write).
refine(YiHQ a _ bs pl rows n bo arr tx log buf msg fence first byte Owner Loc _ _ _).
+intros R w i C p r I b len Rel;exact(High R w i C p r I b len(or_introl Rel)).
+intro Byte;destruct Route as[(_&R)|(Wrong&_)];[exact R|lia].
+intros _;destruct Write as(address&lo&prior&BelowPrior&State&Floor&Gap).
exists address,lo,prior;refine(conj(N.le_trans _ _ _ LogTx BelowPrior)(conj State(conj Floor _))).
intros hp q Hp Ready Reg b len c k Watch Seg;apply(Gap hp q Hp Ready Reg b len c k);[|exact Seg].
destruct Watch as[(Rsv&p&r&I&Rel)|Cache];[left|now right].
split;[exact Rsv|exists p,r;split;[exact I|left;exact Rel]].
Qed.
End StorageHead.
End Qia.

Module QpL.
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
Import list.
Import pan_commonProps.
Import alignment.
Import SourceSemantics.
Import extra.
Import QcM Qar QAZ QrP QaC Qb9 Qfy QZH Qia QeN Qkm Qio QaI QmS Qaq Qas Qad Qa5.
Open Scope N_scope.

 
Definition YpA(hp:word 64)item post:=
forall b len,88<=w2n b ->16<=len ->w2n b+len<=w2n hp ->
(forall c k,YZ item c k ->YU b len c k) ->
forall c k,YZ post c k ->YU b len c k.

Lemma YIt {F}(s:state 64 F)hp r c k:
Ybe s hp r ->YZ r c k ->w2n(Yx r)<=w2n c/\24<=k/\w2n c+k<=w2n hp.
Proof.
intros Row Seg;pose proof(YPB s hp r c k Row Seg)as B.
destruct Row as(Base&_&Wide& (Min&_&_&_&End&pos&next&live&slots&Lay&_)).
pose proof Lay as((TR&NR&OR) &KF&KN&_).
unfold YZ,YJQ,YtE in Seg;unfold sourceBase in Base;
destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]];unfold YcZ,Qas.table_stride in*;nia.
Qed.
End QpL.

Module QcRs.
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
Import list.
Import pan_commonProps.
Import QcM Qol QfJ Qar QY QAZ QrX Qxs QaC QkU QwZ Qb9 Qia QeN Qkm QlS Qbj QaI Qas Qbp QnZ.
Open Scope N_scope.
Local Opaque evaluate guestAst.

 
Theorem YiLW {F}(s t:state 64 F)bs pl rows n bo arr tx log buf msg fence first frames next hp stop:
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
table_heap_frame s t hp stop ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
FLOOKUP(globals t)journal_key=FLOOKUP(globals s)journal_key ->
FLOOKUP(globals t)(strlit "journal")=FLOOKUP(globals s)(strlit "journal") ->
FLOOKUP(globals t)(strlit "journal_cap")=FLOOKUP(globals s)(strlit "journal_cap") ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(Ycp t bs tx msg fence first next ->
forall p r,List.In(p,r)next ->forall b len,YcI t p b len ->
(Ycp s bs tx msg fence first frames/\exists u v,List.In(u,v)frames/\YcI s u b len) \/
w2n hp<=w2n b) ->
YfC bs pl rows n bo arr tx log buf msg fence first t next.
Proof.
intros((ws&item&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)
Frame Ws J L C Before After Step.
pose proof Frame as[Ptr Top Al(Mono&Max)Bs Ts Dom Byte Words].
pose proof Cache as(h&H&_&_&BaseWs&W).
pose proof(Yc0 s hp h Ptr H)as Same;subst h.
pose proof(YkU s hp ws item BaseWs W)as Fit.
assert(Live:YaC t ws item).
{ exists stop;refine(conj Top(conj Al(conj Max(conj BaseWs _)))).
apply(Yis s t hp stop ws item W Mono Ws Dom Byte).
intros b len a Seg(_&End);apply Words;specialize(Fit b len Seg);lia. }
split.
{ exists ws,item;refine(conj Gaps(conj _(conj Live(Yti s t _ _ _ _ _ _ hp stop Tables Frame)))).
destruct Place as(l&u&Min&P).
pose proof P as(tab&b&k&v&c&S&Bound&_).
pose proof W as(_& (_&Slot) &_&Span&_).
unfold Yj in Slot;rewrite S in Slot;injection Slot as E.
exists l,u;split;[exact Min|].
apply(Yrg s t ws bs l u tab P S);[now rewrite E|].
subst tab;destruct(Fit(Yx item)88(or_intror(or_introl(conj eq_refl eq_refl))))as(_&_&End).
intros;apply Words;lia. }
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact(Loc ws item Cache). }
split.
{ intros Res w q Curr p r I b len Rel c k Seg New.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
destruct(Step Res p r I b len Rel)as[(Old&u&v&Hit&Prev)|Above].
- exact(High Old ws item Cache u v Hit b len Prev c k Seg New).
- right;pose proof(Fit c k(or_intror Seg));lia. }
exists address,lo,prior;split;[exact Low|split].
{ exact(YetK s t hp stop bs pl rows n bo arr tx first log(n2w 0)address
(BuilderKeyBuffer buf)msg fence first prior R Frame J L C Before After). }
split;[exact Fl|].
intros h r Ht Rt Registered b len c k Alloc Seg.
destruct R as(rn&rows0&_&_&_&_& (p&old&fresh&warm&Lay) &_&Ext&Cover).
pose proof(Yc0 s hp p Ptr(proj1 Lay))as E;subst p.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YCA s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first rows0 q Ext I hp old fresh warm Lay)as(Rq&_).
pose proof Rq as(Base&Width&Wide&Contents).
pose proof(YcA s hp _ _ _ _ Contents Base Wide)as Bounds.
assert(Ready:Ybe t stop q).
{ split;[exact Base|split;[exact Width|split;[exact Wide|]]].
apply(Yly s t hp stop _ _ _(table_lanes q)_ Contents Mono Width eq_refl Dom Byte).
intros d m a A(_&End);apply Words;destruct(Bounds d m A)as(_&_&Bound);lia. }
assert(q=r)by exact(Ya7 t stop h q r Ready Rt Eq);subst q.
destruct Alloc as[(Res&p0&v&Hit&Rel)|(Above&w&it&Curr&S)].
- destruct(Step Res p0 v Hit b len Rel)as[Old|New].
+exact(Apart hp r Ptr Rq Registered b len c k(or_introl Old)Seg).
+right;destruct(Bounds c k Seg)as(_&_&Bound);lia.
- destruct(live_cache_unique t ws item w it Live Curr)as(-> & ->).
apply(Apart hp r Ptr Rq Registered b len c k);[right;split;[exact Above|exists ws,item;auto]|exact Seg].
Qed.
End QcRs.

Module QyB.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import HostMemory.
Import Qeo Qir Qbhd QbUz QKI Qah QaC QkU QSN QeF QJ Qia QcRs QeN QG Qmw Qba9 QMM QbRg QbR7 QbaA QbaB Q5m QPb QY QgA Qh7 Qj8 Qfb Qet QaJ QZ QfN QbY QaF QQ QbP Qbm QsJ Qcu QbCX Qcg QcKU QHC Qoy Qkm QN Q89 Qi5 Qba Qi8 Qad QoN Qae QwG QN2 QiP Qaq QgF QnZ Q7N Qpu.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst dispatcher.
Import ListNotations.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).
Local Abbreviation F:=HostMemory.HostMemory.

Local Opaque Yws YcH.

 
Definition YnQ(s:S) (frames:list(word 64*word 64))b len:=
exists p r,List.In(p,r)frames/\YcI s p b len.

Lemma YiLX s ev rec tail:
YaK s ev rec tail ->YMz s(YnQ s((ev,rec)::tail)).
Proof.
intros(E&R&Chain)e top rest(E' &R' &Other).
rewrite E in E';injection E' as<-;rewrite R in R';injection R' as<-.
pose proof(Yls s ev rec _ Chain _ Other)as Eq;injection Eq as<-.
intros p r I b len Item;exists p,r;auto.
Qed.

Lemma YiLY(s t:S)ev rec tail root stack:
YaK s ev rec tail ->nested_frames root stack((ev,rec)::tail) ->
Ya3 t ev rec ->Yeb s t ev rec ->
YaK t ev rec tail.
Proof.
intros(_&_&Chain)N(E&R&_)Obs.
exact(conj E(conj R(Ypy s t ev rec _ _ Chain
(proj1(YpO _ _ _ _ _ N))Obs))).
Qed.

Theorem YiLZ input ctxt s0 k(a out:S)root stack ev rec tail(op:word 8)l bs pl rows n bo arr tx log buf msg fence first:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start YA a ->
YeJ a op ->eval a Yaq=Some(ValWord(w2w op)) ->
mapped a ->nested_frames root stack((ev,rec)::tail) ->xinv ev rec tail l a ->
evaluate(YA,a)=(None,out) ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Ycp a bs tx msg fence first((ev,rec)::tail) ->
YaK a ev rec tail ->Yt6 a ->
YfC bs pl rows n bo arr tx log buf msg fence first a((ev,rec)::tail) ->
YfC bs pl rows n bo arr tx log buf msg fence first out((ev,rec)::tail).
Proof.
intros D start Site Price Fetch M N Live Call Before After R Chain Ord Old.
pose proof R as(_& (hp&old&fresh&warm&Hp&Al&Hi&_) &_).
destruct(YaM _ _ _ N)as((Fe&Gap&_) &_).
pose proof Live as(Sx&Ps&_&_).
pose proof(YcD a ev rec Sx)as Low.
destruct(Yi1b input ctxt s0 k a out root stack ev rec tail op hp l _ D Site Price Fetch M N Live Hp Hi Chain Call
(conj(YiLX a ev rec tail Chain)Ord))as(Xu&Obs&Back&_).
pose proof(YiLY a out ev rec tail root stack Chain N(proj1(proj1 Xu))Obs)as Cu.
destruct(YFu a out ev rec hp op Price Fetch M Fe Low Gap(proj1 Sx)Hp Hi Call)as(_&K&W).
pose proof(YgLd a out ev rec op M Fe(proj1 Sx)Price Fetch Call)as J.
destruct(evaluate_invariants _ _ _ _ Call)as(Dom&_&Byte&_).
refine(YiLW a out bs pl rows n bo arr tx log buf msg fence first _ _ hp hp Old _ _
(J QkU.journal_key ltac:(cbn;tauto)) (J(strlit "journal")ltac:(cbn;tauto)) (J(strlit "journal_cap")ltac:(cbn;tauto))Before After _).
- constructor;[exact Hp|unfold Yo;rewrite K by(cbn;tauto);exact Hp|exact Al|exact(conj(N.le_refl _)Hi)|
apply K;cbn;tauto|apply K;cbn;tauto|exact Dom|exact Byte|exact W].
- exact(Yap _ _(proj1 ws_pointer_after_init) (YA,a) (proj1 M)eq_refl _ _ Call).
- intros _ p r I b len Seg;left;exact(conj R(Back ev rec tail Cu p r I b len Seg)).
Qed.
End QyB.

Module QhH.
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
Import list.
Import pan_commonProps.
Import Ql7 QcM Qjg QfJ Q1S Qfn QEl Qar QAZ QrP QnZ QaC Qb9 Qfy QZH QpL Qia QyB QeN QaR Qaq Qas.
Open Scope N_scope.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

 
Definition Yi9 {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ws kb(X:word 64->N->Prop):=
let builder:=BuilderKeyBuffer buf in
Y7 s bs tx msg fence first X/\
exists item address inner,
Yoh s ws item kb bs pl rows n bo arr tx log builder msg fence first/\
Ytb bs tx msg item/\
(forall c k,YZ item c k ->YU log YJ c k) /\
(forall b len,X b len ->forall c k,YZ item c k ->YU b len c k) /\
Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner/\
(forall q,List.In q inner ->Yav(fun b len=>X b len \/YnP ws item b len)q).

Theorem YIT(s:S)bs pl rows n bo arr tx log buf msg fence first frames ws item kb:
let builder:=BuilderKeyBuffer buf in
YfC bs pl rows n bo arr tx log buf msg fence first s frames ->
(exists owns,Y7 s bs tx msg fence first owns/\
forall p r,List.In(p,r)frames ->forall b len,YcI s p b len ->owns b len/\w2n msg+176<=w2n b) ->
Ycp s bs tx msg fence first frames ->w2n bs<=w2n log ->
YbF s ws item kb bs pl rows n bo arr tx log builder msg fence first ->
Yi9 s bs pl rows n bo arr tx log buf msg fence first ws kb(YnQ s frames).
Proof.
intros builder((w0&i0&Gaps&Place&Cache&Tables) &Loc&High&address&lo&prior&Low&R&Fl&Apart)
(owns&Own&Full)Res Before Prefix.
pose proof(proj1 Prefix)as CC.
destruct(live_cache_unique s ws item w0 i0 CC Cache)as(-> & ->).
destruct(Y9u s bs pl rows n bo arr tx log buf address msg fence first lo prior R Fl)as(inner&Prev&Reg).
pose proof Prev as(_& (_&_&_&_&_& (hp&old&fresh&warm&Lay) &_&Ext&_) &_).
set(X:=fun b len=>(exists p r,List.In(p,r)frames/\YcI s p b len) \/YnP ws item b len).
assert(Clear:forall q,List.In q inner ->Yav X q).
{ intros q I.
pose proof(proj1(YCA s bs pl rows n bo arr tx log builder msg fence first inner q Ext I hp old fresh warm Lay))as Rq.
intros b len d size Watch Seg.
destruct Watch as[W|Curr].
{ exact(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size(or_introl(conj Res W))Seg). }
destruct(N.lt_ge_cases lo(w2n b+len))as[Large|Small].
- apply(Apart hp q(proj1 Lay)Rq(Reg q I)b len d size);[|exact Seg].
destruct Curr as[(-> & ->)|S].
+pose proof(Yk2 s ws bs item Cache Place);lia.
+right;split;[exact Large|exists ws,item;auto].
- left;pose proof(Fl _(Reg q I))as Min.
pose proof(proj1(YIt s hp q d size Rq Seg));lia. }
assert(Base:Ybw s bs pl rows n bo arr tx first log(n2w 0)address builder msg fence first(w2n tx)inner).
{ destruct Prev as(pr&Data&Floor).
exists pr;split;[exact Data|intros p RegP;exact(N.le_trans _ _ _ Low(Floor p RegP))]. }
split.
- refine(Yej s bs tx msg fence first _ _ Own _).
intros b len(p&r&I&Rel);exact(proj1(Full p r I b len Rel)).
- exists item,address,inner.
refine(conj(conj Place Prefix)(conj Gaps(conj(Loc ws item Cache)(conj _(conj Base Clear))))).
intros b len(p&r&I&Rel)c k Seg.
destruct(proj2(proj2(Gaps c k Seg)))as[Above|Below].
+exact(High Res ws item Cache p r I b len Rel c k Seg Above).
+right;pose proof(proj2(Full p r I b len Rel));lia.
Qed.

Theorem YiLa(t:S)bs pl rows n bo arr tx log buf msg fence first frames ws kb X:
Yi9 t bs pl rows n bo arr tx log buf msg fence first ws kb X ->
(forall p r,List.In(p,r)frames ->forall b len,YcI t p b len ->X b len) ->
YfC bs pl rows n bo arr tx log buf msg fence first t frames.
Proof.
intros(RT&item&address&next& (Placed&Prefix) &Gaps&Loc&High& (nextP& (rn&Data) &Floor) &Saved)Back.
pose proof(proj1 Prefix)as Live.
split;[exists ws,item;exact(conj Gaps(conj Placed(conj Live(YEF t ws item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Prefix))))|].
split.
{ intros w q Curr;destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->);exact Loc. }
split.
{ intros _ w q Curr p r I b len Rel.
destruct(live_cache_unique t ws item w q Live Curr)as(-> & ->).
intros c k Seg _;exact(High b len(Back p r I b len Rel)c k Seg). }
exists address,(w2n tx),nextP;split;[apply N.le_refl|split;[exists rn,next;exact Data|split;[exact Floor|]]].
destruct Data as(_&_&_&_& (top&os&fs&hot&Post) &_&Et&Cover).
intros h r Ht Ready Registered b len c k Alloc Seg.
destruct(Cover _ Registered)as(q&I&Eq).
destruct(YCA t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first next q Et I top os fs hot Post)as(Q&_).
assert(q=r)by exact(Ya7 t top h q r Q Ready Eq);subst q.
apply(Saved r I b len c k);[|exact Seg].
destruct Alloc as[(_&p&v&Hit&Rel)|(Above&w&it&Now&Part)].
- left;exact(Back p v Hit b len Rel).
- destruct(live_cache_unique t ws item w it Live Now)as(-> & ->).
right;right;exact Part.
Qed.
End QhH.

Module QIR.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem.
Import Parameters.
Import Ast.
Import SourceSemantics.
Import QaA Qgd Qar QY QT QD9 QU Qb3o QbG QbF QiC QbI QQ Qbv Qab QJ Qac QcJY QcJZ Qb3n QR7 QiI Q77 Qh4 Qaa QaR QG Qct.
Open Scope N_scope.

Import alignment.
Definition YiLb {F}(x:state 64 F)msg(base:word 64->N->Prop):=
exists key,Yj x msg 16=Word key/\aligned 3 key/\base key 24.

Lemma YiLc {F}(x y:state 64 F)msg base:
Yj y msg 16=Yj x msg 16 ->YiLb x msg base ->YiLb y msg base.
Proof. intros E(key&Cell&Al);exists key;now rewrite E. Qed.

Import QhH.
Definition YpD {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
exists world kb X,Yi9 s bs pl rows n bo arr tx log buf msg fence first world kb X.

Section Creation.
Context {F:Type}.
Variables(start:state 64 F) (lower:N) (bo arr pl rows n bs ws:word 64).
Definition YiLd msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):=forall en mid child val packet stop,
let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
((child=Yh guestFn_account_deployable/\seed en packet stop) \/ (child=Yh guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->
wrapper_packet_origin start lower child en msg packet ->reached QG.entry_call start child en ->evaluate(child,en)=(Some(panSem.Return val),mid) ->
lower<=clock mid ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
registered en ->registered mid ->Yaw en ->YiLb en msg base ->
YpD en bs pl rows n bo arr tx log buf msg fence first ->
Yaw mid/\(child=Yh guestFn_account_deployable ->YiLb mid msg base/\YpD mid bs pl rows n bo arr tx log buf msg fence first).

Theorem YiLe msg tx log buf dir floor fence first(base:word 64->N->Prop)(watch:word 64->Prop)(seed bridge:state 64 F->word 64->word 64->Prop):
(forall s t packet stop,Yl t=Yl s ->bridge s packet stop ->bridge t packet stop) ->
mapped start ->Ybh start ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->base b len) ->
YiLd msg tx log buf dir floor fence first base watch seed bridge ->
Yerq start lower bo arr pl rows n bs ws msg tx log buf dir floor fence first base watch seed bridge ->forall route last packet stop,
let owns:=Yah base packet stop in
let registered:=fun s=>Y7 s bs tx msg fence first owns/\
Yl8 s bs pl rows n bo arr tx log buf ws dir floor packet(w2n stop-w2n packet)in
wrapper_packet_origin start lower YdI route msg packet ->reached QG.entry_call start YdI route ->
evaluate(YdI,route)=(Some(panSem.Return(ValWord packet)),last) ->
lower<=clock last ->Ya route(strlit "msg")msg ->Yj route msg 24=Word(n2w 0) ->
Ya route(strlit "out")packet ->w2n msg+176<=w2n packet ->w2n packet+96<=w2n stop ->
(forall a,watch a ->w2n a+8<=w2n packet) ->
(forall ls rt,QJ.entry_call route(strlit "account_deployable")YD5(Yh guestFn_account_deployable)ls rt ->seed(set_locals ls(dec_clock route))packet stop) ->
YiLb route msg base ->YpD route bs pl rows n bo arr tx log buf msg fence first ->
(forall a b:state 64 F,Yl b=Yl a ->YpD a bs pl rows n bo arr tx log buf msg fence first ->YpD b bs pl rows n bo arr tx log buf msg fence first) ->registered route ->registered last/\(Yaw route ->Yaw last) /\forall a,watch a ->memory last a=memory route a.
Proof.
intros FrameBridge M Empty Included Links Calls route last packet stop owns registered Origin Visit Run Cut Msg Zero Out Room Span Before Seed Align Bag0 BagFrame Init.
set(P:=fun s:state 64 F=>registered s/\(Yaw route ->Yaw s) /\forall a,watch a ->memory s a=memory route a).
assert(Fr:forall u v,Yl v=Yl u ->P u ->P v).
{ intros u v E(T&L&W);split;[exact(Yf9 u v bs pl rows n bo arr tx log buf ws dir floor packet _ msg fence first owns E T)|].
split;[intro X;exact(Yce u v E(L X))|].
intros a A;exact(eq_trans(f_equal(fun z=>memory z a)E)(W a A)). }
assert(I:P route)by(split;[exact Init|split;[auto|reflexivity]]).
pose proof(path_mapped _ _ _ _ M Visit)as Mr.
assert(At:reached YdI route create_branch route).
{ rewrite(proj2 YqO);eapply reached_child;[eapply reached_child;[apply reached_root|apply seq_left_run]|].
exact(branch_run _ _ _ _ _(Yero route last msg _ Msg Zero Run)). }
assert(Outer:reached QG.entry_call start create_branch route)by(exact(Yn _ _ _ _ _ _ Visit At)).
assert(Use:forall p en mid v,((p=Yh guestFn_account_deployable/\seed en packet stop) \/(p=Yh guestFn_process_create_message/\Ya en(strlit "msg")msg/\bridge en packet stop)) ->
reached create_branch route p en ->evaluate(p,en)=(Some(panSem.Return v),mid) ->lower<=clock mid ->P en ->
(Yaw route ->YiLb en msg base/\YpD en bs pl rows n bo arr tx log buf msg fence first) ->
(p=Yh guestFn_account_deployable ->bridge mid packet stop/\(Yaw route ->YiLb mid msg base/\YpD mid bs pl rows n bo arr tx log buf msg fence first)) /\P mid).
{ intros p en mid v Kind To Ev T(Reg&L&W)Al.
assert(ChildOrigin:wrapper_packet_origin start lower p en msg packet).
{ destruct Origin as(site&ls&ret&V&E&R&C&N&Hp&Path);
exists site,ls,ret;exact(conj V(conj E(conj R(conj C(conj N(conj Hp
(Yn _ _ _ _ _ _ Path(Yn _ _ _ _ _ _ At To)))))))). }
destruct(Calls en mid p v packet stop Kind
ChildOrigin
(Yn _ _ _ _ _ _ Outer To)Ev T Room Span Before Reg)as(Next&R&K).
pose proof(fun X=>Links en mid p v packet stop Kind ChildOrigin
(Yn _ _ _ _ _ _ Outer To)Ev T Room Span Before Reg R(L X) (proj1(Al X))(proj2(Al X)))as Pair.
split;[intro E;split;[exact(Next E)|intro X;exact(proj2(Pair X)E)]|].
split;[exact R|split;[intro X;exact(proj1(Pair X))|]].
intros a A;exact(eq_trans(K a A)(W a A)). }
change(P last).
refine(Yerp route last _ msg packet P Mr Out Msg Zero Run I _ _).
- intros r mid Ev Good Time.
refine(Yern route packet P Fr Mr Out(fun s=>bridge s packet stop/\(Yaw route ->YiLb s msg base/\YpD s bs pl rows n bo arr tx log buf msg fence first))mid r
(fun u v E H=>conj(FrameBridge u v packet stop E(proj1 H))
(fun X=>conj(YiLc u v msg base(f_equal(fun z=>Yj z msg 16)E) (proj1(proj2 H X)))(BagFrame u v E(proj2(proj2 H X)))))Ev Good I _ _ _).
+intros ls rt z v en Enter To Ex T Live;destruct(Use _ en z v(or_introl(conj eq_refl(Seed ls rt Enter)))To Ex ltac:(lia)Live(fun _=>conj Align(BagFrame route en eq_refl Bag0)))as(Next&Pz);split;[exact Pz|split;[apply Next;reflexivity|]].
exact(Ytf _ en z _(strlit "evm_empty")
(YqJ _ _ _ _ _(Yn _ _ _ _ _ _ Outer To)Empty)Ex).
+intros en z v To Ex T Name(Next&Al)Live;exact(proj2(Use _ en z v(or_intror(conj eq_refl(conj(Name msg Msg)Next)))To Ex ltac:(lia)Live Al)).
+intros en z v To Output E Ex((Tables&Catalog) &L&W).
destruct(Yerl en z packet v bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output E Room Tables Catalog Ex)
as(T&C&K);split;[exact(conj T C)|split].
*intro X;exact(Yhxr en z packet v bs tx msg fence first owns _
(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output E Room Tables Ex(L X)).
*intros a A;exact(eq_trans(K a(Before a A))(W a A)).
- intros post To Ex Output((Tables&Catalog) &L&W).
destruct(YeoT post last packet _ bs pl rows n bo arr tx log buf ws dir floor msg fence first owns _
(fun b len R=>or_introl(Included b len R))(or_intror(conj eq_refl eq_refl))ltac:(lia)
(path_mapped _ _ _ _ Mr To)Output Room Tables Catalog Ex)as(T&C&K).
split;[exact(conj T C)|split].
*intro X;exact(Yhxt post last packet _ bs tx msg fence first owns _
(or_intror(conj eq_refl eq_refl))ltac:(lia) (path_mapped _ _ _ _ Mr To)Output Room Tables Ex(L X)).
*intros a A;exact(eq_trans(K a(Before a A))(W a A)).
Qed.

End Creation.
End QIR.

Module Qn7.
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
Import list.
Import pan_commonProps.
Import QaA QZ5 Ql7 QcM QhF Qfn Qar QY QdC QaC Qfy QLM QIR QcW QaR Qaq Qas Qaz QsI.
Open Scope N_scope.

Definition Ym6 {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first:=
exists ws item,
Ytb bs tx msg item/\Ycd s ws bs/\YaC s ws item/\
(forall c k,YZ item c k ->YU log YJ c k) /\
Y7 s bs tx msg fence first
(Ymo ws item bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).

Lemma YiLf {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first(owns:word 64->N->Prop):
YaU s bs tx msg fence first owns ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
sourceBase<=w2n bs ->w2n bs+80<=w2n(YE bs) ->w2n log+YJ<=w2n tx ->
Ybt s log ->storage_before s tx fence ->Yzd s tx log ->
Ym6 s bs pl rows n bo arr tx log buf msg fence first ->
YpD s bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros Tables Sub Base Key Bound Names Cold Journal(ws&item&Loc&Placed&Cache&Gap&Group).
assert(Active:YcV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
{ destruct Tables as(h&o&f&w&Ptr&A&Cap&BT&TF&FM&MF&FH&Bs&Ts&Bl&Tr&Wa& (Ready&Pair) &ND&Bounds).
exists h,o,f,w;do 13(split;[assumption|]).
split;[split;[|exact Pair]|split;[exact ND|intros b k R;exact(Bounds b k(Sub b k R))]].
intros r I;destruct(Ready r I)as(R&Ap);split;[exact R|].
intros b len c k B C;exact(Ap b len c k(Sub b len B)C). }
destruct(Yhxj s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Active Base Bound Names Cold Journal)
as(address&Rows).
pose proof Cache as(top&_&_&_&_&_& (_&Tab) &_&Room&_).
assert(Apart:Yfab ws item bs).
{ pose proof Placed as(lo&hi&_&tab&bound&kinds&live&child&Slot&End&_).
unfold Yj in Tab;rewrite Slot in Tab;injection Tab as Eq;subst tab.
intros b len[(-> & ->)|Seg];unfold YU;[lia|].
destruct(Loc b len Seg)as([Low|High] &_);lia. }
 
exists ws,(YE bs),(fun _ _=>False);split.
- exact(Yej s bs tx msg fence first _ _ Group(fun b len Bad=>False_rect _ Bad)).
- exists item,address,[];refine(conj(conj Placed _)(conj Loc(conj Gap(conj _(conj Rows _))))).
+refine(YO2 s ws item _ bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first Cache Apart _ Group).
intros b len R;specialize(Apart b len R);unfold YU in*;lia.
+intros b len Bad;contradiction.
+intros q Bad;contradiction.
Qed.
End Qn7.

Module QcRt.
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
Import list.
Import pan_commonProps.
Import QaA QbA Qar Qcl QEU Qbs QcW QaR Qas Qcj QE5.
Open Scope N_scope.

 
Lemma YiLg {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first owns extra pl0 rows0 n0 bo0 arr0 buf0:
Ycx bs pl0 rows0 n0 bo0 arr0 tx log buf0 extra s ->
(forall b len,extra b len ->w2n b+len<=w2n msg) ->
YaU s bs tx msg fence first owns ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YLW s msg fence first ->
Y7 s bs tx msg fence first(fun b len=>
YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len \/extra b len).
Proof.
intros((hp0&o&f&H0&_&_&_&_&_&_&B0&T0&_&Old&_) &Ext&Apart)End(hp&old&fresh&warm&H&A&Cap&BT&TF&FM&MF&FH&Bs&Ts&
Bl&Tx&W&Group&ND&Bounds)Sub(h&wm&_&_&_&_&_&_&B&G&_&Floor).
assert(Eq:warm=wm).
{ refine(YuE s hp h msg _ warm wm W B _ _).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(proj1 G r I)). }
subst wm.
 
assert(EO:old=o).
{ refine(YuE s hp hp0 bs _ old o Bl B0 _ _).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_introl I)))))).
- intros r I;exact(proj1(proj1 Old r(in_or_app _ _ _(or_introl I)))). }
assert(EF:fresh=f).
{ refine(YuE s hp hp0 tx _ fresh f Tx T0 _ _).
- intros r I;exact(proj1(proj1 Group r(in_or_app _ _ _(or_introl(in_or_app _ _ _(or_intror I)))))).
- intros r I;exact(proj1(proj1 Old r(in_or_app _ _ _(or_intror I)))). }
subst o f.
apply YBM.
exists hp,old,fresh,warm;do 13(split;[assumption|]).
split;[split;[|exact(proj2 Group)]|split;[exact ND|]].
- intros r I;destruct(proj1 Group r I)as(Ready&Away).
split;[exact Ready|].
intros b len c k[R|X]Seg;[exact(Away b len c k(Sub b len R)Seg)|].
apply in_app_or in I as[L|R];[exact(Apart hp0 old fresh H0 B0 T0 Old r L b len c k X Seg)|].
specialize(Floor r R);specialize(End b len X).
pose proof(proj1(Yda s hp r c k Ready Seg));left;lia.
- intros b len[I|X];[exact(Bounds b len(Sub b len I))|exact(Ext hp H b len X)].
Qed.
End QcRt.

Module QSY.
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
Import HostMemory.
Import QaA QgK QcM QhF Qbn3 Qch Qar Qaw1 Qka Qah QEH Q1P Qan Qbr QaC Q9A QaN QQ Qdv QEU QGJ Qmt Qn1 Qaf QJ QLh Qn7 QcRt QcW Qa7 QN Qaq Qas QG QNy Qaz Qad QE5 QcL.
Open Scope N_scope.
Local Definition warm_cut:=before_mark Ym0 Yd9.
Local Definition warm_calls:=Eval vm_compute in fwd_iter 22(Qdv.callees warm_cut).
Local Definition warm_member f:=List.existsb(fun g=>bool_decide(f=g))warm_calls.
Lemma YiLh:
List.forallb(Qah.entry_ok(strlit "ws")warm_member)(functions guestAst)=true/\
keeps_key(strlit "ws")warm_member warm_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Lemma YiLi {F}(e site:state 64 F):
code e=Yi ->caller_path Ym0 YcS site Yd9 e ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(YfH _ _ _ _ _ Path)as(t&Run&E).
rewrite<-(f_equal snd E:globals t=globals site).
exact(Yap _ _(proj1 YiLh)(warm_cut,e)C(proj2 YiLh)_ t Run).
Qed.

Definition admission_cache {F}(e:state 64 F)bs pl rows n bo arr tx log buf:=
exists world item,w2n YG<=w2n world/\YbU e tx world item/\
Ycd e world bs/\
(forall c k,YZ item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YU log YJ c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) /\
Ycx bs pl rows n bo arr tx log buf(YnP world item)e.

Lemma YiLj {F}(start site e:state 64 F)lower bs pl rows n bo arr tx log buf msg fence first owns pl0 rows0 n0 bo0 arr0 buf0:
mapped start ->Y4v start site e lower ->w2n YG<=w2n bs ->
YaU site bs tx msg fence first owns ->
(forall b len,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b len ->owns b len) ->
YLW site msg fence first ->
admission_cache e bs pl0 rows0 n0 bo0 arr0 tx log buf0 ->
Ym6 site bs pl rows n bo arr tx log buf msg fence first.
Proof.
intros M(pre&mid&Root&Fresh&ToE&Path&Time&Heap&Fr&Keep)Base Tables Sub Warm
(world&item&Low&Cache&Place&Gap&Layout).
assert(R:reached QG.entry_call start(Yde false)mid).
{ rewrite Yh9W in Root;eapply reached_child;[exact Root|apply seq_right_run;exact Fresh]. }
pose proof(YP _ _(YP _ _(proj1 M)_ _ R)_ _(cut_path_reaches _ _ _ _ _ ToE))as Code.
assert(First:first_before YeB Ym0(Yde false)=Some Yd9)
by(vm_compute;reflexivity).
destruct(Ywy YeB Ym0 _ _ _ _ _ Path First)as(other&Head&Tail).
pose proof(YYB _ _ _ _ _ _ Head ToE)as ->.
destruct Fr as((h&t&H&T&Growth) &_&Dom&Byte&Globals).
pose proof Tables as(top&_&_&_&Ptr&Al&Cap&_&TF&FM&_&_&_&Ts&_).
unfold Yo in T;rewrite Ptr in T;injection T as<-.
pose proof(Globals(strlit "ts")(or_introl eq_refl))as Gt.
specialize(Heap tx ltac:(now rewrite<-Gt)h H).
assert(Before:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
pose proof(YkU e tx world item Before Cache)as Fit.
specialize Keep with(h:=h).
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n h ->memory site a=memory e a).
{ intros a L U;exact(Keep a H ltac:(lia)U). }
exists world,item;split;[|split;[|split;[|split]]].
- intros c k S;pose proof(Fit c k(or_intror S))as(_&_&B).
split;[exact(proj1(Gap c k S))|split;right;lia].
- apply(placed_cache_frame e site tx world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- exists top;refine(conj Ptr(conj Al(conj Cap(conj Before _)))).
refine(Yis e site tx top world item Cache ltac:(lia) (YiLi e site Code Tail)Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_&_&B).
apply(Keep a H);unfold YB in Cell;[|lia].
destruct Seg as[(-> &_)|S];[lia|].
destruct Cache as(_&_&_&Room&Ready).
pose proof(YtL _ _ _ Ready _ _ S);lia.
- intros c k S;exact(proj1(proj2(Gap c k S))).
- refine(YiLg site bs pl rows n bo arr tx log buf msg fence first owns(YnP world item)pl0 rows0 n0 bo0 arr0 buf0
_ _ Tables Sub Warm).
+refine(YZA e site bs pl0 rows0 n0 bo0 arr0 tx log buf0 _ h top Layout _ H Ptr(proj1 Growth)Dom Byte Old).
exact(Yd4p e site bs pl0 rows0 n0 bo0 arr0 tx log _ h top(proj1 Layout)H Ptr Al Growth
(Globals _(or_intror(or_introl eq_refl)))Gt Dom Byte Old).
+intros b len S;pose proof(Fit b len S)as(_&_&B);lia.
Qed.
End QSY.

Module QcRu.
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
Import HostMemory.
Import SourceSemantics.
Import QcM QhF QY Qan QaC QEU Qbs QSY Qaq Qas Qaz Qad QcL.
Open Scope N_scope.

 
Lemma reserve_high_cache {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item regions:
w2n YG<=w2n world ->YbU s tx world item ->
Ycd s world bs ->
(forall c k,YZ item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YU log YJ c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
Ycx bs pl rows n bo arr tx log buf regions s ->
(forall c k,YZ item c k ->w2n(YE bs)+64<=w2n c ->regions c k) ->
admission_cache s bs pl rows n bo arr tx log buf.
Proof.
intros Low Cache Placed Gap(Active&_&Apart)High.
exists world,item;refine(conj Low(conj Cache(conj Placed(conj Gap(conj Active _))))).
pose proof(YkU s tx world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
split.
- intros h H b len Region;destruct(Fit _ _ Region)as(L&Size&End).
destruct Active as(top&_&_&Ptr&_&_&_&Bound&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-;lia.
- intros h old fresh H Bl Tx Group r I b len c k Region Sg.
destruct(Fit _ _ Region)as(L&_).
assert(Below:w2n b+len<=w2n bs \/regions b len).
{ destruct Region as[(-> & ->)|Seg].
- destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Placed as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->;left;lia.
- destruct(proj1(Gap _ _ Seg))as[Early|Late];[now left|right;exact(High _ _ Seg Late)]. }
destruct Below as[Early|Late];[|exact(Apart h old fresh H Bl Tx Group r I b len c k Late Sg)].
destruct(proj1 Group r I)as(_&Away).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)c k).
{ apply Away;[left;unfold Ybq;right;right;right;right;right;auto|exact Sg]. }
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
Qed.
End QcRu.

Module QcRv.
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
Import HostMemory.
Import SourceSemantics.
Import QcM QhF QY Qan QaC QEU Qbs QSY Qaq Qas Qaz Qad QcL QcRu Qol Qmt.
Open Scope N_scope.

 
Definition YiLk(bs world:word 64)item(base:word 64->N->Prop)b len:=
base b len \/ (b=world/\len=w2n bs-w2n world) \/
(YZ item b len/\w2n(YE bs)+64<=w2n b).

Lemma YiLl {F}(s:state 64 F)bs pl rows n bo arr tx log buf world item base:
YbU s tx world item ->Ycd s world bs ->
Ycx bs pl rows n bo arr tx log buf(YnP world item)s ->
Ycx bs pl rows n bo arr tx log buf base s ->
Ycx bs pl rows n bo arr tx log buf(YiLk bs world item base)s.
Proof.
intros(_& (_&Slot) &_&Room&_) (_&_&_&tab&_&_&_&_&Eq&Bound&_)
(_&Ext&Apart) (Active&Size&Sep).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split;[exact Active|split].
- intros h H b len[B|[(-> & ->)|(Seg&_)]];[exact(Size h H b len B)| |exact(Ext h H b len(or_intror Seg))].
destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min&_).
destruct Active as(top&_&_&Ptr&_&_&Start&End&_).
unfold Yo in H;rewrite Ptr in H;injection H as<-;lia.
- intros h old fresh H Bl Tx Group r I b len c k[B|[(-> & ->)|(Seg&_)]]Sg.
+exact(Sep h old fresh H Bl Tx Group r I b len c k B Sg).
+destruct(Ext h H world 40(or_introl(conj eq_refl eq_refl)))as(Min&_).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)c k).
{ apply(proj2(proj1 Group r I));[left;unfold Ybq;right;right;right;right;right;auto|exact Sg]. }
unfold YU in*;change(w2n(n2w 88:word 64))with 88 in Prefix;lia.
+exact(Apart h old fresh H Bl Tx Group r I b len c k(or_intror Seg)Sg).
Qed.

Lemma admission_region_cache {F}(s t:state 64 F)bs pl rows n bo arr tx log buf world item base:
w2n YG<=w2n world ->w2n bs<=w2n log ->
YbU s tx world item ->Ycd s world bs ->
(forall c k,YZ item c k ->
(w2n c+k<=w2n bs \/w2n(YE bs)+64<=w2n c) /\YU log YJ c k/\(w2n c+k<=w2n bs \/w2n arr+128<=w2n c)) ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
memaddrs t=memaddrs s ->be t=be s ->
Ycx bs pl rows n bo arr tx log buf(YiLk bs world item base)t ->
(forall b len a,YiLk bs world item base b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory t a=memory s a) ->
admission_cache t bs pl rows n bo arr tx log buf.
Proof.
intros Low Log Cache Placed Gap Name Dom Byte Layout Keep.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Placed as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n bs ->memory t a=memory s a).
{ intros a L U;apply(Keep world(w2n bs-w2n world)a);[right;left;auto|unfold YB;lia|lia]. }
refine(reserve_high_cache t bs pl rows n bo arr tx log buf world item _ Low _ _ Gap Layout _).
- refine(Yis s t tx tx world item Cache(N.le_refl _)Name Dom Byte _).
intros b len a[(-> & ->)|Seg]Cell.
+apply Older;unfold YB in Cell;lia.
+destruct(Gap b len Seg)as([Early|Late] &Sep&_).
*pose proof(YtL _ _ _ Ready _ _ Seg).
apply Older;unfold YB in Cell;lia.
*apply(Keep b len a);[right;right;auto|exact Cell|unfold YU in Sep;unfold YB in Cell;lia].
- exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
intros a L U;apply Older;lia.
- intros;right;right;auto.
Qed.
End QcRv.

Module QcRw.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import QcM Qbn3 QbV Qez QT Qah QU Q1P Qan QdE QQ QcB Qdv QEU Q76 Q6x QTt QEY Qai Qmt Qaf QJ Qcd Qag QSY QcRv Qaa QN QG Qaz.
Open Scope N_scope.
Definition located_cache {F}(start s:state 64 F)bs pl rows n bo arr tx log buf:=
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Ya9 start world) /\
admission_cache s bs pl rows n bo arr tx log buf.

Lemma located_cache_data {F}(start s t:state 64 F)bs pl rows n bo arr tx log buf c dir floor:
mapped s ->Yy t=Yy s ->memaddrs t=memaddrs s ->be t=be s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros M Data Dom Byte Scan(Work&world&item&Low&Cache&Place&Gap&Lc).
pose proof(f_equal fst Data:memory t=memory s)as Mem.
pose proof(f_equal snd Data:globals t=globals s)as Gl.
split;[now rewrite Gl|].
exists world,item;refine(conj Low(conj _(conj _(conj Gap _)))).
- refine(Yis s t tx tx world item Cache(N.le_refl _)_ Dom Byte _).
+now rewrite Gl.
+intros;now rewrite Mem.
- apply(placed_cache_frame s t tx world bs item Cache Place);intros;now rewrite Mem.
- exact(proj1(ordinary_lookup_data s t bs pl rows n bo arr tx log buf _ c dir floor M Data Dom Byte Lc Scan)).
Qed.

Local Definition read_cut:=Yh guestFn_get_account.
Local Definition read_calls:=Eval vm_compute in fwd_iter 22(Qdv.callees read_cut).
Local Definition read_member f:=List.existsb(fun g=>bool_decide(f=g))read_calls.
Lemma YiLm:
List.forallb(Qah.entry_ok(strlit "ws")read_member)(functions guestAst)=true/\
keeps_key(strlit "ws")read_member read_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Theorem account_located_cache input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key nib value(base:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out read_cut s ->
FLOOKUP(globals s)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n log ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
(forall b len,base b len ->w2n bs<=w2n b) ->
query_owned base key ->Ya s(strlit "addr")key ->
Ycx bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
evaluate(read_cut,s)=(Some(panSem.Return value),t) ->lower<=clock t ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Out Here Nib NB SB Floor Log Cell Buf Code High Q Name Layout Scan Run Time
(Work&world&item&Low&Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_&_&w&K&Bound).
pose proof Nib as AtNib.
rewrite(Ylf input ctxt s0 k out s _ D Out Here)in Nib.
change(FLOOKUP(globals(YcC start))YaH=Some(ValWord nib))in Nib.
rewrite K in Nib;injection Nib as<-.
set(regions:=YiLk bs world item base).
assert(Cover:forall b len,regions b len ->w2n w+64<=w2n b/\w2n YG<=w2n b).
{ pose proof Cache as(_&_&_&Room&Ready).
intros b len[B|[(-> &_)|(Seg&_)]];[specialize(High b len B);lia|lia|].
pose proof(YtL _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)]. }
pose proof(Yn _ _ _ _ _ _ Out Here)as At.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as Cs.
pose proof(Yap _ _(proj1 YiLm)(read_cut,s)Cs(proj2 YiLm)_ t Run)as Gl.
destruct(ordinary_account_return input ctxt s0 k s t lower bs pl rows n bo arr tx log buf c dir floor regions w key value
D At AtNib NB SB ltac:(lia)ltac:(lia)Cover Cell Buf Code U P
(YiLl s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
Scan Query Name Run Time)as(Lt&_&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[rewrite Gl;exact Work|].
exact(admission_region_cache s t bs pl rows n bo arr tx log buf world item base Low Log Cache Place Gap Gl Dom Byte Lt
(fun b len a R W _=>Keep b len a R W)).
Qed.
End QcRw.

Module Q3z.
Import QhF Qan QhQ.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QcJA QcH9 Qka QRY Qau QEH Qjd QcEU Qaj QaM QaN QQ Q46 QcEV QXf Qab Qai Qn1 Qc1 QJ Qaa QN QG QNy QcU Qad Qam Qbi Qu2 Qct QcJV QcRw QSY QcM Qol QcL Qmt Qcd QaC Qag Qb1 Qar Qaz QY QQK QEU Qaq Qas Qbh.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.




Theorem fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,Ya9 start world/\
YbU m tx world item/\Ycd m world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
Ycx bs pl rows n bo arr tx log buf(YnP world item)m) ->
caller_path(Yfe "price")YfP p(Yde false)m ->
caller_path YeB Yd9 e YfP p ->
lower<=clock p ->Yaw p ->
forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Index Source Head Tail Time Live tx' log' buf' J' B' Group'.
destruct(Source tx' log' buf' J' B' Group')
as(world&item&Work&Cache&Place&GapC&Layout).
destruct Index as(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap).
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y2V start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUO start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im&FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.

rewrite J' in Journal;injection Journal as<-;rewrite B' in Name;injection Name as<-.
pose proof Group' as(_&_&_&_&_&_&_&_&_&T' &_).
pose proof Group as(h&_&_&H&_&_&_&TxFit&_&T&_).
rewrite T' in T;injection T as<-.
destruct Catalog as((_&_&Pl&_) &_&_&hcat&tabcat&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).

destruct(ordinary_admission_route_layout input ctxt s0 k m p lower D U P At ltac:(lia)Head)as(alloc&key&ToAlloc&Hp&Sender&Transfer).
destruct(ordinary_sender_allocation_layout start first m alloc lower bs pl rows n bo arr cells tx' log' buf' c dir floor
M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G&C&Words&Move).

pose proof Work as(Sponge&_& (digits&HpD&Dig) &_).
assert(Digits:YhA start world).
{ intros w Hw;unfold Yo in HpD,Hw;rewrite HpD in Hw;injection Hw as<-;exact Dig. }
destruct(Yhxd input ctxt s0 k pre m p lower world D U P Root Fresh Time Head Sponge Digits)
as(Gl&Keep).
specialize(Keep alloc key ToAlloc Hp).
pose proof G as(h0&_&_&H0&_&_&_&TxKey&_).
unfold Yo in H0;rewrite Hp in H0;injection H0 as<-.
pose proof(cut_path_reaches _ _ _ _ _ Head)as A.
pose proof(YbD _ _ _ _ A)as Dom.
pose proof(reached_byte_order _ _ _ _ A)as Byte.
assert(Older:forall a,w2n world<=w2n a ->w2n a+8<=w2n tx' ->
(w2n a<w2n bo+88 \/w2n arr<=w2n a) ->memory p a=memory m a).
{ intros a L U0 Away;rewrite Keep by lia;exact(Words h a H Away ltac:(lia)). }
pose proof Cache as(Bind& (_&Slot) &_&Room&Ready).
pose proof Place as(loCache&hiCache&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
- intros w W;rewrite Gl,Bind in W;injection W as<-;exact Work.
- exists world,item;split;[exact Sponge|split;[|split;[|split]]].
+refine(Yis m p tx' tx' world item Cache(N.le_refl _)Gl Dom Byte _).
pose proof(YkU m tx' world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Sponge)Cache)as Fit.
intros b len x S W;pose proof(Fit b len S)as(_&_&Top).
destruct S as[(-> & ->)|Seg];unfold YB in W.
*apply Older;lia.
*pose proof(YtL _ _ _ Ready _ _ Seg).
pose proof(proj1(proj2(proj2(GapC b len Seg))));apply Older;lia.
+exists loCache,hiCache;split;[exact Min|].
apply(Yrg m p world bs loCache hiCache(Yx item)Forest Eq Room).
intros x L U0;apply Older;lia.
+intros b len Seg;destruct(GapC b len Seg)as(L&J&_&Sides);exact(conj L(conj J Sides)).
+destruct(Transfer bs pl rows n bo arr tx' log' buf' c dir floor _ ltac:(lia)ltac:(lia)
(Move _ Layout)C)as(_&_& (Active&Size&Apart) &_).
split;[exact Active|split].
*intros top Ptr0 b len R;exact(Size top Ptr0 b len(or_introl R)).
*intros top old fresh Htop Bl Tr Gr q I b len x k0 R;exact(Apart top old fresh Htop Bl Tr Gr q I b len x k0(or_introl R)).
Qed.
End Q3z.

Module Qwh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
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
Import lemmas.
Import alignment.
Import QcH9 QcM QhF Qbn3 Qbd Qka Qah Qau Q1P Qan QIk Qcl Qaj QaM QaC QQ Qdv Qbb Qai Qaf Qc1 QJ Qcd Q3z QN Qaq Qas QG Qaz QdS QjY Qad QaW Qcj Qae QcL.
Open Scope N_scope.

Local Definition fresh_calls:=Eval vm_compute in fwd_iter 12(Qdv.callees Qc1.fresh_tx_call).
Local Definition fresh_member f:=List.existsb(fun g=>bool_decide(f=g))fresh_calls.
Lemma YiLn:
List.forallb(Qah.entry_ok(strlit "ws")fresh_member)(functions guestAst)=true/\
keeps_key(strlit "ws")fresh_member Qc1.fresh_tx_call=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Definition prior_cache(start pre:state 64 HostMemory.HostMemory) (bs bo arr log:word 64) :=
exists hp world item old,Yo pre hp/\Ya9 start world/\
YbU pre hp world item/\Ycd pre world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
List.Forall2(YaR pre bs)(block_rows++[YaF])old/\
YdP pre hp(YnP world item)old.




Import QEU Qar Qb1.
Lemma prior_cache_allocate(start pre m:state 64 HostMemory.HostMemory)lower bs pl rows n bo arr tx log buf:
mapped start ->base_addr start=n2w sourceBase ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Qc1.fresh_tx_call pre ->
lower<=clock pre ->evaluate(Qc1.fresh_tx_call,pre)=(None,m) ->
prior_cache start pre bs bo arr log ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
exists world item,Ya9 start world/\
YbU m tx world item/\Ycd m world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b) /\(w2n b+len<=w2n bs \/w2n arr+128<=w2n b)) /\
Ycx bs pl rows n bo arr tx log buf(YnP world item)m.

Proof.
intros M Base U P At Time Fresh Seed Active.
destruct Seed
as(hp&world&item&old&H&Work&Cache&Place&Gap&Bl&Group).
destruct(YtI start pre m lower M Base At U P Time Fresh)as(tx0&Ptr&T& (_&Dom&Byte&Words)).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Active as(_&_&_&_&_&_&Bt&_&_&T0&_).
rewrite T in T0;injection T0 as<-.
destruct(YNr start pre m M Base At Fresh)as(addr&stop&Lo&Next&T1&Q&Al&Span&Tables).
rewrite T in T1;injection T1 as<-.
pose proof Work as(Low&_).
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low).
pose proof(YkU pre hp world item Min Cache)as Fit.
pose proof(Yap _ _(proj1 YiLn)(Qc1.fresh_tx_call,pre)
(YP _ _(proj1 M)_ _ At)(proj2 YiLn)_ m Fresh)as Gl.
exists world,item;split;[exact Work|split;[|split;[|split;[exact Gap|]]]].
- refine(Yis pre m hp hp world item Cache(N.le_refl _)Gl Dom Byte _).
intros b len x S W;destruct(Fit _ _ S)as(L&_&Top);unfold YB in W;apply Words;lia.
- apply(placed_cache_frame pre m hp world bs item Cache Place);intros;apply Words;unfold sourceBase in Min;lia.
- split;[exact Active|split].
+intros h Hh b len R;destruct(Fit _ _ R)as(L&Size&Top).
unfold Yo in Hh;rewrite Q in Hh;injection Hh as<-;lia.
+intros h os fs Hh O F0 Gr.
assert(B0:88<=w2n bs).
{ destruct Active as(top&_&_&_&_&_&_&_&_&_&_&_&_&_&Bounds).
exact(proj1(Bounds bs 80(or_introl(or_introl(conj eq_refl eq_refl))))). }
pose proof(YczQ pre m bs hp old B0 Bt Dom Words Bl)as Bm.
pose proof(Fit world 40(or_introl(conj eq_refl eq_refl)))as(_&_&Wtop).
destruct(YcnB m hp stop tx_rows(Yab hp(n2w 72))ltac:(lia)tx_row_compatible Tables)
as(fresh&Slots&Layout).
pose proof(YczK pre m hp stop _ old fresh Group
(fun b len R=>proj2(proj2(Fit b len R)))ltac:(lia)ltac:(lia)Dom Byte Words Layout)as All.
assert(Eo:os=old).
{ refine(YuE m h stop bs _ os old O Bm _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_introl I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_introl I)))). }
assert(Ef:fs=fresh).
{ refine(YuE m h stop hp _ fs fresh F0 Slots _ _).
- intros r I;exact(proj1(proj1 Gr r(in_or_app _ _ _(or_intror I)))).
- intros r I;exact(proj1(proj1 All r(in_or_app _ _ _(or_intror I)))). }
subst os fs;intros r I b len x k0 R;exact(proj2(proj1 All r I)b len x k0(or_introl R)).
Qed.
End Qwh.

Module QeW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QcH9 QcM QhF Qbd Qka QY Qnl Qau Qan Qaj QaM QQ Qtf Qbb Qrr Qai Qbs Qcd Qwh QN Qaq Qas QG Qad QcJH QcL QoG.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Definition YdV(start pre:state 64 HostMemory.HostMemory) (bs arr:word 64):=
exists hp world item,Yo pre hp/\Ya9 start world/\
YbU pre hp world item/\Ycd pre world bs/\
forall b len,YZ item b len ->
w2n b+len<=w2n bs \/ (w2n arr+128<=w2n b/\
Yui pre bs(fun old=>forall r,List.In r old ->
forall c k,YZ r c k ->YU b len c k)).

Definition YiLo(start e:state 64 HostMemory.HostMemory)lower:=
forall pre m first bs pl rows n bo arr ws cells,
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
YdV start pre bs arr.

Import QT QbV Qcc Q2h QJ.

 
Lemma catalog_entry_prior input ctxt s0 k init p pre bs bo arr pl rows n cell log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas init ->reached Yas init p pre ->
YbP pre bo arr pl rows n bs cell ->
FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
YdV start pre bs arr ->prior_cache start pre bs bo arr log.
Proof.
intros D start Init To Cat J(hp&world&item&H&Work&Cache&Place&Gap).
destruct Cat as((B&_) & (idx&Journal) &Indexed&top&directory&parts&records&zones&keybuf&floor&_&_&_&_&_&Code&_).
destruct Journal as(_&key&log0&_&_&_&K&J0&_&_&Before&End&After&_).
rewrite J in J0;injection J0 as<-.
destruct Indexed as(hp0&log0&buf&old&r0&H0&J0&_&_&_&_&Bl&Group&_).
unfold Yo in H0;rewrite H in H0;injection H0 as<-.
pose proof(Yva input ctxt s0 k init _ pre bs key D Init To B K)as Order.
exists hp,world,item,old;refine(conj H(conj Work(conj Cache(conj Place(conj _(conj Bl _)))))).
- intros b len Seg;destruct(Gap b len Seg)as[Low|[High _]];unfold YU;lia.
- split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(Ready&Away);split;[exact Ready|].
intros b len c size Region Sg.
pose proof Work as(Low&_).
pose proof(YkU pre hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache b len Region)as(L&_).
assert(Prefix:YU(n2w 88)(w2n bs+80-88)c size).
{ apply Away;[unfold YC2,Ybq;right;right;right;right;right;auto|exact Sg]. }
unfold YU in Prefix|-*;change(w2n(n2w 88:word 64))with 88 in Prefix.
destruct Region as[(-> & ->)|Seg].
+destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->;lia.
+destruct(Gap b len Seg)as[Early|[_ Late]];[lia|exact(Late hp old Bl(fun q InQ=>proj1(proj1 Group q InQ))r I c size Sg)].
Qed.

Theorem YiLp input ctxt s0 k sys lower bs bo arr pl rows n cell log:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YbP sys bo arr pl rows n bs cell ->
FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) ->
YdV start sys bs arr ->prior_cache start sys bs bo arr log.
Proof.
intros D start U P At Time Cat J Cache.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
destruct(YR0 _ _ start sys lower system_after_record M(Yae _ _ _ D)U P At Time)
as(other&init&Bo&Init&Ptr0&To).
exact(catalog_entry_prior input ctxt s0 k init _ sys bs bo arr pl rows n cell log D Init To Cat J Cache).
Qed.
End QeW.

Module QtY.
Import Base Classical.
Import words.
Import finite_map alist.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import asm.
Import Ast.
Import Parameters.
Import QuB QcM Qol QY QT Qah QU Qcc Qan Qvb QmK Qre QQ Qai Qaf Qc1 QJ Qwh QeW QN Qas QG QdS QjY Qad Qay.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Local Abbreviation sysbody:=(Yh guestFn_process_unchecked_system_transaction).

Import HostMemory.

Lemma YiLq(start s t:state 64 HostMemory.HostMemory)bs pl rows n bo arr c hp top:
YbP s bo arr pl rows n bs c ->w2n bs<=w2n arr ->
Yo s hp ->Yo t top ->w2n hp<=w2n top ->memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
Y6H s t hp bs ->YdV start s bs arr ->YdV start t bs arr.
Proof.
intros Cat Before H T Grow Dom Byte Name Keep(h&world&item&Ptr&Work&Cache&Place&Gap).
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
pose proof Work as(Low&_).
pose proof(YkU s hp world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists top,world,item;refine(conj T(conj Work(conj _(conj _ _)))).
- refine(Yis s t hp top world item Cache Grow Name Dom Byte _).
intros b len a Reg[L R];specialize(Fit b len Reg).
apply Keep;[lia|lia|].
destruct Reg as[(-> & ->)|Seg];[left;lia|destruct(Gap b len Seg)as[Early|[Late _]];lia].
- exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
specialize(Fit world 40(or_introl(conj eq_refl eq_refl))).
pose proof Cat as(_&_& (h&log&buf&items&r&H0&_&_&_&_&_&_&_&_&Bounds&_) &_).
unfold Yo in H0;rewrite H in H0;injection H0 as<-.
pose proof(Bounds bs 80(or_introl(conj eq_refl eq_refl))).
intros a L R;apply Keep;lia.
- intros b len Seg;destruct(Gap b len Seg)as[Early|[Late Sep]];[now left|right;split;[exact Late|]].
exact(Yexq s t bs pl rows n bo arr c hp _ Cat H Dom Byte Keep Sep).
Qed.

Theorem YiLr(start s t:state 64 HostMemory.HostMemory)bo arr pl rows n bs cell:
mapped s ->evaluate(YsW,s)=(None,t) ->
YbP s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->YdV start s bs arr ->YdV start t bs arr.
Proof.
intros M Run C Before Sep.
pose proof C as((Bs&_)&(idx&Journal)&_&hp&directory&parts&records&zones&keybuf&floor&
Dir&_&_&_&_&_&Block&_).
pose proof(proj1 Dir)as H.
destruct(proj1 Block)as(b&len&R&Lo&Hi).
pose proof(proj1(proj2(proj2(proj2 Dir)))b len R)as(_&_&Top).
assert(Fit:w2n bs+80<dimword 64)by(pose proof(w2n_lt hp);lia).
destruct Journal as(h&key&log&owner&tab&_&_&_&_&_&_&_&_&Out&_).
destruct Out as(_&_& (q&Alloc&Range) &_).
unfold Yo in H;rewrite H in Alloc;injection Alloc as<-.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&v&last&Args&Look&Body&_& ->).
change(Some[ValWord(n2w 1)]=Some vs)in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "track_ancestor_access")=Some([(strlit "offset",One)],(Yh guestFn_track_ancestor_access,One)))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 M),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Offset:Ya en(strlit "offset")(n2w 1)).
{ unfold en,Ya;cbn[set_locals locals list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity. }
assert(AtBs:FLOOKUP(globals en)(strlit "bs")=Some(ValWord bs))by(exact Bs).
assert(Effects:forall a,w2n a<w2n bs+56 \/w2n bs+72<=w2n a ->
globals last=globals s/\memory last a=memory s a)
by(intros a Safe;exact(YWW en last bs(n2w 1)a v AtBs Offset Fit Safe Body)).
refine(YiLq start s(set_locals(locals s)last)bs pl rows n bo arr cell hp hp C Before H _(N.le_refl _)Dom Byte _ _ Sep).
- unfold Yo;cbn[set_locals globals];rewrite(proj1(Effects bs ltac:(lia)));exact H.
- cbn[set_locals globals];now rewrite(proj1(Effects bs ltac:(lia))).
- intros a Lower Upper Safe;exact(proj2(Effects a Safe)).
Qed.

Theorem YiLs(start s t:state 64 HostMemory.HostMemory)lower bo arr pl rows n bs cell:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->
YC QG.entry_call start lower ->lower<=clock s ->
reached QG.entry_call start Qc1.fresh_tx_call s ->
evaluate(Qc1.fresh_tx_call,s)=(None,t) ->
YbP s bo arr pl rows n bs cell ->w2n bs<=w2n arr ->
YdV start s bs arr ->YdV start t bs arr.
Proof.
intros M B U P Time At Run C Before Cache.
destruct(YtI start s t lower M B At U P Time Run)as(h&H&Tx&_&Dom&Byte&Older).
destruct(YNr start s t M B At Run)as(owner&stop&_&_&T&Ptr&_&Cap&_).
rewrite Tx in T;injection T as<-.
refine(YiLq start s t bs pl rows n bo arr cell h stop C Before H Ptr ltac:(lia)Dom Byte _ _ Cache).
- exact(Yap _ _(proj1 YiLn)(Qc1.fresh_tx_call,s)
(YP _ _(proj1 M)_ _ At)(proj2 YiLn)_ t Run).
- intros a L E _;exact(Older a L E).
Qed.
End QtY.

Module QcRx.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK Q8e QAI QbM QlN QaAE Qgr QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qnw QSK QzW QeP Qbd QM8 QiM Qoh Qbb QeI Q1c QaI Qfv QgL QajE Qbz.

Import Qb1 Qcl Qbs Qcj Qee QlF QQS Qan Qg6 Qcc.

Import Qct QPn QgE QgG Qaz.
Lemma YiLt {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:
YaZ s bs pl rows n bo arr tx log builder ->Yo s hp ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->
List.In spec(if blk then block_rows++[YaF]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->
YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a) ->
Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybl s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh&Apart).
pose proof(YaQ s hp q Fresh)as Ready.
assert(E:item=q)by(apply(Ya7 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell| | |]];
unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(Yqr t hp stop q Grow);apply(Yep s t hp q R Dom Byte).
assert(O:Ydi(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg[L End];pose proof Ready as(Base&W&Str&Contents).
destruct(YcA s hp _ _ _ _ Contents Base Str b len Seg)as(Low&Len&Roof).
pose proof(Apart _ _ _ _(active_key_region bs pl rows n bo arr tx log builder)Seg)as Outside.
specialize(Apart _ _ _ _ O Seg);unfold YU in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YU in Outside;apply Keep;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma YiLu {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
YaZ s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->
(exists hp stop,Yo s hp/\Yo t stop/\w2n hp<=w2n stop) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->memory t a=memory s a) ->
Yaw s ->Yaw t.
Proof.
intros Group BoLo ArrLo(hp&stop&H&P&Le)Dom Byte GB GT Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as<-;rewrite Tg in U;injection U as<-.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(YhD s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybl s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(YiLt s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H BoLo ArrLo I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YiLt s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H BoLo ArrLo Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End QcRx.

Module QcRy.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import Qje QdV QauA Qhv QbR Qh5 Qs7.

Import QPn QgE Qmt Qa5.

Import QGJ QgG Qau3 QnS Qu3 QavB Q0d QLu Qbc Qu0 QEY.
Import panLang.
Import QT Qeb Qno Qb2.
Local Abbreviation body:=(Yh guestFn_get_code).


Import Q2d QcQF Qgd QcRx Qb2v Qct.
Section Code.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation layout:= (Ycx bs pl rows n bo arr tx log buf extra(F:=F)).
Local Abbreviation addr:=(YE bs).
Lemma YiLv(s t:state 64 F):
mapped s ->layout s ->extra addr 64 ->w2n addr+64<=w2n tx ->
Ya s(strlit "k")addr ->evaluate(YdX 40 "k",s)=(None,t) ->
Yaw s ->Yaw t.
Proof.
intros M Layout Own Bound Addr Run Links.
pose proof Layout as((hp&old&fresh&Ptr&A&Limit&BsEnd&TxEnd&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 40 52 56 8).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybl s tx tx_rows fresh row Tr Member)as(pre&item&post&Cut& (Slot&_)).
destruct(Yk9 s t 40 "k" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(en&fin&rv&T&K&V&Entry&Body&Exit).
assert(Le:layout en)by(change(layout(Yl en));rewrite Entry;exact Layout).
assert(Se:Yj en tx(record_offset row)=Word(Yx item))
by(change(Yj(Yl en)tx(record_offset row)=Word(Yx item));rewrite Entry;exact(proj2 Slot)).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n addr+record_key_size row<=dimword 64).
{ change(w2n addr+52<=dimword 64);pose proof(w2n_lt tx);lia. }
assert(Query:forall a,Ycy addr(record_key_size row)a ->exists b len,extra b len/\YB b len a).
{ intros a(j&J& ->);change(j<52)in J;exists addr,64;split;[exact Own|].
unfold YB;rewrite(Yns addr 52 j ltac:(pose proof(w2n_lt tx);lia)J).
assert(Al:aligned 3 addr)by(apply aligned_align);apply aligned_w2n in Al;change(w2n addr mod 8=0)in Al.
pose proof(N.div_mod(w2n addr)8 ltac:(discriminate));lia. }

apply(Yce fin t Exit).
exact(YeoK bs pl rows n bo arr tx log buf extra en fin false row(Yx item)addr(n2w 1)rv
Le(Yce s en Entry Links)ltac:(intro E;discriminate E)Member Se Me T K V Fit Query Body).
Qed.

Theorem YiLw(s t:state 64 F)rv:
mapped s ->layout s ->extra addr 64 ->FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord addr) ->
w2n bs+80<=w2n addr ->w2n addr+64<=w2n tx ->evaluate(body,s)=(Some(panSem.Return rv),t) ->

Yaw s ->Yaw t.
Proof.
intros M Layout Own Key Low Bound Run Links.
destruct(YeDU s t addr rv M Key ltac:(pose proof(w2n_lt tx);lia)Run)
as[(Data&Dom&Byte)|(u&mid&At&K&Gl&Dom&Byte&Around&Mark&Final&Df&Bf)].
- exact(YG3 s t Data Dom Byte Links).
- pose proof(Yemk s u bs pl rows n bo arr tx log buf extra Layout Low Bound Gl Dom Byte Around)as Lu.
apply(YG3 mid t Final Df Bf).
apply(YiLv u mid(path_mapped _ _ _ _ M At)Lu Own Bound K Mark).
pose proof Layout as((h&_&_&H&_) &_).
assert(Hu:Yo u h)by(unfold Yo;now rewrite Gl).
refine(YiLu s u bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low Bound
(ex_intro _ h(ex_intro _ h(conj H(conj Hu(N.le_refl _)))))Dom Byte _ _(fun h0 x _ _ _=>Around x)Links);now rewrite Gl.
Qed.
End Code.
Import QQK Q28 Qrr QbV Qa9 Qca.
Theorem YiLx input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor sender:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)sender in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body s ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Ycx bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

Yaw s ->Yaw t.
Proof.
intros regions D start Out Site Cell Buf Early End Layout Scan Run Links.
destruct(Yo0 input ctxt s0 k out body s D Out Site)as(block&Name&Key).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in Name;injection Name as<-.
pose proof(Yva input ctxt s0 k out body s _ _ D Out Site Bs Key)as Ord.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
refine(YiLw bs pl rows n bo arr tx log buf regions s t rv
(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))Layout _ Key ltac:(lia)ltac:(lia)Run Links).
left;split;[apply active_key_region|lia].
Qed.
End QcRy.

Module QcRz.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP.
Local Abbreviation mark:=(Yfe "sender").
Import Q66 Q67 QJQ QiK QpN Qd6 Qou Qb2Y QuC Q1P QcQ Qbk Qkd QaT QrW Qa9 Qrr Qah QbV Qanu QAx.
Local Abbreviation body:=(YrA).
Local Definition names:=[strlit "heap_ptr";strlit "bs";strlit "ts";strlit "bal_accounts";Yag false].
Local Example keep_names:Yega YenW names body=true.
Proof. vm_compute;reflexivity. Qed.


Import QcQD Qct.
Theorem YiLy input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor extra:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out body s ->
w2n bs<=floor ->Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(body,s)=(Some(panSem.Return rv),t) ->

Yaw s ->Yaw t.
Proof.
intros D start Out Site Floor Layout Scan Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
pose proof(path_mapped _ _ _ _ M R)as Ms.
destruct output_init_after_tail as(Closed&Good&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Good Bad Out)as(q&st&Mark&Visit&Tail).
pose proof(Yc5 Yd3 _ _ _ _(proj1 M)Visit Mark)as In;rewrite unique_initialized_tail in In;destruct In as[<-|[]].
pose proof(Yn _ _ _ _ _ _ Tail Site)as Full.
pose proof(YP _ _(proj1 M)_ _ Visit)as Cs.
destruct(Ycsb input ctxt s0 k st D Visit)as(owner&ws&B&W&Space).
pose proof Layout as(Group&_).
pose proof Group as(h&_&_&H&A&Limit&_&_&Bs&_).
rewrite(proj2(Yak _ _(proj1 QrW.block_pointer_after_init)_ _ _ _ Cs
(proj2 QrW.block_pointer_after_init)Full))in Bs.
rewrite Bs in B;injection B as<-.
assert(Ws:FLOOKUP(globals s)Yhq=Some(ValWord ws)).
{ rewrite(proj2(Yak _ _ workspace_table_checked Yem st body s Cs eq_refl Full));exact W. }
assert(High:forall a,w2n bs<=w2n a ->memory t a=memory s a)
by(intros a Above;exact(YeQz start s t ws rv M R Ws Run a ltac:(lia))).
assert(Names:forall nm,List.In nm names ->FLOOKUP(globals t)nm=FLOOKUP(globals s)nm).
{ intros nm Member;pose proof keep_names as Ok;unfold Yega in Ok;rewrite List.forallb_forall in Ok;
specialize(Ok nm Member);apply Bool.andb_true_iff in Ok as(Cl&Sf).
exact(Yap _ _ Cl(body,s)(proj1 Ms)Sf _ _ Run). }
assert(Ht:Yo t h)by(unfold Yo;rewrite Names by(left;reflexivity);exact H).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
assert(Grp:YaZ t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ exact(Yd4p s t bs pl rows n bo arr tx log _ h h Group H Ht A ltac:(lia)
(Names _(or_intror(or_introl eq_refl))) (Names _(or_intror(or_intror(or_introl eq_refl))))
Dom Byte(fun a L _=>High a L)). }

exact(Y5F s t bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Grp h h H Ht
(N.le_refl _)Dom Byte(fun _ x _ L _=>High x L)).
Qed.
End QcRz.

Module QcS0.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP.
Local Abbreviation mark:=(Yfe "sender").
Import Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2T Qb2S Qb2R QcEW QnS QgG Qrr Qca.
Local Definition allowed f:=bool_decide(f=strlit "get_code") ||bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example checked_tail:checked_frame_control YOi allowed checked_account_tail=true.
Proof. vm_compute;reflexivity. Qed.


Import QcRy QcRz QcQF Qgd Qct.
Theorem YiLz input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
let pair:=fun u:state 64 HostMemory.HostMemory=>Ycx bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\Yaw u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out checked_account_tail s ->
w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
aligned 3 key ->w2n tx<=w2n key ->
evaluate(checked_account_tail,s)=(Some(panSem.Return rv),t) ->pair s ->pair t.
Proof.
intros regions pair D start Out Site Floor Cell Buf Early End Al Above Run Initial.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Ms.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr(L&C&W);split;[change(Ycx bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact L|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr C)|exact(Yce u v Fr W)]. }
assert(Calls:YlC checked_account_tail s pair allowed).
{ intros site u f args pc ls rt At Here Names Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeU _ _ site u _ args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as(L&Scan&W).
apply(Frame z(Yl z)eq_refl).
destruct Call as(vs&Args&Look&Tick);pose proof(Yc2 _ _ _ _(proj1 Ms)At)as Cu.
unfold allowed in Names;apply Bool.orb_true_iff in Names as[Writer|Read].
- apply Bool.orb_true_iff in Writer as[Gc|Bl].
+apply bool_decide_spec in Gc;subst f.
assert(Fn:FLOOKUP Yi(strlit "get_code")=Some([(strlit "code_hash",One);(strlit "addr",One)],(Yh guestFn_get_code,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(admission_get_code input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key
D Out Inner Cell Buf Early End L Scan Exec)as(Lz&Cz&_);refine(conj Lz(conj Cz _)).

exact(YiLx input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor key
D Out Inner Cell Buf Early End L Scan Exec W).
+apply bool_decide_spec in Bl;subst f.
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YrA,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec)as(Lz&Cz&Keep);refine(conj Lz(conj Cz _)).

exact(YiLy input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out Inner Floor L Scan Exec W).
- rewrite Cu in Look;pose proof(YbQ 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz);refine(conj Lz(conj Cz _)).

exact(YG3 en z Data Dom Byte W). }
apply(Frame(Yl t)t eq_refl).
refine(Y2x _ s pair(proj1 Ms)YOi allowed Calls _ _ checked_tail s t _
(lr0 _ _)Run Logic.I(Frame s(Yl s)eq_refl Initial)).
intros p Sp;apply Ydtb;exact(YcsO checked_account_tail s pair p Sp).
Qed.
End QcS0.

Module QcS1.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka Qch QcP.
Local Abbreviation mark:=(Yfe "sender").
Import Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Import Q9d QcE8 QcED QcEF QSM QbX7 QcEB QcEG QcEI Qd0 QhQ QcEX QcEa Qb2R Qb2P.

Import QcQF QcS0 Qgd Qct.
Theorem YiM0 input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP p ->
caller_path YeB Yd9 e YfP p ->lower<=clock e ->
w2n YG<=w2n bs ->w2n bs<=floor ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y8h p tx h ->
Ycx bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Yaw p ->exists bound,child_run YfP p YsG bound/\caller_path YeB Yd9 e YsG bound/\

Yaw bound.
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(YO7 YeB Yd9 e p(strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")YaeK YsG eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _
(Yn _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yai p _ _ _ _ _ _ _ _ C ProofBatch0076.Q9d.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q9d.YenX p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(YiIK input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P(Yn _ _ _ _ _ _ Out Here)Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce(Yce p en eq_refl Links))
as(next&last&Visit&End&Final&Send&Sm&Lm&Cm&Live).
pose proof Empty as(_&Htx&_).
destruct(YiLz input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out(Yn _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Live)))as(Lz&Cz&Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
exists bound;split;[exact Edge|split;[exact Tail|]].

exact(Yce last bound Final Sz).
Qed.
End QcS1.

Module QcS2.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5 Q9d Quw.
Local Abbreviation mark:=(Yfe "acct").
Definition second_account_site:=match first_before mark YeB YsG with Some q=>q|None=>Skip end.
Import Qb2d Qb2c QSM QcN QcE9 QcEB QcEC Qd0 QcEZ Qb2S Qb2R.

Import QcQE QcQF Qgd Qct.
End QcS2.

Module QcS3.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import Qcc QLG Qez Qc1 Qb1 Qar Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaV QbL Qad QaB Qn1 QcEL QJQ QcEV QcEU.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import QcH9 QcS1 Qct.

Import QcS2 QJb QcG.

Import Q9d.
Lemma YiM1 {F}(p x y:state 64 F):
code p=Yi ->child_run YfP p YsG x ->
child_run YfP p YsG y ->x=y.
Proof.
intros M A B.
assert(No:forall ls rt,QJ.entry_call p(strlit "check_transaction")YaeK YsG ls rt ->False).
{ intros ls rt(vs&Args&Look&_).
pose proof(Yai p _ _ _ _ _ _ _ _ M ProofBatch0076.Q9d.check_decl Look)as E.
vm_compute in E;discriminate E. }
unfold YfP in A,B.
inversion A;subst;[exfalso;eapply No;eassumption|].
inversion B;subst;[exfalso;eapply No;eassumption|].
match goal with E:QJ.entry_call ?st ?f ?args ?a ?ls ?rt,G:QJ.entry_call ?st ?f ?args ?b ?ms ?sh|- _=>
destruct(YdYi _ _ _ _ _ _ _ _ _ E G)as[? ?];subst end.
congruence.
Qed.
End QcS3.

Module QcS4.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5 Q9d Quw.
Local Abbreviation mark:=(Yfe "acct").
Definition second_account_site:=match first_before mark YeB YsG with Some q=>q|None=>Skip end.
Import Qb2d Qb2c QSM QcN QcE9 QcEB QcEC Qd0 QcEZ Qb2S Qb2R.

Import QcQE QcQF Qgd Qct.
Theorem YiM2 input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YsG p ->
caller_path YeB Yd9 e YsG p ->lower<=clock e ->
w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->
Ycx bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Yaw p ->
exists bound,reached YsG p Ypd bound/\
caller_path YeB Yd9 e Ypd bound/\
Ya bound(strlit "sender")key/\Ycx bs pl rows n bo arr tx log buf regions bound/\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\Yaw bound/\
(forall storage,w2n tx+72<=w2n storage ->YhC tx storage p ->YhC tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.Qb2d.shape_checks as(First&Pure&Slots&Shape).
destruct(Ywy mark YeB _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yn _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y6A _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yxv _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YO7 YeB Yd9 e s(strlit "acct")One(strlit "get_account")
[Var Local(strlit "sender")]Ypd eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YEf input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbh.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(YG3 p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbh.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Links)as Live.
destruct(YiIJ input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce(Yce s en eq_refl Live)Q Name Run ltac:(lia))as(Lz&Cz&LinksZ).

split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(Yce z(set_var(strlit "acct")value(set_locals(locals s)z))eq_refl LinksZ)|]]].
intros storage Above Empty.
assert(Ee:YhC tx storage en).
{ change(YhC tx storage s);unfold YhC,Yd6,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End QcS4.

Module QcS5.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Open Scope N_scope.
Local Opaque guestAst Yi.


Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.

Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QaB QbV Qb2a Qb2L QEH Qc5 Q9d QagM Qaag QbWi Quw Qbp Qb2c QcE0 QcE1 QcE6 QbX7 QaC Qrr QcN QcE7 Qb2d QVs Qwn QdZ QcH QSM Qb2Z QbWh.
Local Abbreviation cut:= (before_mark YeB Ypd).
Local Definition edit_name(balance:bool):=if balance then strlit "set_account_balance" else strlit "increment_nonce".
Local Definition edit_args(balance:bool):list(exp 64):=if balance then[Var Local(strlit "sender");Var Local(strlit "bal")]else[Var Local(strlit "sender")].
Local Definition edit_params(balance:bool):=if balance then[(strlit "addr",One);(strlit "amount",Comb[One;One;One;One])]else[(strlit "addr",One)].
Local Definition allowed f:=bool_decide(f=edit_name false) ||bool_decide(f=edit_name true) ||
bool_decide(f=strlit "calculate_blob_gas_price") ||arithmetic_reader 8 f.
Local Example edits_checked:checked_frame_control YOi allowed cut=true/\
(keeps_local(strlit "sender")cut&&nobind(strlit "sender")cut)%bool=true.
Proof. vm_compute;split;reflexivity. Qed.
Local Example edits_bound balance:allcalls(edit_name balance)cut=[edit_args balance] /\
FLOOKUP Yi(edit_name balance)=Some(edit_params balance,(YqC balance,One)).
Proof. destruct balance;vm_compute;split;reflexivity. Qed.
Lemma sender_edit_entry {F} balance(caller:state 64 F)args body ls rt key:
code caller=Yi ->args=edit_args balance ->Ya caller(strlit "sender")key ->
QJ.entry_call caller(edit_name balance)args body ls rt ->
body=YqC balance/\ FLOOKUP ls(strlit "addr")=Some(ValWord key).
Proof.
intros C ->S(vs&A&Look&Tick);rewrite C in Look.
pose proof(proj2(edits_bound balance))as Fn;unfold lookup_code in Look;rewrite Fn in Look.
destruct balance;cbn[edit_args extra.OPT_MMAP eval]in A;unfold Ya in S;rewrite S in A.
- destruct(FLOOKUP(locals caller)(strlit "bal"))as[v|]in A;[injection A as<-|discriminate A].
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
- injection A as<-;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look];split;[reflexivity|cbn[edit_params list.ZIP list.MAP List.map];rewrite FLOOKUP_FUPDATE_LIST;reflexivity].
Qed.


Import QcQF Qgd QcRz Qct.
Local Abbreviation watch:=(Yaw(F:=HostMemory.HostMemory)).
Theorem YiM3 input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycx bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YhC tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP price ->
reached YfP price Ypd s ->caller_path YeB Yd9 e Ypd s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->

(forall balance u v r,reached YfP price(YqC balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
inv u ->evaluate(YqC balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YJ<=w2n bo ->
(forall b len a,regions b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory v a=memory u a) ->watch u ->watch v) ->

inv s ->watch s ->inv e/\watch e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR Wedit Init StartW.
set(pair:=fun u=>inv u/\watch u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp Site))as Ms.
destruct(YAx _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAY _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YWr start price lower bo M(Yae _ _ _ D)U P Rp
ltac:(pose proof(YaE _ _ _ _ Site);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)
as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu);split;[|exact(Yce u v Fr Wu)]. split;[change(Ycx bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(YhC tx storage(Yl v));rewrite Fr;exact Eu. }
assert(Calls:YlC cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeU cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y6E YeB Ypd s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as((L&Scan&Empty) &Wu).
apply(Frame z(Yl z)eq_refl).
pose proof(Yc2 _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(YfB _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YiH _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaO _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo(proj1(Names _ _ Inner))ltac:(intros en1 nib At1 Nib NB b len O;specialize(FloorR b len O);lia)SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YrA,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
split;[|exact(YiLy input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec Wu)]. exact(conj Lz(conj Cz(Yemq bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(YbQ 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
split;[|exact(YG3 en z Data Dom Byte Wu)]. split;[exact Lz|split;[exact Cz|]];unfold YhC,Yd6,Yj;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yl last)e(eq_sym Last)).
refine(Y2x _ s pair(proj1 Ms)YOi allowed Calls _ _(proj1 edits_checked)s last _
(lr0 _ _)Before Logic.I(Frame s(Yl s)eq_refl(conj Init StartW))).
intros p Sp;apply Ydtb;exact(YcsO cut s pair p Sp).
Qed.
End QcS5.

Module QcS6.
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
Import Qb1 QuC QY Qah QNG QML Q1P QZ QaC Qth QkU Qb2Y QLM QPP QN Qaq Qas QaQ Qad QaW Qct.
Open Scope N_scope.

Lemma YiM4 {F}(en z:state 64 F)result:
code en=Yi ->evaluate(YrA,en)=(result,z) ->
FLOOKUP(globals z)journal_key=FLOOKUP(globals en)journal_key/\
FLOOKUP(globals z)(strlit "heap_ptr")=FLOOKUP(globals en)(strlit "heap_ptr").
Proof.
assert(Ok:Yega YenW[journal_key;strlit "heap_ptr"]YrA=true)
by(vm_compute;reflexivity).
intros C Run;unfold Yega in Ok;cbn[List.forallb]in Ok.
apply Bool.andb_true_iff in Ok as(A&Rest);apply Bool.andb_true_iff in Rest as(B&_).
apply Bool.andb_true_iff in A as(Cl&Sf);apply Bool.andb_true_iff in B as(Cb&Sb).
split;[exact(Yap _ _ Cl(YrA,en)C Sf _ _ Run)
|exact(Yap _ _ Cb(YrA,en)C Sb _ _ Run)].
Qed.
Local Opaque evaluate guestAst Yi.

Lemma YiM5 {F}(e site:state 64 F)bs pl rows count bo arr tx log builder:
YaZ e bs pl rows count bo arr tx log builder ->
Yaw e ->w2n bs<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
FLOOKUP(globals site)(strlit "heap_ptr")=FLOOKUP(globals e)(strlit "heap_ptr") ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n bs<=w2n a ->memory site a=memory e a) ->
Yzd e tx log ->Yzd site tx log.
Proof.
intros(hp&_&_&Ptr&_&_&_&Bound&Bs&Ts&_)Links Low Below Key Hp D B Mem
(Old&n&Count&Room&Targets).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
assert(Last:Yo site hp)by(unfold Yo;rewrite Hp;exact Ptr).
assert(Keep:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory site a=memory e a)by auto.
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgQ log i)off=Yj e(YgQ log i)off).
{ intros i off Lt Fit.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YeZi e site tx log hp n hp n Ptr Count(N.le_refl _)Old Last(N.le_refl _)Next D B _ Cells _).
+intros off r I S T b len x Seg In.
destruct(YBL e hp r b len T Seg)as(L&_&H).
pose proof(YtS e hp r b len(proj1 T)Seg)as Min.
assert(Floor:w2n tx+72<=w2n(Yx r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields(Build_record_table 16 20 24 32)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 48 32 32 8)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 64 52 56 8)_ ltac:(cbn[tx_rows List.In];tauto)S). }
unfold YB in In;apply Keep;lia.
+intros i off Lt H;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QcS6.

Module QHL.
Import QaT QcB QT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QcRz QcS5 Qgd QcQF Qbg Qiz QVs QuC QbV QdZ Qka Qez QY QU QcN Qau QEH Qan Qbr Qaj Q9b QaM QaC QeA QaN QQ QEU Qb2Z Q6x QcE7 Qb2d QSM QEY Qab Qai QJ QaV Qac QcS6 QLM Qwn Qaa QN Qaq QbWh QbX7 Qa2 QG Qaz Qam Qct.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Import extra.
Local Abbreviation cut:= (before_mark YeB Ypd).
Local Abbreviation edit_name:=QcS5.edit_name.
Local Abbreviation allowed:=QcS5.allowed.
Local Abbreviation edits_checked:=QcS5.edits_checked.
Local Abbreviation edits_bound:=QcS5.edits_bound.

Definition Yeg {F} tx log(s:state 64 F):=Yaw s/\Yzd s tx log.

Theorem YiM6 input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycx bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YhC tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP price ->
reached YfP price Ypd s ->caller_path YeB Yd9 e Ypd s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall en nib,reached Yas out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
(forall u v rv,reached YfP price YrA u ->
Ycx bs pl rows n bo arr tx log buf regions u ->
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(YrA,u)=(Some(panSem.Return rv),v) ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->
forall b len a,regions b len ->YB b len a ->memory v a=memory u a) ->

w2n bs<=w2n log ->w2n log+YJ<=w2n tx ->
(forall balance u v r,reached YfP price(YqC balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
inv u ->evaluate(YqC balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YJ<=w2n bo ->
(forall b len a,regions b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory v a=memory u a) ->Yeg tx log u ->Yeg tx log v) ->

inv s ->Yeg tx log s ->inv e/\Yeg tx log e/\
(forall b len a,regions b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory e a=memory s a).
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above Workspace Blob LowJ EndJ0 Wedit Init StartW.
set(kept:=fun u:state 64 HostMemory.HostMemory=>forall b len a,regions b len ->YB b len a ->
~(w2n log<=w2n a<w2n log+YJ) ->memory u a=memory s a).
set(pair:=fun u=>inv u/\Yeg tx log u/\kept u).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp Site))as Ms.
destruct(YAx _ _ _ _ _ Path)as(last&Before&Last).
destruct(YAY _ _ _ _ _ Path)as(last' &Before' &Clock);rewrite Before in Before';injection Before' as<-.
destruct(YWr start price lower bo M(Yae _ _ _ D)U P Rp
ltac:(pose proof(YaE _ _ _ _ Site);pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia)Bo)
as(scratch&actual&_&_&Names).
destruct(Names _ _ Site)as(Js&_);rewrite J in Js;injection Js as<-.
assert(Frame:forall u v,Yl v=Yl u ->pair u ->pair v).
{ intros u v Fr((Lu&Cu&Eu) &Wu&Prior);split;[|split;[|intros b len a Reg InA Gap;rewrite(f_equal memory Fr:memory v=memory u);exact(Prior b len a Reg InA Gap)];split;[exact(Yce u v Fr(proj1 Wu))|
refine(YiM5 u v bs pl rows n bo arr tx log _(proj1 Lu) (proj1 Wu)LowJ EndJ0 _ _ _ _ _(proj2 Wu));
try intros;rewrite ?(f_equal globals Fr:globals v=globals u),?(f_equal memory Fr:memory v=memory u);
try reflexivity;[exact(f_equal memaddrs Fr)|exact(f_equal be Fr)]]]. split;[change(Ycx bs pl rows n bo arr tx log buf regions(Yl v));rewrite Fr;exact Lu|].
split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Fr Cu)|].
change(YhC tx storage(Yl v));rewrite Fr;exact Eu. }
assert(Calls:YlC cut s pair allowed).
{ intros site u f args pc ls rt At Here NamesOk Call z val Exec AtU.
pose proof(Yac _ _ _ _ At)as R;pose proof(YeU cut s site u _ args pc ls rt R Here Call)as CutVisit.
pose proof(Y6E YeB Ypd s site u f args pc ls rt R Here Call)as Seen.
set(en:=set_locals ls(dec_clock u))in*.
pose proof(Yn _ _ _ _ _ _ Site Seen)as Inner.
pose proof(path_mapped _ _ _ _ Ms Seen)as Me.
destruct(Frame(Yl u)en eq_refl AtU)as((L&Scan&Empty) &Wu&Prior).
apply(Frame z(Yl z)eq_refl).
pose proof(Yc2 _ _ _ _(proj1 Ms)At)as Cu.
assert(Edit:forall balance,f=edit_name balance ->pair z).
{ intros balance ->;pose proof(YfB _ _ _ _ _ _ At Here)as Actual;rewrite(proj1(edits_bound balance))in Actual;destruct Actual as[Eq|[]].
assert(Addr:Ya u(strlit "sender")key)by(unfold Ya;rewrite(YiH _ _ _ _ _(proj2 edits_checked)At);exact Sender).
destruct(sender_edit_entry balance u args pc ls rt key Cu(eq_sym Eq)Addr Call)as(-> &Name).
pose proof(YaO _ _ _ _ CutVisit)as Time;rewrite Before,Exec in Time;cbn[snd]in Time.
destruct(ordinary_sender_edit_regions input ctxt s0 k out price en z lower balance val bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Inner Bo(proj1(Names _ _ Inner))Workspace SB Bs Arr Floor Tx Cell Buf Code Fit Q Name L Scan Above Empty Exec ltac:(lia))
as((Lz&Cz&_&_&Sl&Root) &_&JournalEnd&Words);split;[exact(conj Lz(conj Cz(conj Sl Root)))|split;[|intros b len a Reg InA Gap;exact(eq_trans(Words b len a Reg InA Gap)(Prior b len a Reg InA Gap))];exact(Wedit balance en z val Inner(proj1(Names _ _ Inner))Name(conj L(conj Scan Empty))Exec ltac:(lia)JournalEnd Words Wu)]. }
unfold allowed in NamesOk;apply Bool.orb_true_iff in NamesOk as[W|Read].
- apply Bool.orb_true_iff in W as[Either|Bl].
+apply Bool.orb_true_iff in Either as[N|B];apply bool_decide_spec in N||apply bool_decide_spec in B;
[exact(Edit false N)|exact(Edit true B)].
+apply bool_decide_spec in Bl;subst f;destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "calculate_blob_gas_price")=Some([(strlit "excess_blob_gas",One)],(YrA,Comb[One;One;One;One])))by(vm_compute;reflexivity).
pose proof(Yai u _ _ _ _ _ _ _ _ Cu Fn Look)as Eq;subst pc.
destruct(ordinary_admission_price input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec)as(Lz&Cz&High).
pose proof L as((h&_&_&H&_) &_).
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(YiM4 en z _(proj1 Me)Exec)as(Key&Hp).
split;[|split;[|intros b len a Reg InA Gap;exact(eq_trans(Blob en z val Inner L Scan Exec High b len a Reg InA)(Prior b len a Reg InA Gap))];split;[exact(YiLy input ctxt s0 k out en z val bs pl rows n bo arr tx log buf cell dir floor regions
D Out(Yn _ _ _ _ _ _ Price Inner)ltac:(lia)L Scan Exec(proj1 Wu))|
exact(YiM5 en z bs pl rows n bo arr tx log _(proj1 L) (proj1 Wu)LowJ EndJ0 Key Hp Dom Byte High(proj2 Wu))]]. exact(conj Lz(conj Cz(Yemq bs pl rows n bo arr tx log buf storage regions en z h L H ltac:(lia)Above Empty(fun a Lo _=>High a Lo)))).
- destruct Call as(vs&Args&Look&Tick);rewrite Cu in Look;pose proof(YbQ 8 f Read vs pc ls rt Look en z _(proj1 Me)Exec)as Data.
destruct(evaluate_invariants _ _ _ _ Exec)as(Dom&_&Byte&_).
destruct(ordinary_lookup_data en z bs pl rows n bo arr tx log buf regions cell dir floor Me Data Dom Byte L Scan)as(Lz&Cz).
pose proof(f_equal snd Data:globals z=globals en)as Gl.
split;[|split;[|intros b len a Reg InA Gap;rewrite(f_equal fst Data:memory z=memory en);exact(Prior b len a Reg InA Gap)];split;[exact(YG3 en z Data Dom Byte(proj1 Wu))|
exact(YiM5 en z bs pl rows n bo arr tx log _(proj1 L) (proj1 Wu)LowJ EndJ0
ltac:(rewrite Gl;reflexivity)ltac:(rewrite Gl;reflexivity)Dom Byte
ltac:(intros;rewrite(f_equal fst Data:memory z=memory en);reflexivity) (proj2 Wu))]]. split;[exact Lz|split;[exact Cz|]];unfold YhC,Yd6,Yj;rewrite(f_equal fst Data:memory z=memory en);exact Empty. }
apply(Frame(Yl last)e(eq_sym Last)).
refine(Y2x _ s pair(proj1 Ms)YOi allowed Calls _ _(proj1 edits_checked)s last _
(lr0 _ _)Before Logic.I(Frame s(Yl s)eq_refl(conj Init(conj StartW(fun _ _ _ _ _ _=>eq_refl))))).
intros p Sp;apply Ydtb;exact(YcsO cut s pair p Sp).
Qed.

Theorem YiM7 input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage(regions:word 64->N->Prop):
let inv:=fun u:state 64 HostMemory.HostMemory=>Ycx bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf cell dir floor/\YhC tx storage u in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP price ->
reached YfP price Ypd s ->caller_path YeB Yd9 e Ypd s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
(forall b len,regions b len ->w2n bs<=w2n b) ->

w2n bs<=w2n log ->w2n log+YJ<=w2n tx ->
(forall balance u v r,reached YfP price(YqC balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
inv u ->evaluate(YqC balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YJ<=w2n bo ->
(forall b len a,regions b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory v a=memory u a) ->Yeg tx log u ->Yeg tx log v) ->

inv s ->Yeg tx log s ->inv e/\Yeg tx log e.
Proof.
intros inv D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above FloorR LowJ EndJ0 Wedit Init StartW.
destruct(YiM6 input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
ltac:(intros en nib At Nib NB b len O;specialize(FloorR b len O);lia)
ltac:(intros u v rv At Layout Scan Run High b len a O CellA;apply High;specialize(FloorR b len O);unfold YB in CellA;lia)
LowJ EndJ0 Wedit Init StartW)as(Result&Links&_).
exact(conj Result Links).
Qed.
End QHL.

Module QcS7.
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
Import Qch Qah Qax Q1P Qaz3 Qbr QaC QkU QED Qbx Qdv Qb2d Qn1 Qc1 QJ QLM QGp QN QzD QaQ Qad QAV QaW QfX Qct.
Open Scope N_scope.

Local Definition YiM8(p:prog 64):=match p with
|Seq Skip(Dec k _ _ _) =>bool_decide(k=strlit "blob_gas_fee")
|_=>false end.
Local Definition YiM9:=before_mark YiM8(Yde false).
Local Definition YiMA:=Eval vm_compute in fwd_iter 28(Qdv.callees YiM9).
Local Definition fee_member f:=List.existsb(fun g=>bool_decide(f=g))YiMA.
Lemma YiMB:
List.forallb(Qah.entry_ok journal_key fee_member)(functions guestAst)=true/\
keeps_key journal_key fee_member YiM9=true/\
List.forallb(YaG YiM8 YxL)(functions guestAst)=true/\
checked_spine YiM8 YxL(Yde false)=true/\
YiM8 Ypd=true.
Proof. vm_compute;repeat split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Theorem YiMC {F}(pre mid q:state 64 F):
code pre=Yi ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
reached(Yde false)mid Ypd q ->
FLOOKUP(globals q)journal_key=Some(ValWord(n2w 0)).
Proof.
intros C Run To.
pose proof(Yfb _ _ _ _ C(seq_right_run _ Skip _ _ Run))as Cm.
destruct YiMB as(Closed&Rule&Ex&Check&Mark).
pose proof(YTQ _ _ Ex _ Check _ _ _ Cm To Mark)as Way.
destruct(YfH _ _ _ _ _ Way)as(t&Ev&E).
rewrite<-(f_equal snd E:globals t=globals q).
exact(eq_trans(Yap _ _ Closed(YiM9,mid)Cm Rule _ t Ev)
(Yebg pre mid C Run)).
Qed.

Lemma YiMD {F}(pre mid q:state 64 F)bs tx log:
code pre=Yi ->evaluate(Qc1.fresh_tx_call,pre)=(None,mid) ->
reached(Yde false)mid Ypd q ->
FLOOKUP(globals q)(strlit "bs")=Some(ValWord bs) ->
FLOOKUP(globals q)(strlit "ts")=Some(ValWord tx) ->
w2n log+YJ<=w2n tx ->Yaw q ->Yzd q tx log.
Proof.
intros C Run To Bs Ts End Links.
pose proof(YiMC pre mid q C Run To)as Zero.
destruct(Links bs tx Bs Ts)as(Floor&Linked&_).
split.
- intros hp count Ptr Name off I;rewrite Zero in Name;injection Name as<-.
assert(Spec:exists r,List.In r tx_rows/\record_offset r=off).
{ destruct I as[<-|[<-|[<-|[]]]];[exists(Build_record_table 16 20 24 32)
|exists(Build_record_table 48 32 32 8)|exists(Build_record_table 64 52 56 8)];
split;try reflexivity;cbn[tx_rows List.In];tauto. }
destruct Spec as(spec&Member& <-).
destruct(Linked spec Member)as(h&r&H&Slot&Ready).
unfold Yo in Ptr,H;rewrite Ptr in H;injection H as<-.
pose proof(Floor spec _ Member Slot)as Low.
exists r;exact(conj Slot(conj Ready(conj(YIx q hp log r Ready ltac:(lia))
(YeLS q log hp r)))).
- exists(n2w 0);exact(conj Zero(conj(N.le_0_l _)(YeLi q log _))).
Qed.
End QcS7.

Module QcS8.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QcS3 QcH9 QcS4 Qgx QbV QeE Qka Qez QT Qah QU Qau QEH Qan QcEU QaT Qaj QaM Qa9 QaC Qbk QaN QQ QcB QEU Q8o QcEV Q28 QQK QcDz Qb2P QSM Qrr QEY Qai QcEb Qn1 Qaf Qc1 QJ QHL QcS7 Qaa QN Qaq QbWh QbX7 QG Qaz Qam Qct.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Definition YiME(start:state 64 HostMemory.HostMemory)lower:=
forall out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage,
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
reached QG.entry_call start Yas out ->reached Yas out YfP price ->
reached YfP price(YqC balance)s ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
(forall en nib,reached Yas out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycx bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n tx+72<=w2n storage ->YhC tx storage s ->
evaluate(YqC balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->

w2n bs+80<=w2n log ->w2n log+YJ<=w2n bo ->
Yeg tx log s ->Yeg tx log t.

Theorem YiMF input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(Yfe "price")YfP p(Yde false)m ->
caller_path YeB Yd9 e YfP p ->

child_run YfP p YsG bound ->
Yaw bound ->

YiME start lower ->forall tx log,
FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->Yeg tx log e.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Head Tail Edge0 Links Edits.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y2V start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUO start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im&FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcDz.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc5 YhT _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yen6 input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(Yhm3 input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.

assert(E:bound0=bound)by exact(YiM1 p bound0 bound(YP _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(YiM2 input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)
as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root YfP p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(Yn _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(Yn _ _ _ _ _ _ Step A)as FromPre.
pose proof(YP _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")Ynq Yal=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")Ydj Yal=true)FromPre));exact Journal. }
destruct(YWr start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&ScratchEnd&LogEnd&Names).
destruct(Names _ _(reached_root YfP p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.

set(regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_&_&_&_&_&_&_&_&Bq&Tq&_) &_).
pose proof(Yva input ctxt s0 k out _ q bs scratch D Ro
(Yn _ _ _ _ _ _ Site Second)Bq(proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(YiMD pre m q bs tx log PreCode Fresh
(Yn _ _ _ _ _ _ A Second)Bq Tq ltac:(lia)Mq)as Old.
assert(StepEdit:forall balance u v r,reached YfP p(YqC balance)u ->
FLOOKUP(globals u)(strlit "journal")=Some(ValWord log) ->Ya u(strlit "addr")key ->
(Ycx bs pl rows n bo arr tx log buf regions u/\
withdrawal_scan_catalog u bs pl rows n bo arr tx log buf c dir floor/\YhC tx storage u) ->
evaluate(YqC balance,u)=(Some(panSem.Return r),v) ->lower<=clock v ->w2n log+YJ<=w2n bo ->
(forall b len a,regions b len ->YB b len a ->~(w2n log<=w2n a<w2n log+YJ) ->memory v a=memory u a) ->
Yeg tx log u ->Yeg tx log v).
{ intros balance u v r R Jv ArgName(LayEd&ScanEd&EmEd)BodyEd TimeEd EndJ WordsEd.
exact(Edits out p u v balance r bs pl rows n bo arr tx log buf c dir floor key storage
Ro Site R BoP Jv ltac:(intros en nib R0 Nib NB b0 len[[_ Hi]|[-> ->]];lia)
ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf ltac:(lia)Fit Q ArgName LayEd ScanEd Order EmEd BodyEd TimeEd ltac:(lia)LogEnd).
}
destruct(YiM7 input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage regions
D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia)
(Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(intros b0 len[[_ Hi]|[-> ->]];lia)ltac:(lia)ltac:(lia)StepEdit(conj Lq(conj Cq Eq)) (conj Mq Old))
as((((_&_&_&_&_&_&_&_&_&Te&_) &_) &_) &FinalLinks).
intros tx0 log0 T0 J1.
rewrite Te in T0;injection T0 as<-.
rewrite(proj1(Names _ _(cut_path_reaches _ _ _ _ _ Tail)))in J1;injection J1 as<-.
exact FinalLinks.
Qed.
End QcS8.

Module QcS9.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import QVs Qch QbV Qez QY Qah QU QEH Q1P Qan Qbr Qaj Q7F QaC QdE QaN QQ QcB Qdv QEU Q28 QQK Qb2d QSM QTt QEY Qai Qmt Qaf QJ Qcd QSY QHL QcRv QcS8 Qaa QN Qaq QhQ QG Qaz Qad Qam.
Open Scope N_scope.
Local Definition edit_cut:=before_mark YeB Ypd.
Local Definition edit_calls:=Eval vm_compute in fwd_iter 22(Qdv.callees edit_cut).
Local Definition edit_member f:=List.existsb(fun g=>bool_decide(f=g))edit_calls.
Lemma YiMG:
List.forallb(Qah.entry_ok(strlit "ws")edit_member)(functions guestAst)=true/\
keeps_key(strlit "ws")edit_member edit_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.
Lemma YiMH {F}(e site:state 64 F):
code e=Yi ->caller_path YeB Yd9 site Ypd e ->
FLOOKUP(globals site)(strlit "ws")=FLOOKUP(globals e)(strlit "ws").
Proof.
intros C Path;destruct(YfH _ _ _ _ _ Path)as(t&Run&E).
rewrite<-(f_equal snd E:globals t=globals site).
exact(Yap _ _(proj1 YiMG)(edit_cut,e)C(proj2 YiMG)_ t Run).
Qed.

Theorem admission_edit_cache input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage:
let base:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP price ->
reached YfP price Ypd s ->caller_path YeB Yd9 e Ypd s ->
lower<=clock e ->FLOOKUP(globals price)(strlit "bo")=Some(ValWord bo) ->FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
w2n YG<=w2n bs ->w2n bs<=w2n bo ->w2n bo<=w2n arr ->w2n arr+128<=floor ->w2n arr+128<=w2n tx ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
w2n bs+80<=w2n key ->query_owned base key ->Ya s(strlit "sender")key ->w2n tx+72<=w2n storage ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
YiME start lower ->
Ycx bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
YhC tx storage s ->Yeg tx log s ->
(forall world,FLOOKUP(globals s)(strlit "ws")=Some(ValWord world) ->Ya9 start world) ->
admission_cache s bs pl rows n bo arr tx log buf ->
admission_cache e bs pl rows n bo arr tx log buf/\Yeg tx log e.
Proof.
intros base D start U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Q Sender Above
LowJ EndJ Edits Layout Scan Root Links Work(world&item&Low&Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_& (digits&Hp&Dig) &nib&K&Nib).
assert(Digits:YhA start world).
{ intros w Hw;unfold Yo in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;exact Dig. }
set(regions:=YiLk bs world item base).
assert(Cover:forall b len,regions b len ->w2n world<=w2n b).
{ pose proof Cache as(_& (_&Slot) &_&Room&Ready).
pose proof Place as(_&_&_&tab&_&_&_&_&Eq&Bound&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
intros b len[[[_ High]|[-> ->]]|[(-> &_)|(Seg&_)]];try lia.
pose proof(YtL _ _ _ Ready _ _ Seg);lia. }
assert(Query:query_owned regions key).
{ split;[exact(proj1 Q)|intros x X;destruct(proj2 Q x X)as(b&len&R&W);exists b,len;exact(conj(or_introl R)W)]. }
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Price Site)))as Cs.
destruct(YiM6 input ctxt s0 k out price s e lower bs pl rows n bo arr tx log buf cell dir floor key storage regions
D U P Out Price Site Path Cut Bo J SB Bs Arr Floor Tx Cell Buf Code Fit Query Sender Above
ltac:(intros en w At W NB b len O;rewrite(Ylf input ctxt s0 k out en _ D Out At)in W;change(FLOOKUP(globals(YcC start))YaH=Some(ValWord w))in W;rewrite K in W;
injection W as<-;specialize(Cover b len O);lia)
ltac:(intros u v rv At _ _ Run _ b len x O InX;apply(YfLa input ctxt s0 k u v world rv D Digits
(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Price At))Run);specialize(Cover b len O);unfold YB in InX;lia)
ltac:(lia)EndJ
ltac:(intros balance u v r R JU Arg((Active&Ext&Apart) &Su&Ru)Run Time LogEnd Words;
refine(Edits out price u v balance r bs pl rows n bo arr tx log buf cell dir floor key storage Out Price R Bo JU
_ SB Bs Arr Floor Tx Cell Buf Code Fit Q Arg _ Su Above Ru Run Time LowJ LogEnd);
[intros en w At W NB b len[[_ Hi]|[-> ->]];lia|
split;[exact Active|split;[intros h H b len O;exact(Ext h H b len(or_introl O))|
intros h old fresh H Bl Tr Gr q I b len x k0 O;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(or_introl O))]]])
(conj(YiLl s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)(conj Scan Root))Links)
as((Le&_) &Result&Keep).
split;[|exact Result].
destruct(YAx _ _ _ _ _ Path)as(last&Run&Fr).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
refine(admission_region_cache s e bs pl rows n bo arr tx log buf world item base Low ltac:(lia)Cache Place Gap
(YiMH s e Cs Path)_ _ Le Keep).
- rewrite<-(f_equal memaddrs Fr:memaddrs last=memaddrs e);exact Dom.
- rewrite<-(f_equal be Fr:be last=be e);exact Byte.
Qed.
End QcS9.

Module QcSA.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QcQE Qgd QcQF QbJ QbV QjP Qez QT QU QcEZ Qan Qbh Qaj QOd QaN QQ QEU Q6x Q28 QQK Qb2P QEY Qab Qai QJ QaV Qac QcRw Qfd Qaa QN Qb2R QG Qaz Qam Qbi Qu2 Qct.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Local Abbreviation mark:=(Yfe "sender").
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Local Abbreviation acct:= (Yh guestFn_get_account).
Theorem admission_sender_cached_tail input ctxt s0 k out s t lower bs pl rows n bo arr tx log buf c dir floor key h rv:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out check s ->evaluate(check,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n YG<=w2n bs ->w2n bs<=floor ->w2n bs<=w2n key ->w2n c+8<=w2n bs ->
w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
Ya s(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y8h s tx h ->
query_owned regions key ->Ycx bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf c dir floor ->
Yaw s ->exists next last,reached check s checked_account_tail next/\
evaluate(checked_account_tail,next)=(Some(panSem.Return rv),last) /\Yl t=Yl last/\
Ya next(strlit "sender")key/\YCS next tx key/\
Ycx bs pl rows n bo arr tx log buf regions next/\
withdrawal_scan_catalog next bs pl rows n bo arr tx log buf c dir floor/\Yaw next/\
(w2n bs<=w2n log ->located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start next bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Run Cut SB Floor KeyLow Cell Buf KeyFit Sender AlignKey Low Empty Q Layout Scan Links.
pose proof(Yn _ _ _ _ _ _ Out Site)as At.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct ProofBatch0124.QcQF.Yen7 as(Prefix&Pure).
destruct(YgF _ _ _ _ Prefix check s s t rv(reached_root _ _)Run)
as(seen&done_&Path&Seen&Slots&Sub).
destruct(YjO _ _ _ _ _ Path _ _ Sub)as(t' &Run' &Fm);rewrite Run in Run';injection Run' as<-.
pose proof(Y6A _ _ _ _ _ Path Pure(proj1 Ms))as Data.
pose proof(Yn _ _ _ _ _ _ At Seen)as Rs.
pose proof(path_mapped _ _ _ _ M Rs)as Mseen.
assert(Send:Ya seen(strlit "sender")key)by(unfold Ya;rewrite(Slots _(or_introl eq_refl));exact Sender).
destruct(Yemg input ctxt s0 k seen D Rs)as(bs' &nib&B&Nib&Nlo).
rewrite ProofBatch0124.QcQF.YeAS in Sub,Seen.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Seen Sub)
as(vs&pc&ls&rt&value&mid&last&Args&Look&Enter&Get&Next&Rest&Exit&_).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(acct,One)))by(vm_compute;reflexivity).
rewrite(proj1 Mseen)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(value' & -> &Name& ->).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
lazymatch type of Next with reached _ _ _ ?st=>set(q:=st)in*end.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
pose proof(YaO _ _ _ _ Enter)as Time;rewrite Run,Get in Time.
destruct(ordinary_lookup_data s seen bs pl rows n bo arr tx log buf regions c dir floor Ms Data
ltac:(rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms)))
ltac:(rewrite(Qbh.reached_byte_order _ _ _ _ Rs);symmetry;exact(Qbh.reached_byte_order _ _ _ _ At))
Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame seen en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
assert(EmptyEn:Y8h en tx h).
{ apply(Yen3 s en tx h);[change(memaddrs seen=memaddrs s);rewrite(proj2 Mseen);exact(eq_sym(proj2 Ms))|
intros;exact(f_equal(fun mem=>mem a)(f_equal fst Data))|exact Empty]. }
pose proof(Yhm1 input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key h value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Q Name AlignKey Low EmptyEn Get ltac:(cbn in Time;lia))as Marked.
assert(Le:Yaw en).
{ apply(Yce seen en eq_refl).
exact(YG3 s seen Data(YbD _ _ _ _ Seen)
(Qbh.reached_byte_order _ _ _ _ Seen)Links). }
destruct(YiIJ input ctxt s0 k en mid lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ At Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Cell Buf KeyFit U P Ls Ce Le Q Name Get ltac:(cbn in Time;lia))
as(Lm&Cm&Keep).
exists q,last;split;[exact Next|split;[exact Rest|split;[exact(eq_trans Fm Exit)|]]].
split;[exact Send|split;[exact Marked|split;[exact Lm|]]].
split;[|split;[exact(Yce mid q eq_refl Keep)|]].
2:{ intros Log Cache.
pose proof(located_cache_data start s seen bs pl rows n bo arr tx log buf c dir floor Ms Data
(YbD _ _ _ _ Seen)(Qbh.reached_byte_order _ _ _ _ Seen)Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en mid lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out(Yn _ _ _ _ _ _ Site Enter)Nib Nlo SB Floor Log Cell Buf KeyFit
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Get ltac:(cbn in Time;lia)Lc). }
exact(withdrawal_scan_catalog_frame mid q _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cm).
Qed.
End QcSA.

Module QcSB.
Import Base Classical.
Import words alignment.
Import finite_map.
Import alist.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import QgG QuC QbV Qez QnS QT Qah Q1P Q7F QQ Qdv QEU Q9w Qb2a Q28 QQK Qrr Qmt Qaf QJ QcRv QcRw Qaa QN Qaq QhQ QG Qaz Qad.
Open Scope N_scope.
Local Definition suffix_cut:=Q9w.checked_account_tail.
Local Definition suffix_calls:=Eval vm_compute in fwd_iter 22(Qdv.callees suffix_cut).
Local Definition suffix_member f:=List.existsb(fun g=>bool_decide(f=g))suffix_calls.
Lemma YiMI:
List.forallb(Qah.entry_ok(strlit "ws")suffix_member)(functions guestAst)=true/\
keeps_key(strlit "ws")suffix_member suffix_cut=true.
Proof. vm_compute;split;reflexivity. Qed.

Local Opaque evaluate guestAst Yi.

Theorem suffix_located_cache input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor key:
let base:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start Yas out ->reached Yas out suffix_cut s ->
w2n bs<=floor ->w2n bs<=w2n log ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
Ycx bs pl rows n bo arr tx log buf base s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(suffix_cut,s)=(Some(panSem.Return rv),t) ->
located_cache start s bs pl rows n bo arr tx log buf ->
located_cache start t bs pl rows n bo arr tx log buf.
Proof.
intros base D start Out Site Floor Log Cell Buf Early End Layout Scan Run
(Work&world&item&Low&Cache&Place&Gap&Lc).
destruct(Work world(proj1 Cache))as(_&_& (digits&Hp&Dig) &_).
assert(Digits:YhA start world).
{ intros w Hw;unfold Yo in Hp,Hw;rewrite Hp in Hw;injection Hw as<-;exact Dig. }
set(regions:=YiLk bs world item base).
set(saved:=YiLk bs world item(fun _ _=>False)).
set(watch:=fun u:state 64 HostMemory.HostMemory=>forall b len a,saved b len ->YB b len a ->memory u a=memory s a).
assert(Sub:forall b len,saved b len ->regions b len)by(intros b len[Bad|R];[contradiction|right;exact R]).
assert(Code:forall u v r,reached Yas out(Yh guestFn_get_code)u ->mapped u ->
Ycx bs pl rows n bo arr tx log buf regions u ->watch u ->
evaluate(Yh guestFn_get_code,u)=(Some(panSem.Return r),v) ->
(forall b len a,regions b len ->YB b len a ->
(w2n a+8<=w2n(YE bs) \/w2n(YE bs)+52<=w2n a) ->
memory v a=memory u a) ->watch v).
{ intros u v r Here _ L Prev _ Keep b len a R W.
rewrite(Keep b len a(Sub b len R)W);[exact(Prev b len a R W)|].
destruct(Yo0 input ctxt s0 k out _ u D Out Here)as(block&Name&Key).
destruct L as((_&_&_&_&_&_&_&_&Bs&_) &_);rewrite Bs in Name;injection Name as<-.
pose proof(Yva input ctxt s0 k out _ u _ _ D Out Here Bs Key).
destruct R as[Bad|[(-> & ->)|(_&Later)]];[contradiction| |];unfold YB in W;lia. }
assert(Price:forall u v r,reached suffix_cut s YrA u ->
evaluate(YrA,u)=(Some(panSem.Return r),v) ->Ycx bs pl rows n bo arr tx log buf regions u ->
(forall a,w2n bs<=w2n a ->memory v a=memory u a) ->watch u ->watch v).
{ intros u v r Here Exec _ _ Prev b len a R W.
rewrite(YfLa input ctxt s0 k u v world r D Digits
(Yn _ _ _ _ _ _ Out(Yn _ _ _ _ _ _ Site Here))Exec a);[exact(Prev b len a R W)|].
destruct Cache as(_&_&_&Room&Ready).
destruct R as[Bad|[(-> &_)|(Seg&_)]];[contradiction|unfold YB in W;lia|].
pose proof(YtL _ _ _ Ready _ _ Seg);unfold YB in W;lia. }
destruct(ordinary_admission_suffix_regions watch input ctxt s0 k out s t rv bs pl rows n bo arr tx log buf cell dir floor regions
D Out Site Floor Cell Buf Early End ltac:(intro H;left;left;split;[apply QgG.active_key_region|exact H])
ltac:(intros u v E Prev b len a R W;rewrite E;exact(Prev b len a R W))Code Price Run
(conj(YiLl s bs pl rows n bo arr tx log buf world item base Cache Place Lc Layout)
(conj Scan(fun _ _ _ _ _=>eq_refl))))as((Active&Ext&Apart) &_&Keep).
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _
(Yn _ _ _ _ _ _ Out Site))as Cs.
pose proof(Yap _ _(proj1 YiMI)(suffix_cut,s)Cs(proj2 YiMI)_ t Run)as Gl.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split;[rewrite Gl;exact Work|].
refine(admission_region_cache s t bs pl rows n bo arr tx log buf world item(fun _ _=>False)Low Log Cache Place Gap Gl Dom Byte _
(fun b len a R W _=>Keep b len a R W)).
split;[exact Active|split].
- intros h H b len R;exact(Ext h H b len(Sub b len R)).
- intros h old fresh H Bl Tr Gr q I b len x k0 R;exact(Apart h old fresh H Bl Tr Gr q I b len x k0(Sub b len R)).
Qed.
End QcSB.

Module QcSC.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd QcS0 QbV Qka Qez QT QU QEH Qan QaM QaN QEU Q9d Q28 QQK Qb2P QEY Qai Qaf QJ Qac QcSA QcRw QcSB Qaa QN QG QNy Qaz Qam Qct.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Local Abbreviation mark:=(Yfe "sender").
Import extra.
Local Abbreviation check:= (Yh guestFn_check_transaction).
Theorem price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key h:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YfP p ->
caller_path YeB Yd9 e YfP p ->lower<=clock e ->
w2n YG<=w2n bs ->w2n bs<=floor ->w2n(YE bs)+64<=w2n arr+128 ->w2n arr+128<=w2n tx ->
w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->
Ya p(strlit "sender")key ->aligned 3 key ->w2n h<=w2n key ->Y8h p tx h ->
Ycx bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Yaw p ->exists bound,child_run YfP p YsG bound/\caller_path YeB Yd9 e YsG bound/\

Yaw bound/\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf).
Proof.
intros regions D start U P Out Site Path Cut SB Floor Code Tx Low Buf Fit Q Sender Al HKey Empty Lp Cp Links.
destruct(YO7 YeB Yd9 e p(strlit "price")(Comb[One;One;One;One])
(strlit "check_transaction")YaeK YsG eq_refl Path)as(pc&ls&rt&value&z&Call&Run&Edge&Tail).
assert(C:code p=Yi)by(exact(YP _ start(evaluate_decls_functions _ guestAst s0 D)_ _
(Yn _ _ _ _ _ _ Out Site))).
destruct Call as(vs&Args&Look&Tick).
pose proof(Yai p _ _ _ _ _ _ _ _ C ProofBatch0076.Q9d.check_decl Look)as ->.
set(en:=set_locals ls(dec_clock p))in*.
assert(Slot:FLOOKUP(locals en)(strlit "sender")=FLOOKUP(locals p)(strlit "sender"))by(exact(ProofBatch0076.Q9d.YenX p vs check ls rt C Args Look)).
assert(Here:reached Yas out check en).
{ eapply reached_child;[exact Site|];eapply bound_run with(rt:=rt);exists vs;exact(conj Args(conj Look Tick)). }
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Time.
change(clock e<=clock z)in Time.
assert(Se:Ya en(strlit "sender")key)by(unfold Ya;rewrite Slot;exact Sender).
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame p en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cp)).
destruct(admission_sender_cached_tail input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key h value
D U P Out Here Run ltac:(lia)SB Floor ltac:(lia)Low Buf ltac:(lia)Se Al HKey Empty Q Lp Ce(Yce p en eq_refl Links))
as(next&last&Visit&End&Final&Send&Sm&Lm&Cm&Live&FirstCache).
pose proof Empty as(_&Htx&_).
destruct(YiLz input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out(Yn _ _ _ _ _ _ Here Visit)Floor Low Buf Code Tx Al ltac:(lia)End(conj Lm(conj Cm Live)))as(Lz&Cz&Sz).
set(bound:=set_var(strlit "price")value(set_locals(locals p)z))in*.
exists bound;split;[exact Edge|split;[exact Tail|]].

split;[exact(Yce last bound Final Sz)|].
intros Log Cache.
change(located_cache start(Yl z)bs pl rows n bo arr tx log buf).
rewrite Final.
exact(suffix_located_cache input ctxt s0 k out next last value bs pl rows n bo arr tx log buf c dir floor key D
Out(Yn _ _ _ _ _ _ Here Visit)Floor Log Low Buf Code Tx Lm Cm End(FirstCache Log Cache)).
Qed.
End QcSC.

Module QcSD.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QcQE Qgd QcQF QbJ QbV Qka QRY Qez QY QT QU QcN QEH Qan Qbh Qaj QaM QaN QQ QEU Qb2c Q6x Q28 QQK Qb2d QSM Quw QEY Qab Qai QJ QcRw Qaa QN QG QNy Qaz Qam Qu2 Qct.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Import extra.
Local Abbreviation mark:=(Yfe "acct").
Definition second_account_site:=match first_before mark YeB YsG with Some q=>q|None=>Skip end.
Theorem second_account_cached_return input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key:
let regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key in
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out YsG p ->
caller_path YeB Yd9 e YsG p ->lower<=clock e ->
w2n YG<=w2n bs ->w2n bs<=w2n arr ->w2n(YE bs)+52<=w2n arr+128 ->
w2n arr+128<=floor ->w2n arr+128<=w2n tx ->w2n c+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n bs+80<=w2n key ->query_owned regions key ->Ya p(strlit "sender")key ->
Ycx bs pl rows n bo arr tx log buf regions p ->withdrawal_scan_catalog p bs pl rows n bo arr tx log buf c dir floor ->
Yaw p ->
exists bound,reached YsG p Ypd bound/\
caller_path YeB Yd9 e Ypd bound/\
Ya bound(strlit "sender")key/\Ycx bs pl rows n bo arr tx log buf regions bound/\
withdrawal_scan_catalog bound bs pl rows n bo arr tx log buf c dir floor/\Yaw bound/\
(w2n bs<=w2n log ->located_cache start p bs pl rows n bo arr tx log buf ->
located_cache start bound bs pl rows n bo arr tx log buf) /\
(forall storage,w2n tx+72<=w2n storage ->YhC tx storage p ->YhC tx storage bound).
Proof.
intros regions D start U P Out Site Path Cut SB Order Key Fl Tx Low Buf Fit Q Sender Layout Scan Links.
destruct ProofBatch0076.Qb2d.shape_checks as(First&Pure&Slots&Shape).
destruct(Ywy mark YeB _ _ _ _ _ Path First)as(s&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as Seen.
pose proof(Yn _ _ _ _ _ _ Site Seen)as S.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Out Site))as Mp.
pose proof(path_mapped _ _ _ _ Mp Seen)as Ms.
pose proof(Y6A _ _ _ _ _ Head Pure(proj1 Mp))as Data.
assert(Send:Ya s(strlit "sender")key)by(unfold Ya;rewrite(Yxv _ _ _ _ _ _ Head Slots);exact Sender).
rewrite Shape in Tail,Seen.
destruct(YO7 YeB Yd9 e s(strlit "acct")One(strlit "get_account")
[Var Local(strlit "sender")]Ypd eq_refl Tail)as(pc&ls&rt&value&z&Call&Run&Edge&End).
set(en:=set_locals ls(dec_clock s))in*.
destruct Call as(vs&Args&Look&Tick).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
assert(Here:reached Yas out(Yh guestFn_get_account)en).
{ eapply reached_child;[exact S|rewrite Shape;eapply bound_run with(rt:=rt);exists vs;auto]. }
rewrite(proj1 Ms)in Look.
destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(arg& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Send;rewrite Send in Args;injection Args as<-.
destruct(YEf input ctxt s0 k out _ en D Out Here)as(owner&nib&B&Nib&Nlo).
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ End))as Time;change(clock e<=clock z)in Time.
eexists;split;[exact(reached_child _ _ _ _ _ _ Seen Edge)|split;[exact End|]].
split;[exact Send|].
destruct(ordinary_lookup_data p s bs pl rows n bo arr tx log buf regions c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbh.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Layout Scan)as(Ls&Cs).
pose proof Ls as((_&_&_&_&_&_&_&_&Bs&_) &_).
change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf c dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cs)).
pose proof(YG3 p s Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbh.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Links)as Live.
destruct(YiIJ input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce(Yce s en eq_refl Live)Q Name Run ltac:(lia))as(Lz&Cz&LinksZ).

split;[exact Lz|split;[exact(withdrawal_scan_catalog_frame z(set_var(strlit "acct")value(set_locals(locals s)z))_ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)|split;[exact(Yce z(set_var(strlit "acct")value(set_locals(locals s)z))eq_refl LinksZ)|]]].
split.
- intros Log Cache.
pose proof(located_cache_data start p s bs pl rows n bo arr tx log buf c dir floor Mp Data
ltac:(rewrite(proj2 Ms);exact(eq_sym(proj2 Mp)))
(Qbh.reached_byte_order _ _ _ _(cut_path_reaches _ _ _ _ _ Head))Scan Cache)as Lc.
exact(account_located_cache input ctxt s0 k out en z lower bs pl rows n bo arr tx log buf c dir floor key nib value regions
D U P Out Here Nib Nlo SB ltac:(lia)Log Low Buf ltac:(lia)
ltac:(intros b len[[_ Hi]|[-> ->]];lia)Q Name Ls Ce Run ltac:(lia)Lc).
- intros storage Above Empty.
assert(Ee:YhC tx storage en).
{ change(YhC tx storage s);unfold YhC,Yd6,Yj;rewrite(f_equal fst Data:memory s=memory p);exact Empty. }
exact(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf c dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ Out Here)Nib Nlo SB ltac:(lia)ltac:(lia)ltac:(intros b len[[_ Hi]|[-> ->]];lia)
Low Buf ltac:(lia)U P Ls Ce Q Name Run ltac:(lia)ltac:(lia)Above Ee).
Qed.
End QcSD.

Module QcSE.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import Qb1 QcS3 QcH9 Qgx QbV QeE Qar Qka Qah QU Qau QEH QcEU QaT Qaj QaM Qa9 Qbk QaN QQ Q8o QcEV Q28 QQK QcDz Qb2P Qrr Qai QcEb Qn1 Qaf Qc1 QJ QSY QHL QcS7 QcS9 QcS8 QcRw QcSC QcSD Qaa QN QbX7 QG Qam Qct.
Open Scope N_scope.
Local Opaque guestAst Yi.

Theorem admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(Yfe "price")YfP p(Yde false)m ->
caller_path YeB Yd9 e YfP p ->

Yaw p ->YiME start lower ->
(forall tx log buf,FLOOKUP(globals pre)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals pre)(strlit "bal_key_buf")=Some(ValWord buf) ->
YaZ m bs pl rows n bo arr tx log(BuilderKeyBuffer buf) ->
located_cache start p bs pl rows n bo arr tx log buf) ->
exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
located_cache start e bs pl rows n bo arr tx log buf/\Yeg tx log e.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Head Tail PriceLinks Edits SeedCache.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y2V start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUO start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im&FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcDz.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc5 YhT _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yen6 input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
destruct(Yhm3 input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs)
as(bound0&Edge&TailB&Sb&Mb&Lb&Cb&CheckStorage).
pose proof(reached_child _ _ _ _ _ _ Site Edge)as Rb.

destruct(price_binding_cache input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs PriceLinks)
as(bound&Edge0&_&Links&PriceCache).
assert(E:bound0=bound)by exact(YiM1 p bound0 bound(YP _ _(proj1 M)_ _ Rp)Edge Edge0).
subst bound0.
destruct(second_account_cached_return input ctxt s0 k out bound e lower bs pl rows n bo arr tx log buf c dir floor key
D U P Ro Rb TailB Cut ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia) (Low c InC)Buf Fit Q Sb Lb Cb Links)
as(q&Qsite&Final&Sq&Lq&Cq&Mq&LookupCache&LookupStorage).
pose proof(reached_child _ _ _ _ _ _(reached_root YfP p)Edge)as StepB.
pose proof Empty as(_&Htx&_).
pose proof(Yn _ _ _ _ _ _ StepB Qsite)as Second.
pose proof(Yn _ _ _ _ _ _ Step A)as FromPre.
pose proof(YP _ _(proj1 M)_ _ Root)as PreCode.
destruct OutPre as(hp&sk&block&ref&_&_&_&Arr& (Bo&_) &_).
assert(BoP:FLOOKUP(globals p)(strlit "bo")=Some(ValWord bo)).
{ rewrite(proj2(Yak _ _(proj1 block_output_name_checked)_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "bo")Ynq Yal=true)FromPre));exact Bo. }
assert(Jp:FLOOKUP(globals p)(strlit "journal")=Some(ValWord log)).
{ rewrite(proj2(Yak _ _(proj2(proj1 journal_globals_fixed))_ _ _ _ PreCode
(eq_refl:keeps_key(strlit "journal")Ydj Yal=true)FromPre));exact Journal. }
destruct(YWr start p lower bo M B U P Rp ltac:(lia)BoP)as(scratch&actual&ScratchEnd&LogEnd&Names).
destruct(Names _ _(reached_root YfP p))as(J0&_);rewrite Jp in J0;injection J0 as<-.
pose proof(CheckStorage storage ltac:(lia)Floor Order(conj Sl Rt))as Eb.
pose proof(LookupStorage storage Order Eb)as Eq.

set(regions:=YmN(Yo5 bs pl rows n bo arr tx log buf)key).
pose proof Lq as((_&_&_&_&_&_&_&_&Bq&Tq&_) &_).
pose proof(Yva input ctxt s0 k out _ q bs scratch D Ro
(Yn _ _ _ _ _ _ Site Second)Bq(proj2(proj2(Names _ _ Second))))as StartJ.
pose proof(YiMD pre m q bs tx log PreCode Fresh
(Yn _ _ _ _ _ _ A Second)Bq Tq ltac:(lia)Mq)as Old.

destruct(LookupCache ltac:(lia) (PriceCache ltac:(lia) (SeedCache tx log buf Journal Name Group)))as(Work&Cache).
destruct(admission_edit_cache input ctxt s0 k out p q e lower bs pl rows n bo arr tx log buf c dir floor key storage
D U P Ro Site Second Final Cut BoP(proj1(Names _ _ Second))ltac:(lia)ltac:(lia)ltac:(lia)Floor ltac:(lia)
(Low c InC)Buf ltac:(lia)Fit Q Sq Order ltac:(lia)ltac:(lia)Edits Lq Cq Eq(conj Mq Old)Work Cache)
as(Result&Live).
exists tx,log,buf;split.
- destruct Result as(_&_&_&_&_&_& (_&_&_&_&_&_&_&_&_&Te&_) &_);exact Te.
- refine(conj(proj1(Names _ _(cut_path_reaches _ _ _ _ _ Tail)))(conj(conj _ Result)Live)).
intros w W;apply Work;rewrite<- (YiMH q e(YP _ _(YP _ _(proj1 M)_ _ Rp)_ _ Second)Final);exact W.
Qed.
End QcSE.

Module QcSF.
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
Import QeK Qaq Qgb Qbf Qam Q0d QLu Qbg Qag Qaf Qab QdI Qu0 QcI QbD QgB.
Local Abbreviation getcode:=(Yh guestFn_get_code).
Import QMt QkZ Qbc Q85 QP4 QDZ Qvp Q5k QgK Q8e QAI QbM QlN QaAE Qgr QS6 QgD QcN Qas Qbt QzR Qbj Qa5 QuD Qcp QaA Q25 Q7w Qr2 QjI Qb9 Qnw QSK QzW QeP Qbd QM8 QiM Qoh Qbb QeI Q1c QaI Qfv QgL QajE Qbz.

Import Qb1 Qcl Qbs Qcj Qee QlF QQS Qan Qg6 Qcc.

Import Qct QPn QgE QgG Qaz Qcr QaC.
Lemma YiMJ bs pl rows n bo arr tx log builder:
Ydi(Ybq bs pl rows n log bo arr builder tx)tx log YJ.
Proof. left;right;right;right;left;right;auto. Qed.
Lemma YiMK {F}(s t:state 64 F)bs pl rows n bo arr tx log builder hp stop(blk:bool)spec item:
YaZ s bs pl rows n bo arr tx log builder ->Yo s hp ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
List.In spec(if blk then block_rows++[YaF]else tx_rows) ->
let base:=if blk then bs else tx in
record_offset spec+8<=(if blk then 80 else 72) ->Yan s base(record_offset spec)(Yx item) ->
YaP s hp item ->w2n hp<=w2n stop ->memaddrs t=memaddrs s ->be t=be s ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->(w2n a+8<=w2n log \/w2n log+YJ<=w2n a) ->memory t a=memory s a) ->
Yan t base(record_offset spec)(Yx item) /\YaP t stop item.
Proof.
intros(h&old&fresh&H&Al&Lim&BT&Th&BG&TG&Block&Tx&ND&Group&Bounds)Ptr BoLo ArrLo Member base Off Slot R Grow Dom Byte Keep.
unfold Yo in H;rewrite Ptr in H;injection H as<-.
pose proof Group as Gr.
assert(Rep:List.Forall2(YaR s base)(if blk then block_rows++[YaF]else tx_rows)(if blk then old else fresh))by(destruct blk;assumption).
destruct(Ybl s base _ _ spec Rep Member)as(pre&q&post&ListEq&Sq&_).
assert(I:List.In q(old++fresh))by(apply in_or_app;destruct blk;[left|right];rewrite ListEq;apply in_elt).
destruct(proj1 Gr q I)as(Fresh&Apart).
pose proof(YaQ s hp q Fresh)as Ready.
assert(E:item=q)by(apply(Ya7 s hp hp item q(proj1 R)Ready);pose proof(proj2 Slot);pose proof(proj2 Sq);congruence).
subst item.

split.
- destruct Slot as(D&Cell);split;[now rewrite Dom|unfold Yj in*;rewrite Keep;[exact Cell| | |]];
unfold base;destruct blk;rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- apply(Yqr t hp stop q Grow);apply(Yep s t hp q R Dom Byte).
assert(O:Ydi(Ybq bs pl rows n log bo arr builder tx)tx(n2w 88)(w2n bs+80-88)).
{ left;right;right;right;right;right;auto. }
intros b len a Seg[L End];pose proof Ready as(Base&W&Str&Contents).
destruct(YcA s hp _ _ _ _ Contents Base Str b len Seg)as(Low&Len&Roof).
pose proof(Apart _ _ _ _(YiMJ bs pl rows n bo arr tx log builder)Seg)as Outside.
specialize(Apart _ _ _ _ O Seg);unfold YU in Apart.
change(w2n(n2w 88:word 64))with 88 in Apart.
unfold YU in Outside;apply Keep;lia.
Qed.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Lemma YiML {F}(s t:state 64 F)bs pl rows n bo arr tx log builder:
YaZ s bs pl rows n bo arr tx log builder ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
(exists hp stop,Yo s hp/\Yo t stop/\w2n hp<=w2n stop) ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "bs")=FLOOKUP(globals s)(strlit "bs") ->
FLOOKUP(globals t)(strlit "ts")=FLOOKUP(globals s)(strlit "ts") ->
(forall h a,Yo s h ->w2n bs<=w2n a ->w2n a+8<=w2n h ->(w2n a+8<=w2n log \/w2n log+YJ<=w2n a) ->memory t a=memory s a) ->
Yaw s ->Yaw t.
Proof.
intros Group BoLo ArrLo(hp&stop&H&P&Le)Dom Byte GB GT Older Links b u B U.
pose proof Group as(h&old&fresh&Ptr&_&_&BT&Th&Bg&Tg&Block&Tx&_).
rewrite GB in B.
rewrite GT in U.
rewrite Bg in B;injection B as<-;rewrite Tg in U;injection U as<-.
unfold Yo in Ptr;rewrite H in Ptr;injection Ptr as<-.
destruct(Links bs tx Bg Tg)as(Floor&Fields&hb&q&Pb&Sb&Rb&Wb).
split;[|split].
- apply(YhD s t tx Floor);intros spec I.
pose proof(transaction_field_fits spec I).
unfold Yj;apply(Older hp _ H);rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
- intros spec I;destruct(Fields spec I)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
destruct(Ybl s tx _ _ spec Tx I)as(pre&item&post&Eq& (Sl&_)).
destruct(YiMK s t bs pl rows n bo arr tx log builder hp stop false spec r
Group H BoLo ArrLo I(transaction_field_fits spec I) (conj(proj1 Sl)Sr)Tr Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,r;exact(conj P(conj(proj2 St)Tt)).
- unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Bin:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(YiMK s t bs pl rows n bo arr tx log builder hp stop true _ q
Group H BoLo ArrLo Bin ltac:(change(72+8<=80);lia)Sb Rb Le Dom Byte(fun a=>Older hp a H))as(St&Tt).
exists stop,q;exact(conj P(conj St(conj Tt Wb))).
Qed.
End QcSF.

Module QcSG.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qar QDi Qgm Qcr QaC QgO Qb1 Qdc Qbt QcF Qbd QaW Qae Qad QZ Qbs Qcl Qaq QY QaH.
Open Scope N_scope.
Import QGN Qcj Qas QbA Qbb Qa5 QbR QbQ Qez Qb2y Qh5 Qe9 Qd7 QS1 Qdf Qhv QauA QQ.
Import Parameters.

Import QEU QGJ.
Import Ast.
Import QcE2 QiX QEY QT Qez Qac QN QJ Qaf QU Qcw Qaz QaQ Qab.

Import QcSF Qb2v Qgd Qct.
Theorem YiMM {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yj s tx 16=Word tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->

Yaw s ->Yaw t.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run Links.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(YYa(Yh guestFn_jset)s s t hp log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia)J Cap T K V(reached_root _ _)Run)
as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write).
assert(Hn:Yo en next)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yj en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact Slot| |];
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }

apply(Yce fin t Frame).
refine(YeoK bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le _
ltac:(intro E;discriminate E)Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body).
refine(YiML s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low ltac:(lia)
(ex_intro _ hp(ex_intro _ next(conj H(conj Hn(proj1 Span)))))Dom Byte _ _ _ Links).
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- intros h x Ph _ End Away;unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
apply Write;lia.
Qed.
End QcSG.

Module QcSH.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qar QDi Qgm Qcr QaC QgO Qb1 Qdc Qbt QcF Qbd QaW Qae Qad QZ Qbs Qcl Qaq QY QaH.
Open Scope N_scope.
Import QGN Qcj Qas QbA Qbb Qa5 QbR QbQ Qez Qb2y Qh5 Qe9 Qd7 QS1 Qdf Qhv QauA QQ.
Import Parameters.

Import QEU QGJ.
Import Ast.
Import QcE2 QiX QEY QT Qez Qac QN QJ QU Qcw Qaz QaQ Qab QcE3 QcE4 QAa Qbo QaB Qeb QaW Qaf Qay.
Import extra.

Import QcSG Qct Qgd.
Theorem YiMN {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value:
mapped s ->Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
query_owned extra key ->evaluate(YDV TransactionWrite expr out,s)=(None,t) ->

Yaw s ->Yaw t.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run Links.
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybl _ _ _ _ _ Tr Member)as(xs&item&ys&Eq&Slot&_).
set(tab:=Yx item)in*.
assert(Dst:eval s(YDW TransactionWrite)=Some(ValWord tab))
by(exact(YBR s "ts" tx 16 tab Ts Slot)).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YDW TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).

apply(Yce z(set_locals(locals s)z)eq_refl).
exact(YiMM en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap(proj2 Slot)eq_refl eq_refl eq_refl Q Body
(Yce s en eq_refl Links)).
Qed.
End QcSH.

Module QcSI.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qb2 Qbd Qar Qez QY QT QU QML QZ Qcl Qb4Y QaC Qth QkU Qb2u QQ Qbb QEU Qbpk Qbs ProtectedGlobal Qb9 QLM QaI QN Qaq Qas QaQ Qad Qbt QaW Qcp Qb4X Qcj Qct Qgm.
Import QjI Qa5 QHU QGp QeP.
Open Scope N_scope.
Lemma YiMO {F}(s:state 64 F)hp row key next arrays:
w2n hp<=w2n(array_keys arrays) ->YXs hp row key ->YaP s next(YdA row arrays) ->w2n hp<=w2n next ->
YXs next(YdA row arrays)key.
Proof.
intros Start(stop&Ak&Az&End&Top&Apart)((_&_&_&_&_&_&_&_&pos&z&ls&free&Lay&_) &_)Grow.
destruct Lay as((Head&NodeEnd&OrdEnd) &Key&KeyEnd&_).
exists stop;refine(conj Ak(conj Az(conj End(conj(N.le_trans _ _ _ Top Grow)_)))).
intros b len Seg;destruct Seg as[(-> & ->)|[(-> & ->)|[(-> & ->)|(-> & ->)]]].
- apply Apart;left;auto.
- left;exact(N.le_trans _ _ _ Top Start).
- left;cbn[YdA Yx table_arrays_at array_keys array_nodes array_order]in*;lia.
- left;cbn[YdA Yx table_arrays_at array_keys array_nodes array_order]in*;lia.
Qed.
Local Opaque evaluate Yi guestAst.

Local Lemma transaction_field_fits spec:List.In spec tx_rows ->record_offset spec+8<=72.
Proof.
cbn[tx_rows List.In];intros[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]];vm_compute;discriminate.
Qed.

Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydi(Ybq bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).
Lemma YiMP(s t:state 64 F) (in_block:bool)row tab key value ret:
Ycx bs pl rows count bo arr tx log buf extra s ->Yaw s ->
(in_block=true ->row=YaF) ->List.In row(if in_block then block_rows++[YaF]else tx_rows) ->
Yj s(if in_block then bs else tx)(record_offset row)=Word tab ->mapped s ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
w2n key+record_key_size row<=dimword 64 ->
(forall a,Ycy key(record_key_size row)a ->exists b len,extra b len/\YB b len a) ->
evaluate(Yh guestFn_htab_set,s)=(Some(panSem.Return ret),t) ->
Yzd s tx log ->Yzd t tx log.
Proof.
intros Layout;pose proof(proj1 Layout)as Active;destruct Layout as((hp&old&fresh&H&Al&Limit&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Group&Bounds) &Ext&Apart).
intros Links BlockOnly Member Slot M T K V Fit Covered Run.
set(combined:=fun b len=>regular b len \/extra b len).
assert(Full:YcY s hp combined(old++fresh)).
{ split;[|exact(proj2 Group)];intros r I;destruct(proj1 Group r I)as(R&A).
split;[exact(YaQ s hp r R)|intros b len c k[O|E]Seg;[exact(A b len c k O Seg)|exact(Apart hp old fresh H Block Tx Group r I b len c k E Seg)]]. }
assert(Range:forall b len,combined b len ->88<=w2n b/\24<=len/\w2n b+len<=w2n hp)
by(intros b len[B|E];[apply Bounds|apply(Ext hp H)];assumption).
assert(Query:forall a,Ycy key(record_key_size row)a ->exists b len,combined b len/\YB b len a)
by(intros a Q;destruct(Covered a Q)as(b&len&E&C);exists b,len;exact(conj(or_intror E)C)).
set(specs:=if in_block then block_rows++[YaF]else tx_rows)in*.
set(owner:=if in_block then bs else tx)in*.
assert(Sel:exists pre item post,old++fresh=pre++item::post/\YaR s owner row item).
{ unfold specs in Member;unfold owner;destruct in_block.
- destruct(Ybl _ _ _ _ _ Block Member)as(pre&item&post& -> &Binding).
exists pre,item,(post++fresh);split;[rewrite<-app_assoc;reflexivity|exact Binding].
- destruct(Ybl _ _ _ _ _ Tx Member)as(pre&item&post& -> &Binding).
exists(old++pre),item,post;split;[rewrite app_assoc;reflexivity|exact Binding]. }
destruct Sel as(pre&item&post&ListEq& ((_&Field) &Size&Str)).
rewrite Slot in Field;injection Field as Addr. rewrite ListEq in Unique,Full.
assert(Arg:Ya s(strlit "t")(Yx item))by(congruence).

destruct(Links bs tx Bs Ts)as(Floor&Fields&hb&br&Pb&Sb&Rb&Wb).
unfold Yo in Pb;rewrite H in Pb;injection Pb as<-.
assert(Live:YaP s hp item).
{ pose proof(proj1(proj1 Full item ltac:(apply in_elt)))as Ready.
unfold owner in Slot;unfold specs in Member;destruct in_block.
- specialize(BlockOnly eq_refl);subst row.
assert(E:item=br)by(apply(Ya7 s hp hp item br Ready(proj1 Rb));
pose proof(proj2 Sb);change(Yj s bs 72=Word tab)in Slot;congruence).
now subst item.
- destruct(Fields row Member)as(hr&r&Pr&Sr&Tr).
unfold Yo in Pr;rewrite H in Pr;injection Pr as<-.
assert(E:item=r)by(apply(Ya7 s hp hp item r Ready(proj1 Tr));congruence).
now subst item. }
destruct(YeoJ s t hp combined pre item post key value ret M Arg K V Unique Range
ltac:(rewrite Size;intros a Q;destruct(Query a Q)as(b&len&O&C);exists b,len;split;[left;exact O|exact C])
ltac:(rewrite Size;exact Fit)H Al Limit Live Full Run)as(stop&a&P&Align&Span&Origin&New&Kept&Keep).
assert(W:forall b len x,combined b len ->YB b len x ->memory t x=memory s x)
by(intros;apply(Keep b len x);[left;assumption|assumption]).
pose proof(proj1(evaluate_invariants _ _ _ _ Run))as Dom.
pose proof(Yczl s t ret(proj1 M)Run)as Gl.
assert(Bt:FLOOKUP(globals t)(strlit "bs")=Some(ValWord bs))by(rewrite Gl by(unfold YwA;cbn[List.map List.In];tauto);exact Bs).
assert(Tt:FLOOKUP(globals t)(strlit "ts")=Some(ValWord tx))by(rewrite Gl by(unfold YwA;cbn[List.map List.In];tauto);exact Ts).
assert(Bframe:YnA s t bs 80).
{ split;[exact Dom|intros c C;apply(W bs 80 c);[left;left;left;auto|exact C]]. }
assert(Tframe:YnA s t tx 72).
{ split;[exact Dom|intros c C;apply(W tx 72 c);[left;right;auto|exact C]]. }

destruct(evaluate_invariants _ _ _ _ Run)as(_&_&Byte&_).

intros(Hist&num&Count&Room&Targets).
assert(Check:globals_check journal_key(routine_keeps_global journal_key 16) (Yh guestFn_htab_set)=true)
by(vm_compute;reflexivity).
assert(Ct:FLOOKUP(globals t)journal_key=Some(ValWord num)).
{ rewrite(globals_check_sound journal_key _(@YvW F journal_key 16)_ Check s t _(proj1 M)Run);exact Count. }
assert(Cells:forall off,off+8<=72 ->Yj t tx off=Yj s tx off).
{ intros off FitO;unfold Yj;apply(proj2 Tframe);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Log:combined log YJ)by(left;left;right;right;right;left;right;auto).
destruct(Range _ _ Log)as(_&_&LogEnd).
assert(Record:forall i off,w2n i<w2n num ->off+8<=32 ->
Yj t(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off Lt FitO.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yj;apply(W _ _ _ Log);unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- intros hp0 c H0 C0 off I.
unfold Yo in H0,P;rewrite P in H0;injection H0 as<-.
rewrite Ct in C0;injection C0 as<-.
destruct(Hist hp num H Count off I)as(r&S&Tr&Away&Saved).
assert(Off:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
assert(KeyFrame:forall i o,w2n i<w2n num ->(o=0 \/o=8) ->
Yj t(YgQ log i)o=Yj s(YgQ log i)o).
{ intros i o Lt Case;apply Record;clear - Lt Case;lia. }
destruct(bool_decide(Yx item=Yx r))eqn:Match.
+apply bool_decide_spec in Match.
assert(E:r=item)by(exact(Ya7 s hp hp r item(proj1 Tr)(proj1 Live)(eq_sym Match))).
subst r;exists(YdA item a);split;[rewrite Cells by exact Off;exact S|].
split;[exact New|split].
*intros b len b' len' [-> ->]Seg;apply(proj2(proj1 Kept(YdA item a)ltac:(apply in_elt))
_ _ _ _ Log Seg).
*refine(YKZ s t log(w2n num)(w2n num)hp stop item(YdA item a)
(N.le_refl _)eq_refl KeyFrame _ Saved).
intros ky Region;destruct Origin as[Same|Fresh].
-- rewrite Same;exact(Y7p hp item ky stop Region(proj1 Span)).
-- exact(YiMO t hp item ky stop a Fresh Region New(proj1 Span)).
+assert(Ne:Yx item<>Yx r)by(intro E;assert(Bb:bool_decide(Yx item=Yx r)=true)by(now apply bool_decide_spec);congruence).
exists r;split;[rewrite Cells by exact Off;exact S|].
split;[|exact(conj Away(YKZ s t log(w2n num)(w2n num)hp stop r r
(N.le_refl _)eq_refl KeyFrame(fun k R=>Y7p hp r k stop R(proj1 Span))Saved))].
apply(Yqr t hp stop r(proj1 Span));apply(Yep s t hp r Tr Dom Byte).
intros b len x Seg InX.
assert(Ij:List.In off[16;32;48;64;24;56])by(clear - I;destruct I as[<-|[<-|[<-|[]]]];cbn[List.In];tauto).
destruct(journal_row off Ij)as(spec&Mem&Eq).
destruct(Ybl s tx _ fresh spec Tx Mem)as(xs&q&ys&E& ((_&Gq) &_)).
assert(InQ:List.In q(old++fresh))by(apply in_or_app;right;rewrite E;apply in_elt).
change(Yj s tx(record_offset spec)=Word(Yx q))in Gq;rewrite Eq in Gq.
assert(EqR:r=q)by(apply(Ya7 s hp hp r q(proj1 Tr)
(YaQ s hp q(proj1(proj1 Group q InQ))));congruence).
subst q;rewrite ListEq in InQ;apply in_app_iff in InQ.
apply(Keep b len x);[right;exists r;split;[|exact Seg]|exact InX].
apply in_or_app;destruct InQ as[L|[E1|R]];[auto|subst r;congruence|auto].
- exists num;refine(conj Ct(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tb&ky&val&Cell&K0&V0&off&I&D&Sl).
exists tb,ky,val;rewrite !Record by(clear - Lt;lia).
refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split;[now rewrite Dom|]].
rewrite Cells;[exact Sl|clear - I;destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End OrdinaryMarks.
End QcSI.

Module QcSJ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import Qeb Qgd Qcw Qbd Qar Qez QY QT QU Qno Qcl QkU QED QaH QQ QEU QEY Qav7 Qbs QJ Qac QHL QLM QcSI QGp QN Qaq Qas Qaz QaQ Qad Qbt QaW Qcp Qct.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YBr {F}(s t:state 64 F)tx log:
Yl t=Yl s ->Yzd s tx log ->Yzd t tx log.
Proof.
intros Frame(Old&n&Count&Room&Target).
split.
- intros h c H C off I.
change(Yo(Yl t)h)in H.
change(FLOOKUP(globals(Yl t))journal_key=Some(ValWord c))in C.
rewrite Frame in H,C.
destruct(Old h c H C off I)as(r&Sl&Ready&Apart&Keys).
exists r;split;[change(Yj(Yl t)tx off=Word(Yx r));rewrite Frame;exact Sl|].
refine(conj(Yh3 s t h r Frame Ready)(conj Apart _)).
change(YkS(Yl t)log(w2n c)h r);rewrite Frame;exact Keys.
- exists n;split;[rewrite(f_equal globals Frame:globals t=globals s);exact Count|].
split;[exact Room|].
change(Yss(Yl t)log(w2n n)(fun tab _=>exists off,List.In off[16;48;64] /\Yan(Yl t)tx off tab)).
rewrite Frame;exact Target.
Qed.
Section OrdinaryMarks.
Context {F:Type}(bs pl rows count bo arr tx log buf cell directory:word 64)(floor:N).
Variable extra:word 64->N->Prop.
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydi(Ybq bs pl rows count log bo arr builder tx)tx).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows count bo arr tx log buf cell directory floor).

Local Abbreviation Lyt:= (Ycx bs pl rows count bo arr tx log buf extra).
Lemma YiMQ(s t:state 64 F)addr ret:
mapped s ->Lyt s ->Yaw s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t) ->
Yzd s tx log ->Yzd t tx log.
Proof.
intros M Layout Links Addr[Fit Query]Run Old.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&Bs&_&Block&_) &_).
assert(In:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block In)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)Bs Slot Run)
as(ent&fin&v&key&En&Exit&Bind&T&K&V&Body).
unfold Ya in Bind,Addr;rewrite Addr in Bind;injection Bind as<-.
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent bs 72=Word(Yx item))
by(change(Yj(Yl ent)bs 72=Word(Yx item));rewrite En;exact(proj2 Slot)).

assert(Le:Yaw ent)by exact(Yce s ent En Links).
apply(YBr fin t tx log Exit).
exact(YiMP bs pl rows count bo arr tx log buf extra ent fin true YaF(Yx item)addr(n2w 1)v
L Le(fun _=>eq_refl)In SlotE Me T K V Fit Query Body(YBr s ent tx log En Old)).
Qed.
Lemma YiMR(s t:state 64 F)addr:
mapped s ->Lyt s ->Yaw s ->
Ya s(strlit "addr")addr ->query_owned extra addr ->
evaluate(YdX 8 "addr",s)=(None,t) ->
Yzd s tx log ->Yzd t tx log.
Proof.
intros M Layout Links Addr[Fit Query]Run Old.
pose proof Layout as((hp&old&fresh&_&_&_&_&_&_&Ts&_&Tx&_) &_).
set(row:=Build_record_table 8 20 24 32).
assert(In:List.In row tx_rows)by(left;reflexivity).
destruct(Ybl s tx _ fresh row Tx In)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr Run)
as(ent&fin&v&T&K&V&En&Body&Exit).
assert(L:Lyt ent)by(change(Lyt(Yl ent));rewrite En;exact Layout).
assert(Me:mapped ent)by(change(mapped(Yl ent));rewrite En;exact M).
assert(SlotE:Yj ent tx 8=Word(Yx item))
by(change(Yj(Yl ent)tx 8=Word(Yx item));rewrite En;exact(proj2 Slot)).

assert(Le:Yaw ent)by exact(Yce s ent En Links).
apply(YBr fin t tx log Exit).
exact(YiMP bs pl rows count bo arr tx log buf extra ent fin false row(Yx item)addr(n2w 1)v
L Le(ltac:(intro E;discriminate E))In SlotE Me T K V Fit Query Body(YBr s ent tx log En Old)).
Qed.
Local Abbreviation opt:= (Yh guestFn_get_account_optional).
Local Abbreviation owns_words s t:= (forall b len a,extra b len ->YB b len a ->memory t a=memory s a).

Hypothesis CellFit:w2n cell+8<=w2n bs.
Hypothesis BufFit:w2n buf+64<=w2n tx.
Hypothesis KeyFit:w2n(YE bs)+52<=w2n tx.
Theorem YiMS(s t:state 64 F)addr rv:
mapped s ->Lyt s ->scan s ->Yeg tx log s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
(forall u v r,reached opt s after_block_read u ->Lyt u ->scan u ->Yeg tx log u ->
evaluate(after_block_read,u)=(Some(panSem.Return r),v) ->clock t<=clock v ->
Lyt v/\scan v/\Yeg tx log v) ->
evaluate(opt,s)=(Some(panSem.Return rv),t) ->
Lyt t/\scan t/\Yeg tx log t.
Proof.
intros M L C Links Q Addr Witness Run.
refine(owned_catalog_optional_observer extra(fun u=>Lyt u/\scan u/\Yeg tx log u)
_ _ _ s t addr rv M(conj L(conj C Links))Q Addr _ Run).
- intros u v Frame(Lu&Cu&W);split.
+change(Lyt(Yl v));rewrite Frame;exact Lu.
+split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
exact(conj(Yce u v Frame(proj1 W))(YBr u v tx log Frame(proj2 W))).
- intros u v key Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_transaction_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(YeoM bs pl rows count bo arr tx log buf extra u v key Mu Lu(proj1 W)K Covered Mark)(YiMR u v key Mu Lu(proj1 W)K Covered Mark(proj2 W))))).
- intros u v key r Mu(Lu&Cu&W)Covered K Mark.
destruct(ordinary_record_mark bs pl rows count bo arr tx log buf cell directory floor extra CellFit BufFit KeyFit u v key r Mu Lu Cu K Covered Mark)as(Lv&Cv&Keep).
exact(conj Lv(conj Cv(conj(YeoL bs pl rows count bo arr tx log buf extra u v key r Mu Lu(proj1 W)K Covered Mark)(YiMQ u v key r Mu Lu(proj1 W)K Covered Mark(proj2 W))))).
- intros u v r Here(Lu&Cu&W)Body Time;exact(Witness u v r Here Lu Cu W Body Time).
Qed.
End OrdinaryMarks.
End QcSJ.

Module QcSK.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Qgd QcQF QcSH QaB Qez QY QT Qaag QU QVj QcN QaC QQ QEU Q6x QcE5 QEY Qac Qag QHL QcS6 QLM QcSJ QgB Qaak Qaz QaQ Qbt QaW QbP8 QRg QAa QcK.
Open Scope N_scope.
Import Parameters.

Import Ast.
Import extra.
Definition YiMT {F}:=
forall(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra expr out key value,
mapped s ->Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
eval s expr=Some(ValWord key) ->eval s out=Some(ValWord value) ->
query_owned extra key ->evaluate(YDV TransactionWrite expr out,s)=(None,t) ->

Yeg tx log s ->Yzd t tx log.
Section SenderCommit.
Context {F:Type}(bs pl rows n bo arr tx log buf cell dir:word 64)(floor:N)(extra:word 64->N->Prop)(key storage:word 64).
Hypothesis Writer:YiMT(F:=F).
Local Abbreviation layout:= (Ycx bs pl rows n bo arr tx log buf extra).
Local Abbreviation scan s:= (withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor).
Definition YiMU(s:state 64 F):=
layout s/\scan s/\ FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
Yj s tx 32=Word storage/\ Yd6 s storage.
Theorem YiMV(s t:state 64 F)val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
query_owned extra key ->YiMU s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(Yh guestFn_modify_state_commit,s)=(Some(panSem.Return ret),t) ->
Yeg tx log s ->YiMU t/\Yeg tx log t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
set(kept:=Yeg(F:=F)tx log).
set(P:=fun u:state 64 F=>exists v,mapped v/\Yy u=Yy v/\memaddrs u=memaddrs v/\be u=be v/\YiMU v/\kept v).
assert(Get:forall u,P u ->YiMU u/\kept u).
{ intros u(v&Mv&Data&Dom&Byte& (Lv&Cv&J&Cap&Sl&Rt) &W).
destruct(ordinary_lookup_data v u bs pl rows n bo arr tx log buf extra cell dir floor Mv Data Dom Byte Lv Cv)as(Lu&Cu).
pose proof(f_equal fst Data:memory u=memory v)as Mem;pose proof(f_equal snd Data:globals u=globals v)as Gl.
split;[unfold YiMU,Yd6,Yj in*;rewrite Mem,Gl;auto 9|].
split;[exact(YG3 v u Data Dom Byte(proj1 W))|].
exact(YiM5 v u bs pl rows n bo arr tx log _(proj1 Lv) (proj1 W)ltac:(lia)ltac:(lia)
ltac:(rewrite Gl;reflexivity)ltac:(rewrite Gl;reflexivity)Dom Byte ltac:(intros;rewrite Mem;reflexivity) (proj2 W)). }
assert(Build:forall u,mapped u ->YiMU u ->kept u ->P u).
{ intros u Mu I W;exists u;auto 8. }
assert(Data:Yd4e P).
{ intros u v Mem Gl Dom Be(x&Mx&D&B&E&Invx&W);exists x;unfold Yy in*;rewrite Mem,Gl,Dom,Be;auto 8. }
apply Get;unshelve refine(Yg3a P key Data _ _ s t val ret M(Build s M Inv Links)Addr Value Run).
- intros u v e1 e2 value Mu Pu A V Write.
destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
destruct(ordinary_sender_write_call u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write)as(Lv&Cv&Jv&Capv&Store&Words).
destruct(Store storage Sl)as(Sv&Root).
apply Build;[exact(YQ _ _ _ _ Write Mu)|unfold YiMU,Yd6;rewrite Root;auto 8|].
split;[exact(YiMN u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write(proj1 W))|].
exact(Writer u v bs pl rows n bo arr tx log buf cell dir floor extra e1 e2 key value
Mu Lu Cu Low Past Tx Floor Cell Buf Code J Cap A V Q Write W).
- intros u v rv Mu Pu Clear;destruct(Get u Pu)as((Lu&Cu&J&Cap&Sl&Rt) &W).
pose proof Lu as((h&os&fs&Hp&Al&Lim&Bf&Tf&Bs&Ts&Bl&Tr&_) &_).
set(peer:=Build_record_table 32 20 24 8).
assert(InPeer:List.In peer tx_rows)by(unfold tx_rows,peer;cbn[List.In];tauto).
destruct(Ybl _ _ _ _ _ Tr InPeer)as(xs&q&ys&Eq& (Access&Field) &_).
assert(Empty:Y2N u)by(exists tx,storage;exact(conj Ts(conj(conj Access Sl)Rt))).
pose proof(YO9 u v rv Mu Empty Clear)as E.
destruct(evaluate_invariants _ _ _ _ Clear)as(D&_&B&_);apply(Data u v(f_equal fst E)(f_equal snd E)D B Pu).
Qed.
Lemma YiMW(u v:state 64 F):
Yl v=Yl u ->YiMU u ->YiMU v.
Proof.
intros Frame(Lu&Cu&J&Cap&Sl&Rt);split.
- change(layout(Yl v));rewrite Frame;exact Lu.
- split;[exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ Frame Cu)|].
change(FLOOKUP(globals(Yl v))(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals(Yl v))(strlit "journal_cap")=Some(ValWord(n2w YbE)) /\
Yj(Yl v)tx 32=Word storage/\Yd6(Yl v)storage).
rewrite Frame;exact(conj J(conj Cap(conj Sl Rt))).
Qed.
Theorem YiMX(s t:state 64 F)val ret:
mapped s ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
query_owned extra key ->YiMU s ->Ya s(strlit "addr")key ->Ya s(strlit "a")val ->
evaluate(YwG,s)=(Some(panSem.Return ret),t) ->
Yeg tx log s ->YiMU t/\Yeg tx log t.
Proof.
intros M Low Past Tx Floor Cell Buf Code Q Inv Addr Value Run Links.
destruct(YaD _ _ s t ret(eq_refl:falls_through(Yzk(strlit "modify_state_commit")
[panLang.Var panLang.Local(strlit "addr");panLang.Var panLang.Local(strlit "a")])=true)Run)as(u&Call&End).
destruct(Yd4k s u(strlit "modify_state_commit") (panLang.Var panLang.Local(strlit "addr")) (panLang.Var panLang.Local(strlit "a")) (Yh guestFn_modify_state_commit)key val
(proj1 M)ltac:(vm_compute;reflexivity)Addr Value Call)as(en&fin&rv&Body&A&V&Entry&Exit).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
destruct(YiMV en fin val rv Me Low Past Tx Floor Cell Buf Code Q
(YiMW s en Entry Inv)A V Body(conj(Yce s en Entry(proj1 Links))(YBr s en tx log Entry(proj2 Links))))as(I&W).
pose proof(eq_trans(YjD _ _ _ _ End)Exit)as Last.
split;[exact(YiMW fin t Last I)|].
exact(conj(Yce fin t Last(proj1 W))(YBr fin t tx log Last(proj2 W))).
Qed.
End SenderCommit.
End QcSK.

Module QcSL.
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
Import Qb1 QY QNG QML QZ QaC Qth QkU QLM QPP QN Qaq Qas QaQ Qad QaW Qct.
Open Scope N_scope.

Local Opaque evaluate guestAst Yi.

Lemma YiMY {F}(e site:state 64 F)bs pl rows count bo arr tx log builder hp top:
YaZ e bs pl rows count bo arr tx log builder ->
Yaw e ->w2n bs<=w2n log ->w2n log+YJ<=w2n tx ->
FLOOKUP(globals site)journal_key=FLOOKUP(globals e)journal_key ->
Yo e hp ->Yo site top ->w2n hp<=w2n top ->
memaddrs site=memaddrs e ->be site=be e ->
(forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory site a=memory e a) ->
Yzd e tx log ->Yzd site tx log.
Proof.
intros(h&_&_&Ptr&_&_&_&Bound&Bs&Ts&_)Links Low Below Key H Last Grow D B Keep
(Old&n&Count&Room&Targets).
pose proof(proj1(Links bs tx Bs Ts))as Fields.
unfold Yo in H,Ptr;rewrite H in Ptr;injection Ptr as Eq;subst h.
assert(Next:FLOOKUP(globals site)journal_key=Some(ValWord n))by now rewrite Key.
assert(Cells:forall off,off+8<=72 ->Yj site tx off=Yj e tx off).
{ intros off Fit;unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
assert(Record:forall i off,w2n i<w2n n ->off+8<=32 ->
Yj site(YgQ log i)off=Yj e(YgQ log i)off).
{ intros i off Lt Fit.
destruct(YxY log i ltac:(lia)ltac:(pose proof(w2n_lt hp);lia))as(A&Z).
unfold Yj;apply Keep;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
split.
- refine(YeZi e site tx log hp n top n H Count(N.le_refl _)Old Last Grow Next D B _ Cells _).
+intros off r I S T b len x Seg In.
destruct(YBL e hp r b len T Seg)as(L&_&Upper).
pose proof(YtS e hp r b len(proj1 T)Seg)as Min.
assert(Floor:w2n tx+72<=w2n(Yx r)).
{ destruct I as[<-|[<-|[<-|[]]]].
- exact(Fields(Build_record_table 16 20 24 32)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 48 32 32 8)_ ltac:(cbn[tx_rows List.In];tauto)S).
- exact(Fields(Build_record_table 64 52 56 8)_ ltac:(cbn[tx_rows List.In];tauto)S). }
unfold YB in In;apply Keep;lia.
+intros i off Lt Fit;apply Record;lia.
- exists n;refine(conj Next(conj Room _)).
intros i Lt;destruct(Targets i Lt)as(tab&key&val&Cell&K&V&off&I&Dom&Slot).
exists tab,key,val;rewrite !Record by lia.
refine(conj Cell(conj K(conj V _)));exists off;split;[exact I|split;[now rewrite D|]].
rewrite Cells;[exact Slot|destruct I as[<-|[<-|[<-|[]]]];lia].
Qed.
End QcSL.

Module QcSM.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qs7 QcQE Qgd QcQD QbJ QbV Qar Qez QT Qaag QU Qan Qbh Qaj QaC QQ QcB QEU Qb2c QGJ QSM Quw QEY Qab Qai QJ QbWi Qac QHL QcS6 QcSL QLM Qfd Qaa QN QbWh QcE0 QG Qaz Qad Qam Qct Qae.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Import extra.
Definition YiMZ(start:state 64 HostMemory.HostMemory)lower:=
forall s t bs pl rows n bo arr tx log buf cell directory floor(extra:word 64->N->Prop)nib addr rv,
reached QG.entry_call start(Yh guestFn_get_account)s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
Yaw s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(Yh guestFn_get_account,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yzd s tx log ->Yzd t tx log.

Theorem YiMa input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key(regions:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start Yas out ->reached Yas out(YqC balance)s ->
(forall en nib,reached Yas out(Yh guestFn_get_account)en ->
FLOOKUP(globals en)YaH=Some(ValWord nib) ->w2n nib+64<=w2n bs ->
forall b len,regions b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n YG<=w2n bs ->w2n bs<=floor ->w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->
w2n(YE bs)+52<=w2n tx ->w2n bs+80<=w2n key ->query_owned regions key ->Ya s(strlit "addr")key ->
Ycx bs pl rows n bo arr tx log buf regions s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
evaluate(YqC balance,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YiMZ start lower ->w2n bs+80<=w2n log ->w2n log+YJ<=w2n tx ->
Yeg tx log s ->exists mid fin,reached(YqC balance)s YwG mid/\
evaluate(YwG,mid)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\
Ycx bs pl rows n bo arr tx log buf regions mid/\
withdrawal_scan_catalog mid bs pl rows n bo arr tx log buf cell dir floor/\
Yeg tx log mid/\
Ya mid(strlit "addr")key/\ (exists copied,Ya mid(strlit "a")copied) /\
forall storage,w2n bs<=w2n tx ->w2n tx+72<=w2n storage ->YhC tx storage s ->YhC tx storage mid.
Proof.
intros D start U P Out Site EF SB Floor Cell Buf Key Fit Q Addr Layout Scan Run Cut Getter LowJ HighJ(Links&J0).
pose proof(Yn _ _ _ _ _ _ Out Site)as R.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M R)as Ms.
pose proof(reached_root(YqC balance)s)as Self;rewrite sender_edit_shape in Self at 2;rewrite sender_edit_shape in Run.
destruct(YeN _ _ _ _ _ _ _ _ _ _ Self Run)
as(vs&pc&ls&rt&value&z&fin&Args&Look&Enter&Get&Next&Rest&Exit&Time).
assert(Fn:FLOOKUP Yi(strlit "get_account")=Some([(strlit "addr",One)],(Yh guestFn_get_account,One)))by(vm_compute;reflexivity).
pose proof(Yai s _ _ _ _ _ _ _ _(proj1 Ms)Fn Look)as ->.
rewrite(proj1 Ms)in Look;destruct(Yd1 _ _ _ _ _ _ _ _ Fn Look)as(v& -> &Name&_).
cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(YEf input ctxt s0 k out _ en D Out(Yn _ _ _ _ _ _ Site Enter))as(owner&nib&B&Nib&Nlo).
pose proof Layout as((_&_&_&_&_&_&_&_&Bs&_) &_);change(FLOOKUP(globals s)(strlit "bs")=Some(ValWord owner))in B;rewrite Bs in B;injection B as<-.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).
pose proof(evaluate_clock _ _ _ _ Rest)as Rem;change(clock fin<=clock z)in Rem.
destruct(YiIJ input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce(Yce s en eq_refl Links)Q Name Get ltac:(lia))
as(Lz&Cz&Kz).
assert(Je:Yzd en tx log).
{ exact(YiM5 s en bs pl rows n bo arr tx log _(proj1 Layout)Links ltac:(lia)HighJ
eq_refl eq_refl eq_refl eq_refl(fun _ _=>eq_refl)J0). }
pose proof(Getter en z bs pl rows n bo arr tx log buf cell dir floor regions nib key value
(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce(Yce s en eq_refl Links)Q Name Get ltac:(lia)
LowJ HighJ Je)as Jz.
assert(Amount:YgPc b balance).
{ intros Bal x X;apply(YgPf start s balance(proj1 M)R Bal x);unfold b in X;cbn[set_var set_locals locals]in X;rewrite FLOOKUP_UPDATE in X;exact X. }
pose proof Lz as(Group&Bounds&_);pose proof Group as(h&_&_&Hp&_&Limit&_).
destruct(YhlY _ s b fin balance h rv Ms Next Hp Limit Amount Rest)as(mid&At&Commit& (G&Old) &Room&Copied&LocalAddr).
pose proof(path_mapped _ _ _ _ Ms Next)as Mb.
pose proof(path_mapped _ _ _ _ Ms At)as Mm.
set(top:=Yab h(n2w 56))in*.
assert(Ht:Yo mid top)by(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity).
assert(Cb:withdrawal_scan_catalog b bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame z b _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Cz)).
assert(Dm:memaddrs mid=memaddrs b)by(rewrite(proj2 Mm);exact(eq_sym(proj2 Mb))).
assert(Be:be mid=be b)by(rewrite(Qbh.reached_byte_order _ _ _ _ At);symmetry;exact(Qbh.reached_byte_order _ _ _ _ Next)).
destruct(active_catalog_older_frame b mid h top bs pl rows n bo arr tx log buf cell dir floor Mb Group Cb Hp Ht
ltac:(apply aligned_align)ltac:(lia)Dm Be(fun a _ E=>Old a E)
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite G,FLOOKUP_UPDATE;reflexivity))as(Gm&Cm).
exists mid,fin;split;[exact At|split;[exact Commit|split;[exact Exit|split;[exact Time|split]]]].
- exact(YZA b mid bs pl rows n bo arr tx log buf regions h top Lz Gm Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)).
- split;[exact Cm|split].
+split;[|refine(YiMY z mid bs pl rows n bo arr tx log _ h top Group Kz ltac:(lia)HighJ
_ Hp Ht ltac:(lia)Dm Be(fun a _ E=>Old a E)Jz);
rewrite G,FLOOKUP_UPDATE;reflexivity].
refine(Y5F b mid bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group Gm h top Hp Ht
ltac:(lia)Dm Be _(Yce z b eq_refl Kz)).
intros hh x Hh _ Ex;change(Yo z hh)in Hh;unfold Yo in Hh;rewrite Hp in Hh;injection Hh as<-;exact(Old x Ex).
+split.
*unfold Ya;rewrite LocalAddr;unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact Addr.
*split;[exists h;exact Copied|]. intros storage Ltx Above Empty.
pose proof(ordinary_account_storage input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell dir floor regions nib key storage value
D(Yn _ _ _ _ _ _ R Enter)Nib Nlo SB ltac:(lia)ltac:(lia)
(EF en nib(Yn _ _ _ _ _ _ Site Enter)Nib Nlo)Cell Buf Key U P Layout Ce Q Name Get ltac:(lia)Ltx Above Empty)as Ez.
exact(Yemq bs pl rows n bo arr tx log buf storage regions b mid h Lz Hp Ltx Above Ez(fun a _ E=>Old a E)).
Qed.
End QcSM.

Module QcSN.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import Ast.
Import QcQD Qcw Qar Qez Qsr Qd7 Qsd QT Qah QU Qan Qaj QaC QkU QQ QcB QEU QGJ QEY Qab Qai Qaf QJ QHL QcSL QcSJ Qaa QN QG Qaz QaQ Qad QnR Qf7 Qgg Qh8.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Import lemmas.
Import panLang.
Import Parameters SourceSemantics.
Import alignment.
Local Abbreviation code_row:=(Build_record_table 40 52 56 8).
Local Abbreviation getcode:=(Yh guestFn_get_code).
Theorem YiMb input ctxt s0 k en last lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start after_block_read en ->FLOOKUP(globals en)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->
w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra en ->
withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell directory floor ->
evaluate(after_block_read,en)=(Some(panSem.Return rv),last) ->lower<=clock last ->
w2n bs<=w2n log ->w2n log+YJ<=w2n tx ->
Ycx bs pl rows n bo arr tx log buf extra last/\
withdrawal_scan_catalog last bs pl rows n bo arr tx log buf cell directory floor/\
(Yeg tx log en ->Yeg tx log last).
Proof.
intros D start At Nib NB SB NF SF EF U P(G&Bounds&ExtraApart)
(hp&segments&records&zones&Dir&Snap&Ix&Floor&Bound&Regions)Run Cut LowJ EndJ.
set(builder:=BuilderKeyBuffer buf)in*.
pose proof G as(h&old&fresh&Ptr&Al&Hi&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&_).
unfold Yo in Ptr;rewrite(proj1 Dir)in Ptr;injection Ptr as<-.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YP _ _(proj1 M)_ _ At)as C.
assert(Keep:forall a,w2n nib+64<=w2n a ->w2n YG<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a).
{ intros a A B Top;apply(YjQ en last a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k en last hp nib a lower rv D At(proj1 Dir)Hi Top Nib A B U P Run Cut). }
assert(Old:forall a,w2n bs<=w2n a ->w2n a+8<=w2n hp ->memory last a=memory en a)by(intros;apply Keep;lia).
destruct(YeF3 input ctxt s0 k en last lower hp directory segments records zones bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Dir Snap
ltac:(intros b len R;pose proof(YuU en hp directory segments records zones floor
(proj2(proj2(proj2(proj2(proj2 Dir)))))Floor b len R);lia)
Run Cut)as(next&Grow&Out&Tables&_).
pose proof(YeF6 input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv buf segments records zones
D At Nib NB U P G Ix SB Run Cut)as Index.
pose proof(Yd7b input ctxt s0 k en last lower bs pl rows n bo arr tx log builder nib rv
D At Nib NB U P G SB Run Cut)as Group.
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).

split.
- exact(YZA en last bs pl rows n bo arr tx log buf extra hp next
(conj G(conj Bounds ExtraApart))Group(proj1 Dir)(proj1 Out)Grow Dom Byte Old).
- split;[exists next,segments,records,zones;exact(conj Out(conj Tables(conj Index(conj Floor(conj(N.le_trans _ _ _ Bound Grow)Regions)))))|].
intros(Links&OldJournal);split.
2:{ assert(Check:List.forallb(Qah.entry_ok journal_key Yqs)(functions guestAst)=true/\
keeps_key journal_key Yqs after_block_read=true)by(vm_compute;split;reflexivity).
exact(YiMY en last bs pl rows n bo arr tx log builder hp next G Links LowJ EndJ
(Yap _ _(proj1 Check)(after_block_read,en)C(proj2 Check)_ _ Run) (proj1 Dir)(proj1 Out)Grow Dom Byte Old OldJournal). }
refine(Y5F en last bs pl rows n bo arr tx log builder G Group hp next(proj1 Dir)(proj1 Out)Grow Dom Byte _ Links).
intros h0 x Ph;unfold Yo in Ph;rewrite(proj1 Dir)in Ph;injection Ph as<-;exact(Old x).
Qed.
Local Abbreviation optional:= (Yh guestFn_get_account_optional).
Theorem YiMc input ctxt s0 k s t lower bs pl rows n bo arr tx log buf cell directory floor
(extra:word 64->N->Prop)nib addr rv:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start optional s ->FLOOKUP(globals s)YaH=Some(ValWord nib) ->
w2n nib+64<=w2n bs ->w2n YG<=w2n bs ->w2n nib+64<=floor ->w2n YG<=floor ->
(forall b len,extra b len ->w2n nib+64<=w2n b/\w2n YG<=w2n b) ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell directory floor ->
w2n bs<=w2n log ->w2n log+YJ<=w2n tx ->Yeg tx log s ->query_owned extra addr ->Ya s(strlit "addr")addr ->
evaluate(optional,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycx bs pl rows n bo arr tx log buf extra t/\
withdrawal_scan_catalog t bs pl rows n bo arr tx log buf cell directory floor/\
Yeg tx log t.
Proof.
intros D start At Nib NB SB NF SF EF Cell Buf Key U P L C LowJ EndJ Links Q Addr Run Cut.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
refine(YiMS bs pl rows n bo arr tx log buf cell directory floor extra Cell Buf Key
s t addr rv Ms L C Links Q Addr _ Run).
intros u v r Here Lu Cu Live Body Time.
assert(Nu:FLOOKUP(globals u)YaH=Some(ValWord nib)).
{ rewrite(proj2(Yak _ _(proj1 nibble_key_checked)_ _ _ _(proj1 Ms)YehC Here));exact Nib. }
destruct(YiMb input ctxt s0 k u v lower bs pl rows n bo arr tx log buf cell directory floor extra nib r
D(Yn _ _ _ _ _ _ At Here)Nu NB SB NF SF EF U P Lu Cu Body ltac:(lia)LowJ EndJ)as(Lv&Cv&W).
exact(conj Lv(conj Cv(W Live))).
Qed.
End QcSN.

Module QcSO.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qs7 Qgd QaB Qez QT Qah QU Qau Qaj QkU QQ QEU Qab QbL Qaf QJ Qac QcSL QcSM QcSJ QcSN Qfd QgB QN Qqd QG QDG.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import extra.
Import panLang.
Local Abbreviation account:= (Yh guestFn_get_account).

Theorem YiMd input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->
YiMZ(set_clock k s0)lower.
Proof.
intros D s t bs pl rows n bo arr tx log buf cell directory floor extra nib addr rv
At Nib NB SB NF SF EF Cell Buf Key U P LayoutS C Links Q Addr Run Cut LowJ EndJ Old.
set(start:=set_clock k s0)in*.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms.
set(Layout:=Ycx(F:=HostMemory.HostMemory)bs pl rows n bo arr tx log buf extra).
set(Catalog:=withdrawal_scan_catalog(F:=HostMemory.HostMemory)).
assert(Frame:forall u v:state 64 HostMemory.HostMemory,Yl v=Yl u ->
Layout u/\ Catalog u bs pl rows n bo arr tx log buf cell directory floor ->
Layout v/\ Catalog v bs pl rows n bo arr tx log buf cell directory floor).
{ intros u v E[W S];split;[change(Layout(Yl v));rewrite E;exact W|exact(withdrawal_scan_catalog_frame u v _ _ _ _ _ _ _ _ _ _ _ _ E S)]. }
rewrite YvS in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&rt&v&z&fin&Args&L&Here&Get&Next&Rest&Exit&Cl).
change(extra.OPT_MMAP(eval s)[Var Local(strlit "addr")]=Some vs)in Args;cbn[extra.OPT_MMAP eval]in Args;unfold Ya in Addr;rewrite Addr in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "get_account_optional")=Some([(strlit "addr",One)],(Yh guestFn_get_account_optional,One)))by(vm_compute;reflexivity).
unfold lookup_code in L;rewrite(proj1 Ms),Fn in L;destruct(_&&_)%bool in L;[injection L as<- <- <-|discriminate L].
lazymatch type of Get with evaluate(_,?st)=_=>set(en:=st)in*end.
lazymatch type of Rest with evaluate(_,?st)=_=>set(b:=st)in*end.
destruct(Frame s en eq_refl(conj LayoutS C))as(Le&Ce).
destruct(YiMc input ctxt s0 k en z lower bs pl rows n bo arr tx log buf cell directory floor extra nib addr v
D Here Nib NB SB NF SF EF Cell Buf Key U P Le Ce ltac:(lia)EndJ(conj(Yce s en eq_refl Links) (YBr s en tx log eq_refl Old))Q eq_refl Get
ltac:(pose proof(evaluate_clock _ _ _ _ Rest)as Bound;change(clock fin<=clock z)in Bound;lia))as(Lz&Cz&Saved).
pose proof(Yce z b eq_refl(proj1 Saved))as LbLinks.
pose proof(YBr z b tx log eq_refl(proj2 Saved))as Jb.
destruct(Frame z b eq_refl(conj Lz Cz))as(Lb&Cb).
destruct(YaD(If Yqn Ygf Skip)_ b fin rv eq_refl Rest)as(mid&Test&End).
pose proof(eq_trans Exit(YjD _ _ _ _ End))as Result.
apply(YBr mid t tx log Result).
destruct(Yqd _ _ _ _ Test)as[(flag&G&Nonzero&Call)| ->];[|exact Jb].
assert(E:reached QG.entry_call start Ygf b).
{ eapply reached_child;[eapply reached_child;[exact Next|apply seq_left_run]|].
pose proof(branch_run _ Ygf Skip b _ G)as Edge;destruct(bool_decide(flag=n2w 0))eqn:V;[apply bool_decide_spec in V;contradiction|exact Edge]. }
pose proof Lb as(Group&Ext&_).
pose proof Group as(hp&old&fresh&Ptr&Align&Hi&BsFit&TxFit&_).
destruct(returning_empty_account_heap_frame start b mid hp M(Yae _ _ _ D)
E Ptr Align Hi ltac:(lia)Call)as(top& [Hp Top AlignStop Span Bg Tg Dom Byte Keep] &Keys).
assert(Check:List.forallb(Qah.entry_ok journal_key empty_account_family)(functions guestAst)=true/\
keeps_key journal_key empty_account_family Ygf=true)by(vm_compute;split;reflexivity).
exact(YiMY b mid bs pl rows n bo arr tx log _ hp top Group LbLinks ltac:(lia)EndJ
(Yap _ _(proj1 Check)(Ygf,b) (YP _ _(proj1 M)_ _ E) (proj2 Check)_ _ Call)
Hp Top(proj1 Span)Dom Byte(fun a _ H=>Keep a H)Jb).
Qed.
End QcSO.

Module QcSP.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import Qgd Qau Qaj QaM QQ Qrr Qab Qai QcSK QcS8 QcSO QcSM QcSJ Qaa QN QbX7 QG.
Open Scope N_scope.
Local Opaque guestAst Yi.

Import panLang.
Import extra.
Theorem YiMe input ctxt s0 k lower:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
YiMT(F:=HostMemory.HostMemory) ->YiME start lower.
Proof.
intros D start U P Writer out price s t balance rv bs pl rows n bo arr tx log buf cell dir floor key storage regions
Out Price Site Bo Journal EF SB Bs Arr Floor Tx Cell Buf Code Fit Q Addr Layout Scan Above Empty Run Cut LoJ EndJ Links.
pose proof(Yn _ _ _ _ _ _ Out Price)as Rp.
pose proof(Yn _ _ _ _ _ _ Price Site)as Inner.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
destruct(YiMa input ctxt s0 k out s t lower balance rv bs pl rows n bo arr tx log buf cell dir floor key regions
D U P Out Inner EF SB ltac:(lia)Cell Buf Code Fit Q Addr Layout Scan Run Cut(YiMd input ctxt s0 k lower D)LoJ ltac:(lia)Links)
as(mid&fin&Visit&Commit&Exit&Time&Lm&Cm&Words&A& (copied&V) &Root).
destruct(YWr start price lower bo M(Yae _ _ _ D)U P Rp
ltac:(pose proof(YaE _ _ _ _ Site);pose proof(evaluate_clock _ _ _ _ Run);lia)Bo)
as(scratch&actual&Order&Before&Globals).
destruct(Globals _ _ Site)as(Js&Cs&Sk);rewrite Journal in Js;injection Js as<-.
pose proof Layout as((_&_&_&_&_&_&_&_&B&_) &_).
pose proof(Yva input ctxt s0 k out _ s bs scratch D Out Inner B Sk)as Ls.
destruct(Globals _ _(Yn _ _ _ _ _ _ Site Visit))as(Jm&Cap&_).
destruct(Root storage ltac:(lia)Above Empty)as(Slot&Zero).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Rp(Yn _ _ _ _ _ _ Site Visit)))as Mm.
destruct(YiMX bs pl rows n bo arr tx log buf cell dir floor regions key storage Writer mid fin copied rv Mm
ltac:(lia)ltac:(lia)Tx Floor Cell Buf Code Q(conj Lm(conj Cm(conj Jm(conj Cap(conj Slot Zero)))))A V Commit Words)
as(Ifin&W).

exact(conj(Yce fin t Exit(proj1 W))(YBr fin t tx log Exit(proj2 W))).
Qed.
End QcSP.

Module QcSQ.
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
Import Qak QaH QcN QXl Qaf Qaw Qag Qbg QfI QT QF2 QY QG Qaa Qxd Qds Qbw QaP Qay QaV QaZW Qbo QcK QKg Qdb Qam QaB QaY QrM QaO QZ QaK QH3 QU Qbf QaC QaZV Qaac Qth QAE QaN QQ QJ Qac QN QaZ Qad Qae.
Import alignment.
Import QZ QHU Qdz Qdj QaH Qaw Qbg QaB QT Qaag QU QaC Qth QQ QbD QJ Qac Qfd QN Qad Qae.

Import QGp QH3 QaxC Qax9 Qaah QaxA Qawd QAE Qag Qmn QtN Qas QiH Qcp Qaf QgB Quz QY QarH QaxF QaxG QaxH QgO Qvp Qbi.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.
Import Qayb.
Theorem YiMf {F} root(start s t:state 64 F)deleting tail hp log n tab flag old ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->
w2n n<YbE ->Ya s(strlit "t")tab ->FLOOKUP(locals s)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]) ->
aligned 3 hp ->
reached root start(YeM1 deleting tail)s ->evaluate(YeM1 deleting tail,s)=(Some(panSem.Return ret),t) ->
exists bytes z fin,eval s Yd4L=Some(ValWord bytes) /\reached root start tail z/\evaluate(tail,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\w2n hp+w2n bytes<=w2n(Yab hp bytes)<=w2n Yz/\Yo z(Yab hp bytes) /\(forall outer,YaP s hp outer ->YkS s log(w2n n)hp outer ->YkS z log(w2n n+1)(Yab hp bytes)outer) /\Yxi s z hp log/\globals z=globals s|+(strlit "heap_ptr",ValWord(Yab hp bytes)).
Proof.
intros M H Fit LogEnd J N Room T O Align At Run.
unfold YeM1 in At,Run.
destruct(YDe _ _ _ _ _ _ _ _ _ At Run)as(v&last&Read&Sh&Visit&Ev).
destruct(returned_decl _ _ _ _ _ _ _ Run)as(w&u&Read' &Ev' & ->);rewrite Read in Read';injection Read' as<-;rewrite Ev in Ev';injection Ev' as<-.
destruct v as[[bytes]| |];try discriminate Sh;set(en:=set_var(strlit "klen")(ValWord bytes)s)in*.
destruct(Yd0R _ root start en last hp bytes ret M H Fit ltac:(apply YaS)Visit Ev)
as(mid&done_&Record&Body&Frame&Cl&L& (G&W) &D&B&Span&Top).
assert(Jm:FLOOKUP(globals mid)(strlit "journal")=Some(ValWord log))by(rewrite G,FLOOKUP_UPDATE;exact J).
assert(Nm:FLOOKUP(globals mid)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(Tm:FLOOKUP(locals mid)(strlit "t")=Some(ValWord tab))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact T).
assert(K:FLOOKUP(locals mid)(strlit "kc")=Some(ValWord hp))by(rewrite L,FLOOKUP_UPDATE;reflexivity).
assert(Om:FLOOKUP(locals mid)(strlit "old")=Some(panSem.RStruct[Val flag;Val old]))by(rewrite L;unfold en;cbn[set_var set_locals locals];repeat rewrite FLOOKUP_UPDATE;exact O).
assert(Bound:w2n log+YJ<=dimword 64)by(pose proof(w2n_lt hp);lia).
assert(Word:forall i off,w2n i<w2n n ->off+8<=32 ->Yj mid(YgQ log i)off=Yj s(YgQ log i)off).
{ intros i off In Size;destruct(YxY log i ltac:(lia)Bound)as(Pos&End).
unfold Yj;apply W;left;rewrite Yq by lia;lia. }
destruct(YeZr root start mid done_ deleting tail log n(panSem.Word tab)(panSem.Word hp)flag old ret
Jm Nm Room Bound Tm K Om Record Body)as(z&fin&Next&Pub&Fz&Names& (Target&Copy&_) &Keep&Away).
exists bytes,z,fin;refine(conj Read(conj Next(conj Pub(conj(eq_trans Frame Fz)(conj(conj Span Top)(conj _ _)))))).
{ unfold Yo;rewrite Names,G,FLOOKUP_UPDATE;reflexivity. }
split;[|split;[|exact(eq_trans Names G)]].
2:{ intros a Low Out;rewrite(Away a);[exact(W a(or_introl Low))|].
unfold Yd4D;destruct(YxY log n Room Bound);lia. }
intros outer Row Past i Below Match;destruct(N.lt_ge_cases(w2n i)(w2n n))as[Lt|Ge].
- rewrite(Keep i 0 Lt ltac:(lia)),(Word i 0 Lt ltac:(lia))in Match.
destruct(Past i Lt Match)as(key&K0&Reg);exists key;split.
+rewrite(Keep i 8 Lt ltac:(lia)),(Word i 8 Lt ltac:(lia));exact K0.
+exact(Y7p hp outer key(Yab hp bytes)Reg ltac:(lia)).
- assert(Eq:i=n)by(apply w2n_11;lia);subst i;rewrite Target in Match;injection Match as Id.
exists hp;split;[exact Copy|];apply(YeLQ s hp outer(Yab hp bytes)Row Align).
+unfold Yab;apply aligned_align.
+rewrite Id in T;rewrite<-(YeMJ s hp outer bytes Row T Read);exact Span.
Qed.
Theorem YiMg {F} root(start s t:state 64 F)hp log n tab ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=w2n hp ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
FLOOKUP(globals s)(strlit "journal_n")=Some(ValWord n) ->Ya s(strlit "t")tab ->
aligned 3 hp ->
reached root start(Yh guestFn_jset)s ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists top z fin,reached root start YFw z/\evaluate(YFw,z)=(Some(panSem.Return ret),fin) /\Yl t=Yl fin/\w2n n<YbE/\w2n hp<=w2n top<=w2n Yz/\aligned 3 top/\Yo z top/\(forall outer,YaP s hp outer ->YkS s log(w2n n)hp outer ->YkS z log(w2n n+1)top outer) /\Yxi s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord top).
Proof.
intros M H Fit Bound J Cap Count T Al At Run;rewrite journal_set_shape in Run,At.
destruct(YeN _ _ _ _ _ _ _ _ _ _ At Run)as(vs&pc&ls&sh&v&mid&last&Args&L&Enter&Get&Next&Body&End&Cl).
destruct(YH2 v(YSh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Args L Get))as(x&y& ->).
rewrite(proj1 M)in L;lazymatch type of Get with evaluate(_,?en)=_=>pose proof(YbQ 8(strlit "htab_get")ltac:(vm_compute;reflexivity)vs pc ls sh L en mid _(proj1 M)Get)as Data end.
injection Data as Mem Gl;change(memory mid=memory s)in Mem;change(globals mid=globals s)in Gl.
lazymatch type of Body with evaluate(_,?st)=_=>set(b:=st)in*end.
assert(Mb:mapped b)by(exact(YQ _ _ _ _ Get M)).
destruct(YaD journal_guard Y7o b last ret eq_refl Body)as(u&Guard&Tail).
assert(G:globals b=globals s)by(exact Gl).
destruct(Yd4H b u(n2w YbE)(proj1 Mb)ltac:(rewrite G;exact Cap)Guard)as(-> &observed&N&Room).
rewrite G,Count in N;injection N as<-;change(w2n n<YbE)in Room.
assert(V:reached root start Y7o b)by(eapply reached_child;[exact Next|apply seq_right_run;exact Guard]).
assert(Tb:Ya b(strlit "t")tab)by(unfold b,Ya;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;exact T).
assert(Old:FLOOKUP(locals b)(strlit "old")=Some(panSem.RStruct[ValWord x;ValWord y]))by(unfold b;cbn[set_var set_locals locals];rewrite FLOOKUP_UPDATE;reflexivity).
destruct(evaluate_invariants _ _ _ _ Get)as(Dom&_&Byte&_).
destruct(YiMf root start b last false YFw hp log n tab(Word x)(Word y)ret Mb
ltac:(unfold Yo;rewrite G;exact H)Fit Bound ltac:(rewrite G;exact J)ltac:(rewrite G;exact Count)Room Tb Old Al V Tail)
as(bytes&z&fin&_&Next' &Pub&Fz&Range&Heap&Safe&Older&Globals).
assert(Post:(forall outer,YaP s hp outer ->YkS s log(w2n n)hp outer ->YkS z log(w2n n+1)(Yab hp bytes)outer) /\Yxi s z hp log/\memaddrs z=memaddrs s/\be z=be s/\globals z=globals s|+(strlit "heap_ptr",ValWord(Yab hp bytes))).
{ split;[intros r Row Past;apply(Safe r(YhG s b hp r Mem Dom Byte Row));unfold YkS,Yj;change(memory b)with(memory mid);rewrite Mem;exact Past|split;[intros a Low Outside;rewrite(Older a Low Outside);exact(f_equal(fun m=>m a)Mem)|]].
split;[exact(eq_trans(YbD _ _ _ _ Next')(eq_sym(YbD _ _ _ _ At)))|split;[exact(eq_trans(Qvp.reached_byte_order _ _ _ _ Next')(eq_sym(Qvp.reached_byte_order _ _ _ _ At)))|rewrite Globals,G;reflexivity]]. }
exists(Yab hp bytes),z,fin;refine(conj Next'(conj Pub(conj(eq_trans End Fz)(conj Room(conj _(conj _(conj Heap Post))))))).
- lia.
- unfold Yab;apply aligned_align.
Qed.
End QcSQ.

Module QcSR.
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
Import QT Qax Q1P Qth Qdv QJ QN QfX.
Open Scope N_scope.

Local Definition publication(p:prog 64):=match p with
|Seq(Assign Global k _) (Seq(Call _ f _)_) =>
(bool_decide(k=strlit "journal_n") &&bool_decide(f=strlit "htab_set"))%bool
|_=>false end.
Local Definition calls:=Eval vm_compute in fwd_iter 24(Qdv.callees(Yh guestFn_jset)).
Local Definition member f:=List.existsb(fun g=>bool_decide(f=g))calls.
Lemma YiMh {F}(s u v:state 64 F):
code s=Yi ->
reached(Yh guestFn_jset)s YFw u ->
reached(Yh guestFn_jset)s YFw v ->u=v.
Proof.
assert(Closed:List.forallb(YaG publication member)(functions guestAst)=true)by(vm_compute;reflexivity).
assert(Path:checked_spine publication member(Yh guestFn_jset)=true)by(vm_compute;reflexivity).
intros C A B;exact(YccF publication member Closed _ s u v YFw Path C eq_refl A B).
Qed.
End QcSR.

Module QcSS.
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
Import QaB QY QT QU QOy QZ QaC QcSQ QgO QaxM QkU Qaah QaH QQ QJ Qac QLM QcSR QiX QN Qdb Qad Qay Qae.
Open Scope N_scope.
Local Opaque evaluate Yi.
Import alignment.
Theorem YiMi {F}(s t:state 64 F)hp tx log tab key val ret:
mapped s ->Yo s hp ->w2n hp<=w2n Yz ->w2n log+YJ<=dimword 64 ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")val ->
aligned 3 hp ->w2n log+YJ<=w2n tx ->w2n tx+72<=w2n hp ->Yan s tx 16 tab ->Yzd s tx log ->
evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->
exists en fin rv next n,reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en/\
evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\Yl t=Yl fin/\clock t=clock fin/\
Ya en(strlit "t")tab/\Ya en(strlit "key")key/\Ya en(strlit "value")val/\
aligned 3 next/\w2n hp<=w2n next<=w2n Yz/\w2n n<YbE/\
globals en=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w) /\
memaddrs en=memaddrs s/\be en=be s/\Yxi s en hp log/\ Yzd en tx log.
Proof.
intros M H Fit Bound J Cap T K V Al0 Before TxFit Slot(Hist&num&Count&CapN&Targets)Run.
set(root:=Yh guestFn_jset);set(start:=s).
pose proof(reached_root root start)as At.
destruct(Yd4a root start s t hp log tab ret M H Fit Bound J Cap T At Run)
as(z&last&next&n&Site&Pub&Frame&Cl&Al&Size&N&Room&G&D&B&Mem&L).
change(FLOOKUP(globals s)journal_key=Some(ValWord n))in N.
change(FLOOKUP(globals s)journal_key=Some(ValWord num))in Count.
rewrite Count in N;injection N as EqN;subst num.
destruct(YiMg root start s t hp log n tab ret M H Fit ltac:(lia)J Cap Count T Al0 At Run)
as(top&other&_&Reach&_&_&_&_&_&Ph&Retained&Older&_).
pose proof(YiMh s z other(proj1 M)Site Reach)as<-.
unfold Yo in Ph;rewrite G,FLOOKUP_UPDATE in Ph;injection Ph as EqTop;subst top.
destruct(YeMS root start s t hp log n tab ret
(fun tb _=>exists off,List.In off[16;48;64] /\Yan s tx off tb)
M H Fit ltac:(lia)J Cap Count T(ex_intro _ 16(conj(or_introl eq_refl)Slot))Targets At Run)
as(_&zz&_&Reach2&_&_&_&_&_&_&NewTargets).
pose proof(YiMh s z zz(proj1 M)Site Reach2)as<-.
pose proof Count as N.
destruct(YaD journal_increment(Seq Yd4b(panLang.Return(Const(n2w 0))))z last ret eq_refl Pub)as(u&Inc&Tail).
assert(Nz:FLOOKUP(globals z)(strlit "journal_n")=Some(ValWord n))by(rewrite G,FLOOKUP_UPDATE;exact N).
assert(E:u=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z).
{ unfold journal_increment in Inc;rewrite evaluate_eqn in Inc;cbn[evaluate_body]in Inc.
assert(Add:eval z(Op asm.Add[Var Global(strlit "journal_n");Const(n2w 1)])=Some(ValWord(n+n2w 1)%w))by(cbn[eval extra.OPT_MMAP];rewrite Nz;reflexivity).
rewrite Add in Inc;
destruct(is_valid_value _ _ _ _)in Inc;[now injection Inc|discriminate Inc]. }
subst u;set(u:=set_global(strlit "journal_n")(ValWord(n+n2w 1)%w)z)in*.
assert(AtCall:reached root start Yd4b u)by(eapply reached_child;[eapply reached_child;[exact Site|apply seq_right_run;exact Inc]|apply seq_left_run]).
destruct(YaD Yd4b _ u last ret eq_refl Tail)as(after&Call&End).
rewrite evaluate_eqn in End;cbn[evaluate_body eval]in End;injection End as _<-.
destruct(YbC _ _ _ _ _ Call Logic.I)as(vs&pc&ls&rt&rv&fin&Args&Look&Ev&_& ->).
assert(ArgsEq:vs=[ValWord tab;ValWord key;ValWord val]).
{ change(extra.OPT_MMAP(eval u)[Var Local(strlit "t");Var Local(strlit "key");Var Local(strlit "value")]=Some vs)in Args.
cbn[extra.OPT_MMAP eval]in Args;change(locals u)with(locals z)in Args.
rewrite(L _(or_introl eq_refl)),(L _(or_intror(or_introl eq_refl))),(L _(or_intror(or_intror(or_introl eq_refl)))),T,K,V in Args;now injection Args. }
subst vs;assert(C:code u=Yi).
{ pose proof(evaluate_code_invariant _ _ _ _ Ev)as Cpu;change(code fin=code u)in Cpu.
pose proof(f_equal code Frame)as Ct;change(code t=code fin)in Ct;rewrite<-Cpu,<-Ct,(evaluate_code_invariant _ _ _ _ Run);exact(proj1 M). }
assert(Fn:FLOOKUP Yi(strlit "htab_set")=Some([(strlit "t",One);(strlit "key",One);(strlit "value",One)],(Yh guestFn_htab_set,One)))by(vm_compute;reflexivity).
pose proof Look as LL;unfold lookup_code in LL;rewrite C,Fn in LL;destruct(_&&_)%bool in LL;[injection LL as<- <- <-|discriminate LL].
lazymatch type of Ev with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(SiteEn:reached(Yh guestFn_jset)s(Yh guestFn_htab_set)en).
{ eapply reached_child;[exact AtCall|apply called_run with(rt:=One);exists[ValWord tab;ValWord key;ValWord val];split;[exact Args|split;[exact Look|exact(YkC _ _ _ _ Call)]]]. }
exists en,fin,rv,next,n;split;[exact SiteEn|split;[exact Ev|split;[exact Frame|split;[exact Cl|]]]].
split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[exact Al|split;[exact Size|split;[exact Room|split;[|refine(conj D(conj B(conj Older _)))]]]]]]].
change(globals z|+(strlit "journal_n",ValWord(n+n2w 1)%w)=(globals s|+(strlit "heap_ptr",ValWord next))|+(strlit "journal_n",ValWord(n+n2w 1)%w));now rewrite G.
assert(Small:w2n n+1<dimword 64)by(change(YbE)with 524288 in Room;change(dimword 64)with 18446744073709551616;lia).
split.
- exact(YeZk s z en tx log hp next n Hist Count H Older D B
ltac:(unfold Yo;rewrite G,FLOOKUP_UPDATE;reflexivity) (proj1 Size)Before TxFit Retained eq_refl Small).
- exists(n+n2w 1)%w;split.
+change(FLOOKUP(globals z|+(journal_key,ValWord(n+n2w 1)%w))journal_key=Some(ValWord(n+n2w 1)%w));rewrite FLOOKUP_UPDATE;reflexivity.
+rewrite Yq by lia;split;[lia|].
intros i Lt;destruct(NewTargets i Lt)as(tb&ky&val0&Cell&K0&V0&off&I&Dom&Sl).
exists tb,ky,val0;refine(conj Cell(conj K0(conj V0 _)));exists off;split;[exact I|split].
*assert(De:memaddrs en=memaddrs s)by exact D;rewrite De;exact Dom.
*change(Yj z tx off=Word tb).
assert(SmallOff:off+8<=72)by(clear - I;destruct I as[<-|[<-|[<-|[]]]];lia).
unfold Yj;rewrite Older;[exact Sl| |];rewrite Yq by(pose proof(w2n_lt hp);lia);lia.
Qed.
End QcSS.

Module QcST.
Import Base Classical.
Import words alignment.
Import finite_map.
Import string.
Import mlstring.
Import panSem panProps.
Import QcSF Qgd Qar Qez QY QT QU QZ QaC QaH QQ QEU QcE2 QEY Qab QHL QLM QcSK QcSI QcSJ QcSS Qas Qaz QaQ Qad Qbt QaW Qay QAa.
Open Scope N_scope.
Import Parameters.

Import Ast.
Theorem YiMj {F}(s t:state 64 F)bs pl rows n bo arr tx log buf cell dir floor extra tab key value ret:
mapped s ->Ycx bs pl rows n bo arr tx log buf extra s ->
withdrawal_scan_catalog s bs pl rows n bo arr tx log buf cell dir floor ->
w2n bs+80<=w2n log ->w2n log+YJ<=w2n arr+128 ->w2n arr+128<=w2n tx ->w2n arr+128<=floor ->
w2n cell+8<=w2n bs ->w2n buf+64<=w2n tx ->w2n(YE bs)+52<=w2n tx ->
FLOOKUP(globals s)(strlit "journal")=Some(ValWord log) ->
FLOOKUP(globals s)(strlit "journal_cap")=Some(ValWord(n2w YbE)) ->
Yan s tx 16 tab ->Ya s(strlit "t")tab ->Ya s(strlit "key")key ->Ya s(strlit "value")value ->
query_owned extra key ->evaluate(Yh guestFn_jset,s)=(Some(panSem.Return ret),t) ->

Yeg tx log s ->Yzd t tx log.
Proof.
intros M Layout Scan Low Past Tx Floor Cell Buf Code J Cap Slot T K V(Fit&Cover)Run(Links&Old).
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &Bounds&_).
destruct(YiMi s t hp tx log tab key value ret M H Limit
ltac:(pose proof(w2n_lt hp);lia)J Cap T K V A ltac:(lia)TxFit Slot Old Run)
as(en&fin&rv&next&count&At&Body&Frame&_&Te&Ke&Ve&Al&Span&_&Gl&Dom&Byte&Write&Je).
assert(Hn:Yo en next)by(unfold Yo;rewrite Gl,!FLOOKUP_UPDATE;reflexivity).
destruct(ordinary_journal_frame s en bs pl rows n bo arr tx log hp next buf cell dir floor extra
M Layout Scan H Hn Al Span Low Past Tx Floor Dom Byte Write
ltac:(intros nm[<-|[<-|[<-|[<-|[]]]]];rewrite Gl,!FLOOKUP_UPDATE;reflexivity))as(Le&Ce).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
assert(Se:Yj en tx(record_offset row)=Word tab).
{ change(memory en(tx+n2w 16)%w=Word tab);rewrite Write;[exact(proj2 Slot)| |];
rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }

apply(YBr fin t tx log Frame).
refine(YiMP bs pl rows n bo arr tx log buf extra en fin false row tab key value rv Le _
ltac:(intro E;discriminate E)Member Se(path_mapped _ _ _ _ M At)Te Ke Ve Fit Cover Body Je).
refine(YiML s en bs pl rows n bo arr tx log(BuilderKeyBuffer buf) (proj1 Layout)Low ltac:(lia)
(ex_intro _ hp(ex_intro _ next(conj H(conj Hn(proj1 Span)))))Dom Byte _ _ _ Links).
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- rewrite Gl,!FLOOKUP_UPDATE;reflexivity.
- intros h x Ph _ End Away;unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
apply Write;lia.
Qed.
Import extra.
Theorem YiMk {F}:YiMT(F:=F).
Proof.
intros s t bs pl rows n bo arr tx log buf cell dir floor extra expr out key value
M Layout Scan Low Past Tx Floor Cell Buf Code J Cap K V Q Run(Links&Old).
pose proof Layout as((hp&old&fresh&H&A&Limit&BsFit&TxFit&Bs&Ts&Bl&Tr&_) &_).
set(row:=Build_record_table 16 20 24 32).
assert(Member:List.In row tx_rows)by(unfold row,tx_rows;cbn[List.In];tauto).
destruct(Ybl _ _ _ _ _ Tr Member)as(xs&item&ys&Eq&Slot&_).
set(tab:=Yx item)in*.
assert(Dst:eval s(YDW TransactionWrite)=Some(ValWord tab))
by(exact(YBR s "ts" tx 16 tab Ts Slot)).
destruct(YbC _ _ _ _ _ Run Logic.I)as(vs&pc&ls&sh&rv&z&Args&Look&Body&_& ->).
change(extra.OPT_MMAP(eval s)[YDW TransactionWrite;expr;out]=Some vs)in Args.
cbn[extra.OPT_MMAP]in Args;rewrite Dst,K,V in Args;injection Args as<-.
unfold lookup_code in Look;rewrite(proj1 M),(withdrawal_writer_lookup TransactionWrite)in Look;
destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Body with evaluate(_,?st)=_=>set(en:=st)in*end.
assert(Ce:withdrawal_scan_catalog en bs pl rows n bo arr tx log buf cell dir floor)
by(exact(withdrawal_scan_catalog_frame s en _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Scan)).

apply(YBr z(set_locals(locals s)z)tx log eq_refl).
exact(YiMj en z bs pl rows n bo arr tx log buf cell dir floor extra tab key value rv
M Layout Ce Low Past Tx Floor Cell Buf Code J Cap Slot eq_refl eq_refl eq_refl Q Body
(conj(Yce s en eq_refl Links)(YBr s en tx log eq_refl Old))).
Qed.
End QcST.

Module QcSU.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QcH9 QEH QaN Qai Qn1 QJ QHL QcS8 QcSP QcST QN QG Qam Qct.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Theorem YiMl input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(Yfe "price")YfP p(Yde false)m ->
caller_path YeB Yd9 e YfP p ->

child_run YfP p YsG bound ->
Yaw bound ->

forall tx log,
FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->Yeg tx log e.
Proof.
intros D start U P Path Head Tail Edge Links.
exact(YiMF input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound
D U P Path Head Tail Edge Links(YiMe input ctxt s0 k lower D U P YiMk)).
Qed.
End QcSU.

Module QcSV.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QcJA QcH9 Qar Qka QRY Qau QEH Qjd QcEU Qbh Qaj QaM QaN QQ Q46 QcEV QXf Qab Qai Qn1 Qc1 QJ Qaa QN QG QNy QcU Qad Qam Qbi Qu2 Qct.
Open Scope N_scope.
Local Opaque guestAst Yi.
Local Example admission_sender_local:spine_slot YeB(strlit "sender")YfP=true.
Proof. vm_compute;reflexivity. Qed.

 

Theorem YiMm input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
Yaw m ->
exists p,caller_path(Yfe "price")YfP p(Yde false)m/\
caller_path YeB Yd9 e YfP p/\lower<=clock p/\Yaw p.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Links.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y2V start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUO start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im&FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(First:first_before(Yfe "price")YeB(Yde false)=Some YfP)by(vm_compute;reflexivity).
destruct(Ywy(Yfe "price")YeB _ _ _ _ _ Path First)as(p&Head&Tail).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&hcat&tabcat&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).

destruct(ordinary_admission_route input ctxt s0 k m p lower D U P At ltac:(lia)Head)as(alloc&key&ToAlloc&Hp&Sender&Transfer).
destruct(ordinary_sender_allocation_frame start first m alloc lower bs pl rows n bo arr cells tx log buf c dir floor
M B U P At ToAlloc Tm Mf Seed Im Floor BufLow Buf Group Scan Margin Ptr Gap)as(G&C&Words).
pose proof(cut_path_reaches _ _ _ _ _ ToAlloc)as R.
pose proof Group as(h&_&_&H&_&Limit&_&_&Bg&Tg&_).
destruct(Yo9(mark_bind "sender" "alloc")_ m alloc YCR(w2n h)
(proj1(proj2 alloc_observers)) (proj1(path_mapped _ _ _ _ M At)) (proj1 alloc_floor_checks)
ltac:(exists h;split;[exact H|lia])R eq_refl)as(key0&Hk&Lh&_).
unfold Yo in Hk;rewrite Hp in Hk;injection Hk as<-.
destruct Im as((hh&sk&hdr&tab&_&_&_&Ord&_) &_).
destruct(Transfer bs pl rows n bo arr tx log buf c dir floor ltac:(lia)ltac:(lia)G C)as(Fit&_& (Live&Bounds&_) &Sc&Keep).
pose proof Live as(stop&_&_&Pstop&_&_&_&_&Bp&Tsp&_).
pose proof(Bounds stop Pstop key 24(or_intror(conj eq_refl eq_refl)))as(_&_&KeyEnd).
exists p;split;[exact Head|split;[exact Tail|split;[lia|]]].
assert(Grow:w2n h<=w2n stop)by lia.
refine(Yhx4 m p bs pl rows n bo arr tx log(BuilderKeyBuffer buf)Group(Gap _ _ _ Group)
Margin ltac:(lia) (ex_intro _ h(ex_intro _ stop(conj H(conj Pstop Grow))))
(YbD _ _ _ _ A) (reached_byte_order _ _ _ _ A)_ _ _ Links).
- now rewrite Bp,Bg.
- now rewrite Tsp,Tg.
- intros h0 x Ph Lx Ex Away;unfold Yo in Ph;rewrite H in Ph;injection Ph as<-.
rewrite Keep by lia;exact(Words h x H Away Ex).
Qed.
End QcSV.

Module QcSW.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import QEU QEY Qsd Qsr Qd7 Qdf Qez Qe9 QnR Qgg Qf7 QcB Qan Qaj Qai QQ QG QN QJ Qaf Qaa Qad QbA Qbb Qbt Qcj QcF Qbs QaW QaQ Qcl Qbd Qdc Qas Qaq Qaz Qar Qb1 QZ QY QaH Qac QU Qae Qab Qcw QaO.
Import panLang.
Import QGJ Q26 Q5I Qu2 QSr Q3R QdJ Qau Q27 Q33 QgK Qbh Qb2 QT QaM QQK Qag.
Import Q3S Qpl Q5Y Q4V QNy QaN Qmo Qn1 Qav QbR Qs7 Qaw ProtectedGlobal Qa3 Qam QB4 QbC.
Import Q6w QPk Q6v Q4j Qri QBL QPn QgE Qwl QaG QmY QFz Qka QcP Q66 Q67 QJQ QiK QpN Qd6 Qou Q7q QXf Q6x Q28 QRY Qch Q7d Qbr Q46 QVR Qfd Q76 QOd QbJ QjP QaV.
Import extra.
Import Q9w Qb2Z Q2d Qbg Q9b QeA Qa2 QuC Qeu QfF Qiz QbD QbV Qb2a QEH Q9d Quw Qb2d Qgx Qbk QaT Qkd QWP QcDz QcEJ Q8o QSM Qah QeE Qa9 QNy Qb2L QJQ QcEB QbWn Qd0 QhQ QnS Qca QbX7 Qb2P QcEb QcEc Qb2R QcEm Qb2U QcE8 QRY QG QJ QN QT QU QQ Qab Qaa Qau Qaj Qbl Qaf Qai QcH QaM Qam Qdq Qb0 Qrm QmK Qc1 Qcc Qwt QEV Qou QY Qad Qae QeD Qax QmP Qac QIM QUV QH8 Qn1 QiK QRF Qb1 Qar Qez QaN QeJ Qa7 QjP Qbo Qaw Q22 Qc5 Qbv QaB QaV QbO.
Import Parameters.
Import Qcc QLG Qez Qc1 Qb1 Qar Qam QG QN QT QJ Qaf QQ Qab Qaa Qai QaV QbL Qad QaB Qn1 QcEL QJQ QcEV QcEU.
Open Scope N_scope.
Local Opaque guestAst Yi.

 

Import QcH9 QcS1 Qct.
Theorem YiMn input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
caller_path(Yfe "price")YfP p(Yde false)m ->
caller_path YeB Yd9 e YfP p ->
Yaw p ->
exists bound,child_run YfP p YsG bound/\
caller_path YeB Yd9 e YsG bound/\Yaw bound.
Proof.
intros D start U P(Root&Fresh&Path&Cut&Mf&Catalog&Receipt&Seed&Sp&Cells&Low&Initial&Ptr&Gap)Head Tail Links.
pose proof Cells as(c&InC).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as B.
pose proof Initial as(OutPre&PreCats).
assert(Tm:lower<=clock m)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Path));lia).
destruct(Y2V start pre m false lower bo arr pl rows n bs c M B U P Root Fresh Tm
(PreCats c InC)(Low c InC))as(tx&log&buf&dir&floor&Journal&Step&Cm&Floor&BufLow&Al&Buf&Group&Scan&Name).
destruct(YUO start lower bo arr pl rows n bs cells pre m M B U P Root Fresh Tm Cells Low Initial)
as(Im&FreshTables).
pose proof(Yn _ _ _ _ _ _ Root Step)as At.
assert(FreshSite:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
pose proof(cut_path_reaches _ _ _ _ _ Head)as A;pose proof(Yn _ _ _ _ _ _ At A)as Rp.
pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Tail))as Tp.
destruct Catalog as((_&_&Pl&_) &_&_&h&tab&parts&records&zones&kb&lo&_&_&_&_&_&Code&_).
destruct Receipt as(pub&rcs&count&_&_&_&Margin&Rc&End&_).
destruct(ordinary_admission_storage input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key&storage&Sender&Fit&Q&L&Cs&Sl&Rt&Order).
destruct ProofBatch0117.QcDz.admission_after_output as(Closed&Allowed&Bad).
destruct(Yfm _ _ _ Closed _ _ _ _(proj1 M)Allowed Bad Rp)as(cmd&out&Marked&Ro&Site).
pose proof(Yc5 YhT _ _ _ _(proj1 M)Ro Marked)as I;destruct block_output_dominates_messages as(_&_&_&Only&_).
rewrite Only in I;destruct I as[<-|[]].
destruct(Yen6 input ctxt s0 k first pre m p lower bs pl rows n bo arr cells tx log buf c dir floor
D U P At ltac:(lia)Head Mf Seed Im Floor BufLow Buf Group Scan ltac:(lia)Margin Ptr Gap FreshSite Fresh)
as(key0&hi&Sender0&KeyAlign&Fit20&HKey&Ts&Empty).
unfold Ya in Sender,Sender0;rewrite Sender in Sender0;injection Sender0 as<-.
exact(YiM0 input ctxt s0 k out p e lower bs pl rows n bo arr tx log buf c dir floor key hi
D U P Ro Site Tail Cut ltac:(lia)ltac:(lia)Code ltac:(lia) (Low c InC)Buf Fit Q Sender KeyAlign HKey Empty L Cs Links).
Qed.
End QcSW.

Module QRr.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QcS3 QcH9 QcS4 Qgx QbV QeE Qka Qez QT Qah QU Qau QEH Qan QcEU QaT Qaj QaM Qa9 QaC Qbk QaN QQ QcB QEU Q8o QcEV Q28 QQK QcDz Qb2P QSM Qrr QEY Qai QcEb Qn1 Qaf Qc1 QJ QHL QcS7 Qaa QN Qaq QbWh QbX7 QG Qaz Qam Qct QLh.
Open Scope N_scope.
Definition YD9(start site e:state 64 HostMemory.HostMemory)lower:=
Y4v start site e lower/\
exists pre mid first bs pl rows n bo arr ws cells,
Y4u start pre mid e first lower bs pl rows n bo arr ws cells.

Local Opaque guestAst Yi.

 

Import QLM QcSU QcSV QcSW Qg6.
Theorem YiMo input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
YcG pre bs ->
forall tx log,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) ->
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) ->Yzd e tx log.
Proof.
intros D start U P Path Index tx log Ts J.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yhrx start pre m e first lower bs pl rows n bo arr ws cells M
(Yae _ _ _ D)U P Path Index)as Fresh.
destruct(YiMm input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path Fresh)
as(p&Head&Tail&Time&Live).
destruct(YiMn input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p D U P Path Head Tail Live)
as(bound&Edge&Post&Links).
exact(proj2(YiMl input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p bound
D U P Path Head Tail Edge Links tx log Ts J)).
Qed.
End QRr.

Module QcSX.
Import Qam Qaa.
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
Import HostMemory.
Import QaA QgK QcM QhF Qbn3 Qch Qar Qaw1 Qka Qah QEH Q1P Qan Qbr QaC Q9A QaN QQ Qdv QEU QGJ Qmt Qn1 Qaf QJ QLh Qn7 QcRt QcW Qa7 QN Qaq Qas QG QNy Qaz Qad QE5 QcL.
Open Scope N_scope.

Import QSY QeW QQS Qb1 QoG Qbd QbA Qbb Qcj Qbt Qdc Qnl Qic QaO Qcd Qac.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Theorem YiMp(start e site:S)bs arr:
code e=Yi ->caller_path Ym0 YcS site Yd9 e ->
(forall prop,Yui e bs prop ->Yui site bs prop) ->
YeoF e site ->
(forall h x,Yo e h ->w2n YG<=w2n x ->w2n x+8<=w2n h ->memory site x=memory e x) ->
YdV start e bs arr ->YdV start site bs arr.
Proof.
intros Code Tail Rows((h&top&H&Ptr&Grow) &_&Dom&Byte&_)Keep
(hp&world&item&P&Work&Cache&Place&Gap).
unfold Yo in P;rewrite H in P;injection P as<-.
pose proof Work as(Low&_).
pose proof(YkU e h world item(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate)Low)Cache)as Fit.
specialize Keep with(h:=h).
exists top,world,item;refine(conj Ptr(conj Work(conj _(conj _ _)))).
- refine(Yis e site h top world item Cache(proj1 Grow) (YiLi e site Code Tail)Dom Byte _).
intros b len a Seg Cell;pose proof(Fit b len Seg)as(_&_&B).
apply(Keep a H);unfold YB in Cell;[|lia].
destruct Seg as[(-> &_)|Sg];[lia|].
destruct Cache as(_&_&_&Room&Ready).
pose proof(YtL _ _ _ Ready _ _ Sg);lia.
- apply(placed_cache_frame e site h world bs item Cache Place).
intros a L U;apply(Keep a H);lia.
- intros b len Seg;destruct(Gap b len Seg)as[Old|[New Sep]];[now left|right;split;[exact New|]].
exact(Rows _ Sep).
Qed.

Import Qri QPk QAV QfX Qax QRr QLh.
End QcSX.

Module QBP.
Import Qab.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import QcS3 QcH9 QcS4 Qgx QbV QeE Qka Qez QT Qah QU Qau QEH Qan QcEU QaT Qaj QaM Qa9 QaC Qbk QaN QQ QcB QEU Q8o QcEV Q28 QQK QcDz Qb2P QSM Qrr QEY Qai QcEb Qn1 Qaf Qc1 QJ QHL QcS7 Qaa QN Qaq QbWh QbX7 QG Qaz Qam Qct QLh.
Open Scope N_scope.
Import QcRw QcSE QSY QcSU QcSP QcST QcSV Qg6 Qb1 Qar.


Import Q3z Qwh QeW QcM QcL Qas Qcj Qtf QcJH Qbs.
Local Abbreviation S:=(state 64 HostMemory.HostMemory).

Lemma YiMq(start e:S)bs pl rows n bo arr tx log buf:
located_cache start e bs pl rows n bo arr tx log buf ->YdV start e bs arr.
Proof.
intros(Work&world&item&Low&Cache&Place&Gap&
(hp&old&fresh&H&_&_&_&Fit&_&_&Block&Tx&_&Group&_) &_&Apart).
exists hp,world,item;refine(conj H(conj(Work world(proj1 Cache))(conj _(conj Place _)))).
- exact(Yis e e tx hp world item Cache ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
- intros b len Seg;destruct(proj2(proj2(Gap b len Seg)))as[Early|Late];[now left|right;split;[exact Late|]].
intros top xs Slots Ready r In c k Sg.
assert(Eq:xs=old).
{ apply(YuE e top hp bs _ xs old Slots Block Ready).
intros q I;exact(proj1(proj1 Group q(in_or_app _ _ _(or_introl I)))). }
subst xs;exact(Apart hp old fresh H Block Tx Group r(in_or_app _ _ _(or_introl In))b len c k(or_intror Seg)Sg).
Qed.

Theorem YiMr input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start pre m e first lower bs pl rows n bo arr ws cells ->
YcG pre bs ->YdV start pre bs arr ->
YdV start e bs arr/\
exists tx log buf,FLOOKUP(globals e)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals e)(strlit "journal")=Some(ValWord log) /\
admission_cache e bs pl rows n bo arr tx log buf.
Proof.
intros D start U P Path Index Cache.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(Yae _ _ _ D)as Base.
pose proof Path as(Root&Fresh&Route&Cut&_&_&_&_&_& (cell&InC) &_& (_&Cats) &_).
assert(At:reached QG.entry_call start Qc1.fresh_tx_call pre)
by(eapply reached_child;[exact Root|apply seq_left_run]).
assert(Time:lower<=clock pre)by(pose proof(YaE _ _ _ _(cut_path_reaches _ _ _ _ _ Route));pose proof(evaluate_clock _ _ _ _ Fresh);lia).
destruct(YR0 _ _ start pre lower ProofBatch0120.QcJH.transaction_output_observer M Base U P Root Time)
as(other&init&Bo&Init&Ptr0&To).
pose proof(Yhrx start pre m e first lower bs pl rows n bo arr ws cells M Base U P Path Index)as LiveIndex.
destruct(YiMm input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells D U P Path LiveIndex)
as(p&Head&Tail&Tp&Live).
pose proof(fresh_cache_price_at input ctxt s0 k e lower pre m first bs pl rows n bo arr ws cells p D U P Path
(fun tx log buf J Name Active=>prior_cache_allocate start pre m lower bs pl rows n bo arr tx log buf M Base U P At Time Fresh
(catalog_entry_prior input ctxt s0 k init _ pre bs bo arr pl rows n cell log D Init To(Cats cell InC)J Cache)Active)
Head Tail Tp Live)as Price.
destruct(admission_to_environment_cache input ctxt s0 k pre m e first lower bs pl rows n bo arr ws cells p
D U P Path Head Tail Live(YiMe input ctxt s0 k lower D U P YiMk)Price)
as(tx&log&buf&Ts&J&Located&_).
split;[|exists tx,log,buf;exact(conj Ts(conj J(proj2 Located)))].
exact(YiMq start e bs pl rows n bo arr tx log buf Located).
Qed.

Import QcSX QRr QoG QNy Qaw1 QQS Qa7.

Definition YiMs(start:S)lower:=
forall pre m env first bs pl rows n bo arr ws cells,
Y4u start pre m env first lower bs pl rows n bo arr ws cells ->
YcG pre bs.

Definition YLf(start site:S)lower bs:=
exists e pl rows n bo arr tx log buf,Y4v start site e lower/\
FLOOKUP(globals site)(strlit "ts")=Some(ValWord tx) /\
FLOOKUP(globals site)(strlit "journal")=Some(ValWord log) /\
admission_cache e bs pl rows n bo arr tx log buf.

Definition YiMt(start en site:S)lower bs arr:=
(exists e,YD9 start site e lower) /\
(YiMs start lower ->YdV start en bs arr ->YdV start site bs arr/\YLf start site lower bs).

Theorem YiMu input ctxt s0 k en m e site first lower bs pl rows n bo arr ws cells:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Y4u start en m e first lower bs pl rows n bo arr ws cells ->
caller_path Ym0 YcS site(Yde false)m ->
Y4v start site e lower ->
(forall prop,Yui e bs prop ->Yui site bs prop) ->
YiMt start en site lower bs arr.
Proof.
intros D start U P Index Path Via Rows.
split.
{ exists e;split;[exact Via|exists en,m,first,bs,pl,rows,n,bo,arr,ws,cells;exact Index]. }
intros Links Cache.
destruct(YiMr input ctxt s0 k en m e first lower bs pl rows n bo arr ws cells
D U P Index(Links en m e first bs pl rows n bo arr ws cells Index)Cache)as(Ready&tx&log&buf&Ts&J&Layout).
split.
2:{ exists e,pl,rows,n,bo,arr,tx,log,buf;split;[exact Via|].
destruct Via as(_&_&_&_&_&_&_&_& (_&_&_&_&Keys) &_).
rewrite(Keys(strlit "ts")(or_introl eq_refl)),
(Keys(strlit "journal")(or_intror(or_intror(or_intror(or_intror(or_introl eq_refl)))))).
exact(conj Ts(conj J Layout)). }
destruct Index as(R&Fresh&PathE&_).
assert(First:first_before YeB Ym0(Yde false)=Some Yd9)
by(vm_compute;reflexivity).
destruct(Ywy YeB Ym0 _ _ _ _ _ Path First)as(other&Head&Tail).
pose proof(YYB _ _ _ _ _ _ Head PathE)as ->.
destruct Via as(_&_&_&_&_&_&_&_&Frame&Keep).
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(YQ _ _ _ _ Fresh(path_mapped _ _ _ _ M R))as Mm.
exact(YiMp start e site bs arr(YP _ _(proj1 Mm)_ _(cut_path_reaches _ _ _ _ _ PathE))Tail Rows Frame Keep Ready).
Qed.
End QBP.

Module QcSY.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaA QcM Qar QY QNG QaH Qd5 QEU QN Qaq Qas Qcj QcL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Lemma YiMv {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first ak ws item:
YcV s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first ->
Ycx bs pl rows n bo arr tx log buf(YnP ws item)s ->
Yan s msg 152 first ->Yan s msg 160 ak ->w2n first+88<=w2n ak ->
sourceBase<=w2n ws ->YbU s tx ws item ->
exists hp old fresh warm,
Ygl s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first hp old fresh warm/\
(forall r,List.In r((old++fresh)++warm) ->Yav(YnP ws item)r).
Proof.
intros Active(_&_&Away) (_&A) (_&K)Gap Base Cache.
destruct Active as(hp&old&fresh&warm&H&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh,warm;split.
- refine(conj H(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj W(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 Group)].
intros r I;destruct(proj1 Group r I)as(R&Clear).
exact(conj(YaQ s hp r R)Clear).
- intros r I;apply in_app_or in I as[Old|New].
+refine(Away hp old fresh H Bl Tr _ r Old).
split.
*intros x X;destruct(proj1 Group x(in_or_app _ _ _(or_introl X)))as(R&Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
*intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
+assert(Higher:w2n first<=w2n(Yx r)).
{ unfold message_access_rows in W.
inversion W as[|a u aa us U Tail];subst.
inversion Tail as[|b v bb vs V Rest];subst.
inversion Rest;subst.
pose proof(proj2(proj1 U))as E;pose proof(proj2(proj1 V))as E'.
change(Yj s msg 152=panSem.Word(Yx u))in E.
change(Yj s msg 160=panSem.Word(Yx v))in E'.
rewrite A in E;rewrite K in E';injection E as Eq;injection E' as Eq'.
destruct New as[<-|[<-|[]]];[rewrite<-Eq;lia|rewrite<-Eq';lia]. }
intros b k c len J Seg.
pose proof(YkU s tx ws item Base Cache b k J)as(_&_&Bound).
pose proof(proj1(proj1 Group r(in_or_app _ _ _(or_intror New))))as R.
pose proof(YtS s hp r c len(YaQ s hp r R)Seg).
unfold YU;lia.
Qed.
End QcSY.

Module QcSZ.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import Qeb Qb2 QcM Qol QhF Qar QY Qah QU Qcl QQ QEU Qbs Qac QN Qaq Qas Qm1 Qkj QaQ Qad Qbt QaW QcL.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Import Qno Qbd QT.
Definition YiMw {F}(s t:state 64 F):=
evaluate(YdX 8 "addr",s)=(None,t) \/
exists ret,evaluate(Yh guestFn_record_pre_state_read,s)=(Some(panSem.Return ret),t).

 
Definition YiMx(bs addr:word 64)(extra:word 64->N->Prop):=
(96<=w2n addr/\w2n addr+20<=w2n bs) \/
(w2n addr+20<=dimword 64/\
forall x,Ycy addr 20 x ->exists b l,extra b l/\YB b l x).

Section Reserve.
Context {F:Type}(bs pl rows n bo arr tx log buf:word 64)(extra:word 64->N->Prop).
Local Abbreviation builder:= (BuilderKeyBuffer buf).
Local Abbreviation regular:= (Ydi(Ybq bs pl rows n log bo arr builder tx)tx).
Local Abbreviation all_regions:= (fun b k=>regular b k \/extra b k).
Local Abbreviation layout:= (Ycx bs pl rows n bo arr tx log buf).

Lemma YiMy(s:state 64 F):
layout extra s ->layout all_regions s.
Proof.
intros(G&Fit&Apart);split;[exact G|split].
- destruct G as(h&_&_&P&_&_&_&_&_&_&_&_&_&_&Bound).
intros hp H b k[R|X];[|exact(Fit hp H b k X)].
unfold Yo in H;rewrite P in H;injection H as<-;exact(Bound b k R).
- intros hp old fresh H Bl Tr Gr r I b k c l[R|X];[exact(proj2(proj1 Gr r I)b k c l R)|exact(Apart hp old fresh H Bl Tr Gr r I b k c l X)].
Qed.

Lemma YiMz(s t:state 64 F)addr:
mapped s ->layout extra s ->
YiMx bs addr extra ->Ya s(strlit "addr")addr ->YiMw s t ->
layout extra t/\Yb8 all_regions s t.
Proof.
intros M Layout Query Addr Run.
pose proof(proj1 Layout)as(hp&old&fresh&H&Al&End&BsFit&TxFit&Bs&Ts&Block&Tx&Unique&Gr&Bounds).
assert(Site:exists(block:bool)row tab en fin rv,
List.In row(if block then block_rows++[YaF]else tx_rows) /\
record_key_size row=20/\Yj s(if block then bs else tx)(record_offset row)=Word tab/\
Ya en(strlit "t")tab/\Ya en(strlit "key")addr/\Ya en(strlit "value")(n2w 1) /\
Yl en=Yl s/\evaluate(Yh guestFn_htab_set,en)=(Some(panSem.Return rv),fin) /\
Yl t=Yl fin).
{ destruct Run as[TxRun|(ret&BlockRun)].
- set(row:=Build_record_table 8 20 24 32).
assert(Member:List.In row tx_rows)by(left;reflexivity).
destruct(Ybl s tx tx_rows fresh row Tx Member)as(pre&item&post&_& (Slot&_)).
destruct(Yk9 s t 8 "addr" tx(Yx item)addr(proj1 M)Ts Slot Addr TxRun)
as(en&fin&rv&E).
exists false,row,(Yx item),en,fin,rv;exact(conj Member(conj eq_refl(conj(proj2 Slot)E))).
- assert(Member:List.In YaF(block_rows++[YaF]))by(apply in_or_app;right;left;reflexivity).
destruct(Ybl s bs _ old YaF Block Member)as(pre&item&post&_& (Slot&_)).
destruct(YoQ s t bs(Yx item)ret(proj1 M)Bs Slot BlockRun)
as(en&fin&rv&key&Entry&Exit&Input&T&K&V&Body).
unfold Ya in Input,Addr;rewrite Addr in Input;injection Input as<-.
exists true,YaF,(Yx item),en,fin,rv.
exact(conj Member(conj eq_refl(conj(proj2 Slot)(conj T(conj K(conj V(conj Entry(conj Body Exit)))))))). }
destruct Site as(block&row&tab&en&fin&rv&Member&Width&Slot&T&K&V&Entry&Body&Exit).
assert(Ge:layout all_regions en).
{ change(layout all_regions(Yl en));rewrite Entry;exact(YiMy s Layout). }
assert(Se:Yj en(if block then bs else tx)(record_offset row)=Word tab)
by(change(Yj(Yl en)(if block then bs else tx)(record_offset row)=Word tab);rewrite Entry;exact Slot).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact M).
assert(Fit:w2n bs+80<=dimword 64)by(pose proof(w2n_lt tx);lia).
assert(Room:w2n addr+20<=dimword 64)by(destruct Query as[[_ U]|[U _]];lia).
assert(Cover:forall x,Ycy addr 20 x ->exists b l,all_regions b l/\YB b l x).
{ intros x Q;destruct Query as[(Low&High)|(_&Extra)].
2:{ destruct(Extra x Q)as(b&l&R&C);exists b,l;exact(conj(or_intror R)C). }
destruct(Yxr bs pl rows n log bo arr builder tx addr 20 Low High Fit x Q)as(b&l&R&C).
exists b,l;exact(conj(or_introl R)C). }
destruct(YeaF bs pl rows n bo arr tx log buf all_regions en fin block row tab addr(n2w 1)rv
Ge Member Se Me T K V ltac:(rewrite Width;lia)ltac:(rewrite Width;exact Cover)Body)as(Done&Words).
- split.
+change(layout extra(Yl t));rewrite Exit.
destruct Done as(G&Range&Away);split;[exact G|split].
*intros h P b l X;exact(Range h P b l(or_intror X)).
*intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
+intros b len a O C;change(memory(Yl t)a=memory(Yl s)a);rewrite Exit,<-Entry;exact(Words b len a O C).
Qed.
End Reserve.

Lemma YiN0 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item addr(extra:word 64->N->Prop):
(forall b len,YnP ws item b len ->extra b len) ->
mapped s ->Ycx bs pl rows n bo arr tx log buf extra s ->
YbU s tx ws item ->Ycd s ws bs ->
YiMx bs addr extra ->Ya s(strlit "addr")addr ->YiMw s t ->
Ycx bs pl rows n bo arr tx log buf extra t/\
YbU t tx ws item/\Ycd t ws bs.
Proof.
intros Incl M Layout Cache Place Query Key Run.
destruct(YiMz bs pl rows n bo arr tx log buf extra s t addr M Layout Query Key Run)as(Next&Keep).
assert(Keys:memaddrs t=memaddrs s/\be t=be s/\FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws")).
{ destruct Run as[R|(ret&R)];destruct(evaluate_invariants _ _ _ _ R)as(D&_&B&_);refine(conj D(conj B _)).
- exact(Yap _ _(proj1 decoder_keeps_ws)(YdX 8 "addr",s)(proj1 M)ltac:(vm_compute;reflexivity)_ t R).
- exact(Yap _ _(proj1 decoder_keeps_ws)(Yh guestFn_record_pre_state_read,s)(proj1 M)ltac:(vm_compute;reflexivity)_ t R). }
destruct Keys as(Dom&Byte&Gl).
split;[exact Next|split].
- refine(Yis s t tx tx ws item Cache(N.le_refl _)Gl Dom Byte _).
+intros p k a J C;exact(Keep p k a(or_intror(Incl _ _ J))C).
- destruct Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrg s t ws bs lo hi(Yx item)Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp&_&_&Ptr&_).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
+left;left;right;right;right;right;right;split;reflexivity.
+unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
Qed.
End QcSZ.

Module QcSa.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QgG QcM Qol QhF QY QT Qah QQ QEU Q2d QcSZ QN Qaq Qas Qm1 Qaz QcL.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Lemma YiN1 {F}(s t:state 64 F)bs pl rows n bo arr tx log buf ws item rv(extra:word 64->N->Prop):
(forall b len,YnP ws item b len ->extra b len) ->
let key:=YE bs in
mapped s ->Ycx bs pl rows n bo arr tx log buf extra s ->
YbU s tx ws item ->Ycd s ws bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n key+64<=w2n b) ->
FLOOKUP(globals s)(strlit "sk_buf")=Some(ValWord key) ->
w2n bs+80<=w2n key ->w2n key+64<=w2n tx ->
evaluate(Yh guestFn_get_code,s)=(Some(panSem.Return rv),t) ->
Ycx bs pl rows n bo arr tx log buf extra t/\
YbU t tx ws item/\Ycd t ws bs.
Proof.
intros Incl key M Layout Cache Place Gap K Low High Run.
pose proof(YiMy bs pl rows n bo arr tx log buf extra s Layout)as Full.
destruct(Yemm bs pl rows n bo arr tx log buf _ s t rv M Full
(or_introl(active_key_region bs pl rows n bo arr tx log _))K Low High Run)as(Done&Keep).
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- destruct Done as(G&Range&Away);split;[exact G|split].
+intros h P b l X;exact(Range h P b l(or_intror X)).
+intros h os fs P Bl Tr Group r I b l c k X;exact(Away h os fs P Bl Tr Group r I b l c k(or_intror X)).
- pose proof Cache as(_& (_&Slot) &_&Room&_).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
split.
+refine(Yis s t tx tx ws item Cache(N.le_refl _)_ Dom Byte _).
*exact(Yap _ _(proj1 decoder_keeps_ws)(Yh guestFn_get_code,s)(proj1 M)ltac:(vm_compute;reflexivity)_ t Run).
*intros b len a J C;apply(Keep b len a(or_intror(Incl _ _ J))C).
fold key;destruct C as[L R];destruct J as[(-> & ->)|Seg];[lia|specialize(Gap b len Seg);lia].
+exists lo,hi;split;[exact Min|].
apply(Yrg s t ws bs lo hi(Yx item)Forest Eq Room).
pose proof(proj1(proj2 Layout))as Fit.
destruct(proj1 Layout)as(hp&_&_&Ptr&_).
pose proof(proj1(Fit hp Ptr ws 40(Incl _ _(or_introl(conj eq_refl eq_refl)))))as W.
intros a A B;apply(Keep(n2w 88)(w2n bs+80-88)a).
*left;left;right;right;right;right;right;split;reflexivity.
*unfold YB;change(w2n(n2w 88:word 64))with 88;lia.
*fold key;lia.
Qed.
End QcSa.

Module QcSb.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QFb QcM Qol QhF Qcw Qar QY QT Qah QNG QlK QEU QGJ Qai Qaf QJ Qcd Qcq Qaa QN Qas QG Qm1 Qcj Qf7 Qgg QcL.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem YiN2 input ctxt s0 k sys s t rv lower bs pl rows n bo arr tx log buf ws item(extra:word 64->N->Prop):
(forall b len,YnP ws item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys after_block_read s ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra s ->
Ya9 start ws ->YbU s tx ws item ->Ycd s ws bs ->
evaluate(after_block_read,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
Ycx bs pl rows n bo arr tx log buf extra t/\
YbU t tx ws item/\Ycd t ws bs.
Proof.
intros Incl D start Sys At U P Layout(Sp&_&_&nib&K&Low)Cache Place Run Cut.
pose proof Layout as((hp&old&fresh&Ptr&Al&Hi&BT&TH&_) &Bounds&_).
pose proof Cache as(_& (_&Slot) &_&Room&Ready).
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
pose proof(Yn _ _ _ _ _ _ Sys At)as Site.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ Site)as C.
pose proof(eq_trans(Ykc input ctxt s0 k sys _ s D Sys At)K)as Nib.
assert(Keep:forall a,w2n ws<=w2n a ->w2n a+8<=w2n hp ->memory t a=memory s a).
{ intros a A B;apply(YjQ s t a rv C);[|exact Run].
exact(initialized_witness_word input ctxt s0 k s t hp nib a lower rv D Site Ptr Hi B Nib ltac:(lia)ltac:(lia)U P Run Cut). }
destruct(evaluate_invariants _ _ _ _ Run)as(Dom&_&Byte&_).
split.
- destruct(Yho after_block_read s t(w2n hp)rv C eq_refl eq_refl eq_refl
(ex_intro _ hp(conj Ptr(conj(N.le_refl _)Hi)))Run)as(next&H&Span).
pose proof(Yd7c input ctxt s0 k sys s t lower bs pl rows n bo arr tx log(BuilderKeyBuffer buf)rv
D Sys At U P(proj1 Layout)ltac:(lia)Run Cut)as Group.
refine(YZA s t bs pl rows n bo arr tx log buf _ hp next Layout Group Ptr H ltac:(lia)Dom Byte _).
intros;apply Keep;lia.
- split.
+refine(Yis s t tx tx ws item Cache(N.le_refl _)_ Dom Byte _).
*exact(Yap _ _(proj1 decoder_keeps_ws)(after_block_read,s)C ltac:(vm_compute;reflexivity)_ t Run).
*intros b len a J[L R];pose proof(Bounds hp Ptr b len(Incl _ _ J))as(_&_&Bound).
apply Keep;[|lia]. destruct J as[(-> &_)|Seg];[lia|].
pose proof(YtS s tx item b len(YaQ _ _ _ Ready)Seg);lia.
+exists lo,hi;split;[exact Min|].
apply(Yrg s t ws bs lo hi(Yx item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
End QcSb.

Module QcSc.
Import Base Classical.
Import words.
Import finite_map.
Import string.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import QcM QhF Qcw QT QU Qaj QQ QEU Qab Qai QiL QJ QaV Qcd Qac QcSZ QcSb Qaa QN QG QcL.
Open Scope N_scope.

Import Parameters.
Import SourceSemantics.
Local Opaque guestAst Yi.
Import lemmas.
Import alignment.
Theorem YiN3 input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf ws item target rv(extra:word 64->N->Prop):
(forall b len,YnP ws item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys block_lookup_tail st ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
Ycx bs pl rows n bo arr tx log buf extra st ->
Ya9 start ws ->YbU st tx ws item ->Ycd st ws bs ->
Ya st(strlit "addr")target ->YiMx bs target extra ->
evaluate(block_lookup_tail,st)=(Some(panSem.Return rv),last) ->lower<=clock last ->
Ycx bs pl rows n bo arr tx log buf extra last/\
YbU last tx ws item/\Ycd last ws bs.
Proof.
intros Incl D start Sys Site U P Layout Work Cache Place Addr Query Run Time.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Site))as Ms.
set(Packet:=fun u:state 64 HostMemory.HostMemory=>Ycx bs pl rows n bo arr tx log buf extra u/\
YbU u tx ws item/\Ycd u ws bs).
assert(G:Packet st)by exact(conj Layout(conj Cache Place)).
change(Packet last).
destruct(Yph _ _ st last target rv(reached_root block_lookup_tail st)(proj1 Ms)Addr Run)as[Eq|(en&fin&before&done_&v&AtMark&Entry&Key&Mark&Next&_&AtW&Read&Exit)].
- change(Packet(Yl last));rewrite Eq;exact G.
- assert(MarkG:Packet en)by(change(Packet(Yl en));rewrite Entry;exact G).
assert(Me:mapped en)by(change(mapped(Yl en));rewrite Entry;exact Ms).
destruct MarkG as(L&C&B).
pose proof(YiN0 en fin bs pl rows n bo arr tx log buf ws item target extra Incl Me L C B Query Key(or_intror(ex_intro _ v Mark)))as Fin.
assert(Gw:Packet before)by(change(Packet(Yl before));rewrite Next;exact Fin).
pose proof(YaO _ _ _ _ AtW)as End;rewrite Run,Read in End;cbn[snd]in End.
destruct Gw as(Lw&Cw&Bw).
change(Packet(Yl last));rewrite Exit.
exact(YiN2 input ctxt s0 k sys before done_ rv lower bs pl rows n bo arr tx log buf ws item extra Incl
D Sys(Yn _ _ _ _ _ _ Site AtW)U P Lw Work Cw Bw Read ltac:(lia)).
Qed.
End QcSc.

Module QcSd.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qeb Qb1 QgK QcM Qol QhF Qar QY QT Qah Qx1 QU Qau QBs Qaj Qca QNQ QQ QMe QEU QGJ Qab Qai Qc8 QJ QaV Qcd Qac QcSa QcSc QcSZ Qbo Qbn9 Qaa QN Qas QG Qm1 Qaz QcL.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiN4 input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev(extra:word 64->N->Prop):
(forall b len,YnP world item b len ->extra b len) ->
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->
Ya9 start world ->YbU ex tx world item ->Ycd ex world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
Ycx bs pl rows n bo arr tx log buf extra ex ->
Ya ex(strlit "addr")target ->YiMx bs target extra ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
Ycx bs pl rows n bo arr tx log buf extra ef/\
YbU ef tx world item/\Ycd ef world bs.
Proof.
intros Incl D start At SiteEx U P Time Bs Lo EndTx Work Cached Placed Gap Init KeyEx Query Call.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yae _ _ _ D)as Bs0.
pose proof(path_mapped _ _ _ _ Ms SiteEx)as Mex.
destruct(YcvF _ _ _ _ target ev(reached_root _ ex)(proj1 Mex)KeyEx Call)
as(mark&after&result&value&lookup&codefin&cv&Addr&Frame&Mark&AfterAt&After&Site&Code&CodeKey&Ef&Credit&Slice&Memory&Carry).
set(Packet:=fun u:state 64 HostMemory.HostMemory=>Ycx bs pl rows n bo arr tx log buf extra u/\
YbU u tx world item/\Ycd u world bs).
assert(Step:forall x y,mapped x ->Packet x ->Ya x(strlit "addr")target ->
evaluate(YdX 8 "addr",x)=(None,y) ->Packet y).
{ intros x y Mx(L&C&Q)A R.
exact(YiN0 x y bs pl rows n bo arr tx log buf world item target extra Incl Mx L C Q Query A(or_introl R)). }
assert(Mm:mapped mark)by(change(mapped(Yl mark));rewrite Frame;exact Mex).
assert(Pm:Packet mark)by(change(Packet(Yl mark));rewrite Frame;exact(conj Init(conj Cached Placed))).
pose proof(Step mark after Mm Pm Addr Mark)as Pa.
pose proof(YQ _ _ _ _ Mark Mm)as Ma.
assert(AddrA:Ya after(strlit "addr")target).
{ destruct(Yc1 mark after None _ _ Mark)as(pc&l&sh&v&m&Ent2&Ev&Eq&Names);unfold Ya;rewrite Names;exact Addr. }
assert(Result:Packet result).
{ destruct(Yx3 _ _ after result target value AfterAt(proj1 Ma)AddrA After)
as[Hit|(second&st&last&rv&SecondAddr&Entry&Second&St&Read&Final)].
- change(Packet(Yl result));rewrite Hit;exact Pa.
- assert(M2:mapped second)by(change(mapped(Yl second));rewrite Entry;exact Ma).
assert(P2:Packet second)by(change(Packet(Yl second));rewrite Entry;exact Pa).
destruct(Step second st M2 P2 SecondAddr Second)as(Layout&Ready&Place).
assert(AddrS:Ya st(strlit "addr")target).
{ destruct(Yc1 second st None _ _ Second)as(pc&l&sh&v&m&Ent2&Ev&Eq&Names);unfold Ya;rewrite Names;exact SecondAddr. }
pose proof(YaO _ _ _ _ St)as Tst;rewrite Call,Read in Tst;cbn[snd]in Tst.
change(Packet(Yl result));rewrite Final.
exact(YiN3 input ctxt s0 k sys st last lower bs pl rows n bo arr tx log buf world item target rv extra Incl
D At(Yn _ _ _ _ _ _ SiteEx St)U P Layout Work Ready Place AddrS Query Read ltac:(lia)). }
destruct Result as(Lr&Cr&Pr).
pose proof(proj1 Lr)as Gr.
pose proof Gr as(hp2&old2&fresh2&Ptr2&Al2&Hi2&Fit2&TFit2&B2&_).
destruct(Memory hp2 Mex Ptr2 Hi2)as(next&Hn&Span2&Ts2&Dom&Byte&Keep).
pose proof(Yn _ _ _ _ _ _ SiteEx Site)as SiteM.
pose proof(Yn _ _ _ _ _ _ At SiteM)as CodeAt.
assert(Aln:aligned 3 next)by(exact(YXY start lookup next M Bs0 CodeAt Hn)).
assert(Bn:FLOOKUP(globals lookup)(strlit "bs")=FLOOKUP(globals result)(strlit "bs")).
{ rewrite B2,<-Bs;exact(proj2(Yak _ _(proj1 Qc8.block_pointer_after_init) (Yh guestFn_process_unchecked_system_transaction)sys _ lookup(proj1 Ms)eq_refl SiteM)). }
assert(Gl:YaZ lookup bs pl rows n bo arr tx log(BuilderKeyBuffer buf)).
{ apply(Yd4p result lookup bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp2 next);try assumption.
intros a _ Bound;exact(Keep a Bound). }
destruct(Ymz input ctxt s0 k sys _ lookup D At SiteM)as(owner2&B3&Buf).
pose proof Gl as(h3&o3&f3&_&_&_&_&_&BG&_);rewrite BG in B3;injection B3 as<-.
pose proof(YZA result lookup bs pl rows n bo arr tx log buf _ hp2 next Lr Gl Ptr2 Hn(proj1 Span2)Dom Byte(fun a _ H=>Keep a H))as Ll.
assert(W:FLOOKUP(globals lookup)(strlit "ws")=FLOOKUP(globals result)(strlit "ws")).
{ rewrite(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)system_keeps_cache_pointer SiteM)).
rewrite(Yap _ _(proj1 decoder_keeps_ws) (YmO(Yh guestFn_get_account_optional),after)
(proj1 Ma)ltac:(vm_compute;reflexivity)_ result After).
symmetry;exact(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _(proj1 Ms)system_keeps_cache_pointer(Yn _ _ _ _ _ _ SiteEx AfterAt))). }
assert(Cl:YbU lookup tx world item).
{ refine(YBS result lookup tx tx world item Cr(N.le_refl _)Dom Byte W _).
intros;apply Keep;lia. }
assert(Pl:Ycd lookup world bs).
{ destruct Pr as(lo&hi&Min&Forest).
pose proof Forest as(tab0&_&_&_&_&Eq&End&_).
pose proof Cr as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrg result lookup world bs lo hi(Yx item)Forest Eq Room).
intros;apply Keep;lia. }
pose proof(YiN1 lookup codefin bs pl rows n bo arr tx log buf world item cv extra Incl(path_mapped _ _ _ _ M CodeAt)
Ll Cl Pl Gap Buf Lo EndTx Code)as Fin.
change(Packet(Yl ef));rewrite Ef;exact Fin.
Qed.

Theorem YiN5 input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock ef ->FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
w2n bs+80<=w2n(YE bs) ->w2n(YE bs)+64<=w2n tx ->
Ya9 start world ->YbU ex tx world item ->Ycd ex world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
Ycx bs pl rows n bo arr tx log buf(YnP world item)ex ->
Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
Ycx bs pl rows n bo arr tx log buf(YnP world item)ef/\
YbU ef tx world item/\Ycd ef world bs.
Proof.
intros D start At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key Low High Call.
exact(YiN4 input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev
(YnP world item) (fun _ _ H=>H)D At Site U P Time Bs Lo EndTx Work Cached Placed Gap Init Key
(or_introl(conj Low High))Call).
Qed.
End QcSd.

Module QcSe.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QcM QhF Qar QT Qcc Qau Qb0Z Qaj QaC QQ QEU Qai Qc1 QJ Qcd Qwh QeW QN Qaq Qas QG Qaz QcL Qad QjY QNQ Qaf Qac Qah Qan.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

 
Theorem YiN6 input ctxt s0 k sys m lower bs bo arr pl rows n cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
lower<=clock sys ->YbP sys bo arr pl rows n bs cell ->
YdV start sys bs arr ->
evaluate(Qc1.fresh_tx_call,sys)=(None,m) ->
exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Ya9 start world/\YaC sys world item/\
YbU m tx world item/\Ycd m world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
Ycx bs pl rows n bo arr tx log buf(YnP world item)m.

Proof.
intros D start U P At Time Cat Cache Fresh.
pose proof Cat as((B&_&_&Low&End&_) &_&
(hp&log&buf&items&r&H&J&Kb&Al&AB&Space&Bind&Group&Unique&Bounds&_) &_).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(Yae _ _ _ D)as Base.
assert(Site:reached QG.entry_call start Qc1.fresh_tx_call sys)
by(eapply reached_child;[exact At|apply seq_left_run]).
destruct(YefE start sys m lower bs pl rows n bo arr log(BuilderKeyBuffer buf)M Base Site U P Time Fresh
ltac:(lia)B(ex_intro _ hp(ex_intro _ items(conj H(conj Bind(conj Group(conj Unique Bounds)))))))as(tx&Active).
exists tx,log,buf;split.
{ pose proof Active as(stop&old&new&_&_&_&_&_&_&Ts&_).
destruct(YtI start sys m lower M Base Site U P Time Fresh)as(v&Hv&Tv&_).
unfold Yo in H,Hv;rewrite H in Hv;injection Hv as<-;rewrite Ts in Tv;injection Tv as<-.
destruct Cat as(_&_&_&hh&dir&parts&records&zones&kb&floor&_&_&_&_&_&Span&_);lia. }
split;[exact J|split;[exact Kb|]].
destruct(prior_cache_allocate start sys m lower bs pl rows n bo arr tx log buf M Base U P Site Time Fresh
(YiLp input ctxt s0 k sys lower bs bo arr pl rows n cell log D U P At Time Cat J Cache)Active)as(world&item&Work&Ready&Place&Gap&Layout).
exists world,item;refine(conj Work(conj _(conj Ready(conj Place(conj _ Layout))))).
2:{ intros b len Seg;destruct(Gap b len Seg)as(K&J0&A&_);exact(conj K(conj J0 A)). }
destruct(fresh_tx_site_heap start sys Qc1.fresh_tx_call M Base eq_refl Site)
as(h&Ptr&Low0&High0&Align).
destruct(YtI start sys m lower M Base Site U P Time Fresh)as(v&Hv&Tv&_&Dom&Byte&Words).
pose proof Active as(stop&old&new&_&_&_&_&_&_&Ts&_).
unfold Yo in Hv;rewrite Ptr in Hv;injection Hv as<-;rewrite Ts in Tv;injection Tv as<-.
assert(Min:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work)).
exists tx;refine(conj Ptr(conj Align(conj High0(conj Min _)))).
refine(YBS m sys tx tx world item Ready(N.le_refl _) (eq_sym Dom)(eq_sym Byte)_ _).
- symmetry;exact(Yap _ _(proj1 YiLn)(Qc1.fresh_tx_call,sys)
(YP _ _(proj1 M)_ _ Site)(proj2 YiLn)_ m Fresh).
- intros a L U0;symmetry;apply Words;unfold sourceBase in Min;lia.
Qed.
End QcSe.

Module QcSf.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QhF QT QU Qcc Qau QNF Qaj QaC QF0 QQ QEU Qab Qai Qc1 QJ QiB Qcd QeW QcSd QcSe Qbo QN Qaq Qas QG Qaz Qn4 QpH QpM QcL QcM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiN7 input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock sys ->
lower<=clock ef ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
evaluate(Qc1.fresh_tx_call,sys)=(None,mid) ->
QJ.entry_call mid(strlit "ext_code_of")[Var Local(strlit "target")](Yh guestFn_ext_code_of)ls rt ->
evaluate(Yh guestFn_ext_code_of,set_locals ls(dec_clock mid))=(Some(panSem.Return ev),ef) ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Y4d mid ->
exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Ya9 start world/\YaC sys world item/\
YbU(set_var(strlit "code")ev(set_locals(locals mid)ef))tx world item/\Ycd(set_var(strlit "code")ev(set_locals(locals mid)ef))world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
Ycx bs pl rows n bo arr tx log buf(YnP world item)(set_var(strlit "code")ev(set_locals(locals mid)ef)).

Proof.
intros D start At U P Cut Time Cat Cache Lo Fresh Ent Call Rmid.
pose proof(proj1(proj1 Cat))as Bs.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M At)as Ms;pose proof(Yae _ _ _ D)as Bs0.
pose proof(YQ _ _ _ _ Fresh Ms)as Mm.
destruct(Yef9 mid ls rt(proj1 Mm)Ent)as(target&Key&KeyEx).
assert(KeyS:Ya sys(strlit "target")target).
{ destruct(Yc1 sys mid None _ _ Fresh)as(sub&lk&rk&vk&fk&En&Body&Fr&Names).
unfold Ya in Key|-*;rewrite Names in Key;exact Key. }
destruct(YcRP start sys target(proj1 M)At KeyS)as(g&Member&Actual).
destruct(YcRS start sys g M Bs0 At Member)as(ptr&G&TLo&_);rewrite Actual in G;injection G as<-.
destruct(Y7h input ctxt s0 k sys target D At KeyS)as(owner0&B&THi);rewrite Bs in B;injection B as<-.
assert(SiteEx:reached(Yh guestFn_process_unchecked_system_transaction)sys(Yh guestFn_ext_code_of)(set_locals ls(dec_clock mid))).
{ eapply reached_child;[exact Rmid|change Y4d with(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yla);exact(bound_run _ _ _ _ _ _ _ ls rt Ent)]. }
destruct(YiN6 input ctxt s0 k sys mid lower bs bo arr pl rows n cell
D U P At Cut Cat Cache Fresh)as(tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Ready&Place&Gap&Layout).
pose proof(YiN5 input ctxt s0 k sys(set_locals ls(dec_clock mid))ef lower bs pl rows n bo arr tx log buf world item target ev
D At SiteEx U P Time Bs Lo EndTx Work Ready Place(fun b len I=>proj1(Gap b len I))Layout KeyEx
ltac:(unfold sourceBase in TLo;lia)ltac:(lia)Call)as(L&C&Q).
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;exact(conj Work(conj OriginCache(conj C(conj Q(conj Gap L))))).
Qed.
End QcSf.

Module QcSg.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaB QhF QT Qcc QaC QEU Qai Qaf Qc1 QJ QaV QiB Qcd Qac QeW QcSf QgB QN Qaq Qas QG Qaz Qn4 Qam QcL QcM.
Open Scope N_scope.
Local Opaque evaluate guestAst Yi.

Theorem YiN8 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists ready last,reached(Yh guestFn_process_unchecked_system_transaction)sys Yla ready/\
evaluate(Yla,ready)=(Some(panSem.Return ret),last) /\Yl fin=Yl last/\lower<=clock last/\
exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Ya9 start world/\YaC sys world item/\
YbU ready tx world item/\Ycd ready world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
Ycx bs pl rows n bo arr tx log buf(YnP world item)ready.

Proof.
intros D start At U P Cut Run Cat Cache Lo.
pose proof(evaluate_clock _ _ _ _ Run)as Time.
pose proof(YP _ _(evaluate_decls_functions _ guestAst s0 D:code start=Yi)_ _ At)as C.
pose proof Run as SeqRun.
change(evaluate(Seq Qc1.fresh_tx_call Y4d,sys)=(Some(panSem.Return ret),fin))in SeqRun.
destruct(YaD Qc1.fresh_tx_call _ _ _ _ eq_refl SeqRun)as(mid&Fresh&Tail).
assert(Mid:reached(Yh guestFn_process_unchecked_system_transaction)sys Y4d mid)
by(eapply reached_child;[apply reached_root|exact(seq_right_run _ _ _ _ Fresh)]).
change(evaluate(DecCall(strlit "code")(Comb[One;One])(strlit "ext_code_of")[Var Local(strlit "target")]Yla,mid)=(Some(panSem.Return ret),fin))in Tail.
destruct(YJS _ _ _ _ _ _ _ _ _ _ Mid Tail)as(vs&pc&ls&rt&ev&ef&last&Args&Look&SiteEx&Call&Post&Running&Exit).
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
pose proof(Yai _ _ _ _ _ _ _ _ _(YP _ _ C _ _ Mid)Fn Look)as ->.
assert(Tick:clock mid<>0).
{ intro Z;rewrite evaluate_eqn in Tail;cbn[evaluate_body]in Tail;rewrite Args,Look,Z in Tail;discriminate Tail. }
pose proof(YaO _ _ _ _ SiteEx)as T;rewrite Run,Call in T;cbn[snd]in T.
pose proof(YaO _ _ _ _ Post)as E;rewrite Run,Running in E;cbn[snd]in E.
exists(set_var(strlit "code")ev(set_locals(locals mid)ef)),last;split;[exact Post|split;[exact Running|split;[exact Exit|split;[lia|]]]].
exact(YiN7 input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef
D At U P ltac:(lia)ltac:(lia)Cat Cache Lo Fresh(ex_intro _ vs(conj Args(conj Look Tick)))Call Mid).
Qed.
End QcSg.

Module QcSh.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaA Qjg Qol QhF Qar QY QT Qah QNG QKQ QU Qcc QbC Qau Qax Qan Qbh Qaj QaC QNQ QQ Qdn QGJ Qab Qai QJ QiB Qcd Qac Qfy QcSY QeW QcSg QQd Qaa QN Qaq Qas QG Qm1 Qaz QOf QPd Qad Qbp Qcj QCb QcL QcM.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example constructor_keeps_cache_pointer:
keeps_key(strlit "ws")Ynj Yla=true.
Proof. vm_compute;reflexivity. Qed.

Theorem YiN9 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->lower<=clock fin ->
evaluate(Yh guestFn_process_unchecked_system_transaction,sys)=(Some(panSem.Return ret),fin) ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists wrapper end_ msg fence first,
reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe wrapper/\
evaluate(Yhe,wrapper)=(Some(panSem.Return ret),end_) /\Yl fin=Yl end_/\
lower<=clock end_/\Ya wrapper(strlit "m")msg/\
exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Ya9 start world/\YaC sys world item/\
YbU wrapper tx world item/\Ycd wrapper world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcV wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ytb bs tx msg item/\
(forall kb,w2n kb+32<=w2n world ->
YbF wrapper world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
Proof.
intros D start At U P Cut Run Cat Cache Lo.
destruct(YiN8 input ctxt s0 k sys fin lower bs pl rows n bo arr cell ret D At U P Cut Run Cat Cache Lo)
as(ready&last&Ready&Ext&Exit&Time&tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Place&Gap&Layout).
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
destruct(Yd7g YF9 Yla Yhe ready last ret returning_system_constructor_path Ext)
as(wrapper&end_&Route&Wrap&Frames&Times).
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(Yn _ _ _ _ _ _ Ready From)as W.
pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof(proj1 Layout)as Gr.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&BT&TF&_).
destruct(Y0T sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7k start wrapper next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.

pose proof(evaluate_clock _ _ _ _ Wrap)as Tw.
destruct(YczO input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)
as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YHs _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YHs _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- exact(reached_byte_order _ _ _ _ From).
}

pose proof(Y49 ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp next Gr Fr)as G.
destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(YczT ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
pose proof(YZA ready wrapper bs pl rows n bo arr tx log buf _ hp next Layout G Ptr Hn ltac:(lia)Dom Byte(fun a _ H=>Keep a H))as New.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(proj1 Mr)constructor_keeps_cache_pointer From))as WsKeep.
assert(Cw:YbU wrapper tx world item).
{ refine(YBS ready wrapper tx tx world item Cached(N.le_refl _)Dom Byte WsKeep _).
intros;apply Keep;lia. }
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
pose proof Cached as(_& (_&Slot) &_&Room&R).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Pl:Ycd wrapper world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrg ready wrapper world bs lo hi(Yx item)Forest Eq Room).
intros;apply Keep;lia. }
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work)).
pose proof(YkU ready tx world item Base Cached)as Fit.
exists wrapper,end_,msg,hp,first;split;[exact W|split;[exact Wrap|split;[now rewrite Exit|split;[lia|split;[exact Name|]]]]].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cw|split;[exact Pl|split;[exact Gap|split;[exact Active|]]]]].
split.
- intros b len Seg;split;[exact(proj1(Gap b len Seg))|].
pose proof(proj2(proj2(Fit b len(or_intror Seg))));unfold YU;lia.
- intros kb Small;split.
+exists next;refine(conj Hn(conj Aln(conj _(conj Base _))));[lia|].
exact(Yis wrapper wrapper tx next world item Cw ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
+split.
*intros b len Jb;unfold YU;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(proj1(Gap b len Seg));lia.
*split.
-- intros b len Jb;unfold YU;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(YtS ready tx item b len(YaQ _ _ _ R)Seg);lia.
-- exact(YiMv wrapper bs pl rows n bo arr tx log buf msg hp first ak world item Active New P1 P2 GapF Base Cw).
Qed.
End QcSh.

Module QZT.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qb1 QaA QcM Qjg Qol QhF QY QNQ Qd5 Qaq Qas Qad Qbp QcL.
Open Scope N_scope.

Lemma YiNA {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first:
YcV s bs pl rows n bo arr tx log builder msg fence first ->
YaZ s bs pl rows n bo arr tx log builder.
Proof.
intros(hp&old&fresh&warm&H&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&W&Group&ND&Bounds).
exists hp,old,fresh;split;[exact H|split;[exact Al|split;[exact Cap|split;[exact BT|split;[lia|]]]]].
split;[exact B|split;[exact T|split;[exact Bl|split;[exact Tr|]]]].
split;[rewrite map_app in ND;exact(NoDup_app_remove_r _ _ ND)|].
split;[|intros b k O;exact(Bounds b k(or_introl O))].
split.
- intros x X;destruct(proj1 Group x(in_or_app _ _ _(or_introl X)))as(R&Clear).
split;[exact R|intros b l c k O;exact(Clear b l c k(or_introl O))].
- intros x y X Y;apply(proj2 Group);apply in_or_app;now left.
Qed.

Lemma YiNB {F}(x y:state 64 F)ws item kb bs pl rows n bo arr tx log builder msg fence first hp stop:
YbF x ws item kb bs pl rows n bo arr tx log builder msg fence first ->
table_heap_frame x y hp stop ->
FLOOKUP(globals y)(strlit "ws")=FLOOKUP(globals x)(strlit "ws") ->
YbF y ws item kb bs pl rows n bo arr tx log builder msg fence first.
Proof.
intros C[H Ptr Al Bounds Bs Ts D B Keep]Ws.
pose proof C as((h&H0&_&_&Low&Ready) &Apart&KeyBuf&top&old&fresh&warm&Layout&Sep).
pose proof Layout as(Ht&_&_&BT&TF&FM&MF&FH&_).
unfold Yo in H,H0,Ht;rewrite H in H0,Ht;injection H0 as<-;injection Ht as<-.
split.
+exists stop;refine(conj Ptr(conj Al(conj(proj2 Bounds)(conj Low _)))).
refine(Yis x y hp stop ws item Ready(proj1 Bounds)Ws D B _).
intros base len a R W;apply Keep.
pose proof(YkU x hp ws item Low Ready base len R);unfold YB in W;lia.
+split;[exact Apart|split;[exact KeyBuf|exists stop,old,fresh,warm;split;[|exact Sep]]].
refine(YqN x y bs pl rows n bo arr tx log builder msg fence first hp stop old fresh warm
Layout Ptr Al Bounds Bs Ts D B _).
intros a Cell;apply Keep;exact(Ys0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Layout a Cell).
Qed.

Lemma placed_cache_frame {F}(s t:state 64 F)hp stop tx bs ws item:
table_heap_frame s t hp stop ->w2n tx<=w2n hp ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
YbU s tx ws item ->Ycd s ws bs ->w2n bs<=w2n tx ->
YbU t tx ws item/\Ycd t ws bs.
Proof.
intros[H Ptr Al Bounds Bs Ts D B Keep]Limit W Ready(lo&hi&Min&Forest)Low.
split.
- refine(YBS s t tx tx ws item Ready(N.le_refl _)D B W _).
intros;apply Keep;lia.
- pose proof Forest as(tab&_&_&_&_&Eq&End&_).
destruct Ready as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrg s t ws bs lo hi(Yx item)Forest Eq Room).
intros;apply Keep;lia.
Qed.
End QZT.

Module QcSi.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaA Qjg Qol QhF Qar QY QT Qah QNG QKQ QU Qcc QbC Qau Qax Qan Qbh Qaj QaC QNQ QQ Qdn QGJ Qab QJ QiB Qcd Qac Qfy QcSY QeW QcSg QQd Qaa QN Qaq Qas QG Qm1 QOf QPd Qad Qbp Qcj QCb QcL QcM Qaz QaV Qai.
Import words.
Import QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn.
Import option.
Import asm.
Import list.
Import alist.
Import finite_map alist.
Import panSem.
Import QN QT QJ.
Import words.
Import panProps.
Import QG.
Import asm.
Import QbD QU Qdn QaY QQ Qbx QjY Qaz QaV Qai.
Import words.
Import QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo QBs Qu0 Qxj Qcw QgK Qx1.
Import asm.
Import Qdn QiB Qc1 Qaz QaV Qai.
Import words.
Import QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qca QaW Qbs Qb1 QbD QLA Qn4 QiB QpH QpM QF0 Qbo Qu0 Qxj Qcw QgK Qx1 QAI Qdn QjY.
Import asm.
Import Qb1 QgK Qca QBs Qu0 QaV Qai.
Import words.
Import QN QT QJ Qah QU QG QQ Qaa Qbx QaY Qad Qab Qaj QaQ Qau Qan Qc8 Qac Qaz Qca QaW Qbs Qb1 Qcw QgK QFb Qsm QiL.
Import asm.
Import Qbo Qn4.
Import alist.
Import QFb QiL QKd QaM QNF QcSf QcSh.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Local Example constructor_keeps_cache_pointer:
keeps_key(strlit "ws")Ynj Yla=true.
Proof. vm_compute;reflexivity. Qed.

Import QaH.

 
Theorem YiNC input ctxt s0 k sys wrapper lower bs pl rows n bo arr cell:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached(Yh guestFn_process_unchecked_system_transaction)sys Yhe wrapper ->lower<=clock wrapper ->
YbP sys bo arr pl rows n bs cell ->YdV start sys bs arr ->
w2n bs+80<=w2n(YE bs) ->
exists msg fence first,Ya wrapper(strlit "m")msg/\
exists tx log buf,w2n(YE bs)+64<=w2n tx/\FLOOKUP(globals sys)(strlit "journal")=Some(ValWord log) /\
FLOOKUP(globals sys)(strlit "bal_key_buf")=Some(ValWord buf) /\
exists world item,Ya9 start world/\YaC sys world item/\
YbU wrapper tx world item/\Ycd wrapper world bs/\
(forall b len,YZ item b len ->
(w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) /\
YU log YJ b len/\
(w2n b+len<=w2n bo+88 \/w2n arr<=w2n b)) /\
YcV wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first/\
Ytb bs tx msg item/\
(forall kb,w2n kb+32<=w2n world ->
YbF wrapper world item kb bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first) /\
Yan wrapper msg 152 first.
Proof.
intros D start At U P W Tw Cat Cache Lo.
assert(M:mapped start)by exact(conj(evaluate_decls_functions _ guestAst s0 D)(YR guestAst _ s0 D)).
pose proof(path_mapped _ _ _ _ M At)as Ms.
destruct(Yef8 sys wrapper(proj1 Ms)W)as(mid&ls&rt&ev&ef&Fresh&Ent&Call&Rmid&Ready&Route).
set(ready:=set_var(strlit "code")ev(set_locals(locals mid)ef))in*.
assert(Time:lower<=clock ef).
{ pose proof(YaE _ _ _ _(YdO _ _ _ _ _ Route))as K;change(clock wrapper<=clock ef)in K;lia. }
pose proof(YaE _ _ _ _ W)as Tsys.
destruct(YiN7 input ctxt s0 k sys lower bs pl rows n bo arr cell mid ls rt ev ef
D At U P ltac:(lia)Time Cat Cache Lo Fresh Ent Call Rmid)
as(tx&log&buf&EndTx&J&KB&world&item&Work&OriginCache&Cached&Place&Gap&Layout).
fold ready in Cached,Place,Layout.
pose proof(path_mapped _ _ _ _ Ms Ready)as Mr.
pose proof(YdO _ _ _ _ _ Route)as From.
pose proof(path_mapped _ _ _ _ Ms W)as Mw.
pose proof(proj1 Layout)as Gr.
pose proof Gr as(hp&o&f&Ptr&Al&Hi&BT&TF&_).
destruct(Y0T sys ready wrapper hp Ms Mr Ptr Hi Ready Route)
as(msg&Name&LowMsg& (next&Hn&Span) &Keep).
pose proof(Yd7k start wrapper next M(Yae _ _ _ D) (Yn _ _ _ _ _ _ At W)Hn)as Aln.

destruct(YczO input ctxt s0 k wrapper msg lower D(Yn _ _ _ _ _ _ At W)U P ltac:(lia)Name)
as(first&ak&stop&P1&P2&BaseF&BeforeF&GapF&Cold&Storage).
pose proof(proj1 Storage)as Hs;unfold Yo in Hs;rewrite Hn in Hs;injection Hs as<-.
assert(Fr:table_heap_frame ready wrapper hp next).
{ constructor;try assumption;try lia.
- exact(YHs _ _ _ _ _ _ _(proj1 Mr)(proj1 system_constructor_keys)Route).
- exact(YHs _ _ _ _ _ _ _(proj1 Mr)(proj2 system_constructor_keys)Route).
- now rewrite(proj2 Mw),(proj2 Mr).
- exact(reached_byte_order _ _ _ _ From).
}

pose proof(Y49 ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)hp next Gr Fr)as G.
destruct Fr as[_ _ _ _ Bsg Tsg Dom Byte _].
pose proof(YczT ready wrapper bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg hp first ak next Gr Ptr LowMsg Dom Byte Keep Bsg Tsg P1 P2 BaseF BeforeF GapF Cold Storage)as Active.
pose proof(YZA ready wrapper bs pl rows n bo arr tx log buf _ hp next Layout G Ptr Hn ltac:(lia)Dom Byte(fun a _ H=>Keep a H))as New.
pose proof(proj2(Yak _ _(proj1 decoder_keeps_ws)_ _ _ _
(proj1 Mr)constructor_keeps_cache_pointer From))as WsKeep.
assert(Cw:YbU wrapper tx world item).
{ refine(YBS ready wrapper tx tx world item Cached(N.le_refl _)Dom Byte WsKeep _).
intros;apply Keep;lia. }
destruct Place as(lo&hi&Min&Forest).
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
pose proof Cached as(_& (_&Slot) &_&Room&R).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
assert(Pl:Ycd wrapper world bs).
{ exists lo,hi;split;[exact Min|].
apply(Yrg ready wrapper world bs lo hi(Yx item)Forest Eq Room).
intros;apply Keep;lia. }
assert(Base:sourceBase<=w2n world)by exact(N.le_trans sourceBase(w2n YG)_ ltac:(vm_compute;discriminate) (proj1 Work)).
pose proof(YkU ready tx world item Base Cached)as Fit.
exists msg,hp,first;split;[exact Name|].
exists tx,log,buf;split;[exact EndTx|split;[exact J|split;[exact KB|]]].
exists world,item;split;[exact Work|];split;[exact OriginCache|split;[exact Cw|split;[exact Pl|split;[exact Gap|split;[exact Active|]]]]].
split.
- intros b len Seg;split;[exact(proj1(Gap b len Seg))|].
pose proof(proj2(proj2(Fit b len(or_intror Seg))));unfold YU;lia.
- split;[|exact P1].
intros kb Small;split.
+exists next;refine(conj Hn(conj Aln(conj _(conj Base _))));[lia|].
exact(Yis wrapper wrapper tx next world item Cw ltac:(lia)eq_refl eq_refl eq_refl(fun _ _ _ _ _=>eq_refl)).
+split.
*intros b len Jb;unfold YU;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(proj1(Gap b len Seg));lia.
*split.
-- intros b len Jb;unfold YU;destruct Jb as[(-> & ->)|Seg];[lia|].
pose proof(YtS ready tx item b len(YaQ _ _ _ R)Seg);lia.
-- exact(YiMv wrapper bs pl rows n bo arr tx log buf msg hp first ak world item Active New P1 P2 GapF Base Cw).
Qed.
End QcSi.

Module Q7i.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaA Ql7 Qjg QcW QaI QaR Qy6 Qad Qcj.
Open Scope N_scope.

 
Lemma YiND {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first owns:
YcV s bs pl rows n bo arr tx log builder msg fence first ->
Y7 s bs tx msg fence first owns ->
YaU s bs tx msg fence first owns.
Proof.
intros(h&os&fs&ws&H&_&_&_&_&_&_&_&_&_&O&R&W&Group&_)
(hp&old&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds).
unfold Yo in H,Ptr;rewrite Ptr in H;injection H as<-.
assert(Ready:forall r,List.In r((os++fs)++ws) ->Ybe s hp r).
{ intros r I;exact(YaQ s hp r(proj1(proj1 Group r I))). }
assert(Live:forall r,List.In r((old++fresh)++warm) ->Ybe s hp r)
by(intros r I;exact(proj1(proj1 G r I))).
assert(E:os=old).
{ refine(Ysz s hp hp _ _ _ _ O Bl _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now left. }
assert(Fresh:fs=fresh).
{ refine(Ysz s hp hp _ _ _ _ R Tr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;left;apply in_or_app;now right. }
assert(Warm:ws=warm).
{ refine(Ysz s hp hp _ _ _ _ W Wr _ _);intros r I;[apply Ready|apply Live];apply in_or_app;now right. }
subst os fs ws.
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj _(conj ND Bounds))))))))))))))).
split;[|exact(proj2 G)].
intros r I;exact(conj(proj1(proj1 Group r I))(proj2(proj1 G r I))).
Qed.

Lemma YiNE {F}(s:state 64 F)bs pl rows n bo arr tx log builder msg fence first world item kb:
YcV s bs pl rows n bo arr tx log builder msg fence first ->
YbF s world item kb bs pl rows n bo arr tx log builder msg fence first ->
YaU s bs tx msg fence first
(Ymo world item bs pl rows n bo arr tx log builder fence first).
Proof.
intros Active Prefix.
exact(YiND s bs pl rows n bo arr tx log builder msg fence first _ Active
(YEF _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix)).
Qed.
End Q7i.

Module QcSj.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Qol QhF QY Qah QbZ QZX QacU QacE QZ Qap QNQ QQ Qai Qf8 Qaf QJ QcW Qaa QN Qas QG Qm1 QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Lemma YiNF {F}(s t:state 64 F)tx bs world item:
YbU s tx world item ->Ycd s world bs ->w2n bs<=w2n tx ->
memaddrs t=memaddrs s ->be t=be s ->
FLOOKUP(globals t)(strlit "ws")=FLOOKUP(globals s)(strlit "ws") ->
(forall a,w2n world<=w2n a ->w2n a+8<=w2n tx ->memory t a=memory s a) ->
YbU t tx world item/\Ycd t world bs.
Proof.
intros C(lo&hi&Min&Forest)Low D B W Keep.
split;[exact(YBS s t tx tx world item C(N.le_refl _)D B W Keep)|].
pose proof Forest as(tab&_&_&_&_&Eq&End&_).
destruct C as(_& (_&Slot) &_&Room&_).
unfold Yj in Slot;rewrite Eq in Slot;injection Slot as ->.
exists lo,hi;split;[exact Min|].
apply(Yrg s t world bs lo hi(Yx item)Forest Eq Room).
intros;apply Keep;lia.
Qed.

Lemma YiNG {F}(start en s t:state 64 F)lower child bs tx msg fence first(owns:word 64->N->Prop)rv world item:
mapped start ->base_addr start=n2w sourceBase ->YD QG.entry_call start lower ->YC QG.entry_call start lower ->
reached QG.entry_call start YaI en ->FLOOKUP(globals en)(strlit "ev")=Some(ValWord child) ->YdS child ->YH child ->
Yj en child 112=panSem.Word msg ->reached YaI en Yfz s ->
owns fence(w2n first-w2n fence) ->YaU s bs tx msg fence first owns ->
YbU s tx world item ->Ycd s world bs ->
evaluate(Yfz,s)=(Some(panSem.Return rv),t) ->lower<=clock t ->
YaU t bs tx msg fence first owns/\YbU t tx world item/\Ycd t world bs.
Proof.
intros M B U P Root Ev Cells Fr Link At Reg G C Place Run Time.
split;[exact(Yd8p start en s t lower child bs tx msg fence first owns rv M B U P Root Ev Cells Fr Link At Reg G Run Time)|].
destruct G as(h&_&_&_&_&_&Max&BT&TF&FM&MF&FH&_).
destruct(evaluate_invariants _ _ _ _ Run)as(D&_&Byte&_).
refine(YiNF s t tx bs world item C Place ltac:(lia)D Byte _ _).
- exact(Yap _ _(proj1 decoder_keeps_ws) (Yfz,s)
(YP _ _(proj1 M)_ _(Yn _ _ _ _ _ _ Root At))ltac:(vm_compute;reflexivity)_ t Run).
- intros a _ End;change(w2n h<=scratchStart)in Max.
refine(YRH start en s t lower child msg rv a M B U P Root Ev Cells Fr Link At ltac:(lia)_ _ Run Time);
intro Eq;apply(f_equal w2n)in Eq;rewrite Yq in Eq by(pose proof(w2n_lt h);lia);lia.
Qed.
End QcSj.

Module QcSk.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import QaA Qar QEU QZT QcW Qas Qad Qcj.
Open Scope N_scope.

 
Lemma YiNH {F}(s:state 64 F)bs pl rows n bo arr tx log buf msg fence first(owns:word 64->N->Prop):
(forall b k,YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first b k ->owns b k) ->
YaU s bs tx msg fence first owns ->
Ycx bs pl rows n bo arr tx log buf owns s.
Proof.
intros Incl(hp&old&fresh&warm&Ptr&Al&Cap&BT&TF&FM&MF&FH&B&T&Bl&Tr&Wr&G&ND&Bounds).
set(regular:=YS bs pl rows n bo arr tx log(BuilderKeyBuffer buf)fence first).
assert(Group:YdP s hp regular((old++fresh)++warm)).
{ split;[|exact(proj2 G)].
intros r I;destruct(proj1 G r I)as(R&Clear).
split;[exact R|intros b k c len J;exact(Clear b k c len(Incl _ _ J))]. }
split.
- apply(YiNA s bs pl rows n bo arr tx log(BuilderKeyBuffer buf)msg fence first).
exists hp,old,fresh,warm.
refine(conj Ptr(conj Al(conj Cap(conj BT(conj TF(conj FM(conj MF(conj FH(conj B(conj T(conj Bl(conj Tr(conj Wr(conj Group(conj ND _))))))))))))))).
intros b len O;exact(Bounds b len(Incl _ _ O)).
- split.
+intros h H b len O;unfold Yo in H;rewrite Ptr in H;injection H as<-;exact(Bounds b len O).
+intros h os fs H O F' Other r I b k c len X.
assert(Sub:YdP s hp regular(old++fresh)).
{ split.
- intros x J;apply(proj1 Group);apply in_or_app;now left.
- intros x y X0 Y;apply(proj2 Group);apply in_or_app;now left. }
destruct(YpQ s hp h bs tx _ _ old fresh os fs regular _ Bl Tr Sub O F' Other)as(<- & <-).
exact(proj2(proj1 G r(in_or_app _ _ _(or_introl I)))b k c len X).
Qed.
End QcSk.

Module QcSl.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import Qb2 Ql7 QhF Qar QT QU QSJ QYN Qan Qa8 Qai Qf8 QJ QaV Qcd QaA QcM QcSZ QcSk QcSd QcW Qaa QN Qaq Qas QG Qaz Qbt QcL.
Open Scope N_scope.
Local Opaque evaluate Yi guestAst.

Theorem YiNI input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev(owns:word 64->N->Prop):
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
(forall b len,YS bs pl rows n bo arr tx log builder fence first b len ->owns b len) ->
(forall b len,YnP world item b len ->owns b len) ->
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->
reached YaI dispatch(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yaj bs tx ->w2n YG<=w2n bs ->
Ya9 start world ->YbU ex tx world item ->Ycd ex world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaU ex bs tx msg fence first owns ->
Ya ex(strlit "addr")target ->w2n target+20<=dimword 64 ->
(forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a) ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
YaU ef bs tx msg fence first owns/\
(forall a,Ykt dispatch msg a ->memory ef a=memory ex a) /\
YbU ef tx world item/\Ycd ef world bs.
Proof.
intros D start builder Reg Incl At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Room Q Run.
pose proof Order as(Lo&EndTx).
destruct(Yd9Q input ctxt s0 k sys dispatch ex ef target ev lower bs pl rows n bo arr tx log builder msg fence first owns
Reg D At Site Visit U P Time Group Order Floor Key Room Q Run)as(Post&Keep).
pose proof(Yn _ _ _ _ _ _ Site Visit)as Hit.
pose proof(YaO _ _ _ _ Hit)as T;rewrite Run in T;cbn[snd]in T.
pose proof(YiNH ex bs pl rows n bo arr tx log buf msg fence first owns Reg Group)as Layout.
destruct(YiN4 input ctxt s0 k sys ex ef lower bs pl rows n bo arr tx log buf world item target ev owns Incl
D At Hit U P ltac:(lia)Bs Lo EndTx Work Cached Placed Gap Layout Key(or_intror(conj Room Q))Run)as(_&Ready).
exact(conj Post(conj Keep Ready)).
Qed.

Theorem YiNJ input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
let builder:=BuilderKeyBuffer buf in
let owns:=Ymo world item bs pl rows n bo arr tx log builder fence first in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->
reached YaI dispatch(Yh guestFn_ext_code_of)ex ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Yaj bs tx ->w2n YG<=w2n bs ->
Ya9 start world ->YbU ex tx world item ->Ycd ex world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaU ex bs tx msg fence first owns ->
Ya ex(strlit "addr")target ->96<=w2n target ->w2n target+20<=w2n bs ->
evaluate(Yh guestFn_ext_code_of,ex)=(Some(panSem.Return ev),ef) ->
YaU ef bs tx msg fence first owns/\
(forall a,Ykt dispatch msg a ->memory ef a=memory ex a) /\
YbU ef tx world item/\Ycd ef world bs.
Proof.
intros D start builder owns At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key Low High Run.
pose proof Order as(Lo&EndTx).
pose proof(w2n_lt tx)as Bound.
assert(Q:forall a,Ycy target 20 a ->exists b len,owns b len/\YB b len a).
{ intros a A.
destruct(Yxr bs pl rows n log bo arr builder tx target 20 Low High ltac:(lia)a A)as(b&len&R&C).
exists b,len;exact(conj(or_introl(or_introl R))C). }
exact(YiNI input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item target ev owns
D(fun _ _ O=>or_introl O) (fun _ _ O=>or_intror O)At Site Visit U P Time Bs Order Floor Work Cached Placed Gap Group Key ltac:(lia)Q Run).
Qed.
End QcSl.

Module QcSm.
Import Base Classical.
Import words alignment.
Import finite_map.
Import panSem panProps.
Import mlstring.
Import string.
Import lemmas.
Import Ast.
Import SourceSemantics Parameters.
Import panLang.
Import extra.
Import Parameters.
Import SourceSemantics.
Import lemmas.
Import alignment.
Import alignment.
Import Ql7 QhF Qar QT QU QVW QacF QbG Qan Qaj QQ Qa8 Qab Qai Qf8 Qac4 QJ Qcd Qac QcSl QcW Qaa QN Qas QG QBJ Qaz QcL.
Open Scope N_scope.
Local Opaque evaluate guestAst.

Theorem YiNK input ctxt s0 k sys dispatch warmed fin key stop lower bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI dispatch ->reached YaI dispatch Yjd warmed ->
YD QG.entry_call start lower ->YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
let builder:=BuilderKeyBuffer buf in
let base:=Ymo world item bs pl rows n bo arr tx log builder fence first in
let owns:=Yah base key stop in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya9 start world ->YbU warmed tx world item ->Ycd warmed world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaU warmed bs tx msg fence first owns ->Yaj bs tx ->w2n YG<=w2n bs ->
Ya warmed(strlit "daddr")key ->aligned 3 key ->w2n key+24<=w2n stop ->evaluate(Yjd,warmed)=(None,fin) ->
exists post last,reached Yjd warmed Yn2 post/\evaluate(Yn2,post)=(None,last) /\Yl fin=Yl last/\
YaU post bs tx msg fence first owns/\YbU post tx world item/\Ycd post world bs.
Proof.
intros D start Sys Active At U P Time builder base owns Bs Work Cache Place Away G Order Floor K Al Gap Run.
assert(M:mapped start)by(split;[exact(evaluate_decls_functions _ guestAst s0 D)|exact(YR guestAst _ s0 D)]).
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys(Yn _ _ _ _ _ _ Active At)))as Mw.
pose proof(reached_root Yjd warmed)as Self;rewrite delegated_result_site in Run,Self.
destruct(YBu _ _ _ _ _ _ _ _ _ Self Run)as(vs&b&ls&sh&val&ef&last&Args&Look&Entry&Call&Shape&Resume&Tail& ->).
cbn[extra.OPT_MMAP eval]in Args;rewrite K in Args;injection Args as<-.
assert(Fn:FLOOKUP Yi(strlit "ext_code_of")=Some([(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))by(vm_compute;reflexivity).
unfold lookup_code in Look;rewrite(proj1 Mw),Fn in Look;destruct(_&&_)%bool in Look;[injection Look as<- <- <-|discriminate Look].
lazymatch type of Call with evaluate(_,?ex)=_=>pose proof(YiNI input ctxt s0 k sys dispatch ex ef lower bs pl rows n bo arr tx log buf msg fence first world item key val owns
D(fun _ _ O=>or_introl(or_introl O)) (fun _ _ O=>or_introl(or_intror O))Sys Active(Yn _ _ _ _ _ _ At Entry)U P Time Bs Order Floor Work Cache Place Away G eq_refl
ltac:(pose proof(w2n_lt stop);lia) (YrN key stop base Al Gap)Call)as(End&_&Ready)end.
eexists;exists last;split;[exact Resume|split;[exact Tail|split;[reflexivity|exact(conj End Ready)]]].
Qed.
End QcSm.

Module QcSn.
Import Base.
Import words.
Import lemmas.
Import finite_map.
Import string.
Import extra.
Import mlstring.
Import panLang.
Import panSem panProps.
Import Ast.
Import SourceSemantics Parameters.
Import Ql7 QhF QBA Qar QY QT Qah QbZ Qks QU QSJ Qnk QAN Qce Q5X Qan QZ Qap Qaj QaH QQ Qa8 Qab Qai Qjs Qf8 Qaf QJ Qcd Qac QcSl QcW QKg Qaa QN Qaq QiW Qas QG Qaz Qn4 QL8 QcL.
Open Scope N_scope.
Local Opaque evaluate. Local Transparent Yi.

Theorem YiNL input ctxt s0 k sys en ended rv lower child bs pl rows n bo arr tx log buf msg fence first world item:
evaluate_decls(set_structs ctxt(sourceInitialState input))guestAst=Some s0 ->let start:=set_clock k s0 in
reached QG.entry_call start(Yh guestFn_process_unchecked_system_transaction)sys ->
reached(Yh guestFn_process_unchecked_system_transaction)sys YaI en ->
YD QG.entry_call start lower ->
YC QG.entry_call start lower ->
lower<=clock(snd(evaluate(Yh guestFn_process_unchecked_system_transaction,sys))) ->
YdS child ->YH child ->Yan en child 112 msg ->
Ydc en child msg ->YfV en msg bs ->
let builder:=BuilderKeyBuffer buf in
let owns:=Ymo world item bs pl rows n bo arr tx log builder fence first in
FLOOKUP(globals sys)(strlit "bs")=Some(ValWord bs) ->
Ya9 start world ->YbU en tx world item ->Ycd en world bs ->
(forall b len,YZ item b len ->w2n b+len<=w2n bs \/w2n(YE bs)+64<=w2n b) ->
YaU en bs tx msg fence first owns ->
Yaj bs tx ->w2n YG<=w2n bs ->
Ygb en(child+n2w 168)%w ->
evaluate(YaI,en)=(Ydt false rv,ended) ->
exists gate z,reached YaI en Yfh gate/\
evaluate(Yfh,gate)=(Some(panSem.Return rv),z) /\Yl ended=Yl z/\
Ydc gate child msg/\YaU gate bs tx msg fence first owns/\
YbU gate tx world item/\Ycd gate world bs.
Proof.
intros D start Sys Visit Prior Saved Time Cells Fr Link(tab&Ev&ChildSlot&MsgSlot)Inputs builder owns Bs Work Cache Place Gap Group Order Floor Ord Run.
assert(M:mapped start).
{ split;[change(code s0=Yi);unfold Yi;exact(evaluate_decls_functions _ guestAst s0 D)|
change(memaddrs s0=ordinaryDomain);exact(YR guestAst _ s0 D)]. }
pose proof(path_mapped _ _ _ _ M(Yn _ _ _ _ _ _ Sys Visit))as Me.
destruct(YD7 false _ _ en ended child msg rv(reached_root _ _)
(proj1 Me)Ev Link(YEu en msg bs Inputs)Run)
as(site&last&target&At&Eq&Key&Target&Name&Final&Eval).
pose proof Inputs as(ptr&Low&High&Field&_).
rewrite Field in Target;injection Target as<-.
pose proof(path_mapped _ _ _ _ Me At)as Ms.
assert(Fn:FLOOKUP(code site)(strlit "ext_code_of")=Some(
[(strlit "addr",One)],(Yh guestFn_ext_code_of,Comb[One;One])))
by(rewrite(proj1 Ms);vm_compute;reflexivity).
change(evaluate(DecCall(strlit "rcode")(Comb[One;One])(strlit "ext_code_of")
[Var Local(strlit "recipient")](local_tail YGe),site)=(Ydt false rv,last))in Eval.
destruct(YEw false YaI en site last _ _ _ _ _ _ _ ptr rv
(proj1 Ms) (YhN(strlit "ext_code_of")eq_refl)At Fn Key Eval)
as(ex&ef&val&post&end_post&AtEx&Arg&Frame&Call&Post&Tail&FramePost&Exit&Slot&Names).
assert(Prefix:Yl ex=Yl en)by now rewrite Frame,Eq.
assert(Gx:YaU ex bs tx msg fence first owns)
by(change(YaU(Yl ex)bs tx msg fence first owns);rewrite Prefix;exact Group).
assert(Cx:YbU ex tx world item)
by(change(YbU(Yl ex)tx world item);rewrite Prefix;exact Cache).
assert(Px:Ycd ex world bs)by(change(Ycd(Yl ex)world bs);rewrite Prefix;exact Place).
pose proof Group as(hp&old&fresh&warm&_&_&_&Bf&Tf&Mf&Top&Hfirst&_).
destruct(YiNJ input ctxt s0 k sys en ex ef lower bs pl rows n bo arr tx log buf msg fence first world item ptr val
D Sys Visit AtEx Prior Saved Time Bs Order Floor Work Cx Px Gap Gx Arg ltac:(unfold sourceBase in Low;lia)ltac:(lia)Call)
as(Ge&Word&Ce&Pe).
assert(Mp:Ya post(strlit "msg")msg)by(unfold Ya;rewrite Names;[exact Name|discriminate]).
destruct(YJy _ _ _ _ msg rv(YP _ _(proj1 Me)_ _ Post)Post Mp Tail)
as(gate&z&Gate&_&Gp&R&Z).
assert(Obs:forall a,Ykt en msg a ->memory gate a=memory en a).
{ intros a Where;change(memory(Yl gate)a=memory en a);rewrite Gp,FramePost.
change(memory ef a=memory en a);rewrite(Word a Where).
change(memory(Yl ex)a=memory en a);now rewrite Frame,Eq. }
assert(Handle:Ydc gate child msg).
{ exists tab;split.
- rewrite(proj2(Yak _ _(proj1 active_writer_table)_ en _ _(proj1 Me)dispatch_keeps_ev Gate));exact Ev.
- split;unfold Yj;rewrite Obs;try assumption.
+right;split;[rewrite Yq by(pose proof(proj1 Cells);lia);pose proof(proj1 Fr);lia|exact Ord].
+left;unfold YB;rewrite Yq by(pose proof(w2n_lt hp);lia);lia. }
exists gate,z;split;[exact Gate|split;[exact R|split;[now rewrite Final,Exit|split;[exact Handle|]]]].
assert(E:Yl gate=Yl ef)by now rewrite Gp,FramePost.
change(YaU(Yl gate)bs tx msg fence first owns/\
YbU(Yl gate)tx world item/\Ycd(Yl gate)world bs).
rewrite E;exact(conj Ge(conj Ce Pe)).
Qed.
End QcSn.
